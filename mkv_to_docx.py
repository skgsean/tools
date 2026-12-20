#!/usr/bin/env python3
"""根据实际对白识别 MKV 英文字幕，接回小写续行，每分钟用红色粗体标记时间。

用法（macOS，Python 3.9+，需要 ffmpeg 和 ffprobe，无需 pip 安装包）：
  python3 mkv_to_docx.py                    # 回车扫描当前目录，或拖入路径
  python3 mkv_to_docx.py "/Volumes/TV Shows"
  python3 mkv_to_docx.py --list "S01E01.mkv"        # 查看字幕流编号
  python3 mkv_to_docx.py --check "S01E01.mkv"       # 检测各轨正文，不写入 Word
  python3 mkv_to_docx.py --track 3 "S01E01.mkv"     # 手选绝对流编号 3
  python3 mkv_to_docx.py --overwrite "/path/to/tv"  # 明确允许覆盖已有文档
"""

import argparse
import html
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unicodedata
from xml.sax.saxutils import escape
from zipfile import ZIP_DEFLATED, ZipFile


IMAGE_CODECS = {"hdmv_pgs_subtitle", "dvd_subtitle", "dvb_subtitle", "xsub"}
ENGLISH = re.compile(r"(?<![a-z])(?:english|eng|en)(?![a-z])|英[文语語]", re.I)
MIXED = re.compile(
    r"双语|雙語|中英|英中|[简繁簡]英|英[简繁簡]|bilingual|dual[ -]?sub"
    r"|中文|汉语|漢語|(?<![a-z])(?:chi|zho|chs|cht|zh|chinese)(?![a-z])", re.I)
PARTIAL = re.compile(r"\b(?:forced|signs?|foreign parts?|songs? only)\b|强制|強制|标牌|標牌", re.I)
SDH = re.compile(r"\b(?:sdh|cc|hoh)\b|closed captions?|hearing.impaired|听障|聽障", re.I)
COMMENT = re.compile(r"\b(?:commentary|commentaries)\b|解说|解說|评论音轨|評論音軌", re.I)
# 清除显示样式，保留说话人、音效、歌词、标点。
STYLE = re.compile(r"</?(?:i|b|u|s|font)(?:\s+[^>]*)?>|\{\\[^{}\n]*\}", re.I)
ENTITY = re.compile(r"&(?:#[0-9]+|#x[0-9a-fA-F]+|[a-zA-Z][a-zA-Z0-9]+);")
TIMESTAMP = r"\d{2,}:\d{2}:\d{2},\d{3}"
CUE = re.compile(rf"^\d+\n({TIMESTAMP}) --> {TIMESTAMP}[^\n]*\n", re.M)
MARKER_INTERVAL_MS = 60 * 1000
MAX_CONTINUATION_MS = 120_000  # 保持原有续行判断，不随时间标记间隔变化。


def executable(name):
    # 从 Finder、IDE 等启动 Python 时，PATH 有时不包含 Homebrew。
    found = shutil.which(name)
    if found:
        return found
    for directory in ("/opt/homebrew/bin", "/usr/local/bin"):
        found = shutil.which(name, path=directory)
        if found:
            return found
    raise RuntimeError(f"找不到 {name}，请先在终端执行 brew install ffmpeg。")


def run(*args):
    proc = subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True)
    if proc.returncode:
        error = proc.stderr.decode("utf-8", "replace").strip()
        raise RuntimeError(error[-600:] or f"{args[0]} 退出码 {proc.returncode}")
    return proc.stdout.decode("utf-8-sig")


def tracks(path):
    data = run(executable("ffprobe"), "-v", "error", "-select_streams", "s",
               "-show_entries", "stream=index,codec_name:stream_tags=language,title:"
               "stream_disposition=default,forced,hearing_impaired,comment",
               "-of", "json", str(path))
    return json.loads(data).get("streams", [])


def describe(track):
    tags = track.get("tags", {})
    flags = [k for k, v in track.get("disposition", {}).items() if v]
    return " ".join(filter(None, [f"#{track['index']}", tags.get("language", "未标语言"),
                                  track.get("codec_name", "未知格式"), tags.get("title"),
                                  ",".join(flags)]))


def english_hint(track):
    tags = track.get("tags", {})
    lang = tags.get("language", "").strip().lower().replace("_", "-").split("-")[0]
    title = tags.get("title", "")
    if MIXED.search(title):
        return False
    if lang in {"eng", "en", "english"}:
        return True
    return lang in {"", "und", "unk", "unknown"} and bool(ENGLISH.search(title))


def priority(track):
    """常规英文优先，其次 SDH/CC，强制或标识字幕放在最后。"""
    flags = track.get("disposition", {})
    title = track.get("tags", {}).get("title", "")
    partial = bool(flags.get("forced") or PARTIAL.search(title))
    sdh = bool(flags.get("hearing_impaired") or SDH.search(title))
    return partial, sdh, not flags.get("default"), track["index"]


def clean_srt(text):
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    text = ENTITY.sub(lambda m: html.unescape(m[0]), STYLE.sub("", text))
    text = re.sub(r"[\x00-\x08\x0b-\x0c\x0e-\x1f\ufffe\uffff]", "", text)
    return parse_cues(text)


def extract_tracks(path, selected):
    """正常情况只读一遍视频。临时字幕只在本机处理，退出临时目录时清理。"""
    base = [executable("ffmpeg"), "-nostdin", "-v", "error", "-copyts", "-i", str(path)]

    def mapping(track, destination):
        codec = "copy" if track.get("codec_name") == "subrip" else "srt"
        return ["-map", f"0:{track['index']}", "-c:s", codec, "-f", "srt", destination]

    if len(selected) == 1:
        track = selected[0]
        return [(track, clean_srt(run(*base, *mapping(track, "pipe:1"))))]

    results = []
    with tempfile.TemporaryDirectory(prefix="mkv-english-") as directory:
        files = [Path(directory) / f"{s['index']}.srt" for s in selected]
        command = base.copy()
        for track, target in zip(selected, files):
            command.extend(mapping(track, str(target)))
        try:
            run(*command)
            retry = False
        except RuntimeError:
            # 某条轨道不支持转换时，逐条重试，避免影响其他可读轨道。
            retry = True
        for track, target in zip(selected, files):
            try:
                text = (run(*base, *mapping(track, "pipe:1")) if retry
                        else target.read_text(encoding="utf-8-sig"))
                results.append((track, clean_srt(text)))
            except (OSError, RuntimeError, ValueError) as exc:
                print(f"  跳过 #{track['index']}，字幕读取失败：{exc}")
    if not results:
        raise RuntimeError("所有候选字幕轨都无法读取")
    return results


# 通过 macOS 自带的 NaturalLanguage 识别语言。对白作为 JSON 数据走标准输入，
# 不拼进脚本或命令行，不调用网络服务。一次处理本集所有轨道的样本。
RECOGNIZER = """
ObjC.import('Foundation');
ObjC.import('NaturalLanguage');
function run() {
    const data = $.NSFileHandle.fileHandleWithStandardInput.readDataToEndOfFile;
    const samples = JSON.parse(ObjC.unwrap($.NSString.alloc.initWithDataEncoding(
        data, $.NSUTF8StringEncoding)));
    return JSON.stringify(samples.map(function (text) {
        const detector = $.NLLanguageRecognizer.alloc.init;
        detector.processString($(text));
        const lang = ObjC.unwrap(detector.dominantLanguage) || 'und';
        const scores = ObjC.deepUnwrap(detector.languageHypothesesWithMaximum(3));
        return [lang, scores[lang] || 0];
    }));
}
"""


def recognize(samples):
    try:
        result = subprocess.run(
            ["/usr/bin/osascript", "-l", "JavaScript", "-e", RECOGNIZER],
            input=json.dumps(samples).encode(), capture_output=True, check=True, timeout=30)
        answers = json.loads(result.stdout)
        if len(answers) != len(samples):
            raise ValueError("结果数与样本数不符")
        return answers
    except (OSError, subprocess.SubprocessError, ValueError, TypeError):
        print("  系统语言识别不可用，改用本地英文词汇和字符检测。")
        return [("und", 0)] * len(samples)


WORDS = re.compile(r"[a-z]+(?:'[a-z]+)?")
COMMON = set("""the and that this those these you're we're they're what when where why how
who which it's i've i'm you'll don't can't won't didn't isn't have has had do does did i am
you your yours me my she he her him his we our us they them their is are was were will
would could should can must just with from for about by of it if but an to on at
in there here then really know think want going need come got get right look listen
something someone anything everything please thank thanks sorry hello hi hey yeah yes
good morning night welcome love time again let's all now never always back see go tell
been being talking wait help ready still believe home alone english subtitles world text""".split())
# 只有少量证据时，避免依赖 me、in、come 等多种语言共用的单词。
DISTINCT = {w for w in COMMON if len(w) > 2} - {"come", "can", "was", "all", "text"}


def language_samples(cues):
    """均匀抽取最多 120 条。检测时忽略角色名和音效，导出时保留原内容。"""
    rows = []
    foreign = 0
    for _, lines in cues:
        raw = " ".join(lines)
        if any(c.isalpha() and not c.isascii() and "LATIN" not in unicodedata.name(c, "")
               for c in raw):
            foreign += 1
        cleaned = []
        for line in lines:
            line = re.sub(r"\[[^\]]*\]|\([^)]*\)", " ", line)
            line = re.sub(r"^\s*[-–—]?\s*[A-Z][A-Z .'-]{0,32}:\s*", "", line).strip()
            if any(c.isalpha() for c in line):
                cleaned.append(line[:400])
        if cleaned:
            rows.append(cleaned)
    if len(rows) > 120:
        rows = [rows[i * (len(rows) - 1) // 119] for i in range(120)]

    # 分片投票，降低片头、片尾或一小段外语台词的影响。
    count = min(5, max(1, len(rows) // 15))
    blocks = ["\n".join(" ".join(row) for row in rows[i*len(rows)//count:(i+1)*len(rows)//count])
              for i in range(count)]
    # 检查双行中上下两种语言并列的情况（例如英西双语）。
    pairs = [row for row in rows if len(row) == 2]
    parallel = []
    if len(pairs) >= max(3, len(rows) * 0.4):
        parallel = ["\n".join(row[i] for row in pairs) for i in (0, 1)]
    return blocks, parallel, foreign / len(cues)


def judge_language(track, blocks, foreign, votes, parallel):
    """返回 2（正文支持）、1（短文本有辅助证据）或 0（不自动导出）。"""
    if foreign >= 0.15:
        return 0, "非英文或混合字幕（含较多非拉丁文字）"
    if len(parallel) == 2 and min(score for lang, score in parallel) >= 0.85:
        if parallel[0][0] != parallel[1][0] and "en" in {p[0] for p in parallel}:
            return 0, "疑似上下行双语"

    words = WORDS.findall(" ".join(blocks).lower().replace("’", "'"))
    hits = [word for word in words if word in COMMON]
    english = sum(lang == "en" and score >= 0.65 for lang, score in votes)
    others = [lang for lang, score in votes if lang not in {"en", "und"} and score >= 0.75]
    if others and len(others) * 2 >= len(votes):
        return 0, "检测到其他语言 " + ", ".join(sorted(set(others)))
    if english * 2 > len(votes) and len(words) >= 2:
        return 2, "正文为英文"
    if not others and DISTINCT.intersection(hits):
        if len(set(hits)) >= 2 and len(hits) >= len(words) * 0.12:
            return 2, "英文词汇匹配"
        if len(words) <= 12 and (english or english_hint(track)):
            return 1, "短字幕，英文线索有限"
    if len(words) < 5:
        return 0, "可判断的对白太少"
    return 0, "未能确认英文"


def choose_english(extracted):
    profiles = [language_samples(cues) for _, cues in extracted]
    samples = [s for blocks, pair, _ in profiles for s in blocks + pair]
    answers = iter(recognize(samples))
    matches = []
    for (track, cues), (blocks, pair, foreign) in zip(extracted, profiles):
        votes = [next(answers) for _ in blocks]
        parallel = [next(answers) for _ in pair]
        level, reason = judge_language(track, blocks, foreign, votes, parallel)
        if level and not english_hint(track):
            reason += "（语言标签缺失或不符）"
        print(f"  {describe(track)} · {len(cues)} 条 · {reason}")
        if level:
            matches.append((level, track, cues))
    if not matches:
        return None
    longest = max(len(cues) for _, _, cues in matches)

    def rank(item):
        level, track, cues = item
        partial, sdh, not_default, index = priority(track)
        # 防止少量标牌翻译被误当成整集对白。其余沿用普通英文、SDH、强制字幕的顺序。
        sparse = longest >= 20 and len(cues) * 5 < longest
        return (partial or sparse, -level, partial, sdh, not english_hint(track), not_default, index)

    _, track, cues = min(matches, key=rank)
    return track, cues


def milliseconds(stamp):
    h, m, s, ms = map(int, re.split("[:,]", stamp))
    return ((h * 60 + m) * 60 + s) * 1000 + ms


def parse_cues(text):
    """只从 SRT 头部取时间，避免误删对白中的独立数字。"""
    headers = list(CUE.finditer(text))
    cues = []
    for i, header in enumerate(headers):
        stop = headers[i + 1].start() if i + 1 < len(headers) else len(text)
        # 保留每条字幕中的原始分行，包括同一时间两个人的对白。
        lines = [line.strip() for line in text[header.end():stop].splitlines() if line.strip()]
        if lines:
            cues.append((milliseconds(header.group(1)), lines))
    if not cues:
        raise ValueError("字幕轨为空或缺少有效时间轴")
    return cues


def time_label(start):
    # 满一小时后才显示小时。
    hours, remainder = divmod(start // 1000, 3600)
    minutes, seconds = divmod(remainder, 60)
    prefix = f"{hours:02}:" if hours else ""
    return f"[{prefix}{minutes:02}:{seconds:02}]"


def continues(previous, line):
    """小写起首的对白续行可接回上句，独立的角色名、音效及换人标记保持分行。"""
    first = line.lstrip("\"'“‘ \t")[:1]
    if not first.islower() or not previous:
        return False
    if previous.endswith(":") or previous.startswith(("♪", "♫")):
        return False
    return not re.fullmatch(r"(?:\[[^\]]*\]|\([^)]*\))[\s.!?]*", previous)


def dialogue_lines(cues):
    """同一条字幕内部和相邻字幕之间都检查续行，合并后沿用第一行的开始时间。"""
    pending = ""
    row_start = 0
    keep_next = False
    for start, lines in cues:
        for i, line in enumerate(lines):
            if continues(pending, line) and start - row_start < MAX_CONTINUATION_MS:
                pending += " " + line
            else:
                if pending:
                    yield row_start, pending, keep_next
                pending, row_start = line, start
            keep_next = i + 1 < len(lines)
    if pending:
        yield row_start, pending, keep_next


def reading_lines(cues):
    """先接回续句，再插入时间，避免在一句话中间插入时间标记。"""
    last_marker = -1
    for start, line, keep_next in dialogue_lines(cues):
        marker = (start // MARKER_INTERVAL_MS) * MARKER_INTERVAL_MS
        if marker > last_marker:
            yield time_label(marker), True, True
            last_marker = marker
        yield line, keep_next, False


def word_bytes(cues):
    """让时间标记与首句同页，同一条字幕的多行也尽量留在一起。"""
    paragraphs = []
    for line, keep_next, is_marker in reading_lines(cues):
        keep = "<w:keepNext/>" if keep_next else ""
        style = '<w:rPr><w:b/><w:color w:val="FF0000"/></w:rPr>' if is_marker else ""
        paragraphs.append(
            f'<w:p><w:pPr>{keep}<w:keepLines/>'
            '<w:spacing w:before="0" w:after="0" w:line="276" w:lineRule="auto"/></w:pPr>'
            f'<w:r>{style}<w:t xml:space="preserve">{escape(line)}</w:t></w:r></w:p>')
    ns = "http://schemas.openxmlformats.org"
    buffer = io.BytesIO()
    with ZipFile(buffer, "w", compression=ZIP_DEFLATED) as doc:
        doc.writestr("[Content_Types].xml",
            f'<Types xmlns="{ns}/package/2006/content-types">'
            '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
            '<Default Extension="xml" ContentType="application/xml"/>'
            '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
            '</Types>')
        doc.writestr("_rels/.rels",
            f'<Relationships xmlns="{ns}/package/2006/relationships">'
            f'<Relationship Id="rId1" Type="{ns}/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
            '</Relationships>')
        doc.writestr("word/document.xml",
            f'<w:document xmlns:w="{ns}/wordprocessingml/2006/main"><w:body>'
            + "".join(paragraphs) + '</w:body></w:document>')
    return buffer.getvalue()


def save(target, data, overwrite):
    if not overwrite:
        # 独占创建，防止扫描期间刚好有另一个程序创建了同名文档。
        out = target.open("xb")
        try:
            with out:
                out.write(data)
        except (OSError, KeyboardInterrupt):
            target.unlink(missing_ok=True)
            raise
        return
    # 覆盖模式也要等新文档完整写好后，再原子替换旧文档。
    out = tempfile.NamedTemporaryFile(dir=target.parent, delete=False)
    tmp = Path(out.name)
    try:
        with out:
            out.write(data)
        os.replace(tmp, target)
    finally:
        tmp.unlink(missing_ok=True)


def process(path, args):
    target = path.with_suffix(".docx")
    if not (args.list or args.check or args.overwrite) and os.path.lexists(target):
        print("  跳过：同名文档已存在。需要重建时可加 --overwrite。")
        return "跳过"
    streams = tracks(path)
    if args.list:
        for stream in streams:
            print(" ", describe(stream))
        if not streams:
            print("  没有内嵌字幕轨。")
        return "已查看"
    if not streams:
        print("  跳过：没有内嵌字幕轨。")
        return "跳过"
    if args.track is not None and not any(s["index"] == args.track for s in streams):
        raise ValueError(f"找不到字幕流 #{args.track}，请用 --list 查看编号。")

    selected = []
    for stream in streams:
        if args.track is not None and stream["index"] != args.track:
            continue
        if stream.get("codec_name") in IMAGE_CODECS:
            print(f"  {describe(stream)} · 图片字幕，需要 OCR，已略过。")
            continue
        if args.track is None and (stream.get("disposition", {}).get("comment")
                                   or COMMENT.search(stream.get("tags", {}).get("title", ""))):
            print(f"  {describe(stream)} · 解说字幕，已略过。")
            continue
        selected.append(stream)
    if not selected:
        return "跳过"
    extracted = extract_tracks(path, selected)
    # 手选轨道时尊重用户指定的绝对流编号，不再自动筛选。
    chosen = extracted[0] if args.track is not None else choose_english(extracted)
    if not chosen:
        print("  跳过：没有确认到独立英文对白。可对单个 MKV 用 --track 手动指定。")
        return "跳过"
    track, cues = chosen
    if priority(track)[0]:
        print("  注意：此轨可能只包含强制字幕或标识翻译，缺少完整对白。")
    if args.check:
        print(f"  将选用 #{track['index']}（仅检测，未写入文档）")
        return "已检测"
    save(target, word_bytes(cues), args.overwrite)
    print(f"  已导出 {len(cues)} 条字幕 · {describe(track)} → {target.name}")
    return "已导出"


def input_path(raw):
    if raw is None:
        print(f"当前工作目录：{Path.cwd()}")
        raw = input("输入或拖入文件夹 / MKV 文件，直接回车扫描当前目录及子目录：").strip()
    if not raw:
        return Path.cwd()
    path = Path(raw).expanduser()
    if not path.exists():
        # 兼容终端拖入后产生的反斜杠转义、单引号和双引号。
        try:
            parts = shlex.split(raw)
        except ValueError:
            parts = []
        if len(parts) == 1:
            path = Path(parts[0]).expanduser()
    return path.absolute()


def main():
    parser = argparse.ArgumentParser(description="根据字幕正文识别英文，保存为同名 DOCX，合并小写续行，每分钟用红色粗体标一次时间。")
    parser.add_argument("path", nargs="?", help="目录或单个 MKV 文件，省略时交互输入")
    parser.add_argument("--overwrite", action="store_true", help="允许替换已有同名 DOCX")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--list", action="store_true", help="只列出内嵌字幕轨，不写文件")
    group.add_argument("--check", action="store_true", help="检测字幕正文并显示选轨结果，不写文件")
    group.add_argument("--track", type=int, help="对单个 MKV 手动指定 --list 中的流编号，跳过语言筛选")
    args = parser.parse_args()
    root = input_path(args.path)
    action = "已查看" if args.list else "已检测" if args.check else "已导出"
    counts = {action: 0, "跳过": 0, "失败": 0}

    def problem(exc):
        counts["失败"] += 1
        print(f"  失败：{exc}", file=sys.stderr, flush=True)

    def files():
        if root.is_file() and root.suffix.lower() == ".mkv":
            yield root
        elif root.is_dir():
            if args.track is not None:
                parser.error("--track 只能用于单个 MKV，每个文件的流编号可能不同。")
            for folder, dirs, names in os.walk(root, onerror=problem, followlinks=False):
                dirs.sort(key=str.casefold)
                for name in sorted(names, key=str.casefold):
                    if name.lower().endswith(".mkv") and not name.startswith("._"):
                        yield Path(folder) / name
        else:
            parser.error(f"路径不存在，或不是文件夹 / MKV 文件：{root}")

    executable("ffprobe")
    if not args.list:
        executable("ffmpeg")
    for path in files():
        print(f"\n{path}", flush=True)
        try:
            counts[process(path, args)] += 1
        except (OSError, RuntimeError, ValueError) as exc:
            problem(exc)
    if not sum(counts.values()):
        print("没有找到 MKV 文件。")
    print("\n" + "，".join(f"{key} {n}" for key, n in counts.items()))
    return 1 if counts["失败"] else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit("\n已中断。")
    except (EOFError, RuntimeError, OSError, ValueError) as error:
        sys.exit(f"无法运行：{error}")
