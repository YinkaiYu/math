#!/usr/bin/env python3
"""Export paper/main.tex and paper/refs.bib to synchronized SVGs, Markdown, and bilingual HTML."""

from __future__ import annotations

import argparse
import html
import re
import sys
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    from paper_zh import ENV_KINDS_ZH, ZH_MAP
except ImportError:
    ENV_KINDS_ZH = {}
    ZH_MAP = {}

ROOT = Path(__file__).resolve().parents[1]
PAPER_DIR = ROOT / "paper"
TEX_PATH = PAPER_DIR / "main.tex"
BIB_PATH = PAPER_DIR / "refs.bib"
FIG1_SVG_PATH = PAPER_DIR / "figures" / "cantor-coboundary-threshold.svg"
FIG2_SVG_PATH = PAPER_DIR / "figures" / "two-saddle-gaussian.svg"
MD_PATH = PAPER_DIR / "main.md"
HTML_PATH = PAPER_DIR / "main.html"
REFDOC_PATH = ROOT / "docs" / "references.md"

REPO_URL = "https://github.com/YinkaiYu/math"
PAGES_URL = "https://www.yykspace.com/math/papers/06-ergodic-optimization-cantor-gauss/"

TEX_MACROS = [
    (re.compile(r"\\Z(?![A-Za-z])"), r"\\mathbb{Z}"),
    (re.compile(r"\\Q(?![A-Za-z])"), r"\\mathbb{Q}"),
    (re.compile(r"\\R(?![A-Za-z])"), r"\\mathbb{R}"),
    (re.compile(r"\\C(?![A-Za-z])"), r"\\mathbb{C}"),
    (re.compile(r"\\N(?![A-Za-z])"), r"\\mathbb{N}"),
    (re.compile(r"\\T(?![A-Za-z])"), r"\\mathbb{T}"),
    (re.compile(r"\\ii(?![A-Za-z])"), r"\\mathrm{i}"),
]


def expand_math_macros(expr: str) -> str:
    """Expand custom LaTeX macros so GitHub MathJax and KaTeX render identically."""
    for pat, repl in TEX_MACROS:
        expr = pat.sub(repl, expr)
    return expr


def read_balanced_arg(text: str, pos: int) -> tuple[str, int]:
    """Read a braced `{...}` argument starting at `pos`."""
    while pos < len(text) and text[pos].isspace():
        pos += 1
    if pos >= len(text) or text[pos] != "{":
        raise ValueError(f"Expected '{{' at position {pos}: {text[pos:pos+30]!r}")
    depth = 0
    start = pos + 1
    i = pos
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start:i], i + 1
        i += 1
    raise ValueError(f"Unclosed brace starting at {pos}")


def read_optional_arg(text: str, pos: int) -> tuple[str | None, int]:
    """Read an optional `[...]` argument starting at `pos` if present."""
    j = pos
    while j < len(text) and text[j].isspace():
        j += 1
    if j >= len(text) or text[j] != "[":
        return None, pos
    depth = 0
    start = j + 1
    i = j
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return text[start:i], i + 1
        i += 1
    raise ValueError(f"Unclosed bracket starting at {j}")


ACCENT_REPLACEMENTS = [
    ("\\'E", "É"),
    ("\\'{E}", "É"),
    ("\\'e", "é"),
    ("\\'{e}", "é"),
    ("\\'a", "á"),
    ("\\'{a}", "á"),
    ("\\'c", "ć"),
    ("\\'{c}", "ć"),
    ("\\'i", "í"),
    ("\\'{i}", "í"),
    ("\\'o", "ó"),
    ("\\'{o}", "ó"),
    ("\\'n", "ń"),
    ("\\'{n}", "ń"),
    ("\\`a", "à"),
    ("\\`{a}", "à"),
    ("\\`e", "è"),
    ("\\`{e}", "è"),
    ("\\^e", "ê"),
    ("\\^{e}", "ê"),
    ("\\v{L}", "Ľ"),
    ("\\v L", "Ľ"),
    ("\\v{l}", "ľ"),
    ("\\v l", "ľ"),
    ("\\v{r}", "ř"),
    ("\\v r", "ř"),
    ("\\v{R}", "Ř"),
    ("\\v R", "Ř"),
    ("\\v{c}", "č"),
    ("\\v c", "č"),
    ("\\v{C}", "Č"),
    ("\\v C", "Č"),
    ("\\v{s}", "š"),
    ("\\v s", "š"),
    ("\\v{S}", "Š"),
    ("\\v S", "Š"),
    ("\\H{o}", "ő"),
    ("\\H o", "ő"),
    ('\\"U', "Ü"),
    ('\\"{U}', "Ü"),
    ('\\"O', "Ö"),
    ('\\"{O}', "Ö"),
    ('\\"A', "Ä"),
    ('\\"{A}', "Ä"),
    ('\\"a', "ä"),
    ('\\"{a}', "ä"),
    ('\\"e', "ë"),
    ('\\"{e}', "ë"),
    ('\\"o', "ö"),
    ('\\"{o}', "ö"),
    ('\\"u', "ü"),
    ('\\"{u}', "ü"),
]


def unlatex_text(s: str) -> str:
    """Convert BibTeX/LaTeX prose accents and punctuation to Unicode text."""
    s = s.replace("\\texorpdfstring", "")
    for pat, repl in ACCENT_REPLACEMENTS:
        s = s.replace(pat, repl)
    s = s.replace("\\#", "#")
    s = s.replace("\\S\\S", "§§").replace("\\S", "§")
    s = s.replace("~", " ").replace("\\ ", " ")
    s = s.replace("---", "—").replace("--", "–")
    s = s.replace("\\ldots", "…").replace("\\dots", "…")
    s = s.replace("\\quad", " ").replace("\\;", " ")
    s = s.replace("\\newline", " ")
    s = re.sub(r"\{(\$[^$]+\$)\}", r"\1", s)
    s = re.sub(r"\{([^{}$\\]+)\}", r"\1", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def clean_md_hyphen_math(s: str) -> str:
    """Replace `word-$x$` with `word-*x*` (or `word-N`) so GitHub MathJax renders cleanly."""
    def repl(m: re.Match[str]) -> str:
        prefix, tok = m.group(1), m.group(2)
        if tok.isdigit():
            return f"{prefix}-{tok}"
        return f"{prefix}-*{tok}*"

    parts = re.split(r"(\$\$.*?\$\$|```.*?```|`[^`]*`)", s, flags=re.S)
    for idx in range(0, len(parts), 2):
        parts[idx] = re.sub(r"([A-Za-z0-9\u4e00-\u9fff]+)-\$([A-Za-z0-9]+)\$", repl, parts[idx])
    return "".join(parts)


def _strip_accents_ascii(s: str) -> str:
    """Approximate BibTeX plain.bst purify$ ASCII folding for sort keys."""
    tbl = str.maketrans({
        "é": "e", "É": "E", "è": "e", "ê": "e", "ë": "e",
        "á": "a", "à": "a", "ä": "a", "Ä": "A",
        "ó": "o", "ö": "o", "Ö": "O", "ő": "o",
        "ú": "u", "ü": "u", "Ü": "U",
        "í": "i", "ć": "c", "č": "c", "Č": "C",
        "ń": "n", "ř": "r", "Ř": "R", "š": "s", "Š": "S",
        "ľ": "l", "Ľ": "L",
    })
    return s.translate(tbl)


def _format_name_list(raw: str) -> str:
    if not raw:
        return ""
    parts = [p.strip() for p in re.split(r"\s+and\s+", raw)]
    formatted = []
    for a in parts:
        clean = unlatex_text(a)
        if "," in clean:
            last, first = [x.strip() for x in clean.split(",", 1)]
            formatted.append(f"{first} {last}".strip())
        else:
            formatted.append(clean)
    if len(formatted) == 1:
        return formatted[0]
    if len(formatted) == 2:
        return f"{formatted[0]} and {formatted[1]}"
    return ", ".join(formatted[:-1]) + f", and {formatted[-1]}"


@dataclass
class BibEntry:
    key: str
    entry_type: str
    fields: dict[str, str]
    number: int = 0

    @property
    def authors_list(self) -> list[str]:
        raw = self.fields.get("author", "")
        if not raw:
            return []
        return [p.strip() for p in re.split(r"\s+and\s+", raw)]

    def sort_key(self) -> tuple:
        """Match BibTeX plain.bst alphabetical sort key."""
        author_keys = []
        for a in self.authors_list:
            clean = _strip_accents_ascii(unlatex_text(a))
            if "," in clean:
                last, first = [x.strip() for x in clean.split(",", 1)]
            else:
                tokens = clean.split()
                last = tokens[-1] if tokens else ""
                first = " ".join(tokens[:-1])
            author_keys.append((re.sub(r"[^a-z0-9 ]", "", last.lower()), re.sub(r"[^a-z0-9 ]", "", first.lower())))
        title_clean = _strip_accents_ascii(unlatex_text(self.fields.get("title", "")).lower())
        title_clean = re.sub(r"^(?:a|an|the)\s+", "", title_clean)
        title_clean = re.sub(r"[^a-z0-9 ]", "", title_clean)
        year = self.fields.get("year", "")
        return (author_keys, year, title_clean)

    def format_authors(self) -> str:
        return _format_name_list(self.fields.get("author", ""))

    def format_markdown(self) -> str:
        return clean_md_hyphen_math(self._format(is_html=False))

    def format_html(self) -> str:
        return self._format(is_html=True)

    def _format(self, is_html: bool) -> str:
        f = self.fields
        authors = self.format_authors()
        title_raw = expand_math_macros(unlatex_text(f.get("title", "")))
        year = f.get("year", "").strip()
        doi = f.get("doi", "").strip()
        url = f.get("url", "").strip()

        def emph(x: str) -> str:
            return f"<em>{html.escape(x)}</em>" if is_html else f"*{x}*"

        def esc(x: str) -> str:
            return html.escape(x) if is_html else x

        def code(x: str) -> str:
            return f"<code>{html.escape(x)}</code>" if is_html else f"`{x}`"

        note_raw = f.get("note", "")
        note_parts = re.split(r"(\\url\{[^}]+\})", note_raw)
        note_rendered = ""
        for np_seg in note_parts:
            um = re.match(r"\\url\{([^}]+)\}", np_seg)
            if um:
                u = um.group(1).strip()
                note_rendered += f'<a href="{html.escape(u)}" target="_blank" rel="noopener">{html.escape(u)}</a>' if is_html else f"[{u}]({u})"
            else:
                lead = " " if np_seg[:1].isspace() and note_rendered else ""
                trail = " " if np_seg[-1:].isspace() else ""
                ntxt = unlatex_text(np_seg)
                note_rendered += (lead + esc(ntxt) + trail) if ntxt else ""

        howpub_raw = f.get("howpublished", "")
        howpub_parts = re.split(r"(\\(?:texttt|nolinkurl)\{[^}]+\})", howpub_raw)
        howpub_rendered = ""
        for hp in howpub_parts:
            m = re.match(r"\\(?:texttt|nolinkurl)\{([^}]+)\}", hp)
            if m:
                howpub_rendered += code(m.group(1))
            else:
                lead = " " if hp[:1].isspace() and howpub_rendered else ""
                trail = " " if hp[-1:].isspace() else ""
                txt = unlatex_text(hp)
                howpub_rendered += (lead + esc(txt) + trail) if txt else ""

        title_part = emph(title_raw) if self.entry_type == "book" else esc(title_raw)
        pieces = [f"{esc(authors)}.", f"{title_part}."]

        if self.entry_type == "article":
            journal = emph(unlatex_text(f.get("journal", "")))
            vol = unlatex_text(f.get("volume", ""))
            num = unlatex_text(f.get("number", ""))
            pages = unlatex_text(f.get("pages", ""))
            loc = journal
            if vol:
                loc += f", {esc(vol)}"
                if num:
                    loc += f"({esc(num)})"
            if pages:
                loc += f":{esc(pages)}"
            if year:
                loc += f", {esc(year)}"
            pieces.append(loc + ".")
        elif self.entry_type == "book":
            series = unlatex_text(f.get("series", ""))
            vol = f.get("volume", "").strip()
            pub = unlatex_text(f.get("publisher", ""))
            addr = unlatex_text(f.get("address", ""))
            if series and vol:
                pieces.append(f"Volume {esc(vol)} of {emph(series)}.")
            pub_str = esc(pub)
            if addr:
                pub_str += f", {esc(addr)}"
            if year:
                pub_str += f", {esc(year)}"
            pieces.append(pub_str + ".")
        elif self.entry_type in ("incollection", "inproceedings"):
            editors = _format_name_list(f.get("editor", ""))
            booktitle = emph(unlatex_text(f.get("booktitle", "")))
            series = unlatex_text(f.get("series", ""))
            vol = f.get("volume", "").strip()
            pages = unlatex_text(f.get("pages", ""))
            pub = unlatex_text(f.get("publisher", ""))
            addr = unlatex_text(f.get("address", ""))
            loc = f"In {esc(editors)}, editors, {booktitle}" if editors else f"In {booktitle}"
            if vol and series:
                loc += f", volume {esc(vol)} of {emph(series)}"
            elif vol:
                loc += f", volume {esc(vol)}"
            if pages:
                loc += f", pages {esc(pages)}"
            loc += "."
            pieces.append(loc)
            pub_str = esc(pub)
            if addr:
                pub_str += f", {esc(addr)}"
            if year:
                pub_str += f", {esc(year)}"
            pieces.append(pub_str + ".")
        else:
            months = {
                "jan": "January", "feb": "February", "mar": "March", "apr": "April",
                "may": "May", "jun": "June", "jul": "July", "aug": "August",
                "sep": "September", "oct": "October", "nov": "November", "dec": "December",
            }
            mon_raw = f.get("month", "").strip().lower()
            mon = months.get(mon_raw, unlatex_text(f.get("month", "")))
            date_bits = " ".join(p for p in (mon, year) if p)
            if howpub_rendered and date_bits and date_bits.lower() not in howpub_rendered.lower():
                pieces.append(f"{howpub_rendered}, {esc(date_bits)}.")
            elif howpub_rendered:
                pieces.append(f"{howpub_rendered}.")
            elif date_bits:
                pieces.append(f"{esc(date_bits)}.")

        if note_rendered:
            nr = note_rendered.rstrip()
            pieces.append(nr if nr.endswith(".") else f"{nr}.")

        links = []
        if doi:
            doi_url = f"https://doi.org/{doi}"
            if is_html:
                links.append(f'<a href="{html.escape(doi_url)}" target="_blank" rel="noopener">doi:{html.escape(doi)}</a>')
            else:
                links.append(f"[doi:{doi}]({doi_url})")
        elif url:
            if is_html:
                links.append(f'<a href="{html.escape(url)}" target="_blank" rel="noopener">Link</a>')
            else:
                links.append(f"[Link]({url})")

        body = " ".join(p for p in pieces if p)
        if links:
            body += " " + " ".join(links)
        return body


def parse_bib(bib_text: str) -> dict[str, BibEntry]:
    """Parse paper/refs.bib and assign plain.bst reference numbers."""
    entries: list[BibEntry] = []
    i = 0
    n = len(bib_text)
    while i < n:
        at = bib_text.find("@", i)
        if at == -1:
            break
        m = re.match(r"@(\w+)\s*\{", bib_text[at:])
        if not m:
            i = at + 1
            continue
        etype = m.group(1).lower()
        pos = at + m.end()
        comma = bib_text.find(",", pos)
        key = bib_text[pos:comma].strip()
        pos = comma + 1
        fields: dict[str, str] = {}
        while pos < n:
            while pos < n and bib_text[pos] in " \t\r\n,":
                pos += 1
            if pos >= n or bib_text[pos] == "}":
                pos += 1
                break
            fm = re.match(r"(\w+)\s*=\s*", bib_text[pos:])
            if not fm:
                break
            fname = fm.group(1).lower()
            pos += fm.end()
            if bib_text[pos] == "{":
                val, pos = read_balanced_arg(bib_text, pos)
            elif bib_text[pos] == '"':
                endq = bib_text.find('"', pos + 1)
                val = bib_text[pos + 1 : endq]
                pos = endq + 1
            else:
                endv = pos
                while endv < n and bib_text[endv] not in ",}\r\n":
                    endv += 1
                val = bib_text[pos:endv].strip()
                pos = endv
            fields[fname] = re.sub(r"\s+", " ", val).strip()
        entries.append(BibEntry(key=key, entry_type=etype, fields=fields))
        i = pos

    entries.sort(key=lambda e: e.sort_key())
    by_key: dict[str, BibEntry] = {}
    for idx, entry in enumerate(entries, 1):
        entry.number = idx
        by_key[entry.key] = entry
    return by_key


def generate_cantor_bandwidth_svg(lang: str = "en", id_prefix: str = "") -> str:
    """Generate SVG matching Figure 1: shifted grid Gamma_1 and strict/weak bandwidths."""
    p = id_prefix
    is_zh = lang == "zh"
    font = '"Noto Serif SC", "Songti SC", Georgia, serif' if is_zh else "Georgia, serif"
    if is_zh:
        title_txt = "平移网格 Gamma_1 与严格及端点弱余边界带宽"
        desc_txt = "左图：4 进制缺数字 1 时，T_4 不变平移网格 {2/9, 5/9, 8/9} 夹逼禁用柱面 I_1 = (1/4, 1/2)，左右间隙为 1/36 与 1/18。右图：所有数字的严格带宽 H = b - 1、端点数字的弱带宽 H = b - 2、H ≤ b - 3 的 Ahlfors 正则 log_b(2) 障碍，以及 4 进制内部数字在 k = 3 处的带宽 2 抬升。"
        pan_a = '(a) 网格 Γ<tspan dy="3" font-size="9">1</tspan><tspan dy="-3"> 夹逼 I</tspan><tspan dy="3" font-size="9">1</tspan><tspan dy="-3"> (b = 4, a = 1)</tspan>'
        forb = '禁用柱面 I<tspan dy="3" font-size="8.5">1</tspan>'
        gap_l = "间隙 1/36"
        gap_r = "间隙 1/18"
        bot_a = 'T<tspan dy="2.5" font-size="8">4</tspan><tspan dy="-2.5">(Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5">) = Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5">，Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5"> ∩ I</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5"> = ∅，消去 h ≤ 2</tspan>'
        pan_b = "(b) 严格带宽与端点弱带宽"
        ylab = "次数 H"
        xlab = "进制 b"
        lift_lbl = "b = 4, H = 2 抬升 (k = 3)"
        strict_lbl = '严格 H = b − 1 (κ<tspan dy="3" font-size="8.5">b</tspan><tspan dy="-3"> &gt; 0)</tspan>'
        weak_lbl = "端点弱带宽 H = b − 2"
        blk1 = "受阻 H ≤ b − 3"
        blk2 = '(维数 log<tspan dy="2.5" font-size="8">b</tspan><tspan dy="-2.5"> 2 测度)</tspan>'
    else:
        title_txt = "Shifted grid Gamma_1 and strict versus edge weak coboundary bandwidths"
        desc_txt = "Left panel: in base 4 with forbidden digit 1, the shifted T_4-invariant grid {2/9, 5/9, 8/9} brackets the cylinder I_1 = (1/4, 1/2) at gaps 1/36 and 1/18. Right panel: strict coboundary bandwidth H = b - 1 (all digits), edge-digit weak superlogarithmic bandwidth H = b - 2, the Ahlfors-regular log_b(2) obstruction for H ≤ b - 3 (all digits), and the base 4 interior-digit bandwidth 2 radian-Gaussian lift at k = 3."
        pan_a = '(a) Grid Γ<tspan dy="3" font-size="9">1</tspan><tspan dy="-3"> bracketing I</tspan><tspan dy="3" font-size="9">1</tspan><tspan dy="-3"> (b = 4, a = 1)</tspan>'
        forb = 'Forbidden I<tspan dy="3" font-size="8.5">1</tspan>'
        gap_l = "gap 1/36"
        gap_r = "gap 1/18"
        bot_a = 'T<tspan dy="2.5" font-size="8">4</tspan><tspan dy="-2.5">(Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5">) = Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5">,  Γ</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5"> ∩ I</tspan><tspan dy="2.5" font-size="8">1</tspan><tspan dy="-2.5"> = ∅,  annihilates h ≤ 2</tspan>'
        pan_b = "(b) Strict vs. edge weak bandwidth"
        ylab = "degree H"
        xlab = "base b"
        lift_lbl = "b = 4, H = 2 lift (k = 3)"
        strict_lbl = 'Strict H = b − 1 (κ<tspan dy="3" font-size="8.5">b</tspan><tspan dy="-3"> &gt; 0)</tspan>'
        weak_lbl = "Edge weak H = b − 2"
        blk1 = "Blocked H ≤ b − 3"
        blk2 = '(dim log<tspan dy="2.5" font-size="8">b</tspan><tspan dy="-2.5"> 2 measure)</tspan>'

    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 270" width="100%" role="img" aria-labelledby="{p}fig1-title {p}fig1-desc">
  <title id="{p}fig1-title">{html.escape(title_txt)}</title>
  <desc id="{p}fig1-desc">{html.escape(desc_txt)}</desc>
  <rect x="0" y="0" width="860" height="270" rx="8" fill="#FFFFFF"/>
  <defs>
    <marker id="{p}arr-navy" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1B365D"/>
    </marker>
    <marker id="{p}arr-burg" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7A1F3D"/>
    </marker>
    <marker id="{p}arr-teal" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#0F766E"/>
    </marker>
  </defs>

  <!-- Left panel: [0,1) for b=4, a=1 -->
  <text x="208" y="24" text-anchor="middle" font-size="13" font-weight="700" font-family='{font}' fill="#1B365D">{pan_a}</text>
  <rect x="122" y="72" width="86" height="78" fill="#FDF2F4"/>
  <line x1="122" y1="66" x2="122" y2="156" stroke="#7A1F3D" stroke-width="1.6" stroke-dasharray="4 3"/>
  <line x1="208" y1="66" x2="208" y2="156" stroke="#7A1F3D" stroke-width="1.6" stroke-dasharray="4 3"/>
  <line x1="36" y1="150" x2="380" y2="150" stroke="#1B365D" stroke-width="2.2"/>

  <!-- Axis ticks 0, 1/4, 1/2, 3/4, 1 -->
  <line x1="36" y1="143" x2="36" y2="157" stroke="#1B365D" stroke-width="1.6"/>
  <text x="36" y="173" text-anchor="middle" font-size="11.5" font-family='{font}' fill="#1B365D">0</text>
  <line x1="122" y1="143" x2="122" y2="157" stroke="#1B365D" stroke-width="1.6"/>
  <text x="122" y="173" text-anchor="middle" font-size="11.5" font-family='{font}' fill="#1B365D">1/4</text>
  <line x1="208" y1="143" x2="208" y2="157" stroke="#1B365D" stroke-width="1.6"/>
  <text x="208" y="173" text-anchor="middle" font-size="11.5" font-family='{font}' fill="#1B365D">1/2</text>
  <line x1="294" y1="143" x2="294" y2="157" stroke="#1B365D" stroke-width="1.6"/>
  <text x="294" y="173" text-anchor="middle" font-size="11.5" font-family='{font}' fill="#1B365D">3/4</text>
  <line x1="380" y1="143" x2="380" y2="157" stroke="#1B365D" stroke-width="1.6"/>
  <text x="380" y="173" text-anchor="middle" font-size="11.5" font-family='{font}' fill="#1B365D">1</text>

  <text x="165" y="102" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#7A1F3D">{forb}</text>
  <text x="165" y="122" text-anchor="middle" font-size="11" font-family='{font}' fill="#7A1F3D">(1/4, 1/2)</text>

  <!-- Shifted grid points 2/9 (x=112.4), 5/9 (x=227.1), 8/9 (x=341.8) -->
  <line x1="112.4" y1="54" x2="112.4" y2="150" stroke="#0F766E" stroke-width="1.8"/>
  <circle cx="112.4" cy="150" r="4" fill="#0F766E"/>
  <text x="112.4" y="47" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#0F766E">2/9</text>

  <line x1="227.1" y1="54" x2="227.1" y2="150" stroke="#0F766E" stroke-width="1.8"/>
  <circle cx="227.1" cy="150" r="4" fill="#0F766E"/>
  <text x="227.1" y="47" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#0F766E">5/9</text>

  <line x1="341.8" y1="54" x2="341.8" y2="150" stroke="#0F766E" stroke-width="1.8"/>
  <circle cx="341.8" cy="150" r="4" fill="#0F766E"/>
  <text x="341.8" y="47" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#0F766E">8/9</text>

  <!-- Gaps -->
  <line x1="112.4" y1="196" x2="122" y2="196" stroke="#0F766E" stroke-width="1.2"/>
  <text x="95" y="213" text-anchor="middle" font-size="11" font-family='{font}' fill="#0F766E">{gap_l}</text>
  <line x1="208" y1="196" x2="227.1" y2="196" stroke="#0F766E" stroke-width="1.2"/>
  <text x="234" y="213" text-anchor="middle" font-size="11" font-family='{font}' fill="#0F766E">{gap_r}</text>
  <text x="208" y="244" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">{bot_a}</text>

  <!-- Divider -->
  <line x1="422" y1="16" x2="422" y2="254" stroke="#C9D6E8" stroke-width="1.4"/>

  <!-- Right panel: Strict vs edge weak bandwidth -->
  <text x="642" y="24" text-anchor="middle" font-size="13" font-weight="700" font-family='{font}' fill="#1B365D">{pan_b}</text>

  <!-- Shaded regions (b in [3,16] -> x in [486, 804], H in [0,16] -> y in [222, 46]) -->
  <polygon points="486,222 804,222 804,79" fill="#FDF2F4"/>
  <polygon points="486,211 804,68 804,57 486,200" fill="#DCE7F5"/>
  <polygon points="486,200 804,57 804,44 486,44" fill="#D5EFEA"/>

  <!-- Axes -->
  <line x1="458" y1="222" x2="834" y2="222" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy)"/>
  <line x1="458" y1="222" x2="458" y2="38" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy)"/>
  <text x="466" y="45" font-size="11" font-style="italic" font-family='{font}' fill="#1B365D">{ylab}</text>
  <text x="645" y="258" text-anchor="middle" font-size="11.5" font-style="italic" font-family='{font}' fill="#1B365D">{xlab}</text>

  <!-- Boundary lines -->
  <line x1="486" y1="200" x2="804" y2="57" stroke="#0F766E" stroke-width="2.2"/>
  <line x1="486" y1="211" x2="804" y2="68" stroke="#1B365D" stroke-width="1.6" stroke-dasharray="5 3"/>
  <line x1="486" y1="222" x2="804" y2="79" stroke="#7A1F3D" stroke-width="1.5" stroke-dasharray="2 3"/>

  <!-- Ticks: b=3 (486), 4 (510.5), 5 (535), 10 (657), 16 (804) -->
  <line x1="486" y1="218" x2="486" y2="226" stroke="#1B365D" stroke-width="1.3"/>
  <text x="486" y="240" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">3</text>
  <line x1="510.5" y1="218" x2="510.5" y2="226" stroke="#1B365D" stroke-width="1.3"/>
  <text x="510.5" y="240" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">4</text>
  <line x1="535" y1="218" x2="535" y2="226" stroke="#1B365D" stroke-width="1.3"/>
  <text x="535" y="240" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">5</text>
  <line x1="657" y1="218" x2="657" y2="226" stroke="#1B365D" stroke-width="1.3"/>
  <text x="657" y="240" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">10</text>
  <line x1="804" y1="218" x2="804" y2="226" stroke="#1B365D" stroke-width="1.3"/>
  <text x="804" y="240" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">16</text>

  <!-- Base 4 lift marker at (b=4, H=2): x=510.5, y=200 -->
  <circle cx="510.5" cy="200" r="3.8" fill="#7A1F3D"/>
  <line x1="600" y1="200" x2="518" y2="200" stroke="#7A1F3D" stroke-width="1.3" marker-end="url(#{p}arr-burg)"/>
  <text x="606" y="204" font-size="11" font-family='{font}' fill="#7A1F3D">{lift_lbl}</text>

  <!-- Region labels -->
  <text x="596" y="69" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#0F766E">{strict_lbl}</text>
  <text x="466" y="106" font-size="11" font-family='{font}' fill="#1B365D">{weak_lbl}</text>
  <line x1="582" y1="112" x2="616" y2="152" stroke="#1B365D" stroke-width="1.2" marker-end="url(#{p}arr-navy)"/>
  <text x="742" y="148" text-anchor="middle" font-size="11.5" font-weight="700" font-family='{font}' fill="#7A1F3D">{blk1}</text>
  <text x="742" y="166" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#7A1F3D">{blk2}</text>
</svg>
"""


def generate_two_saddle_gaussian_svg(lang: str = "en", id_prefix: str = "") -> str:
    """Generate SVG matching Figure 2: Wiener-normalized balance and certified defect."""
    p = id_prefix
    is_zh = lang == "zh"
    font = '"Noto Serif SC", "Songti SC", Georgia, serif' if is_zh else "Georgia, serif"
    a12_coeffs = [170, -1082, -142, 17687, 10136, -70352, -54392, 118720, 104720, -91840, -87360, 26880, 26880]

    def defect(u: float) -> float:
        a12 = sum(c * (u ** k) for k, c in enumerate(a12_coeffs)) / 5.0
        d = 4.0 * u * u - 2.0 * u - 1.0
        return (u * u * d * d * a12) / 6.0

    def to_xy(u: float, y: float) -> str:
        return f"{460.0 + (u + 0.5) * 244.0:.1f},{220.0 - y * 158.0:.1f}"

    y_cap = 1.05
    us = [-0.5 + 1.5 * i / 300.0 for i in range(301)]
    left_pts: list[str] = []
    right_pts: list[str] = []
    in_left = True
    prev_u, prev_y = us[0], defect(us[0])
    left_pts.append(to_xy(prev_u, prev_y))
    for u in us[1:]:
        y = defect(u)
        if in_left:
            if y <= y_cap:
                left_pts.append(to_xy(u, y))
            else:
                t = (y_cap - prev_y) / (y - prev_y)
                left_pts.append(to_xy(prev_u + t * (u - prev_u), y_cap))
                in_left = False
        else:
            if y <= y_cap:
                if not right_pts:
                    t = (y_cap - prev_y) / (y - prev_y)
                    right_pts.append(to_xy(prev_u + t * (u - prev_u), y_cap))
                right_pts.append(to_xy(u, y))
        prev_u, prev_y = u, y

    left_str = " ".join(left_pts)
    right_str = " ".join(right_pts)
    y_cut_px = 220.0 - y_cap * 158.0

    if is_zh:
        title_txt = "Wiener 归一化阈值平衡与经认证的非负分解"
        desc_txt = "左图：C_3(1) 上的 Wiener 归一化阈值比较。双鞍轨道平均在 (1/6, 1/6) 交汇，三鞍 {1,2,5} 核超过 0.179，同尺度下高斯核 f_{q_*} 位于 0.1183（原始值 B(q_*) 约 0.2485）。右图：[-1/2, 1] 上的精确非负余边界余项 (1/6) u^2 D(u)^2 A_12(u)，在 y = 1.05 处截断，8 块 Bernstein 面板认证 A_12(u) ≥ 593/320 > 0。"
        pan_a = '(a) C<tspan dy="2.5" font-size="9">3</tspan><tspan dy="-2.5">(1) 上的 Wiener 归一化阈值</tspan>'
        ylab = 'κ / ‖F‖<tspan dy="2.5" font-size="8">A(𝕋)</tspan>'
        gauss_top = '高斯 q<tspan dy="2.5" font-size="8">*</tspan><tspan dy="-2.5">: 0.1183</tspan>'
        gauss_sub = '(原始 B(q<tspan dy="2" font-size="7.5">*</tspan><tspan dy="-2">) ≈ 0.2485)</tspan>'
        pan_b = '(b) 经认证余项 (1/6) u<tspan dy="-4" font-size="9">2</tspan><tspan dy="4"> D(u)</tspan><tspan dy="-4" font-size="9">2</tspan><tspan dy="4"> A</tspan><tspan dy="3" font-size="9">12</tspan><tspan dy="-3">(u) ≥ 0</tspan>'
        cut1 = "截断 y = 1.05"
        cut2 = "最大 ≈ 4.01"
        cut3 = "(u ≈ 0.499)"
        badge_sub = "(8 块 Bernstein 面板)"
        bot_b = '二重零点：u<tspan dy="2.5" font-size="8">±</tspan><tspan dy="-2.5"> = (1 ± √5)/4 (O</tspan><tspan dy="2.5" font-size="8">0022</tspan><tspan dy="-2.5">)，u = 0 (O</tspan><tspan dy="2.5" font-size="8">02</tspan><tspan dy="-2.5">)</tspan>'
    else:
        title_txt = "Wiener-normalized threshold balance and certified nonnegativity factorization"
        desc_txt = "Left panel: Wiener-normalized thresholds on C_3(1). Period-2 and period-4 averages intersect at (1/6, 1/6), surpassed by the three-saddle {1,2,5} kernel (>= 0.179); on the same Wiener scale, the Gaussian f_{q_*} sits at 0.1183 (raw B(q_*) near 0.2485). Right panel: exact nonnegative defect (1/6) u^2 D(u)^2 A_12(u) on [-1/2, 1], truncated above y = 1.05 (interior max near 4.01 at u = 0.499), with eight Bernstein panels certifying A_12(u) >= 593/320 > 0."
        pan_a = '(a) Wiener-normalized thresholds on C<tspan dy="2.5" font-size="9">3</tspan><tspan dy="-2.5">(1)</tspan>'
        ylab = 'κ / ‖F‖<tspan dy="2.5" font-size="8">A(𝕋)</tspan>'
        gauss_top = 'Gauss q<tspan dy="2.5" font-size="8">*</tspan><tspan dy="-2.5">: 0.1183</tspan>'
        gauss_sub = '(raw B(q<tspan dy="2" font-size="7.5">*</tspan><tspan dy="-2">) ≈ 0.2485)</tspan>'
        pan_b = '(b) Certified defect (1/6) u<tspan dy="-4" font-size="9">2</tspan><tspan dy="4"> D(u)</tspan><tspan dy="-4" font-size="9">2</tspan><tspan dy="4"> A</tspan><tspan dy="3" font-size="9">12</tspan><tspan dy="-3">(u) ≥ 0</tspan>'
        cut1 = "cut y = 1.05"
        cut2 = "max ≈ 4.01"
        cut3 = "(u ≈ 0.499)"
        badge_sub = "(8 Bernstein panels)"
        bot_b = 'Double zeros: u<tspan dy="2.5" font-size="8">±</tspan><tspan dy="-2.5"> = (1 ± √5)/4 (O</tspan><tspan dy="2.5" font-size="8">0022</tspan><tspan dy="-2.5">), u = 0 (O</tspan><tspan dy="2.5" font-size="8">02</tspan><tspan dy="-2.5">)</tspan>'

    # Left panel scale: w in [0, 0.45] -> x = 52 + 720*w in [52, 376]
    # y_val in [0, 0.26] -> py = 226 - 680*y_val (0.25->56, 0.179->104.3, 1/6->112.7, 0.1183->145.6, 0.025->209)
    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 275" width="100%" role="img" aria-labelledby="{p}fig2-title {p}fig2-desc">
  <title id="{p}fig2-title">{html.escape(title_txt)}</title>
  <desc id="{p}fig2-desc">{html.escape(desc_txt)}</desc>
  <rect x="0" y="0" width="860" height="275" rx="8" fill="#FFFFFF"/>
  <defs>
    <marker id="{p}arr-navy2" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1B365D"/>
    </marker>
  </defs>

  <!-- Left panel: Wiener-normalized thresholds on C_3(1) -->
  <text x="210" y="24" text-anchor="middle" font-size="13" font-weight="700" font-family='{font}' fill="#1B365D">{pan_a}</text>

  <!-- Lower envelope fill: (0,0)->(1/6,1/6)->(0.45,0.025) -->
  <polygon points="52,226 172,112.7 376,209 376,226" fill="#D5EFEA"/>

  <!-- Axes -->
  <line x1="52" y1="226" x2="394" y2="226" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy2)"/>
  <line x1="52" y1="226" x2="52" y2="38" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy2)"/>
  <text x="400" y="230" font-size="11.5" font-style="italic" font-family='{font}' fill="#1B365D">w</text>
  <text x="60" y="45" font-size="10.5" font-family='{font}' fill="#1B365D">{ylab}</text>

  <!-- Line 1: O_02 = w from (0,0) to (0.25,0.25)->(232, 56) -->
  <line x1="52" y1="226" x2="232" y2="56" stroke="#1B365D" stroke-width="2.2"/>
  <text x="108" y="156" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#1B365D" transform="rotate(-43.4 108 156)">O<tspan dy="2.5" font-size="8">02</tspan><tspan dy="-2.5">: w</tspan></text>

  <!-- Line 2: O_0022 = (1-2w)/4 from (0,0.25)->(52,56) to (0.45,0.025)->(376,209) -->
  <line x1="52" y1="56" x2="376" y2="209" stroke="#7A1F3D" stroke-width="2.2"/>
  <text x="296" y="187" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#7A1F3D" transform="rotate(25.3 296 187)">O<tspan dy="2.5" font-size="8">0022</tspan><tspan dy="-2.5">: (1 − 2w)/4</tspan></text>

  <!-- Reference line 1: 3-saddle {1,2,5} >= 0.179 (py=104.3) -->
  <line x1="52" y1="104.3" x2="376" y2="104.3" stroke="#0F766E" stroke-width="1.5" stroke-dasharray="5 3"/>
  <text x="378" y="96" text-anchor="end" font-size="11" font-family='{font}' fill="#0F766E">{{1, 2, 5}} ≥ 0.179</text>

  <!-- Reference line 2: Gaussian q_* Wiener-normalized 0.1183 (py=145.6) -->
  <line x1="52" y1="145.6" x2="376" y2="145.6" stroke="#94A3B8" stroke-width="1.4" stroke-dasharray="2 3"/>
  <text x="378" y="124" text-anchor="end" font-size="10.5" font-family='{font}' fill="#1B365D">{gauss_top}</text>
  <text x="378" y="139" text-anchor="end" font-size="9" font-family='{font}' fill="#526071">{gauss_sub}</text>

  <!-- Apex dot (1/6, 1/6) -> (172, 112.7) -->
  <line x1="172" y1="112.7" x2="172" y2="226" stroke="#1B365D" stroke-width="1.1" stroke-dasharray="2 2"/>
  <circle cx="172" cy="112.7" r="4" fill="#0F766E"/>
  <text x="52" y="242" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">0</text>
  <text x="172" y="242" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">1/6</text>
  <text x="340" y="242" text-anchor="middle" font-size="11" font-family='{font}' fill="#1B365D">0.4</text>
  <text x="45" y="149" text-anchor="end" font-size="10" font-family='{font}' fill="#1B365D">0.12</text>
  <text x="45" y="116" text-anchor="end" font-size="11" font-family='{font}' fill="#1B365D">1/6</text>
  <text x="45" y="60" text-anchor="end" font-size="11" font-family='{font}' fill="#1B365D">1/4</text>

  <!-- Vertical separator -->
  <line x1="420" y1="16" x2="420" y2="260" stroke="#C9D6E8" stroke-width="1.4"/>

  <!-- Right panel: Certified defect u^2 D(u)^2 A_12(u) / 6 on [-0.5, 1.0] -->
  <text x="642" y="24" text-anchor="middle" font-size="13" font-weight="700" font-family='{font}' fill="#1B365D">{pan_b}</text>

  <!-- 8 Bernstein panel vertical guidelines (x = 460 + j*45.75) -->
  <line x1="505.8" y1="{y_cut_px:.1f}" x2="505.8" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="551.5" y1="{y_cut_px:.1f}" x2="551.5" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="597.2" y1="{y_cut_px:.1f}" x2="597.2" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="643.0" y1="{y_cut_px:.1f}" x2="643.0" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="688.8" y1="{y_cut_px:.1f}" x2="688.8" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="734.5" y1="{y_cut_px:.1f}" x2="734.5" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>
  <line x1="780.2" y1="{y_cut_px:.1f}" x2="780.2" y2="220" stroke="#C9D6E8" stroke-width="0.9" stroke-dasharray="2 3"/>

  <!-- Axes & explicit y-ticks 0.5 (141.0), 1.0 (62.0) -->
  <line x1="454" y1="220" x2="842" y2="220" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy2)"/>
  <line x1="460" y1="220" x2="460" y2="42" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy2)"/>
  <line x1="456" y1="141" x2="464" y2="141" stroke="#1B365D" stroke-width="1.2"/>
  <text x="452" y="144" text-anchor="end" font-size="9.5" font-family='{font}' fill="#1B365D">0.5</text>
  <line x1="456" y1="62" x2="464" y2="62" stroke="#1B365D" stroke-width="1.2"/>
  <text x="452" y="65" text-anchor="end" font-size="9.5" font-family='{font}' fill="#1B365D">1.0</text>
  <text x="846" y="224" font-size="11.5" font-style="italic" font-family='{font}' fill="#1B365D">u</text>

  <!-- Explicit truncation line at y = 1.05 -->
  <line x1="650" y1="{y_cut_px:.1f}" x2="754" y2="{y_cut_px:.1f}" stroke="#7A1F3D" stroke-width="1.2" stroke-dasharray="4 3"/>

  <!-- Exact densely sampled curve (step 0.005, truncated at y = 1.05) -->
  <polyline fill="none" stroke="#1B365D" stroke-width="2.2" stroke-linejoin="round" stroke-linecap="round" points="{left_str}"/>
  <polyline fill="none" stroke="#1B365D" stroke-width="2.2" stroke-linejoin="round" stroke-linecap="round" points="{right_str}"/>

  <!-- Truncation callout & exact Bernstein badge -->
  <text x="702" y="72" text-anchor="middle" font-size="9.5" font-family='{font}' fill="#7A1F3D">{cut1}</text>
  <text x="702" y="86" text-anchor="middle" font-size="9.5" font-family='{font}' fill="#7A1F3D">{cut2}</text>
  <text x="702" y="100" text-anchor="middle" font-size="9" font-family='{font}' fill="#7A1F3D">{cut3}</text>

  <rect x="478" y="74" width="150" height="42" rx="4" fill="#D5EFEA" stroke="#0F766E" stroke-width="0.9"/>
  <text x="553" y="92" text-anchor="middle" font-size="10.5" font-weight="700" font-family='{font}' fill="#0F766E">A<tspan dy="2.5" font-size="8">12</tspan><tspan dy="-2.5">(u) ≥ 593/320 &gt; 0</tspan></text>
  <text x="553" y="108" text-anchor="middle" font-size="9.5" font-family='{font}' fill="#0F766E">{badge_sub}</text>

  <!-- Three double-zero markers (u_- = -0.3090 -> 506.6, 0 -> 582.0, u_+ = 0.8090 -> 779.4) -->
  <circle cx="506.6" cy="220" r="3.8" fill="#7A1F3D"/>
  <circle cx="582.0" cy="220" r="3.8" fill="#0F766E"/>
  <circle cx="779.4" cy="220" r="3.8" fill="#7A1F3D"/>

  <!-- Ticks & bottom note -->
  <text x="460" y="236" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#1B365D">−1/2</text>
  <text x="506.6" y="236" text-anchor="middle" font-size="10.5" font-weight="700" font-family='{font}' fill="#7A1F3D">u<tspan dy="2.5" font-size="8">−</tspan></text>
  <text x="582.0" y="236" text-anchor="middle" font-size="10.5" font-weight="700" font-family='{font}' fill="#0F766E">0</text>
  <text x="779.4" y="236" text-anchor="middle" font-size="10.5" font-weight="700" font-family='{font}' fill="#7A1F3D">u<tspan dy="2.5" font-size="8">+</tspan></text>
  <text x="826" y="236" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#1B365D">1</text>
  <text x="642" y="259" text-anchor="middle" font-size="10.5" font-family='{font}' fill="#7A1F3D">{bot_b}</text>
</svg>
"""


@dataclass
class DocState:
    bib: dict[str, BibEntry]
    sec_num: int = 0
    in_appendix: bool = False
    subsec_num: int = 0
    thm_num: int = 0
    eq_num: int = 0
    fig_num: int = 0
    tab_num: int = 0
    labels: dict[str, tuple[str, str, str]] = field(default_factory=dict)
    toc: list[tuple[int, str, str]] = field(default_factory=list)
    toc_zh: list[tuple[int, str, str]] = field(default_factory=list)

    @property
    def sec_label(self) -> str:
        if self.in_appendix:
            return chr(ord("A") + self.sec_num - 1)
        return str(self.sec_num)


def tr_zh(text: str) -> str:
    """Look up the Chinese translation for a normalized LaTeX prose string."""
    key = " ".join(text.split())
    if key not in ZH_MAP:
        raise KeyError(f"Missing Chinese translation for: {key!r}")
    return ZH_MAP[key]


def preprocess_latex_body(tex: str) -> str:
    """Extract document body after tableofcontents and before bibliography."""
    start = tex.find("\\section{")
    end = tex.find("\\bibliographystyle{")
    if start == -1 or end == -1:
        raise ValueError("Could not locate document body between first \\section and \\bibliographystyle")
    body = tex[start:end].replace("\\qedhere", "").replace("\\leavevmode", "")
    lines = [ln for ln in body.splitlines() if not ln.lstrip().startswith("%")]
    return "\n".join(lines)


def find_matching_end(text: str, pos: int, env: str) -> int:
    """Find the index of the matching `\\end{env}` starting at `pos`, handling nested `env`."""
    begin_tag = f"\\begin{{{env}}}"
    end_tag = f"\\end{{{env}}}"
    depth = 1
    i = pos
    while i < len(text):
        nb = text.find(begin_tag, i)
        ne = text.find(end_tag, i)
        if ne == -1:
            return -1
        if nb != -1 and nb < ne:
            depth += 1
            i = nb + len(begin_tag)
        else:
            depth -= 1
            if depth == 0:
                return ne
            i = ne + len(end_tag)
    return -1


def split_top_level_items(inner: str) -> list[str]:
    """Split a list body on top-level `\\item` commands, preserving nested lists."""
    items: list[str] = []
    depth = 0
    i = 0
    n = len(inner)
    cur_start: int | None = None
    while i < n:
        mb = re.match(r"\\begin\{(itemize|enumerate)\}", inner[i:])
        if mb:
            depth += 1
            i += mb.end()
            continue
        me = re.match(r"\\end\{(itemize|enumerate)\}", inner[i:])
        if me:
            depth = max(0, depth - 1)
            i += me.end()
            continue
        if depth == 0 and inner.startswith("\\item", i) and not (i + 5 < n and inner[i + 5].isalpha()):
            if cur_start is not None:
                items.append(inner[cur_start:i].strip())
            cur_start = i + 5
            i += 5
            continue
        i += 1
    if cur_start is not None:
        items.append(inner[cur_start:].strip())
    return items


def split_blocks(body: str) -> list[dict]:
    """Parse LaTeX body into structured AST blocks."""
    blocks: list[dict] = []
    i = 0
    n = len(body)

    def flush_prose(buf: str) -> None:
        for chunk in re.split(r"\n\s*\n", buf.strip()):
            c = chunk.strip()
            if c:
                blocks.append({"type": "para", "text": c})

    buf = ""
    while i < n:
        if body.startswith("\\appendix", i) and not (i + 9 < n and body[i + 9].isalpha()):
            flush_prose(buf)
            buf = ""
            blocks.append({"type": "appendix"})
            i += 9
            continue

        m_sec = re.match(r"\\(sub)?section\{", body[i:])
        if m_sec:
            flush_prose(buf)
            buf = ""
            is_sub = bool(m_sec.group(1))
            title, pos = read_balanced_arg(body, i + len(m_sec.group(0)) - 1)
            label = None
            ml = re.match(r"\s*\\label\{([^}]+)\}", body[pos:])
            if ml:
                label = ml.group(1)
                pos += ml.end()
            blocks.append({"type": "subsection" if is_sub else "section", "title": title, "label": label})
            i = pos
            continue

        if body.startswith("\\[", i):
            flush_prose(buf)
            buf = ""
            endm = body.find("\\]", i + 2)
            if endm == -1:
                raise ValueError("Unclosed \\[")
            blocks.append({"type": "disp_math", "math": body[i + 2 : endm].strip(), "label": None})
            i = endm + 2
            continue

        m_env = re.match(r"\\begin\{([A-Za-z*]+)\}", body[i:])
        if m_env:
            env = m_env.group(1)
            end_tag = f"\\end{{{env}}}"
            pos = i + m_env.end()
            if env == "highlightbox":
                endb = find_matching_end(body, pos, env)
                inner = body[pos:endb]
                flush_prose(buf)
                buf = ""
                blocks.extend(split_blocks(inner))
                i = endb + len(end_tag)
                continue
            flush_prose(buf)
            buf = ""
            endb = find_matching_end(body, pos, env)
            if endb == -1:
                raise ValueError(f"Unclosed environment {env}")
            content = body[pos:endb]
            if env in ("theorem", "proposition", "lemma", "corollary", "remark", "proof"):
                opt, after_opt = read_optional_arg(content, 0)
                inner = content[after_opt:].strip()
                label = None
                ml = re.match(r"\\label\{([^}]+)\}", inner)
                if ml:
                    label = ml.group(1)
                    inner = inner[ml.end() :].strip()
                blocks.append({"type": "env", "env": env, "opt": opt, "label": label, "inner": inner})
            elif env in ("equation", "align*"):
                label = None
                ml = re.search(r"\\label\{([^}]+)\}", content)
                if ml:
                    label = ml.group(1)
                    content = content[: ml.start()] + content[ml.end() :]
                blocks.append({"type": "env_math", "env": env, "math": content.strip(), "label": label})
            elif env in ("enumerate", "itemize"):
                opt, after_opt = read_optional_arg(content, 0)
                blocks.append({"type": "list", "env": env, "opt": opt, "inner": content[after_opt:].strip()})
            elif env == "figure":
                blocks.append({"type": "figure", "inner": content})
            elif env == "table":
                blocks.append({"type": "table", "inner": content})
            else:
                blocks.append({"type": "raw", "env": env, "inner": content})
            i = endb + len(end_tag)
            continue

        buf += body[i]
        i += 1

    flush_prose(buf)
    return blocks


def assign_labels(blocks: list[dict], state: DocState) -> None:
    """First pass: assign exact section, theorem, equation, figure, and table numbers."""
    for blk in blocks:
        t = blk["type"]
        if t == "appendix":
            state.in_appendix = True
            state.sec_num = 0
        elif t == "section":
            state.sec_num += 1
            state.subsec_num = 0
            state.thm_num = 0
            state.eq_num = 0
            num = state.sec_label
            hid = f"sec-{num}"
            blk["num"] = num
            blk["id"] = hid
            blk["in_appendix"] = state.in_appendix
            if blk["label"]:
                state.labels[blk["label"]] = ("Appendix" if state.in_appendix else "Section", num, hid)
        elif t == "subsection":
            state.subsec_num += 1
            num = f"{state.sec_label}.{state.subsec_num}"
            hid = f"sec-{num.replace('.', '-')}"
            blk["num"] = num
            blk["id"] = hid
            if blk["label"]:
                state.labels[blk["label"]] = ("Section", num, hid)
        elif t == "env":
            env = blk["env"]
            if env in ("theorem", "proposition", "lemma", "corollary"):
                state.thm_num += 1
                num = f"{state.sec_label}.{state.thm_num}"
                kind = env.capitalize()
                hid = f"{env}-{num.replace('.', '-')}"
                blk["num"] = num
                blk["kind"] = kind
                blk["id"] = hid
                if blk["label"]:
                    state.labels[blk["label"]] = (kind, num, hid)
            else:
                blk["num"] = None
                blk["kind"] = env.capitalize()
                blk["id"] = ""
            inner_blocks = split_blocks(blk["inner"])
            assign_labels(inner_blocks, state)
            blk["children"] = inner_blocks
        elif t == "env_math" and blk["env"] == "equation":
            state.eq_num += 1
            num = f"{state.sec_label}.{state.eq_num}"
            hid = f"eq-{num.replace('.', '-')}"
            blk["num"] = num
            blk["id"] = hid
            if blk["label"]:
                state.labels[blk["label"]] = ("Equation", num, hid)
        elif t == "figure":
            state.fig_num += 1
            num = str(state.fig_num)
            hid = f"fig-{num}"
            blk["num"] = num
            blk["id"] = hid
            ml = re.search(r"\\label\{([^}]+)\}", blk["inner"])
            if ml:
                state.labels[ml.group(1)] = ("Figure", num, hid)
        elif t == "table":
            state.tab_num += 1
            num = str(state.tab_num)
            hid = f"tab-{num}"
            blk["num"] = num
            blk["id"] = hid
            ml = re.search(r"\\label\{([^}]+)\}", blk["inner"])
            if ml:
                state.labels[ml.group(1)] = ("Table", num, hid)
        elif t == "list":
            parsed_items = []
            for it in split_top_level_items(blk["inner"]):
                ch = split_blocks(it)
                assign_labels(ch, state)
                parsed_items.append(ch)
            blk["items"] = parsed_items


def render_inline(text: str, state: DocState, is_html: bool, id_suffix: str = "") -> str:
    """Render inline LaTeX prose (inline math, refs, cites, formatting, accents)."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] == "$":
            end = i + 1
            while end < n:
                if text[end] == "\\" and end + 1 < n:
                    end += 2
                    continue
                if text[end] == "$":
                    break
                end += 1
            math_inner = expand_math_macros(text[i + 1 : end])
            if is_html:
                out.append(f'<span class="math-inline">${html.escape(math_inner)}$</span>')
            else:
                out.append(f"${math_inner}$")
            i = end + 1
            continue

        if text.startswith("\\texorpdfstring", i):
            a1, pos = read_balanced_arg(text, i + len("\\texorpdfstring"))
            _, pos = read_balanced_arg(text, pos)
            out.append(render_inline(a1, state, is_html, id_suffix))
            i = pos
            continue

        if text.startswith("\\cite", i) and not (i + 5 < n and text[i + 5].isalpha()):
            pos = i + 5
            opt, pos = read_optional_arg(text, pos)
            keys_str, pos = read_balanced_arg(text, pos)
            keys = [k.strip() for k in keys_str.split(",")]
            if is_html:
                parts = []
                for idx, k in enumerate(keys):
                    num = state.bib[k].number
                    link = f'<a class="cite-link" data-ref="ref-{html.escape(k)}" href="#ref-{html.escape(k)}">{num}</a>'
                    if opt and idx == len(keys) - 1:
                        link += ", " + render_inline(opt, state, True, id_suffix)
                    parts.append(link)
                out.append("[" + ", ".join(parts) + "]")
            else:
                parts = []
                for idx, k in enumerate(keys):
                    num = state.bib[k].number
                    link = f"[{num}](#ref-{k})"
                    if opt and idx == len(keys) - 1:
                        link += ", " + render_inline(opt, state, False, id_suffix)
                    parts.append(link)
                out.append("[" + ", ".join(parts) + "]")
            i = pos
            continue

        if text.startswith("\\eqref", i):
            lbl, pos = read_balanced_arg(text, i + 6)
            kind, num, hid = state.labels[lbl]
            if is_html:
                out.append(f'<a class="xref" data-target="{hid}{id_suffix}" href="#{hid}{id_suffix}">({num})</a>')
            else:
                out.append(f"[({num})](#{hid})")
            i = pos
            continue

        if text.startswith("\\ref", i):
            lbl, pos = read_balanced_arg(text, i + 4)
            kind, num, hid = state.labels[lbl]
            if is_html:
                out.append(f'<a class="xref" data-target="{hid}{id_suffix}" href="#{hid}{id_suffix}">{num}</a>')
            else:
                out.append(f"[{num}](#{hid})")
            i = pos
            continue

        matched_fmt = None
        for cmd in ("\\emph", "\\textbf", "\\textit", "\\texttt", "\\paragraph"):
            if text.startswith(cmd, i) and (i + len(cmd) < n and text[i + len(cmd)] == "{"):
                matched_fmt = cmd
                break
        if matched_fmt:
            arg, pos = read_balanced_arg(text, i + len(matched_fmt))
            inner = render_inline(arg, state, is_html, id_suffix)
            if matched_fmt in ("\\emph", "\\textit"):
                out.append(f"<em>{inner}</em>" if is_html else f"*{inner}*")
            elif matched_fmt in ("\\textbf", "\\paragraph"):
                out.append(f"<strong>{inner}</strong>" if is_html else f"**{inner}**")
            elif matched_fmt == "\\texttt":
                out.append(f"<code>{inner}</code>" if is_html else f"`{inner}`")
            i = pos
            continue

        if text.startswith("\\href", i):
            u, pos = read_balanced_arg(text, i + 5)
            t, pos = read_balanced_arg(text, pos)
            inner = render_inline(t, state, is_html, id_suffix)
            if is_html:
                out.append(f'<a href="{html.escape(u)}" target="_blank" rel="noopener">{inner}</a>')
            else:
                out.append(f"[{inner}]({u})")
            i = pos
            continue
        if text.startswith("\\url", i):
            u, pos = read_balanced_arg(text, i + 4)
            if is_html:
                out.append(f'<a href="{html.escape(u)}" target="_blank" rel="noopener"><code>{html.escape(u)}</code></a>')
            else:
                out.append(f"[{u}]({u})")
            i = pos
            continue

        matched_acc = False
        for pat, repl in ACCENT_REPLACEMENTS:
            if text.startswith(pat, i):
                out.append(repl)
                i += len(pat)
                matched_acc = True
                break
        if matched_acc:
            continue

        if text.startswith("\\leavevmode", i):
            i += 11
            continue
        if text.startswith("\\qquad", i):
            out.append("  ")
            i += 6
            continue
        if text.startswith("\\quad", i):
            out.append(" ")
            i += 5
            continue
        if text.startswith("\\implies", i):
            out.append("⇒")
            i += 8
            continue
        if text.startswith("\\S\\S", i):
            out.append("§§")
            i += 4
            continue
        if text.startswith("\\S", i):
            out.append("§")
            i += 2
            continue
        if text.startswith("\\newline", i):
            out.append(" ")
            i += 8
            continue
        if text.startswith("\\ldots", i):
            out.append("…")
            i += 6
            continue
        if text.startswith("\\dots", i):
            out.append("…")
            i += 5
            continue
        if text.startswith("---", i):
            out.append("—")
            i += 3
            continue
        if text.startswith("--", i):
            out.append("–")
            i += 2
            continue
        if text[i] == "~":
            out.append(" ")
            i += 1
            continue
        if text.startswith("\\_", i):
            out.append("_")
            i += 2
            continue
        if text.startswith("\\#", i):
            out.append("#")
            i += 2
            continue
        if text[i] == "\\":
            if i + 1 < n and text[i + 1] in ",;! ":
                out.append(" " if text[i + 1] == " " else "")
                i += 2
                continue

        ch = text[i]
        if ch in "\r\n":
            out.append(" ")
        elif ch in "{}" and text[i : i + 2] != "{}":
            pass
        else:
            out.append(html.escape(ch) if is_html else ch)
        i += 1

    res = re.sub(r" {2,}", " ", "".join(out)).strip()
    if is_html:
        segs = re.split(r'(<span class="math-inline">.*?</span>)', res, flags=re.S)
    else:
        segs = re.split(r"(\$.*?\$)", res, flags=re.S)
    for idx_s in range(0, len(segs), 2):
        segs[idx_s] = re.sub(r"\s+([.,;:?!])", r"\1", segs[idx_s])
    out_str = "".join(segs)
    return out_str if is_html else clean_md_hyphen_math(out_str)


def localize_display_math_zh(expr: str) -> str:
    """Translate English condition phrases inside display math for the Chinese edition."""
    replacements = [
        (r"\text{for all sufficiently large }", r"\text{对所有充分大的 }"),
        (r"\text{ for all }", r"\text{ 对所有 }"),
        (r"\text{for all }", r"\text{对所有 }"),
        (r"\text{group }", r"\text{分组 }"),
        (r"\text{and}", r"\text{且}"),
    ]
    for src, dst in replacements:
        expr = expr.replace(src, dst)
    return expr


def format_display_math(expr: str, env: str = "disp", eq_num: str | None = None, eq_id: str | None = None, is_html: bool = False, id_suffix: str = "") -> str:
    expr = expand_math_macros(expr.strip())
    if id_suffix == "-zh":
        expr = localize_display_math_zh(expr)
    if env == "align*":
        expr = f"\\begin{{aligned}}\n{expr}\n\\end{{aligned}}"
    if is_html:
        if eq_num:
            return (
                f'<div class="math-block numbered" id="{eq_id}{id_suffix}">'
                f'<div class="math-expr">$${expr}$$</div>'
                f'<span class="eq-num">({eq_num})</span>'
                f"</div>"
            )
        return f'<div class="math-block">$${expr}$$</div>'
    if eq_num:
        return f'<a id="{eq_id}"></a>\n$$\n{expr} \\tag{{{eq_num}}}\n$$'
    return f"$$\n{expr}\n$$"


def extract_caption(inner: str) -> str:
    idx = inner.find("\\caption{")
    if idx == -1:
        return ""
    cap, _ = read_balanced_arg(inner, idx + 8)
    return cap


def parse_table_rows(inner: str) -> tuple[list[str], list[list[str]]]:
    m = re.search(r"\\toprule(.*?)\\midrule(.*?)\\bottomrule", inner, re.S)
    if not m:
        raise ValueError("Table missing toprule/midrule/bottomrule")
    hdr_raw = m.group(1).strip().rstrip("\\").strip()
    headers = [c.strip() for c in hdr_raw.split("&")]
    rows = []
    for line in m.group(2).strip().split("\\\\"):
        line = line.strip()
        if not line:
            continue
        rows.append([c.strip() for c in line.split("&")])
    return headers, rows


def figure_meta(blk_inner: str, num: str, lang: str = "en", id_prefix: str = "") -> tuple[str, str, str]:
    if "fig:two-saddle-gaussian" in blk_inner or num == "2":
        return (
            "figures/two-saddle-gaussian.svg",
            f"Figure {num}: Wiener-normalized threshold balance and certified nonnegativity factorization",
            generate_two_saddle_gaussian_svg(lang=lang, id_prefix=id_prefix),
        )
    return (
        "figures/cantor-coboundary-threshold.svg",
        f"Figure {num}: Shifted grid Gamma_1 and strict versus edge weak coboundary bandwidths",
        generate_cantor_bandwidth_svg(lang=lang, id_prefix=id_prefix),
    )


def render_blocks_md(blocks: list[dict], state: DocState, indent: str = "") -> list[str]:
    out: list[str] = []
    for blk in blocks:
        t = blk["type"]
        if t == "section":
            title = render_inline(blk["title"], state, False)
            prefix = "Appendix " if blk.get("in_appendix") else ""
            out.append(f'<a id="{blk["id"]}"></a>\n## {prefix}{blk["num"]}. {title}\n')
        elif t == "subsection":
            title = render_inline(blk["title"], state, False)
            out.append(f'<a id="{blk["id"]}"></a>\n### {blk["num"]}. {title}\n')
        elif t == "para":
            out.append(indent + render_inline(blk["text"], state, False) + "\n")
        elif t == "disp_math":
            out.append(format_display_math(blk["math"], is_html=False) + "\n")
        elif t == "env_math":
            out.append(format_display_math(blk["math"], env=blk["env"], eq_num=blk.get("num"), eq_id=blk.get("id"), is_html=False) + "\n")
        elif t == "env":
            env = blk["env"]
            kind = blk["kind"]
            num = blk.get("num")
            opt = f" ({render_inline(blk['opt'], state, False)})" if blk["opt"] else ""
            if env == "proof":
                head = f"*{render_inline(blk['opt'], state, False) if blk['opt'] else 'Proof'}.*"
                children_md = render_blocks_md(blk["children"], state)
                if children_md:
                    if not children_md[0].startswith(("$$", "<a", "-", "1.")):
                        children_md[0] = f"{head} {children_md[0]}"
                    else:
                        children_md.insert(0, head + "\n")
                    last = children_md[-1].rstrip()
                    children_md[-1] = last + " $\\square$\n"
                out.extend(children_md)
            elif env == "remark":
                children_md = render_blocks_md(blk["children"], state)
                rem_head = f"**Remark{opt}.**"
                if children_md:
                    children_md[0] = f"{rem_head} {children_md[0]}"
                out.extend(children_md)
            else:
                hid = blk["id"]
                header = f'<a id="{hid}"></a>\n> **{kind} {num}{opt}.** '
                children_md = render_blocks_md(blk["children"], state)
                quoted = []
                for idx_c, ch in enumerate(children_md):
                    lines = ch.rstrip("\n").splitlines()
                    if idx_c == 0:
                        quoted.append(header + lines[0])
                        for ln in lines[1:]:
                            quoted.append("> " + ln if ln else ">")
                    else:
                        quoted.append(">")
                        for ln in lines:
                            quoted.append("> " + ln if ln else ">")
                out.append("\n".join(quoted) + "\n")
        elif t == "list":
            is_enum = blk["env"] == "enumerate"
            opt = blk.get("opt") or ""
            alpha = "alph" in opt
            roman = "roman" in opt
            romans = ["i", "ii", "iii", "iv", "v", "vi"]
            for idx_i, ch_blocks in enumerate(blk["items"], 1):
                if alpha:
                    prefix = f"({chr(96 + idx_i)}) "
                elif roman:
                    prefix = f"({romans[idx_i - 1]}) "
                elif is_enum:
                    prefix = f"{idx_i}. "
                else:
                    prefix = "- "
                rendered = render_blocks_md(ch_blocks, state)
                first = rendered[0].rstrip("\n")
                item_lines = [prefix + first]
                for extra in rendered[1:]:
                    for ln in extra.rstrip("\n").splitlines():
                        item_lines.append("  " + ln if ln else "")
                out.append("\n".join(item_lines) + "\n")
        elif t == "figure":
            cap = render_inline(extract_caption(blk["inner"]), state, False)
            hid = blk["id"]
            src, alt, _ = figure_meta(blk["inner"], blk["num"])
            out.append(
                f'<a id="{hid}"></a>\n\n'
                f'<p align="center">\n'
                f'  <img src="{src}" alt="{alt}" width="760">\n'
                f'</p>\n\n'
                f'**Figure {blk["num"]}.** {cap}\n'
            )
        elif t == "table":
            def format_md_cell(raw_cell: str) -> str:
                cell = render_inline(raw_cell, state, False)
                segs = re.split(r"(\$[^$]+\$|`[^`]*`)", cell)
                for idx_c, seg in enumerate(segs):
                    if seg.startswith("$") and seg.endswith("$"):
                        inner_m = seg[1:-1]
                        inner_m = re.sub(r"\|([^|]+)\|", r"\\lvert \1\\rvert", inner_m)
                        inner_m = inner_m.replace("|", "\\mid ")
                        segs[idx_c] = f"${inner_m}$"
                    elif not seg.startswith("`"):
                        segs[idx_c] = seg.replace("|", "\\|")
                return "".join(segs)

            cap = render_inline(extract_caption(blk["inner"]), state, False)
            headers, rows = parse_table_rows(blk["inner"])
            hid = blk["id"]
            tbl = [
                f'<a id="{hid}"></a>\n',
                f"**Table {blk['num']}.** {cap}\n",
                "| " + " | ".join(format_md_cell(h) for h in headers) + " |",
                "| " + " | ".join("---" for _ in headers) + " |",
            ]
            for r in rows:
                tbl.append("| " + " | ".join(format_md_cell(c) for c in r) + " |")
            out.append("\n".join(tbl) + "\n")
    return out


def render_blocks_html(blocks: list[dict], state: DocState, lang: str = "en") -> list[str]:
    is_zh = lang == "zh"
    id_suffix = "-zh" if is_zh else ""
    t_fn = tr_zh if is_zh else (lambda s: s)
    toc_list = state.toc_zh if is_zh else state.toc
    out: list[str] = []
    for blk in blocks:
        t = blk["type"]
        if t == "section":
            title_html = render_inline(t_fn(blk["title"]), state, True, id_suffix)
            toc_title_html = re.sub(r"</?a\b[^>]*>", "", title_html)
            prefix = ("附录 " if is_zh else "Appendix ") if blk.get("in_appendix") else ""
            toc_list.append((1, f"{prefix}{blk['num']}. {toc_title_html}", f"{blk['id']}{id_suffix}"))
            out.append(f'<h2 id="{blk["id"]}{id_suffix}" class="sec-heading"><span class="sec-num">{prefix}{blk["num"]}.</span> {title_html}</h2>')
        elif t == "subsection":
            title_html = render_inline(t_fn(blk["title"]), state, True, id_suffix)
            toc_title_html = re.sub(r"</?a\b[^>]*>", "", title_html)
            toc_list.append((2, f"{blk['num']}. {toc_title_html}", f"{blk['id']}{id_suffix}"))
            out.append(f'<h3 id="{blk["id"]}{id_suffix}" class="subsec-heading"><span class="sec-num">{blk["num"]}.</span> {title_html}</h3>')
        elif t == "para":
            out.append(f'<p>{render_inline(t_fn(blk["text"]), state, True, id_suffix)}</p>')
        elif t == "disp_math":
            out.append(format_display_math(blk["math"], is_html=True, id_suffix=id_suffix))
        elif t == "env_math":
            out.append(format_display_math(blk["math"], env=blk["env"], eq_num=blk.get("num"), eq_id=blk.get("id"), is_html=True, id_suffix=id_suffix))
        elif t == "env":
            env = blk["env"]
            kind = ENV_KINDS_ZH.get(blk["kind"], blk["kind"]) if is_zh else blk["kind"]
            num = blk.get("num")
            opt_txt = render_inline(t_fn(blk["opt"]), state, True, id_suffix) if blk["opt"] else ""
            opt = f' <span class="env-opt">（{opt_txt}）</span>' if (opt_txt and is_zh) else (f' <span class="env-opt">({opt_txt})</span>' if opt_txt else "")
            children_html = render_blocks_html(blk["children"], state, lang=lang)
            if env == "proof":
                default_proof = "证明" if is_zh else "Proof"
                title_txt = opt_txt if opt_txt else default_proof
                punct = "：" if is_zh else "."
                if children_html and children_html[0].startswith("<p>"):
                    children_html[0] = f'<p><span class="proof-title">{title_txt}{punct}</span> ' + children_html[0][3:]
                else:
                    children_html.insert(0, f'<p><span class="proof-title">{title_txt}{punct}</span></p>')
                if children_html and children_html[-1].endswith("</p>"):
                    children_html[-1] = children_html[-1][:-4] + ' <span class="qed" aria-label="QED">&#x25A1;</span></p>'
                else:
                    children_html.append('<p class="qed-line"><span class="qed" aria-label="QED">&#x25A1;</span></p>')
                out.append('<div class="env-proof">\n' + "\n".join(children_html) + "\n</div>")
            elif env == "remark":
                rem_title = f"注{opt}。" if is_zh else f"Remark{opt}."
                if children_html and children_html[0].startswith("<p>"):
                    children_html[0] = f'<p><span class="remark-title">{rem_title}</span> ' + children_html[0][3:]
                out.append('<aside class="env-remark">\n' + "\n".join(children_html) + "\n</aside>")
            else:
                cls = "env-card env-main" if blk["label"] in ("thm:bandwidth", "thm:gaussian-opt", "thm:four-norms", "thm:all-base", "thm:obstructions") else "env-card"
                title_sep = "" if is_zh else " "
                title_end = "。" if is_zh else "."
                if children_html and children_html[0].startswith("<p>"):
                    children_html[0] = f'<p><span class="env-title">{kind}{title_sep}{num}{opt}{title_end}</span> ' + children_html[0][3:]
                else:
                    children_html.insert(0, f'<p><span class="env-title">{kind}{title_sep}{num}{opt}{title_end}</span></p>')
                out.append(f'<section id="{blk["id"]}{id_suffix}" class="{cls}">\n' + "\n".join(children_html) + "\n</section>")
        elif t == "list":
            is_enum = blk["env"] == "enumerate"
            opt = blk.get("opt") or ""
            alpha = "alph" in opt
            roman = "roman" in opt
            tag = "ol" if is_enum else "ul"
            cls = ' class="alpha-list"' if alpha else (' class="roman-list"' if roman else "")
            items_html = []
            for ch_blocks in blk["items"]:
                rendered = render_blocks_html(ch_blocks, state, lang=lang)
                items_html.append("<li>\n" + "\n".join(rendered) + "\n</li>")
            out.append(f"<{tag}{cls}>\n" + "\n".join(items_html) + f"\n</{tag}>")
        elif t == "figure":
            cap = render_inline(t_fn(extract_caption(blk["inner"])), state, True, id_suffix)
            svg_prefix = "zh-" if is_zh else "en-"
            _, _, svg_inline = figure_meta(blk["inner"], blk["num"], lang=lang, id_prefix=svg_prefix)
            fig_lbl = f'图 {blk["num"]}：' if is_zh else f'Figure {blk["num"]}. '
            out.append(
                f'<figure id="{blk["id"]}{id_suffix}" class="paper-figure">\n'
                f'  <div class="svg-frame">{svg_inline}</div>\n'
                f'  <figcaption><strong>{fig_lbl}</strong>{cap}</figcaption>\n'
                f"</figure>"
            )
        elif t == "table":
            cap = render_inline(t_fn(extract_caption(blk["inner"])), state, True, id_suffix)
            headers, rows = parse_table_rows(blk["inner"])
            ths = "".join(f"<th>{render_inline(t_fn(h), state, True, id_suffix)}</th>" for h in headers)
            trs = []
            for r in rows:
                tds = "".join(f"<td>{render_inline(t_fn(c), state, True, id_suffix)}</td>" for c in r)
                trs.append(f"<tr>{tds}</tr>")
            tab_lbl = f'表 {blk["num"]}：' if is_zh else f'Table {blk["num"]}. '
            out.append(
                f'<div id="{blk["id"]}{id_suffix}" class="table-wrap">\n'
                f'  <div class="table-caption"><strong>{tab_lbl}</strong>{cap}</div>\n'
                f'  <table class="paper-table">\n'
                f"    <thead><tr>{ths}</tr></thead>\n"
                f"    <tbody>\n      " + "\n      ".join(trs) + "\n    </tbody>\n"
                f"  </table>\n"
                f"</div>"
            )
    return out


def extract_abstract(tex: str) -> list[str]:
    m = re.search(r"\\noindent\\textbf\{\\color\{navy\}Abstract\.\}\\quad\s*(.*?)\\end\{highlightbox\}", tex, re.S)
    if not m:
        raise ValueError("Could not extract abstract from paper/main.tex")
    raw = m.group(1).strip()
    return [p.strip() for p in re.split(r"\n\s*\n", raw) if p.strip()]


def build_bibtex_entry() -> str:
    return """@article{yu2026ergodic-cantor-gauss,
  author       = {Yu, Yin-Kai},
  title        = {Ergodic optimization and radian Gauss sums on missing-digit Cantor sets},
  institution  = {Institute of Physics, Chinese Academy of Sciences},
  email        = {yuyinkai@iphy.ac.cn},
  year         = {2026},
  month        = {December},
  note         = {Preprint and Lean 4 formalization},
  url          = {https://github.com/YinkaiYu/math/tree/main/papers/06-ergodic-optimization-cantor-gauss}
}"""


def dump_untranslated_strings() -> list[str]:
    """Collect every normalized prose string needed by ZH_MAP in document order."""
    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    body = preprocess_latex_body(tex)
    blocks = split_blocks(body)
    state = DocState(bib=bib)
    assign_labels(blocks, state)

    keys: list[str] = []

    def add_k(s: str) -> None:
        k = " ".join(s.split())
        if k and k not in keys:
            keys.append(k)

    for ap in extract_abstract(tex):
        for sc in re.split(r"(\\\[.*?\\\])", ap, flags=re.S):
            sc = sc.strip()
            if sc and not (sc.startswith("\\[") and sc.endswith("\\]")):
                add_k(sc)

    def walk(blks: list[dict]) -> None:
        for blk in blks:
            t = blk["type"]
            if t in ("section", "subsection"):
                add_k(blk["title"])
            elif t == "para":
                add_k(blk["text"])
            elif t == "env":
                if blk["opt"]:
                    add_k(blk["opt"])
                walk(blk["children"])
            elif t == "list":
                for it in blk["items"]:
                    walk(it)
            elif t == "figure":
                add_k(extract_caption(blk["inner"]))
            elif t == "table":
                add_k(extract_caption(blk["inner"]))
                hdrs, rows = parse_table_rows(blk["inner"])
                for h in hdrs:
                    add_k(h)
                for r in rows:
                    for c in r:
                        add_k(c)

    walk(blocks)
    return keys


def build_outputs() -> tuple[str, str, str, str]:
    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    body = preprocess_latex_body(tex)
    blocks = split_blocks(body)
    state = DocState(bib=bib)
    assign_labels(blocks, state)

    abstract_paras = extract_abstract(tex)
    svg1_content = generate_cantor_bandwidth_svg()
    svg2_content = generate_two_saddle_gaussian_svg()

    md_parts = [
        "# Ergodic optimization and radian Gauss sums on missing-digit Cantor sets\n",
        "**Yin-Kai Yu**  ",
        "*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026\n",
        f"[PDF Edition](main.pdf) · [Online HTML Reader]({PAGES_URL}) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)\n",
        "---\n",
        "## Abstract\n",
    ]
    for ap in abstract_paras:
        sub_chunks = re.split(r"(\\\[.*?\\\])", ap, flags=re.S)
        for sc in sub_chunks:
            sc = sc.strip()
            if not sc:
                continue
            if sc.startswith("\\[") and sc.endswith("\\]"):
                md_parts.append(format_display_math(sc[2:-2], is_html=False) + "\n")
            else:
                md_parts.append(render_inline(sc, state, False) + "\n")

    md_parts.append(
        "**2020 Mathematics Subject Classification.** Primary 37A30, 11K16; Secondary 11L05, 11J82, 42A05, 37D35.  \n"
        "**Keywords.** Ergodic optimization, missing-digit Cantor sets, trigonometric coboundaries, radian Gauss sums, Chebyshev polynomials, Bernstein certificates, theta renormalization.\n"
    )
    md_parts.append("---\n")
    md_parts.extend(render_blocks_md(blocks, state))
    md_parts.append('<a id="sec-references"></a>\n## References\n')
    ordered_bib = sorted(bib.values(), key=lambda e: e.number)
    for entry in ordered_bib:
        md_parts.append(f'<a id="ref-{entry.key}"></a>\n{entry.number}. {entry.format_markdown()}\n')
    md_content = "\n".join(md_parts).rstrip() + "\n"

    abs_html_parts = []
    abs_html_parts_zh = []
    for ap in abstract_paras:
        sub_chunks = re.split(r"(\\\[.*?\\\])", ap, flags=re.S)
        for sc in sub_chunks:
            sc = sc.strip()
            if not sc:
                continue
            if sc.startswith("\\[") and sc.endswith("\\]"):
                abs_html_parts.append(format_display_math(sc[2:-2], is_html=True))
                abs_html_parts_zh.append(format_display_math(sc[2:-2], is_html=True, id_suffix="-zh"))
            else:
                abs_html_parts.append(f"<p>{render_inline(sc, state, True)}</p>")
                abs_html_parts_zh.append(f"<p>{render_inline(tr_zh(sc), state, True, '-zh')}</p>")
    abs_html = "\n".join(abs_html_parts)
    abs_html_zh = "\n".join(abs_html_parts_zh)

    body_html = "\n".join(render_blocks_html(blocks, state, lang="en"))
    body_html_zh = "\n".join(render_blocks_html(blocks, state, lang="zh"))
    refs_html = "\n".join(
        f'<li id="ref-{html.escape(e.key)}" value="{e.number}">{e.format_html()}</li>'
        for e in ordered_bib
    )

    toc_items = ['<li class="toc-l1"><a href="#abstract">Abstract</a></li>']
    for lvl, title_html, hid in state.toc:
        toc_items.append(f'<li class="toc-l{lvl}"><a href="#{hid}">{title_html}</a></li>')
    toc_items.append('<li class="toc-l1"><a href="#sec-references">References</a></li>')
    toc_html = "\n".join(toc_items)

    toc_items_zh = ['<li class="toc-l1"><a href="#abstract-zh">摘要</a></li>']
    for lvl, title_html, hid in state.toc_zh:
        toc_items_zh.append(f'<li class="toc-l{lvl}"><a href="#{hid}">{title_html}</a></li>')
    toc_items_zh.append('<li class="toc-l1"><a href="#sec-references">参考文献</a></li>')
    toc_html_zh = "\n".join(toc_items_zh)

    bibtex_text = html.escape(build_bibtex_entry())

    html_content = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Ergodic optimization and radian Gauss sums on missing-digit Cantor sets — Yin-Kai Yu</title>
  <meta name="author" content="Yin-Kai Yu">
  <meta name="description" content="Exact strict and edge weak coboundary bandwidths, certified fixed-q Gaussian and two-saddle optima on C_3(1), Wiener/L^2/L^1 kernel classification, all-base uniqueness of (3,1), base-4 bandwidth-2 lift, and theta-renormalization obstructions.">
  <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
  <style>
    :root {{
      --bg: #ffffff;
      --bg-soft: #f6f8fb;
      --bg-nav: rgba(255, 255, 255, 0.92);
      --text: #1c2430;
      --text-muted: #526071;
      --navy: #1b365d;
      --burgundy: #7a1f3d;
      --border: #dce4ef;
      --shadow: 0 8px 28px rgba(17, 34, 68, 0.12);
      --flash: #fff3bf;
      --font-serif: "Palatino Linotype", "Book Antiqua", Palatino, Georgia, serif;
      --font-sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
      --font-mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    }}
    html[data-theme="dark"] {{
      --bg: #0f141c;
      --bg-soft: #171f2b;
      --bg-nav: rgba(15, 20, 28, 0.92);
      --text: #e6ebf2;
      --text-muted: #9aa7b8;
      --navy: #8ab4f8;
      --burgundy: #f28b82;
      --border: #283446;
      --shadow: 0 8px 28px rgba(0, 0, 0, 0.52);
      --flash: #3b3315;
    }}
    * {{ box-sizing: border-box; }}
    html {{ scroll-behavior: smooth; }}
    body {{
      margin: 0;
      background: var(--bg);
      color: var(--text);
      font-family: var(--font-serif);
      font-size: 17.5px;
      line-height: 1.7;
      transition: background 0.2s ease, color 0.2s ease;
    }}
    .progress-bar {{
      position: fixed;
      top: 0;
      left: 0;
      height: 3px;
      width: 0%;
      background: linear-gradient(90deg, var(--navy), var(--burgundy));
      z-index: 1000;
    }}
    .topbar {{
      position: sticky;
      top: 0;
      z-index: 900;
      background: var(--bg-nav);
      backdrop-filter: blur(8px);
      border-bottom: 1px solid var(--border);
      font-family: var(--font-sans);
    }}
    .topbar-inner {{
      max-width: 1220px;
      margin: 0 auto;
      padding: 0.65rem 1.25rem;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 0.75rem;
      flex-wrap: wrap;
    }}
    .brand {{
      font-weight: 600;
      font-size: 0.92rem;
      color: var(--navy);
      text-decoration: none;
    }}
    .actions {{
      display: flex;
      align-items: center;
      gap: 0.5rem;
      flex-wrap: wrap;
    }}
    .btn {{
      display: inline-flex;
      align-items: center;
      gap: 0.35rem;
      padding: 0.38rem 0.72rem;
      border-radius: 6px;
      border: 1px solid var(--border);
      background: var(--bg-soft);
      color: var(--text);
      font-family: var(--font-sans);
      font-size: 0.82rem;
      font-weight: 500;
      text-decoration: none;
      cursor: pointer;
    }}
    .btn:hover {{ border-color: var(--navy); color: var(--navy); }}
    .btn-primary {{
      background: var(--navy);
      color: #ffffff;
      border-color: var(--navy);
    }}
    html[data-theme="dark"] .btn-primary {{ color: #0f141c; }}
    .btn-primary:hover {{ opacity: 0.9; color: #ffffff; }}
    html[data-theme="dark"] .btn-primary:hover {{ color: #0f141c; }}
    .toc-toggle {{ display: none; }}
    .layout {{
      max-width: 1220px;
      margin: 0 auto;
      padding: 2rem 1.25rem 4rem;
      display: grid;
      grid-template-columns: 270px minmax(0, 780px);
      gap: 2.5rem;
      align-items: start;
    }}
    .toc-sidebar {{
      position: sticky;
      top: 4.3rem;
      max-height: calc(100vh - 5.2rem);
      overflow-y: auto;
      padding-right: 0.6rem;
      font-family: var(--font-sans);
      font-size: 0.83rem;
    }}
    .toc-title {{
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.06em;
      font-size: 0.72rem;
      color: var(--text-muted);
      margin-bottom: 0.6rem;
    }}
    .toc-list {{
      list-style: none;
      padding: 0;
      margin: 0;
      border-left: 1px solid var(--border);
    }}
    .toc-list li {{ margin: 0.22rem 0; }}
    .toc-list a {{
      display: block;
      padding: 0.2rem 0 0.2rem 0.75rem;
      color: var(--text-muted);
      text-decoration: none;
      border-left: 2px solid transparent;
      margin-left: -1px;
    }}
    .toc-list .toc-l2 a {{ padding-left: 1.45rem; font-size: 0.79rem; }}
    .toc-list a:hover, .toc-list a.active {{
      color: var(--navy);
      border-left-color: var(--navy);
      font-weight: 600;
    }}
    .paper-header {{
      text-align: center;
      margin-bottom: 1.75rem;
    }}
    .paper-header h1 {{
      margin: 0 0 0.6rem;
      font-size: 1.95rem;
      line-height: 1.25;
      color: var(--navy);
    }}
    .author-name {{ font-size: 1.12rem; font-weight: 600; margin-bottom: 0.2rem; }}
    .author-affil {{ color: var(--text-muted); font-style: italic; font-size: 0.96rem; }}
    .author-meta {{ color: var(--text-muted); font-size: 0.9rem; margin-top: 0.2rem; font-family: var(--font-sans); }}
    .author-meta a {{ color: var(--navy); text-decoration: none; }}
    .abstract-box {{
      background: var(--bg-soft);
      border-left: 3.5px solid var(--navy);
      padding: 1rem 1.25rem;
      margin: 1.4rem 0;
      border-radius: 0 6px 6px 0;
    }}
    .abstract-label {{ font-weight: 700; color: var(--navy); margin-bottom: 0.35rem; }}
    .msc-line {{
      font-size: 0.88rem;
      color: var(--text-muted);
      margin-bottom: 1.75rem;
      font-family: var(--font-sans);
    }}
    h2.sec-heading {{
      margin-top: 2.5rem;
      margin-bottom: 0.85rem;
      padding-bottom: 0.3rem;
      border-bottom: 1px solid var(--border);
      color: var(--navy);
      font-size: 1.4rem;
    }}
    h3.subsec-heading {{
      margin-top: 1.8rem;
      margin-bottom: 0.65rem;
      color: var(--navy);
      font-size: 1.12rem;
    }}
    .env-card {{
      margin: 1.25rem 0;
      padding: 0.85rem 1.1rem;
      border-left: 3px solid var(--border);
      background: var(--bg-soft);
      border-radius: 0 6px 6px 0;
    }}
    .env-card.env-main {{ border-left-color: var(--navy); }}
    .env-title {{ font-weight: 700; color: var(--navy); }}
    .env-opt {{ font-weight: 600; }}
    .env-proof {{ margin: 0.95rem 0 1.4rem; }}
    .proof-title {{ font-style: italic; font-weight: 600; }}
    .qed {{ float: right; color: var(--text-muted); }}
    .env-remark {{
      margin: 1.25rem 0;
      padding: 0.85rem 1.1rem;
      border-left: 3px solid var(--burgundy);
      background: var(--bg-soft);
      border-radius: 0 6px 6px 0;
      font-size: 0.95rem;
    }}
    .remark-title {{ font-weight: 700; color: var(--burgundy); }}
    .math-block {{
      margin: 1rem 0;
      overflow-x: auto;
      padding: 0.15rem 0;
    }}
    .math-block.numbered {{
      display: grid;
      grid-template-columns: 1fr auto;
      align-items: center;
      gap: 0.75rem;
    }}
    .eq-num {{ color: var(--text-muted); font-size: 0.95rem; }}
    a.xref {{ color: var(--navy); text-decoration: none; }}
    a.cite-link {{ color: var(--burgundy); text-decoration: none; }}
    a.xref:hover, a.cite-link:hover {{ text-decoration: underline; }}
    .paper-figure {{
      margin: 1.6rem 0;
      text-align: center;
    }}
    .svg-frame {{
      max-width: 780px;
      margin: 0 auto;
      border: 1px solid var(--border);
      border-radius: 8px;
      overflow: hidden;
      background: #ffffff;
    }}
    .paper-figure figcaption, .table-caption {{
      margin-top: 0.65rem;
      font-size: 0.9rem;
      color: var(--text-muted);
      text-align: left;
    }}
    .table-wrap {{
      margin: 1.5rem 0;
      overflow-x: auto;
    }}
    .table-caption {{ margin-bottom: 0.5rem; margin-top: 0; }}
    .paper-table {{
      width: 100%;
      border-collapse: collapse;
      font-size: 0.9rem;
      font-family: var(--font-sans);
    }}
    .paper-table th, .paper-table td {{
      text-align: left;
      padding: 0.55rem 0.75rem;
      border-bottom: 1px solid var(--border);
      vertical-align: top;
    }}
    .paper-table thead th {{
      border-top: 2px solid var(--navy);
      border-bottom: 1.5px solid var(--navy);
      color: var(--navy);
      font-weight: 600;
    }}
    ol.alpha-list {{ list-style-type: lower-alpha; }}
    ol.roman-list {{ list-style-type: lower-roman; }}
    .refs-list {{
      padding-left: 1.6rem;
      font-size: 0.93rem;
      line-height: 1.6;
    }}
    .refs-list li {{ margin-bottom: 0.6rem; }}
    .refs-list a {{ color: var(--navy); text-decoration: none; }}
    .refs-list a:hover {{ text-decoration: underline; }}
    html[data-lang="zh"] .lang-en {{ display: none !important; }}
    html:not([data-lang="zh"]) .lang-zh {{ display: none !important; }}
    html[data-lang="zh"] body {{
      font-family: "Noto Serif SC", "Source Han Serif SC", "Songti SC", "SimSun", var(--font-serif);
    }}
    .flash-target {{ animation: targetFlash 1.4s ease; }}
    @keyframes targetFlash {{
      0% {{ background-color: var(--flash); }}
      100% {{ background-color: transparent; }}
    }}
    .preview-popover {{
      position: fixed;
      z-index: 950;
      max-width: 440px;
      max-height: 240px;
      overflow: hidden;
      padding: 0.7rem 0.9rem;
      border-radius: 8px;
      border: 1px solid var(--border);
      background: var(--bg);
      color: var(--text);
      box-shadow: var(--shadow);
      font-size: 0.86rem;
      line-height: 1.5;
      pointer-events: none;
      display: none;
    }}
    dialog {{
      border: 1px solid var(--border);
      border-radius: 10px;
      background: var(--bg);
      color: var(--text);
      max-width: 640px;
      width: 92%;
      box-shadow: var(--shadow);
      padding: 1.25rem;
      font-family: var(--font-sans);
    }}
    dialog::backdrop {{ background: rgba(10, 18, 30, 0.55); }}
    dialog pre {{
      background: var(--bg-soft);
      padding: 0.9rem;
      border-radius: 6px;
      overflow-x: auto;
      font-family: var(--font-mono);
      font-size: 0.82rem;
      border: 1px solid var(--border);
    }}
    html, body {{ overflow-x: clip; }}
    .layout > *, .paper-main {{ min-width: 0; max-width: 100%; }}
    .katex-display {{ overflow-x: auto; overflow-y: hidden; -webkit-overflow-scrolling: touch; padding: 0.2rem 0; max-width: 100%; }}
    .eq-block, .eq-row, .table-wrap, .figure-box {{ max-width: 100%; overflow-x: auto; -webkit-overflow-scrolling: touch; }}
    .figure-box svg, figure svg, .paper-main svg {{ max-width: 100%; height: auto; }}
    .refs-list li, .paper-main code {{ overflow-wrap: anywhere; word-break: break-word; }}
    @media (hover: none), (pointer: coarse) {{
      .preview-popover {{ display: none !important; }}
    }}
    @media (max-width: 960px) {{
      .layout {{ grid-template-columns: 1fr; padding-top: 1.15rem; gap: 0.9rem; }}
      .toc-toggle {{ display: inline-flex; }}
      .toc-sidebar {{ position: static; max-height: 60vh; overflow-y: auto; border-bottom: 1px solid var(--border); padding-bottom: 0.9rem; margin-bottom: 0.5rem; display: none; }}
      .toc-sidebar.open {{ display: block; }}
    }}
    @media (max-width: 680px) {{
      body {{ font-size: 15.5px; line-height: 1.68; }}
      .topbar-inner {{ flex-direction: column; align-items: stretch; gap: 0.45rem; padding: 0.55rem 0.9rem; }}
      .brand {{ font-size: 0.9rem; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 100%; }}
      .actions {{ display: flex; flex-wrap: nowrap; overflow-x: auto; -webkit-overflow-scrolling: touch; scrollbar-width: none; gap: 0.35rem; padding-bottom: 0.1rem; }}
      .actions::-webkit-scrollbar {{ display: none; }}
      .actions .btn {{ flex: 0 0 auto; white-space: nowrap; padding: 0.32rem 0.62rem; font-size: 0.78rem; }}
      .layout {{ padding: 0.9rem 1rem 3rem; }}
      .paper-header h1 {{ font-size: 1.48rem; line-height: 1.28; }}
      .sec-heading, h2 {{ font-size: 1.22rem; scroll-margin-top: 6.2rem; }}
      h3, .thm-box, .env-box, .eq-block, .eq-row, [id] {{ scroll-margin-top: 6.2rem; }}
      .abstract-box, .thm-box, .env-box, .proof-box, .highlight-box {{ padding: 0.85rem 0.95rem; border-radius: 8px; }}
      .paper-main table {{ display: block; overflow-x: auto; -webkit-overflow-scrolling: touch; max-width: 100%; font-size: 0.84rem; }}
      .paper-main th, .paper-main td {{ padding: 0.42rem 0.55rem; }}
      .eq-row {{ gap: 0.5rem; }}
      .eq-num {{ font-size: 0.82rem; }}
      dialog {{ width: 95%; padding: 1rem; }}
    }}
  </style>
</head>
<body>
  <div class="progress-bar" id="progressBar"></div>
  <header class="topbar">
    <div class="topbar-inner">
      <a class="brand" href="#top"><span class="lang-en">Ergodic optimization &amp; radian Gauss sums</span><span class="lang-zh">缺字 Cantor 集上的遍历优化与弧度高斯和</span></a>
      <div class="actions">
        <button class="btn toc-toggle" id="tocToggle" type="button"><span class="lang-en">Contents</span><span class="lang-zh">目录</span></button>
        <a class="btn btn-primary" href="main.pdf"><span class="lang-en">Download PDF</span><span class="lang-zh">下载 PDF</span></a>
        <button class="btn" id="bibBtn" type="button"><span class="lang-en">Copy BibTeX</span><span class="lang-zh">复制 BibTeX</span></button>
        <a class="btn" href="{REPO_URL}/blob/main/papers/06-ergodic-optimization-cantor-gauss/paper/main.md" target="_blank" rel="noopener">Markdown</a>
        <a class="btn" href="{REPO_URL}/blob/main/papers/06-ergodic-optimization-cantor-gauss/lean/Main.lean" target="_blank" rel="noopener">Lean 4</a>
        <a class="btn" href="{REPO_URL}/tree/main/papers/06-ergodic-optimization-cantor-gauss" target="_blank" rel="noopener">GitHub</a>
        <button class="btn" id="langBtn" type="button" aria-label="Switch language">中文</button>
        <button class="btn" id="themeBtn" type="button" aria-label="Toggle color theme"><span class="lang-en">Theme</span><span class="lang-zh">主题</span></button>
      </div>
    </div>
  </header>

  <div class="layout" id="top">
    <aside class="toc-sidebar" id="tocSidebar" aria-label="Table of contents">
      <div class="toc-title"><span class="lang-en">Contents</span><span class="lang-zh">目录</span></div>
      <ul class="toc-list lang-en">
        {toc_html}
      </ul>
      <ul class="toc-list lang-zh">
        {toc_html_zh}
      </ul>
    </aside>

    <main class="paper-main">
      <div class="lang-en">
        <header class="paper-header">
          <h1>Ergodic optimization and radian Gauss sums on missing-digit Cantor sets</h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">Institute of Physics, Chinese Academy of Sciences</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; December 2026</div>
        </header>

        <section id="abstract" class="abstract-box">
          <div class="abstract-label">Abstract</div>
          {abs_html}
        </section>

        <div class="msc-line">
          <strong>2020 Mathematics Subject Classification.</strong> Primary 37A30, 11K16; Secondary 11L05, 11J82, 42A05, 37D35.<br>
          <strong>Keywords.</strong> Ergodic optimization, missing-digit Cantor sets, trigonometric coboundaries, radian Gauss sums, Chebyshev polynomials, Bernstein certificates, theta renormalization.
        </div>

        {body_html}
      </div>

      <div class="lang-zh">
        <header class="paper-header">
          <h1>缺字 Cantor 集上的遍历优化与弧度高斯和</h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">中国科学院物理研究所（Institute of Physics, Chinese Academy of Sciences）</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; 2026 年 12 月</div>
        </header>

        <section id="abstract-zh" class="abstract-box">
          <div class="abstract-label">摘要</div>
          {abs_html_zh}
        </section>

        <div class="msc-line">
          <strong>2020 数学主题分类：</strong>主分类 37A30, 11K16；次分类 11L05, 11J82, 42A05, 37D35。<br>
          <strong>关键词：</strong>遍历优化，缺字 Cantor 集，三角余边界，弧度高斯和，Chebyshev 多项式，Bernstein 证书，Theta 重整化。
        </div>

        {body_html_zh}
      </div>

      <h2 id="sec-references" class="sec-heading"><span class="lang-en">References</span><span class="lang-zh">参考文献</span></h2>
      <ol class="refs-list">
        {refs_html}
      </ol>
    </main>
  </div>

  <div class="preview-popover" id="previewPopover" role="tooltip"></div>

  <dialog id="bibDialog">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:0.5rem;">
      <strong>BibTeX Citation</strong>
      <button class="btn" id="closeBib" type="button">Close</button>
    </div>
    <pre id="bibCode">{bibtex_text}</pre>
    <div style="display:flex;justify-content:flex-end;gap:0.5rem;">
      <button class="btn btn-primary" id="copyBib" type="button">Copy to Clipboard</button>
    </div>
  </dialog>

  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
  <script>
    document.addEventListener("DOMContentLoaded", function () {{
      if (typeof renderMathInElement === "function") {{
        renderMathInElement(document.body, {{
          delimiters: [
            {{ left: "$$", right: "$$", display: true }},
            {{ left: "$", right: "$", display: false }}
          ],
          macros: {{
            "\\\\Z": "\\\\mathbb{{Z}}",
            "\\\\Q": "\\\\mathbb{{Q}}",
            "\\\\R": "\\\\mathbb{{R}}",
            "\\\\C": "\\\\mathbb{{C}}",
            "\\\\N": "\\\\mathbb{{N}}",
            "\\\\T": "\\\\mathbb{{T}}",
            "\\\\ii": "\\\\mathrm{{i}}"
          }},
          throwOnError: false,
          strict: false
        }});
      }}

      const root = document.documentElement;
      const saved = localStorage.getItem("paper-theme");
      if (saved === "dark") root.setAttribute("data-theme", "dark");
      document.getElementById("themeBtn").addEventListener("click", function () {{
        const next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
        root.setAttribute("data-theme", next);
        localStorage.setItem("paper-theme", next);
      }});

      const tocSidebar = document.getElementById("tocSidebar");
      document.getElementById("tocToggle").addEventListener("click", function () {{
        tocSidebar.classList.toggle("open");
      }});
      tocSidebar.querySelectorAll("a").forEach(function (a) {{
        a.addEventListener("click", function () {{ tocSidebar.classList.remove("open"); }});
      }});

      const langBtn = document.getElementById("langBtn");
      const applyLang = function (lang) {{
        root.setAttribute("data-lang", lang);
        root.setAttribute("lang", lang === "zh" ? "zh-CN" : "en");
        langBtn.textContent = lang === "zh" ? "EN" : "中文";
        document.title = lang === "zh"
          ? "缺字 Cantor 集上的遍历优化与弧度高斯和 — Yin-Kai Yu"
          : "Ergodic optimization and radian Gauss sums on missing-digit Cantor sets — Yin-Kai Yu";
      }};
      const urlLang = new URLSearchParams(window.location.search).get("lang");
      const initLang = (urlLang === "zh" || urlLang === "en") ? urlLang : (localStorage.getItem("paper-lang") || "en");
      applyLang(initLang);
      langBtn.addEventListener("click", function () {{
        const next = root.getAttribute("data-lang") === "zh" ? "en" : "zh";
        applyLang(next);
        localStorage.setItem("paper-lang", next);
      }});

      const bar = document.getElementById("progressBar");
      const updateProgress = function () {{
        const h = document.documentElement.scrollHeight - window.innerHeight;
        bar.style.width = (h > 0 ? Math.min(100, (window.scrollY / h) * 100) : 0) + "%";
      }};
      window.addEventListener("scroll", updateProgress, {{ passive: true }});
      updateProgress();

      const tocLinks = Array.from(document.querySelectorAll(".toc-list a"));
      const targets = Array.from(new Set(tocLinks.map(a => document.querySelector(a.getAttribute("href"))).filter(Boolean)));
      const observer = new IntersectionObserver(entries => {{
        entries.forEach(entry => {{
          if (entry.isIntersecting) {{
            tocLinks.forEach(a => a.classList.remove("active"));
            document.querySelectorAll('.toc-list a[href="#' + entry.target.id + '"]').forEach(a => a.classList.add("active"));
          }}
        }});
      }}, {{ rootMargin: "-15% 0px -70% 0px" }});
      targets.forEach(t => observer.observe(t));

      document.querySelectorAll('a[href^="#"]').forEach(link => {{
        link.addEventListener("click", function () {{
          tocSidebar.classList.remove("open");
          const target = document.querySelector(this.getAttribute("href"));
          if (target) {{
            target.classList.remove("flash-target");
            void target.offsetWidth;
            target.classList.add("flash-target");
          }}
        }});
      }});

      const popover = document.getElementById("previewPopover");
      let hideTimer = null;
      const showPopover = function (anchor) {{
        const id = anchor.getAttribute("data-ref") || anchor.getAttribute("data-target");
        const target = id ? document.getElementById(id) : null;
        if (!target) return;
        clearTimeout(hideTimer);
        popover.innerHTML = target.innerHTML;
        popover.style.display = "block";
        const r = anchor.getBoundingClientRect();
        const top = Math.min(window.innerHeight - popover.offsetHeight - 12, r.bottom + 8);
        const left = Math.max(12, Math.min(window.innerWidth - popover.offsetWidth - 12, r.left));
        popover.style.top = Math.max(52, top) + "px";
        popover.style.left = left + "px";
      }};
      const hidePopover = function () {{
        hideTimer = setTimeout(() => {{ popover.style.display = "none"; }}, 120);
      }};
      document.querySelectorAll("a.cite-link, a.xref").forEach(a => {{
        a.addEventListener("mouseenter", () => showPopover(a));
        a.addEventListener("mouseleave", hidePopover);
      }});

      const dlg = document.getElementById("bibDialog");
      document.getElementById("bibBtn").addEventListener("click", () => dlg.showModal());
      document.getElementById("closeBib").addEventListener("click", () => dlg.close());
      document.getElementById("copyBib").addEventListener("click", function () {{
        navigator.clipboard.writeText(document.getElementById("bibCode").textContent).then(() => {{
          this.textContent = "Copied!";
          setTimeout(() => {{ this.textContent = "Copy to Clipboard"; }}, 1600);
        }});
      }});
    }});
  </script>
</body>
</html>
"""
    return svg1_content, svg2_content, md_content, html_content


def verify_repository_consistency(svg1_content: str, svg2_content: str, md_content: str, html_content: str) -> list[str]:
    """Check synchronization, citation coverage, XML/HTML validity, and Markdown links."""
    errors: list[str] = []

    for path, expected in (
        (FIG1_SVG_PATH, svg1_content),
        (FIG2_SVG_PATH, svg2_content),
        (MD_PATH, md_content),
        (HTML_PATH, html_content),
    ):
        if not path.exists():
            errors.append(f"Missing generated file: {path.relative_to(ROOT)}")
        elif path.read_text(encoding="utf-8") != expected:
            errors.append(f"Out-of-sync generated file: {path.relative_to(ROOT)} (run python3 scripts/export_paper.py)")

    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    bib_keys = set(bib.keys())
    cite_keys = set()
    for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.split(","):
            cite_keys.add(k.strip())
    if cite_keys != bib_keys:
        errors.append(f"Citation mismatch between main.tex and refs.bib: {cite_keys ^ bib_keys}")

    # Verify exact 1-to-1 numbering parity with paper/main.bbl when present
    bbl_path = PAPER_DIR / "main.bbl"
    if bbl_path.exists():
        bbl_keys = re.findall(r"\\bibitem\{([^}]+)\}", bbl_path.read_text(encoding="utf-8"))
        exp_keys = [e.key for e in sorted(bib.values(), key=lambda e: e.number)]
        if bbl_keys != exp_keys:
            errors.append(f"Citation numbering mismatch vs main.bbl: bbl={bbl_keys} != export={exp_keys}")

    if REFDOC_PATH.exists():
        refdoc = REFDOC_PATH.read_text(encoding="utf-8")
        doc_keys = set(re.findall(r"^\| `([^`]+)` \|", refdoc, re.M))
        if doc_keys != bib_keys:
            errors.append(f"Citation mismatch between docs/references.md and refs.bib: {doc_keys ^ bib_keys}")

    for name, svg in (
        ("cantor-coboundary-threshold.svg (en)", svg1_content),
        ("two-saddle-gaussian.svg (en)", svg2_content),
        ("cantor-coboundary-threshold.svg (zh)", generate_cantor_bandwidth_svg("zh", "zh-")),
        ("two-saddle-gaussian.svg (zh)", generate_two_saddle_gaussian_svg("zh", "zh-")),
    ):
        try:
            ET.fromstring(svg)
        except ET.ParseError as exc:
            errors.append(f"Invalid SVG XML in {name}: {exc}")

    no_script_html = re.sub(r"<script.*?</script>|<style.*?</style>|<pre.*?</pre>", "", html_content, flags=re.S)
    id_list = re.findall(r'id="([^"]+)"', no_script_html)
    ids = set(id_list)
    if len(id_list) != len(ids):
        seen_ids: set[str] = set()
        dups = sorted({x for x in id_list if x in seen_ids or seen_ids.add(x)})
        errors.append(f"Duplicate HTML id attributes: {dups}")
    for href in re.findall(r'href="#([^"]+)"', no_script_html):
        if href not in ids:
            errors.append(f"Broken internal HTML anchor #{href}")

    for entry in bib.values():
        for fmt_name, fmt_txt in (("md", entry.format_markdown()), ("html", entry.format_html())):
            if re.search(r"(?<!\.)\.\.(?!\.)", fmt_txt):
                errors.append(f"Double period in {fmt_name} bibliography entry {entry.key}: {fmt_txt}")

    no_math_html = re.sub(r"\$\$.*?\$\$|\$.*?\$", "", no_script_html, flags=re.S)
    stray = re.findall(r"\\(?:cite|ref|eqref|emph|textbf|textit|texttt|paragraph|frac|sum|prod|binom|qedhere|'|\"|\^|`|v|H)\b", no_math_html)
    if stray:
        errors.append(f"Unexpanded LaTeX commands in HTML prose: {sorted(set(stray))}")

    md_files = [ROOT / "README.md", ROOT / "AGENTS.md", MD_PATH]
    md_files += list((ROOT / "docs").glob("*.md"))
    for mf in md_files:
        if not mf.exists():
            continue
        txt = mf.read_text(encoding="utf-8")
        no_code = re.sub(r"\$\$.*?\$\$|```.*?```|`[^`]*`", "", txt, flags=re.S)
        hyphen_math = re.findall(r"[A-Za-z0-9\u4e00-\u9fff]+-\$[^$\n]+\$", no_code)
        if hyphen_math:
            errors.append(f"GFM-unsafe hyphen-math token in {mf.relative_to(ROOT)}: {hyphen_math}")
        txt_nomath = re.sub(r"\$.*?\$", "", no_code, flags=re.S)
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", txt_nomath):
            target = m.group(1)
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path_part = target.split("#")[0]
            if not (mf.parent / path_part).resolve().exists():
                errors.append(f"Broken Markdown link in {mf.relative_to(ROOT)}: {target}")

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify generated outputs are up-to-date and valid")
    parser.add_argument("--dump-keys", action="store_true", help="Print normalized prose keys for translation")
    args = parser.parse_args()

    if args.dump_keys:
        for idx, k in enumerate(dump_untranslated_strings(), 1):
            print(f"{idx:03d}: {k}")
        return 0

    svg1_content, svg2_content, md_content, html_content = build_outputs()

    if args.check:
        errors = verify_repository_consistency(svg1_content, svg2_content, md_content, html_content)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        print("export_paper.py --check passed: SVGs, Markdown, HTML, citations, and links are synchronized.")
        return 0

    FIG1_SVG_PATH.parent.mkdir(parents=True, exist_ok=True)
    FIG1_SVG_PATH.write_text(svg1_content, encoding="utf-8")
    FIG2_SVG_PATH.write_text(svg2_content, encoding="utf-8")
    MD_PATH.write_text(md_content, encoding="utf-8")
    HTML_PATH.write_text(html_content, encoding="utf-8")
    print(
        f"Wrote {FIG1_SVG_PATH.relative_to(ROOT)}, {FIG2_SVG_PATH.relative_to(ROOT)}, "
        f"{MD_PATH.relative_to(ROOT)}, {HTML_PATH.relative_to(ROOT)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
