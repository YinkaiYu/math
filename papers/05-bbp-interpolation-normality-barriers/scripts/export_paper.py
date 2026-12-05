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
BBL_PATH = PAPER_DIR / "main.bbl"
FIG1_SVG_PATH = PAPER_DIR / "figures" / "euler-beta-crt-bands.svg"
FIG2_SVG_PATH = PAPER_DIR / "figures" / "all-base-potential-barrier.svg"
MD_PATH = PAPER_DIR / "main.md"
HTML_PATH = PAPER_DIR / "main.html"
REFDOC_PATH = ROOT / "docs" / "references.md"

REPO_URL = "https://github.com/YinkaiYu/math"
PAGES_URL = "https://www.yykspace.com/math/papers/05-bbp-interpolation-normality-barriers/"

TEX_MACROS = [
    (re.compile(r"\\Z(?![A-Za-z])"), r"\\mathbb{Z}"),
    (re.compile(r"\\Q(?![A-Za-z])"), r"\\mathbb{Q}"),
    (re.compile(r"\\R(?![A-Za-z])"), r"\\mathbb{R}"),
    (re.compile(r"\\C(?![A-Za-z])"), r"\\mathbb{C}"),
    (re.compile(r"\\N(?![A-Za-z])"), r"\\mathbb{N}"),
    (re.compile(r"\\T(?![A-Za-z])"), r"\\mathbb{T}"),
    (re.compile(r"\\ii(?![A-Za-z])"), r"\\mathrm{i}"),
    (re.compile(r"\\lcm(?![A-Za-z])"), r"\\operatorname{lcm}"),
    (re.compile(r"\\ord(?![A-Za-z])"), r"\\operatorname{ord}"),
    (re.compile(r"\\Res(?![A-Za-z])"), r"\\operatorname{Res}"),
    (re.compile(r"\\Disc(?![A-Za-z])"), r"\\operatorname{Disc}"),
    (re.compile(r"\\Bad(?![A-Za-z])"), r"\\operatorname{Bad}"),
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
    ('\\"{\\i}', "ï"),
    ('\\"\\i', "ï"),
    ('\\"i', "ï"),
    ('\\"U', "Ü"),
    ('\\"{U}', "Ü"),
    ('\\"O', "Ö"),
    ('\\"{O}', "Ö"),
    ('\\"A', "Ä"),
    ('\\"{A}', "Ä"),
    ('\\"a', "ä"),
    ('\\"{a}', "ä"),
    ('\\"o', "ö"),
    ('\\"{o}', "ö"),
    ('\\"u', "ü"),
    ('\\"{u}', "ü"),
    ("\\l{}", "ł"),
    ("\\l ", "ł"),
]


def unlatex_text(s: str) -> str:
    """Convert BibTeX/LaTeX prose accents and punctuation to Unicode text."""
    s = s.replace("\\texorpdfstring", "")
    s = re.sub(r"\{(\$[^$]+\$)\}", r"\1", s)
    parts = re.split(r"(\$[^$]+\$)", s)
    for idx in range(0, len(parts), 2):
        seg = parts[idx]
        for pat, repl in ACCENT_REPLACEMENTS:
            seg = seg.replace(pat, repl)
        seg = seg.replace("\\#", "#").replace("\\&", "&")
        seg = seg.replace("\\S\\S", "§§").replace("\\S", "§")
        seg = seg.replace("~", " ").replace("\\ ", " ")
        seg = seg.replace("---", "—").replace("--", "–")
        seg = seg.replace("\\ldots", "…").replace("\\dots", "…")
        seg = seg.replace("\\quad", " ").replace("\\;", " ")
        seg = seg.replace("\\newline", " ")
        seg = re.sub(r"\{([^{}$\\]+)\}", r"\1", seg)
        parts[idx] = seg
    return re.sub(r"\s+", " ", "".join(parts)).strip()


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


def purify_bibtex(s: str) -> str:
    """Approximate BibTeX plain.bst `purify$` (keep ASCII alphanumerics and spaces)."""
    t = unlatex_text(s)
    # Strip accents to base ASCII letters as BibTeX purify$ does
    trans = str.maketrans(
        "ÉéáćíóńèêĽľřŘčČšŠőïÜÖÄäöüł",
        "EeacioneeLlrRcCsSoiUOAaoul",
    )
    t = t.translate(trans)
    t = re.sub(r"[^A-Za-z0-9\s]", "", t)
    return re.sub(r"\s+", " ", t).strip().lower()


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
            clean = unlatex_text(a)
            if "," in clean:
                last, first = [x.strip() for x in clean.split(",", 1)]
            else:
                tokens = clean.split()
                last = tokens[-1] if tokens else ""
                first = " ".join(tokens[:-1])
            author_keys.append((purify_bibtex(last), purify_bibtex(first)))
        title_clean = re.sub(r"^(?:a|an|the)\s+", "", purify_bibtex(self.fields.get("title", "")))
        year = self.fields.get("year", "")
        return (author_keys, year, title_clean)

    def format_authors(self) -> str:
        formatted = []
        for a in self.authors_list:
            clean = unlatex_text(a)
            if "," in clean:
                last, first = [x.strip() for x in clean.split(",", 1)]
                formatted.append(f"{first} {last}".strip())
            else:
                formatted.append(clean)
        if not formatted:
            return ""
        if len(formatted) == 1:
            return formatted[0]
        if len(formatted) == 2:
            return f"{formatted[0]} and {formatted[1]}"
        return ", ".join(formatted[:-1]) + f", and {formatted[-1]}"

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
        howpub_parts = re.split(r"(\\texttt\{[^}]+\})", howpub_raw)
        howpub_rendered = ""
        for hp in howpub_parts:
            m = re.match(r"\\texttt\{([^}]+)\}", hp)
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
            elif series:
                pieces.append(f"{emph(series)}.")
            pub_str = esc(pub)
            if addr:
                pub_str += f", {esc(addr)}"
            if year:
                pub_str += f", {esc(year)}"
            pieces.append(pub_str + ".")
        elif self.entry_type == "incollection":
            booktitle = emph(unlatex_text(f.get("booktitle", "")))
            series = unlatex_text(f.get("series", ""))
            vol = f.get("volume", "").strip()
            pages = unlatex_text(f.get("pages", ""))
            pub = unlatex_text(f.get("publisher", ""))
            addr = unlatex_text(f.get("address", ""))
            loc = f"In {booktitle}"
            if series and vol:
                loc += f", volume {esc(vol)} of {emph(series)}"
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
            if year and year in howpub_rendered:
                date_bits = ""
            else:
                date_bits = " ".join(p for p in (mon, year) if p)
            if howpub_rendered and date_bits:
                pieces.append(f"{howpub_rendered}, {esc(date_bits)}.")
            elif howpub_rendered:
                pieces.append(f"{howpub_rendered}.")
            elif date_bits:
                pieces.append(f"{esc(date_bits)}.")

        if note_rendered:
            pieces.append(f"{note_rendered}.")

        links = []
        if doi and doi not in note_raw:
            doi_url = f"https://doi.org/{doi}"
            if is_html:
                links.append(f'<a href="{html.escape(doi_url)}" target="_blank" rel="noopener">doi:{html.escape(doi)}</a>')
            else:
                links.append(f"[doi:{doi}]({doi_url})")
        elif url and url not in note_raw and not doi:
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


def generate_euler_beta_svg(lang: str = "en", id_prefix: str = "") -> str:
    """Generate SVG matching Figure 1: discrete F_5 Euler-Beta CRT reciprocity and disjoint prime bands."""
    is_zh = lang == "zh"
    p = id_prefix
    if is_zh:
        title = "Euler-Beta 模 p 中国剩余互反律（p = 5 离散余数）与不交素数频带"
        desc = "左图：p = 5、ℓ = 1、m = 2 时在 𝔽₅ 中的精确离散余数 (2, 2, 3, 2, 1) 与下一块起点 1。右图：位于 2K_b(n)+1 上方的两两不交多尺度素数频带，以及进制 2 与进制 3 第一平台频带的自动不交性。"
        left_hdr = "离散 𝔽₅ 余数（p = 5, ℓ = 1, m = 2）："
        mod_lbl = "mod 5"
        flat_lbl = "平坦平台"
        flat_sub = "S₀ ≡ 2"
        act_lbl = "活跃过渡"
        act_sub = "3 → 2 → 1"
        next_lbl = "下一块"
        next_sub = "S₁ ≡ 1"
        r_hdr1 = '两两不交多尺度频带 P<tspan baseline-shift="sub" font-size="8.5">N,ℓ</tspan><tspan baseline-shift="super" font-size="8.5">(R)</tspan>（p &gt; 2K<tspan baseline-shift="sub" font-size="8.5">b</tspan>(n) + 1）：'
        r_hdr2 = '自动跨进制不交性 (b<tspan baseline-shift="sub" font-size="8.5">1</tspan>, b<tspan baseline-shift="sub" font-size="8.5">2</tspan>) = (2, 3)：'
        font_fam = "'Noto Serif SC', Georgia, serif"
    else:
        title = "Euler-Beta modulo p CRT reciprocity (p = 5 discrete residues) and disjoint prime bands"
        desc = "Left: exact discrete residues (2, 2, 3, 2, 1) in F_5 for p = 5, l = 1, m = 2 and closure to 1 at K = 10. Right: pairwise-disjoint multi-scale prime bands above 2 K_b(n)+1 and automatic disjointness of the base 2 and base 3 first-plateau bands."
        left_hdr = "Discrete 𝔽₅ residues (p = 5, ℓ = 1, m = 2):"
        mod_lbl = "mod 5"
        flat_lbl = "Flat plateau"
        flat_sub = "S₀ ≡ 2"
        act_lbl = "Active transition"
        act_sub = "3 → 2 → 1"
        next_lbl = "Next"
        next_sub = "S₁ ≡ 1"
        r_hdr1 = 'Disjoint multi-scale bands P<tspan baseline-shift="sub" font-size="8.5">N,ℓ</tspan><tspan baseline-shift="super" font-size="8.5">(R)</tspan> (p &gt; 2K<tspan baseline-shift="sub" font-size="8.5">b</tspan>(n) + 1):'
        r_hdr2 = 'Automatic cross-base disjointness (b<tspan baseline-shift="sub" font-size="8.5">1</tspan>, b<tspan baseline-shift="sub" font-size="8.5">2</tspan>) = (2, 3):'
        font_fam = "Georgia, serif"

    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 256" width="100%" role="img" aria-labelledby="{p}fig1-title {p}fig1-desc">
  <title id="{p}fig1-title">{title}</title>
  <desc id="{p}fig1-desc">{desc}</desc>
  <rect x="0" y="0" width="840" height="256" rx="8" fill="#FFFFFF"/>
  <defs>
    <marker id="{p}arr-navy-1" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1B365D"/>
    </marker>
  </defs>

  <!-- Left panel: Discrete F_5 residues (p=5, l=1, m=2) -->
  <text x="48" y="26" font-size="11.5" font-weight="700" font-family="{font_fam}" fill="#1B365D">{left_hdr}</text>
  <rect x="64" y="42" width="110" height="162" fill="#DCE7F5"/>
  <rect x="174" y="42" width="166" height="162" fill="#FDF2F4"/>
  <rect x="340" y="42" width="60" height="162" fill="#D5EFEA"/>

  <line x1="48" y1="208" x2="412" y2="208" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy-1)"/>
  <line x1="48" y1="208" x2="48" y2="32" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy-1)"/>
  <line x1="174" y1="38" x2="174" y2="208" stroke="#1B365D" stroke-width="1.2" stroke-dasharray="4 3"/>
  <line x1="340" y1="38" x2="340" y2="208" stroke="#0F766E" stroke-width="1.2" stroke-dasharray="4 3"/>

  <!-- Y ticks: 1, 2, 3, 4 -->
  <line x1="44" y1="172" x2="52" y2="172" stroke="#94A3B8" stroke-width="1"/>
  <text x="40" y="176" text-anchor="end" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">1</text>
  <line x1="44" y1="136" x2="52" y2="136" stroke="#94A3B8" stroke-width="1"/>
  <text x="40" y="140" text-anchor="end" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">2</text>
  <line x1="44" y1="100" x2="52" y2="100" stroke="#94A3B8" stroke-width="1"/>
  <text x="40" y="104" text-anchor="end" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">3</text>
  <line x1="44" y1="64" x2="52" y2="64" stroke="#94A3B8" stroke-width="1"/>
  <text x="40" y="68" text-anchor="end" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">4</text>
  <text x="40" y="42" text-anchor="end" font-size="10" font-family="Georgia, serif" fill="#1B365D">{mod_lbl}</text>

  <!-- Dotted guides between discrete points -->
  <line x1="92" y1="136" x2="147" y2="136" stroke="#1B365D" stroke-width="1.6" stroke-dasharray="2 3"/>
  <polyline points="147,136 202,100 257,136 312,172" fill="none" stroke="#7A1F3D" stroke-width="1.6" stroke-dasharray="2 3"/>
  <line x1="312" y1="172" x2="368" y2="172" stroke="#0F766E" stroke-width="1.6" stroke-dasharray="2 3"/>

  <!-- Discrete points (K=5..10): (2, 2, 3, 2, 1 | 1) -->
  <circle cx="92"  cy="136" r="4.5" fill="#1B365D"/>
  <text x="92"  y="124" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#1B365D">2</text>
  <circle cx="147" cy="136" r="4.5" fill="#1B365D"/>
  <text x="147" y="124" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#1B365D">2</text>
  <circle cx="202" cy="100" r="4.5" fill="#7A1F3D"/>
  <text x="202" y="88"  text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#7A1F3D">3</text>
  <circle cx="257" cy="136" r="4.5" fill="#7A1F3D"/>
  <text x="257" y="124" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#7A1F3D">2</text>
  <circle cx="312" cy="172" r="4.5" fill="#7A1F3D"/>
  <text x="312" y="160" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#7A1F3D">1</text>
  <circle cx="368" cy="172" r="4.5" fill="#0F766E"/>
  <text x="368" y="160" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#0F766E">1</text>

  <!-- X axis labels -->
  <text x="92"  y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">5</text>
  <text x="147" y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">6</text>
  <text x="202" y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#7A1F3D">7</text>
  <text x="257" y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#7A1F3D">8</text>
  <text x="312" y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#7A1F3D">9</text>
  <text x="368" y="226" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#0F766E">10</text>
  <text x="410" y="226" text-anchor="middle" font-size="11" font-style="italic" font-family="Georgia, serif" fill="#1B365D">K</text>

  <!-- Zone annotations -->
  <text x="119" y="62" text-anchor="middle" font-size="11" font-weight="700" font-family="{font_fam}" fill="#1B365D">{flat_lbl}</text>
  <text x="119" y="79" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">{flat_sub}</text>
  <text x="257" y="62" text-anchor="middle" font-size="11" font-weight="700" font-family="{font_fam}" fill="#7A1F3D">{act_lbl}</text>
  <text x="257" y="79" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#7A1F3D">{act_sub}</text>
  <text x="370" y="102" text-anchor="middle" font-size="10.5" font-weight="700" font-family="{font_fam}" fill="#0F766E">{next_lbl}</text>
  <text x="370" y="119" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#0F766E">{next_sub}</text>

  <line x1="428" y1="20" x2="428" y2="236" stroke="#E2E8F0" stroke-width="1"/>

  <!-- Right panel: Disjoint bands -->
  <text x="448" y="38" font-size="11.5" font-weight="700" font-family="{font_fam}" fill="#1B365D">{r_hdr1}</text>
  <line x1="448" y1="92" x2="816" y2="92" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy-1)"/>
  <rect x="468" y="58" width="72" height="24" fill="#DCE7F5" stroke="#1B365D" stroke-width="1.2"/>
  <rect x="556" y="58" width="88" height="24" fill="#D5EFEA" stroke="#0F766E" stroke-width="1.2"/>
  <rect x="664" y="58" width="128" height="24" fill="#FBE8EC" stroke="#7A1F3D" stroke-width="1.2"/>
  <text x="504" y="74" text-anchor="middle" font-size="11" font-family="Georgia, serif" fill="#1B365D">ℓ = R</text>
  <text x="600" y="74" text-anchor="middle" font-size="11" font-family="Georgia, serif" fill="#0F766E">ℓ = 2</text>
  <text x="728" y="74" text-anchor="middle" font-size="11" font-family="Georgia, serif" fill="#7A1F3D">ℓ = 1</text>
  <text x="468" y="111" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">2A<tspan baseline-shift="sub" font-size="8">b</tspan></text>
  <text x="792" y="111" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">(2R+1)A<tspan baseline-shift="sub" font-size="8">b</tspan></text>

  <text x="448" y="152" font-size="11.5" font-weight="700" font-family="{font_fam}" fill="#1B365D">{r_hdr2}</text>
  <line x1="448" y1="206" x2="816" y2="206" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy-1)"/>
  <rect x="488" y="172" width="84" height="24" fill="#DCE7F5" stroke="#1B365D" stroke-width="1.2"/>
  <rect x="658" y="172" width="126" height="24" fill="#D5EFEA" stroke="#0F766E" stroke-width="1.2"/>
  <text x="530" y="188" text-anchor="middle" font-size="11" font-family="Georgia, serif" fill="#1B365D">b = 2</text>
  <text x="615" y="189" text-anchor="middle" font-size="13" font-weight="700" font-family="Georgia, serif" fill="#7A1F3D">&lt;</text>
  <text x="721" y="188" text-anchor="middle" font-size="11" font-family="Georgia, serif" fill="#0F766E">b = 3</text>
  <text x="488" y="225" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">5N/6</text>
  <text x="572" y="225" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#1B365D">N</text>
  <text x="658" y="225" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#0F766E">(5/6)N log<tspan baseline-shift="sub" font-size="8">2</tspan>3</text>
  <text x="784" y="225" text-anchor="middle" font-size="10.5" font-family="Georgia, serif" fill="#0F766E">N log<tspan baseline-shift="sub" font-size="8">2</tspan>3</text>
</svg>
"""


def generate_all_base_barrier_svg(lang: str = "en", id_prefix: str = "") -> str:
    """Generate SVG matching Figure 2: dyadic potential-game pruning and all-base barrier."""
    is_zh = lang == "zh"
    p = id_prefix
    if is_zh:
        title = "二进势博弈剪枝与同时全进制障碍"
        desc = "左图：二进 (c, 2^{-m})-势剪枝至多剔除 B/4 个 (a) 类与 B/4 个 (b) 类子单元，保留 Hausdorff 维数至少为 1 - 1/m 的 2^{m-1}-叉 Cantor 子树。右图：超越数、坏逼近数、完整双边 Ridout 集与全进制非稠密集的可数交达到满 Hausdorff 维数 1。"
        l_hdr = '二进 (c, 2<tspan baseline-shift="super" font-size="8.5">−m</tspan>)-势剪枝（B = 2<tspan baseline-shift="super" font-size="8.5">m</tspan>）：'
        parent_lbl = '父单元 J（Φ<tspan baseline-shift="sub" font-size="8.5">k</tspan>(J) ≤ (1/12) ρ<tspan baseline-shift="sub" font-size="8.5">k</tspan><tspan baseline-shift="super" font-size="8.5">c</tspan>）'
        type_a = "(a) 类：≤ B/4 个子单元被已清算开球击中"
        type_b = '(b) 类：≤ B/4 个满足 Φ<tspan baseline-shift="sub" font-size="8">k+1</tspan> &gt; (1/12) ρ<tspan baseline-shift="sub" font-size="8">k+1</tspan><tspan baseline-shift="super" font-size="8">c</tspan>'
        surv_lbl = '≥ 2<tspan baseline-shift="super" font-size="8.5">m−1</tspan> 个子单元存留 ⇒ dim<tspan baseline-shift="sub" font-size="8.5">H</tspan> ≥ 1 − 1/m'
        box1 = '<tspan font-weight="700">超越数</tspan>  ∩  <tspan font-weight="700">Bad</tspan>（有界连分数）'
        box2 = '<tspan font-weight="700">完整双边 Ridout</tspan>  ⋂ Ridout(P, D, ε)'
        box3a = '全进制非稠密  ⋂ ND<tspan baseline-shift="sub" font-size="8.5">b</tspan>'
        box3b = '（或对一切 b ≥ 2 遗漏定字 0<tspan baseline-shift="super" font-size="8">M−1</tspan>1，M = M<tspan baseline-shift="sub" font-size="8">b</tspan>(m)）'
        box4a = 'dim<tspan baseline-shift="sub" font-size="8.5">H</tspan>(B<tspan baseline-shift="sub" font-size="8.5">all</tspan> ∩ [u, v]) = 1'
        box4b = '（一致情形 ≥ 1 − 1/m；Mahler S-数 B<tspan baseline-shift="sub" font-size="8">all</tspan><tspan baseline-shift="super" font-size="8">*</tspan>）'
        font_fam = "'Noto Serif SC', Georgia, serif"
    else:
        title = "Dyadic potential-game pruning and simultaneous all-base barrier"
        desc = "Left: dyadic (c, 2^{-m})-potential pruning removes at most B/4 Type (a) and B/4 Type (b) children to preserve a 2^{m-1}-ary Cantor subtree of Hausdorff dimension at least 1 - 1/m. Right: countable intersection of Transcendental, Badly Approximable, full Two-Sided Ridout, and All-Base Non-Dense sets achieving Hausdorff dimension 1."
        l_hdr = 'Dyadic (c, 2<tspan baseline-shift="super" font-size="8.5">−m</tspan>)-potential pruning (B = 2<tspan baseline-shift="super" font-size="8.5">m</tspan>):'
        parent_lbl = 'Parent cell J (Φ<tspan baseline-shift="sub" font-size="8.5">k</tspan>(J) ≤ (1/12) ρ<tspan baseline-shift="sub" font-size="8.5">k</tspan><tspan baseline-shift="super" font-size="8.5">c</tspan>)'
        type_a = "Type (a): ≤ B/4 hit by resolved balls"
        type_b = 'Type (b): ≤ B/4 with Φ<tspan baseline-shift="sub" font-size="8">k+1</tspan> &gt; (1/12) ρ<tspan baseline-shift="sub" font-size="8">k+1</tspan><tspan baseline-shift="super" font-size="8">c</tspan>'
        surv_lbl = '≥ 2<tspan baseline-shift="super" font-size="8.5">m−1</tspan> children survive ⇒ dim<tspan baseline-shift="sub" font-size="8.5">H</tspan> ≥ 1 − 1/m'
        box1 = '<tspan font-weight="700">Transcendental</tspan>  ∩  <tspan font-weight="700">Bad</tspan> (bounded CF)'
        box2 = '<tspan font-weight="700">Full Two-Sided Ridout</tspan>  ⋂ Ridout(P, D, ε)'
        box3a = 'All-Base Non-Dense  ⋂ ND<tspan baseline-shift="sub" font-size="8.5">b</tspan>'
        box3b = '(or word 0<tspan baseline-shift="super" font-size="8">M−1</tspan>1 with M = M<tspan baseline-shift="sub" font-size="8">b</tspan>(m) for all b ≥ 2)'
        box4a = 'dim<tspan baseline-shift="sub" font-size="8.5">H</tspan>(B<tspan baseline-shift="sub" font-size="8.5">all</tspan> ∩ [u, v]) = 1'
        box4b = '(uniform ≥ 1 − 1/m; Mahler S-number B<tspan baseline-shift="sub" font-size="8">all</tspan><tspan baseline-shift="super" font-size="8">*</tspan>)'
        font_fam = "Georgia, serif"

    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 270" width="100%" role="img" aria-labelledby="{p}fig2-title {p}fig2-desc">
  <title id="{p}fig2-title">{title}</title>
  <desc id="{p}fig2-desc">{desc}</desc>
  <rect x="0" y="0" width="840" height="270" rx="8" fill="#FFFFFF"/>
  <defs>
    <marker id="{p}arr-navy-2" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1B365D"/>
    </marker>
    <marker id="{p}arr-burg-2" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7A1F3D"/>
    </marker>
  </defs>

  <!-- Left panel: Dyadic pruning -->
  <text x="26" y="30" font-size="11.5" font-weight="700" font-family="{font_fam}" fill="#1B365D">{l_hdr}</text>
  <rect x="30" y="44" width="368" height="32" fill="#DCE7F5" stroke="#1B365D" stroke-width="1.5"/>
  <text x="214" y="64" text-anchor="middle" font-size="11" font-family="{font_fam}" fill="#1B365D">{parent_lbl}</text>

  <line x1="214" y1="76" x2="214" y2="108" stroke="#1B365D" stroke-width="1.6" marker-end="url(#{p}arr-navy-2)"/>

  <rect x="30"  y="112" width="46" height="32" fill="#D5EFEA" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="76"  y="112" width="46" height="32" fill="#FBE8EC" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="122" y="112" width="46" height="32" fill="#D5EFEA" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="168" y="112" width="46" height="32" fill="#F1F5F9" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="214" y="112" width="46" height="32" fill="#D5EFEA" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="260" y="112" width="46" height="32" fill="#FBE8EC" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="306" y="112" width="46" height="32" fill="#F1F5F9" stroke="#1B365D" stroke-width="1.1"/>
  <rect x="352" y="112" width="46" height="32" fill="#D5EFEA" stroke="#1B365D" stroke-width="1.1"/>

  <text x="53"  y="133" text-anchor="middle" font-size="12" font-family="Georgia, serif" fill="#0F766E">✓</text>
  <text x="99"  y="133" text-anchor="middle" font-size="11.5" font-style="italic" font-family="Georgia, serif" fill="#7A1F3D">a</text>
  <text x="145" y="133" text-anchor="middle" font-size="12" font-family="Georgia, serif" fill="#0F766E">✓</text>
  <text x="191" y="133" text-anchor="middle" font-size="11.5" font-style="italic" font-family="Georgia, serif" fill="#1B365D">b</text>
  <text x="237" y="133" text-anchor="middle" font-size="12" font-family="Georgia, serif" fill="#0F766E">✓</text>
  <text x="283" y="133" text-anchor="middle" font-size="11.5" font-style="italic" font-family="Georgia, serif" fill="#7A1F3D">a</text>
  <text x="329" y="133" text-anchor="middle" font-size="11.5" font-style="italic" font-family="Georgia, serif" fill="#1B365D">b</text>
  <text x="375" y="133" text-anchor="middle" font-size="12" font-family="Georgia, serif" fill="#0F766E">✓</text>

  <text x="32" y="170" font-size="11" font-family="{font_fam}" fill="#7A1F3D">{type_a}</text>
  <text x="32" y="194" font-size="11" font-family="{font_fam}" fill="#1B365D">{type_b}</text>

  <rect x="30" y="212" width="368" height="36" rx="5" fill="#D5EFEA" stroke="#0F766E" stroke-width="1.5"/>
  <text x="214" y="234" text-anchor="middle" font-size="11" font-weight="700" font-family="{font_fam}" fill="#0F766E">{surv_lbl}</text>

  <line x1="422" y1="20" x2="422" y2="250" stroke="#E2E8F0" stroke-width="1"/>

  <!-- Right panel: Countable intersection stack -->
  <rect x="448" y="20" width="366" height="40" rx="5" fill="#F6F8FB" stroke="#1B365D" stroke-width="1.5"/>
  <text x="631" y="44" text-anchor="middle" font-size="11" font-family="{font_fam}" fill="#1B365D">{box1}</text>

  <line x1="631" y1="60" x2="631" y2="76" stroke="#1B365D" stroke-width="1.5" marker-end="url(#{p}arr-navy-2)"/>

  <rect x="448" y="80" width="366" height="40" rx="5" fill="#F6F8FB" stroke="#1B365D" stroke-width="1.5"/>
  <text x="631" y="104" text-anchor="middle" font-size="11" font-family="{font_fam}" fill="#1B365D">{box2}</text>

  <line x1="631" y1="120" x2="631" y2="136" stroke="#1B365D" stroke-width="1.5" marker-end="url(#{p}arr-navy-2)"/>

  <rect x="448" y="140" width="366" height="46" rx="5" fill="#FDF2F4" stroke="#7A1F3D" stroke-width="1.5"/>
  <text x="631" y="159" text-anchor="middle" font-size="11" font-weight="700" font-family="{font_fam}" fill="#7A1F3D">{box3a}</text>
  <text x="631" y="177" text-anchor="middle" font-size="10" font-family="{font_fam}" fill="#1C2430">{box3b}</text>

  <line x1="631" y1="186" x2="631" y2="202" stroke="#7A1F3D" stroke-width="1.5" marker-end="url(#{p}arr-burg-2)"/>

  <rect x="448" y="206" width="366" height="46" rx="5" fill="#D5EFEA" stroke="#0F766E" stroke-width="1.5"/>
  <text x="631" y="225" text-anchor="middle" font-size="11" font-weight="700" font-family="Georgia, serif" fill="#0F766E">{box4a}</text>
  <text x="631" y="243" text-anchor="middle" font-size="10" font-family="{font_fam}" fill="#1C2430">{box4b}</text>
</svg>
"""


@dataclass
class DocState:
    bib: dict[str, BibEntry]
    sec_num: int = 0
    subsec_num: int = 0
    thm_num: int = 0
    eq_num: int = 0
    fig_num: int = 0
    tab_num: int = 0
    labels: dict[str, tuple[str, str, str]] = field(default_factory=dict)
    toc: list[tuple[int, str, str]] = field(default_factory=list)
    toc_zh: list[tuple[int, str, str]] = field(default_factory=list)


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
                endb = body.find(end_tag, pos)
                inner = body[pos:endb]
                flush_prose(buf)
                buf = ""
                blocks.extend(split_blocks(inner))
                i = endb + len(end_tag)
                continue
            flush_prose(buf)
            buf = ""
            # Handle nested environments of the same name (e.g. nested enumerate)
            depth = 1
            search_pos = pos
            open_tag = f"\\begin{{{env}}}"
            endb = -1
            while depth > 0:
                next_open = body.find(open_tag, search_pos)
                next_close = body.find(end_tag, search_pos)
                if next_close == -1:
                    raise ValueError(f"Unclosed environment {env}")
                if next_open != -1 and next_open < next_close:
                    depth += 1
                    search_pos = next_open + len(open_tag)
                else:
                    depth -= 1
                    if depth == 0:
                        endb = next_close
                    search_pos = next_close + len(end_tag)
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


def split_top_level_items(inner: str) -> list[str]:
    """Split a list body on top-level `\\item` tokens (ignoring nested lists)."""
    items: list[str] = []
    cur: list[str] = []
    depth = 0
    i = 0
    n = len(inner)
    started = False
    while i < n:
        if inner.startswith("\\begin{enumerate}", i) or inner.startswith("\\begin{itemize}", i):
            depth += 1
            cur.append(inner[i])
            i += 1
            continue
        if inner.startswith("\\end{enumerate}", i) or inner.startswith("\\end{itemize}", i):
            depth -= 1
            cur.append(inner[i])
            i += 1
            continue
        if depth == 0 and re.match(r"\\item\b", inner[i:]):
            if started:
                items.append("".join(cur).strip())
            started = True
            cur = []
            i += 5
            continue
        if started:
            cur.append(inner[i])
        i += 1
    if started:
        items.append("".join(cur).strip())
    return items


def assign_labels(blocks: list[dict], state: DocState) -> None:
    """First pass: assign exact section, theorem, equation, figure, and table numbers."""
    for blk in blocks:
        t = blk["type"]
        if t == "section":
            state.sec_num += 1
            state.subsec_num = 0
            state.thm_num = 0
            state.eq_num = 0
            num = str(state.sec_num)
            hid = f"sec-{num}"
            blk["num"] = num
            blk["id"] = hid
            if blk["label"]:
                state.labels[blk["label"]] = ("Section", num, hid)
        elif t == "subsection":
            state.subsec_num += 1
            num = f"{state.sec_num}.{state.subsec_num}"
            hid = f"sec-{num.replace('.', '-')}"
            blk["num"] = num
            blk["id"] = hid
            if blk["label"]:
                state.labels[blk["label"]] = ("Section", num, hid)
        elif t == "env":
            env = blk["env"]
            if env in ("theorem", "proposition", "lemma", "corollary"):
                state.thm_num += 1
                num = f"{state.sec_num}.{state.thm_num}"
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
            num = f"{state.sec_num}.{state.eq_num}"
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
            if id_suffix == "-zh":
                math_inner = localize_math_text_zh(math_inner)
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
            _, num, hid = state.labels[lbl]
            if is_html:
                out.append(f'<a class="xref" data-target="{hid}{id_suffix}" href="#{hid}{id_suffix}">({num})</a>')
            else:
                out.append(f"[({num})](#{hid})")
            i = pos
            continue

        if text.startswith("\\ref", i):
            lbl, pos = read_balanced_arg(text, i + 4)
            _, num, hid = state.labels[lbl]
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
        if text.startswith("\\&", i):
            out.append("&amp;" if is_html else "&")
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


MATH_TEXT_ZH = [
    ("\\text{ finite primes}", "\\text{ 有限素数}"),
    ("\\text{ odd integer}", "\\text{ 为奇数}"),
    ("\\text{ prime}", "\\text{ 为素数}"),
    ("\\text{and}", "\\text{且}"),
    ("\\text{ for infinitely many }", "\\text{ 对无穷多 }"),
    ("\\text{ with }", "\\text{ 满足 }"),
]


def localize_math_text_zh(expr: str) -> str:
    """Translate inline English words inside math \\text{...} blocks for Chinese mode."""
    for src, dst in MATH_TEXT_ZH:
        expr = expr.replace(src, dst)
    return expr


def format_display_math(
    expr: str,
    env: str = "disp",
    eq_num: str | None = None,
    eq_id: str | None = None,
    is_html: bool = False,
    id_suffix: str = "",
    is_zh: bool = False,
) -> str:
    expr = expand_math_macros(expr.strip())
    if is_zh:
        expr = localize_math_text_zh(expr)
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
    if "fig:all-base-barrier" in blk_inner or num == "2":
        return (
            "figures/all-base-potential-barrier.svg",
            f"Figure {num}: Dyadic potential-game pruning and simultaneous all-base barrier",
            generate_all_base_barrier_svg(lang=lang, id_prefix=id_prefix),
        )
    return (
        "figures/euler-beta-crt-bands.svg",
        f"Figure {num}: Euler-Beta modulo p CRT reciprocity (p = 5 discrete residues) and disjoint prime bands",
        generate_euler_beta_svg(lang=lang, id_prefix=id_prefix),
    )


def render_blocks_md(blocks: list[dict], state: DocState, indent: str = "") -> list[str]:
    out: list[str] = []
    for blk in blocks:
        t = blk["type"]
        if t == "section":
            title = render_inline(blk["title"], state, False)
            out.append(f'<a id="{blk["id"]}"></a>\n## {blk["num"]}. {title}\n')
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
                if children_md:
                    children_md[0] = f"**Remark{opt}.** {children_md[0]}"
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
                f'  <img src="{src}" alt="{alt}" width="720">\n'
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
            toc_list.append((1, f"{blk['num']}. {toc_title_html}", f"{blk['id']}{id_suffix}"))
            out.append(f'<h2 id="{blk["id"]}{id_suffix}" class="sec-heading"><span class="sec-num">{blk["num"]}.</span> {title_html}</h2>')
        elif t == "subsection":
            title_html = render_inline(t_fn(blk["title"]), state, True, id_suffix)
            toc_title_html = re.sub(r"</?a\b[^>]*>", "", title_html)
            toc_list.append((2, f"{blk['num']}. {toc_title_html}", f"{blk['id']}{id_suffix}"))
            out.append(f'<h3 id="{blk["id"]}{id_suffix}" class="subsec-heading"><span class="sec-num">{blk["num"]}.</span> {title_html}</h3>')
        elif t == "para":
            out.append(f'<p>{render_inline(t_fn(blk["text"]), state, True, id_suffix)}</p>')
        elif t == "disp_math":
            out.append(format_display_math(blk["math"], is_html=True, id_suffix=id_suffix, is_zh=is_zh))
        elif t == "env_math":
            out.append(format_display_math(blk["math"], env=blk["env"], eq_num=blk.get("num"), eq_id=blk.get("id"), is_html=True, id_suffix=id_suffix, is_zh=is_zh))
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
                cls = (
                    "env-card env-main"
                    if blk["label"] in ("thm:euler-beta-crt", "thm:multibase-equidist", "thm:intact-barriers", "thm:all-base-barrier")
                    else "env-card"
                )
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
            _, _, svg_inline = figure_meta(blk["inner"], blk["num"], lang=lang, id_prefix=f"{lang}-")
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
    return """@misc{yu2026bbp-barriers,
  author       = {Yu, Yin-Kai},
  title        = {Can BBP equidistribution force normality?},
  institution  = {Institute of Physics, Chinese Academy of Sciences},
  email        = {yuyinkai@iphy.ac.cn},
  year         = {2026},
  month        = {December},
  note         = {Preprint and Lean 4 formalization},
  url          = {https://github.com/YinkaiYu/math/tree/main/papers/05-bbp-interpolation-normality-barriers}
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
    svg1_content = generate_euler_beta_svg()
    svg2_content = generate_all_base_barrier_svg()

    md_parts = [
        "# Can BBP equidistribution force normality?\n",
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
        "**2020 Mathematics Subject Classification.** Primary 11K16; Secondary 11J82, 11J61, 11L07, 28A78.  \n"
        "**Keywords.** BBP formula, Euler–Beta series, Chinese remainder theorem, prime-component equidistribution, potential games, normality barriers.\n"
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
  <title>Can BBP equidistribution force normality? — Yin-Kai Yu</title>
  <meta name="author" content="Yin-Kai Yu">
  <meta name="description" content="Complete multi-scale Euler-Beta modulo p CRT reciprocity, unconditional all-base and cross-base prime-component equidistribution, intact-product BBP and analytic barriers, and a simultaneous all-base Hausdorff-dimension-one Diophantine barrier.">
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
      font-size: 2rem;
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
      <a class="brand" href="#top"><span class="lang-en">Can BBP equidistribution force normality?</span><span class="lang-zh">BBP 均匀分布能否迫出正规性？</span></a>
      <div class="actions">
        <button class="btn toc-toggle" id="tocToggle" type="button"><span class="lang-en">Contents</span><span class="lang-zh">目录</span></button>
        <a class="btn btn-primary" href="main.pdf"><span class="lang-en">Download PDF</span><span class="lang-zh">下载 PDF</span></a>
        <button class="btn" id="bibBtn" type="button"><span class="lang-en">Copy BibTeX</span><span class="lang-zh">复制 BibTeX</span></button>
        <a class="btn" href="{REPO_URL}/blob/main/papers/05-bbp-interpolation-normality-barriers/paper/main.md" target="_blank" rel="noopener">Markdown</a>
        <a class="btn" href="{REPO_URL}/blob/main/papers/05-bbp-interpolation-normality-barriers/lean/Main.lean" target="_blank" rel="noopener">Lean 4</a>
        <a class="btn" href="{REPO_URL}/tree/main/papers/05-bbp-interpolation-normality-barriers" target="_blank" rel="noopener">GitHub</a>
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
          <h1>Can BBP equidistribution force normality?</h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">Institute of Physics, Chinese Academy of Sciences</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; December 2026</div>
        </header>

        <section id="abstract" class="abstract-box">
          <div class="abstract-label">Abstract</div>
          {abs_html}
        </section>

        <div class="msc-line">
          <strong>2020 Mathematics Subject Classification.</strong> Primary 11K16; Secondary 11J82, 11J61, 11L07, 28A78.<br>
          <strong>Keywords.</strong> BBP formula, Euler–Beta series, Chinese remainder theorem, prime-component equidistribution, potential games, normality barriers.
        </div>

        {body_html}
      </div>

      <div class="lang-zh">
        <header class="paper-header">
          <h1>BBP 均匀分布能否迫出正规性？</h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">中国科学院物理研究所（Institute of Physics, Chinese Academy of Sciences）</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; 2026 年 12 月</div>
        </header>

        <section id="abstract-zh" class="abstract-box">
          <div class="abstract-label">摘要</div>
          {abs_html_zh}
        </section>

        <div class="msc-line">
          <strong>2020 数学主题分类：</strong>主分类 11K16；次分类 11J82, 11J61, 11L07, 28A78。<br>
          <strong>关键词：</strong>BBP 公式，Euler–Beta 级数，中国剩余定理，素数分量等分布，势函数博弈，正规性障碍。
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
            "\\\\ii": "\\\\mathrm{{i}}",
            "\\\\lcm": "\\\\operatorname{{lcm}}",
            "\\\\ord": "\\\\operatorname{{ord}}",
            "\\\\Res": "\\\\operatorname{{Res}}",
            "\\\\Disc": "\\\\operatorname{{Disc}}",
            "\\\\Bad": "\\\\operatorname{{Bad}}"
          }},
          throwOnError: false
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
          ? "BBP 均匀分布能否迫出正规性？ — Yin-Kai Yu"
          : "Can BBP equidistribution force normality? — Yin-Kai Yu";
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


def verify_repository_consistency(
    svg1_content: str, svg2_content: str, md_content: str, html_content: str
) -> list[str]:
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

    if BBL_PATH.exists():
        bbl_keys = re.findall(r"\\bibitem\{([^}]+)\}", BBL_PATH.read_text(encoding="utf-8"))
        exp_keys = [e.key for e in sorted(bib.values(), key=lambda e: e.number)]
        if bbl_keys != exp_keys:
            diffs = [(i + 1, a, b) for i, (a, b) in enumerate(zip(bbl_keys, exp_keys)) if a != b]
            errors.append(f"Citation numbering mismatch between main.bbl and export_paper.py: {diffs[:6]}")

    if REFDOC_PATH.exists():
        refdoc = REFDOC_PATH.read_text(encoding="utf-8")
        doc_keys = re.findall(r"^\| `([^`]+)` \|", refdoc, re.M)
        exp_keys = [e.key for e in sorted(bib.values(), key=lambda e: e.number)]
        if set(doc_keys) != bib_keys:
            errors.append(f"Citation mismatch between docs/references.md and refs.bib: {set(doc_keys) ^ bib_keys}")
        elif doc_keys != exp_keys:
            errors.append("Order mismatch between docs/references.md and plain.bst sorted refs.bib")

    for name, svg in (
        ("euler-beta-crt-bands.svg", svg1_content),
        ("all-base-potential-barrier.svg", svg2_content),
    ):
        try:
            ET.fromstring(svg)
        except ET.ParseError as exc:
            errors.append(f"Invalid SVG XML in {name}: {exc}")

    no_script_html = re.sub(r"<script.*?</script>|<style.*?</style>|<pre.*?</pre>", "", html_content, flags=re.S)
    id_list = re.findall(r'id="([^"]+)"', no_script_html)
    ids = set(id_list)
    if len(id_list) != len(ids):
        seen_id: set[str] = set()
        dups = sorted({x for x in id_list if x in seen_id or seen_id.add(x)})
        errors.append(f"Duplicate HTML/SVG element IDs: {dups[:10]}")
    for href in re.findall(r'href="#([^"]+)"', no_script_html):
        if href not in ids:
            errors.append(f"Broken internal HTML anchor #{href}")

    no_math_html = re.sub(r"\$\$.*?\$\$|\$.*?\$", "", no_script_html, flags=re.S)
    stray = re.findall(r"\\(?:cite|ref|eqref|emph|textbf|textit|texttt|paragraph|frac|sum|prod|binom|qedhere|texorpdfstring)\b", no_math_html)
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
