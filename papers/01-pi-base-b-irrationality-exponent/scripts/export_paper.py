#!/usr/bin/env python3
"""Export paper/main.tex and paper/refs.bib to synchronized SVG, Markdown, and HTML."""

from __future__ import annotations

import argparse
import html
import re
import sys
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paper_zh import ENV_KINDS_ZH, ZH_MAP

ROOT = Path(__file__).resolve().parents[1]
PAPER_DIR = ROOT / "paper"
TEX_PATH = PAPER_DIR / "main.tex"
BIB_PATH = PAPER_DIR / "refs.bib"
SVG_PATH = PAPER_DIR / "figures" / "parameter-wedge.svg"
MD_PATH = PAPER_DIR / "main.md"
HTML_PATH = PAPER_DIR / "main.html"
REFDOC_PATH = ROOT / "docs" / "references.md"

REPO_URL = "https://github.com/YinkaiYu/pi-base-b-irrationality-exponent"
PAGES_URL = "https://www.yykspace.com/pi-base-b-irrationality-exponent/"

TEX_MACROS = [
    (re.compile(r"\\Z(?![A-Za-z])"), r"\\mathbb{Z}"),
    (re.compile(r"\\Q(?![A-Za-z])"), r"\\mathbb{Q}"),
    (re.compile(r"\\R(?![A-Za-z])"), r"\\mathbb{R}"),
    (re.compile(r"\\C(?![A-Za-z])"), r"\\mathbb{C}"),
    (re.compile(r"\\N(?![A-Za-z])"), r"\\mathbb{N}"),
    (re.compile(r"\\ii(?![A-Za-z])"), r"\\mathrm{i}"),
    (re.compile(r"\\lcm(?![A-Za-z])"), r"\\operatorname{lcm}"),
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


def unlatex_text(s: str) -> str:
    """Convert BibTeX/LaTeX prose accents and punctuation to Unicode text."""
    s = s.replace("\\texorpdfstring", "")
    # Clean brace-protected letters inside words
    s = s.replace("\\'E", "É").replace("\\'{E}", "É")
    s = s.replace("\\'e", "é").replace("\\'{e}", "é")
    s = s.replace("\\`e", "è").replace("\\`{e}", "è")
    s = s.replace("\\^e", "ê").replace("\\^{e}", "ê")
    s = s.replace("\\H{o}", "ő").replace("\\H o", "ő")
    s = s.replace("\\\"o", "ö").replace("\\\"{o}", "ö")
    s = s.replace("\\S\\S", "§§").replace("\\S", "§")
    s = s.replace("~", " ").replace("\\ ", " ")
    s = s.replace("---", "—").replace("--", "–")
    s = s.replace("\\ldots", "…").replace("\\dots", "…")
    s = s.replace("\\quad", " ").replace("\\;", " ")
    s = s.replace("\\newline", " ")
    # Remove single grouping braces around capitalized letters or inline math in BibTeX titles
    s = re.sub(r"\{(\$[^$]+\$)\}", r"\1", s)
    s = re.sub(r"\{([^{}$\\]+)\}", r"\1", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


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
        parts = [p.strip() for p in re.split(r"\s+and\s+", raw)]
        return parts

    def sort_key(self) -> tuple:
        """Approximate BibTeX plain.bst alphabetical sort key."""
        author_keys = []
        for a in self.authors_list:
            clean = unlatex_text(a)
            if "," in clean:
                last, first = [x.strip() for x in clean.split(",", 1)]
            else:
                tokens = clean.split()
                last = tokens[-1] if tokens else ""
                first = " ".join(tokens[:-1])
            author_keys.append((last.lower(), first.lower()))
        title_clean = unlatex_text(self.fields.get("title", "")).lower()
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
        return self._format(is_html=False)

    def format_html(self) -> str:
        return self._format(is_html=True)

    def _format(self, is_html: bool) -> str:
        f = self.fields
        authors = self.format_authors()
        title_raw = expand_math_macros(unlatex_text(f.get("title", "")))
        year = f.get("year", "").strip()
        doi = f.get("doi", "").strip()
        url = f.get("url", "").strip()
        note = unlatex_text(f.get("note", ""))

        def emph(x: str) -> str:
            return f"<em>{html.escape(x)}</em>" if is_html else f"*{x}*"

        def esc(x: str) -> str:
            return html.escape(x) if is_html else x

        def code(x: str) -> str:
            return f"<code>{html.escape(x)}</code>" if is_html else f"`{x}`"

        # Handle \texttt{...} inside howpublished without stripping boundary spaces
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
            if howpub_rendered:
                pieces.append(f"{howpub_rendered}.")

        if note:
            pieces.append(f"{esc(note)}.")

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


def generate_parameter_wedge_svg() -> str:
    """Generate publication-grade SVG matching Figure 1 (theta, A parameter wedge)."""
    # Coordinate mapping: theta in [0.72, 1.00], A in [0.72, 1.00]
    # Plot area: x in [72, 472] (scale 1428.57 per 1.0? Use clean affine map!)
    # Let theta=0.72 -> x=88, theta=1.00 -> x=468 (width 380 for 0.28 => s = 380/0.28)
    # Let A=0.72 -> y=340, A=1.00 -> y=42 (height 298? Make square aspect ratio!)
    # Square aspect ratio: 0.28 -> 336 px => 1200 px per unit!
    # x(theta) = 90 + (theta - 0.72) * 1200   (0.72 -> 90, 1.00 -> 426, axis end 1.025 -> 456)
    # y(A)     = 378 - (A - 0.72) * 1200       (0.72 -> 378, 1.00 -> 42, axis top 1.025 -> 12)
    def px(theta: float) -> float:
        return 90.0 + (theta - 0.72) * 1200.0

    def py(A: float) -> float:
        return 378.0 - (A - 0.72) * 1200.0

    pts_sqrt = []
    for step in range(41):
        th = 0.72 + 0.28 * (step / 40.0)
        pts_sqrt.append(f"{px(th):.1f},{py(th**0.5):.1f}")
    sqrt_path = "M " + " L ".join(pts_sqrt)
    wedge_poly = " ".join(pts_sqrt) + f" {px(0.72):.1f},{py(0.72):.1f}"

    ticks_x = []
    ticks_y = []
    for val in [0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
        xv = px(val)
        yv = py(val)
        ticks_x.append(
            f'<line x1="{xv:.1f}" y1="378" x2="{xv:.1f}" y2="384" stroke="#1B365D" stroke-width="1.2"/>'
            f'<text x="{xv:.1f}" y="399" text-anchor="middle" font-size="12" fill="#1B365D">{val:.2f}</text>'
        )
        ticks_y.append(
            f'<line x1="84" y1="{yv:.1f}" x2="90" y2="{yv:.1f}" stroke="#1B365D" stroke-width="1.2"/>'
            f'<text x="78" y="{yv + 4:.1f}" text-anchor="end" font-size="12" fill="#1B365D">{val:.2f}</text>'
        )

    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 600 422" width="100%" role="img" aria-labelledby="wedge-title wedge-desc">
  <title id="wedge-title">Admissible parameter wedge A squared less than theta less than A less than 1</title>
  <desc id="wedge-desc">Plot in the (theta, A) plane near (1,1) comparing the general-denominator threshold A = (1+theta)/2 against the common-base threshold lines A = (1+nu*theta)/(1+nu) for nu = 2.0, 1.5, and 1.2.</desc>
  <rect x="0" y="0" width="600" height="422" rx="8" fill="#FFFFFF"/>
  <defs>
    <marker id="arrow-navy" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1B365D"/>
    </marker>
  </defs>

  <!-- Shaded admissible wedge -->
  <polygon points="{wedge_poly}" fill="#DCE7F5" stroke="none"/>

  <!-- Axes -->
  <line x1="78" y1="378" x2="462" y2="378" stroke="#1B365D" stroke-width="1.6" marker-end="url(#arrow-navy)"/>
  <line x1="90" y1="390" x2="90" y2="16" stroke="#1B365D" stroke-width="1.6" marker-end="url(#arrow-navy)"/>
  <text x="472" y="382" font-size="15" font-style="italic" font-family="Georgia, serif" fill="#1B365D">θ</text>
  <text x="90" y="12" text-anchor="middle" font-size="15" font-style="italic" font-family="Georgia, serif" fill="#1B365D">A</text>

  <!-- Ticks -->
  {''.join(ticks_x)}
  {''.join(ticks_y)}

  <!-- Lower boundary A = theta -->
  <line x1="{px(0.72):.1f}" y1="{py(0.72):.1f}" x2="{px(1.0):.1f}" y2="{py(1.0):.1f}" stroke="#1B365D" stroke-width="2"/>
  <text x="276" y="218" font-size="13" font-family="Georgia, serif" fill="#1B365D"><tspan font-style="italic">A</tspan> = <tspan font-style="italic">θ</tspan></text>

  <!-- Upper boundary A = sqrt(theta) -->
  <path d="{sqrt_path}" fill="none" stroke="#1B365D" stroke-width="2"/>
  <text x="168" y="152" text-anchor="middle" font-size="13" font-family="Georgia, serif" fill="#1B365D"><tspan font-style="italic">A</tspan> = √<tspan font-style="italic">θ</tspan></text>

  <!-- Old barrier nu=2: A = (1+theta)/2 -->
  <line x1="{px(0.72):.1f}" y1="{py(0.86):.1f}" x2="{px(1.0):.1f}" y2="{py(1.0):.1f}" stroke="#7A1F3D" stroke-width="2" stroke-dasharray="6,4"/>
  <line x1="{px(0.86):.1f}" y1="{py(0.93):.1f}" x2="294" y2="54" stroke="#7A1F3D" stroke-width="0.9" opacity="0.75"/>
  <text x="288" y="47" text-anchor="middle" font-size="13" font-family="Georgia, serif" fill="#7A1F3D"><tspan font-style="italic">ν</tspan> = 2 (old): <tspan font-style="italic">A</tspan> = (1 + <tspan font-style="italic">θ</tspan>)/2</text>

  <!-- New threshold lines A = (1 + nu*theta)/(1 + nu) -->
  <line x1="{px(0.72):.1f}" y1="{py((1+2*0.72)/3):.1f}" x2="{px(1.0):.1f}" y2="{py(1.0):.1f}" stroke="#0F766E" stroke-width="1.8"/>
  <line x1="{px(0.80):.1f}" y1="{py((1+2*0.80)/3):.1f}" x2="438" y2="74" stroke="#0F766E" stroke-width="0.9" opacity="0.65"/>
  <text x="444" y="78" font-size="13" font-family="Georgia, serif" fill="#0F766E"><tspan font-style="italic">ν</tspan> = 2.0</text>

  <line x1="{px(0.72):.1f}" y1="{py((1+1.5*0.72)/2.5):.1f}" x2="{px(1.0):.1f}" y2="{py(1.0):.1f}" stroke="#0F766E" stroke-width="1.8"/>
  <line x1="{px(0.82):.1f}" y1="{py((1+1.5*0.82)/2.5):.1f}" x2="438" y2="116" stroke="#0F766E" stroke-width="0.9" opacity="0.65"/>
  <text x="444" y="120" font-size="13" font-family="Georgia, serif" fill="#0F766E"><tspan font-style="italic">ν</tspan> = 1.5</text>

  <line x1="{px(0.72):.1f}" y1="{py((1+1.2*0.72)/2.2):.1f}" x2="{px(1.0):.1f}" y2="{py(1.0):.1f}" stroke="#0F766E" stroke-width="1.8"/>
  <line x1="{px(0.84):.1f}" y1="{py((1+1.2*0.84)/2.2):.1f}" x2="438" y2="158" stroke="#0F766E" stroke-width="0.9" opacity="0.65"/>
  <text x="444" y="162" font-size="13" font-family="Georgia, serif" fill="#0F766E"><tspan font-style="italic">ν</tspan> = 1.2</text>

  <!-- Corner point (1,1) -->
  <circle cx="{px(1.0):.1f}" cy="{py(1.0):.1f}" r="4.5" fill="#1B365D"/>
  <text x="434" y="34" font-size="13" font-family="Georgia, serif" fill="#1B365D">(1, 1)</text>

  <!-- Interior wedge callout -->
  <line x1="{px(0.81):.1f}" y1="{py(0.835):.1f}" x2="294" y2="274" stroke="#1B365D" stroke-width="0.9" opacity="0.7"/>
  <text x="300" y="278" font-size="13" font-family="Georgia, serif" fill="#1B365D">Admissible wedge <tspan font-style="italic">A</tspan>² &lt; <tspan font-style="italic">θ</tspan> &lt; <tspan font-style="italic">A</tspan></text>
</svg>
"""
    return svg


@dataclass
class DocState:
    bib: dict[str, BibEntry]
    sec_num: int = 0
    subsec_num: int = 0
    thm_num: int = 0
    eq_num: int = 0
    fig_num: int = 0
    tab_num: int = 0
    labels: dict[str, tuple[str, str, str]] = field(default_factory=dict)  # label -> (kind, display_num, html_id)
    toc: list[tuple[int, str, str]] = field(default_factory=list)  # (level, title_html, html_id)
    toc_zh: list[tuple[int, str, str]] = field(default_factory=list)  # (level, title_html, html_id)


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
    body = tex[start:end]
    # Remove LaTeX comment lines
    lines = [ln for ln in body.splitlines() if not ln.lstrip().startswith("%")]
    return "\n".join(lines)


def split_blocks(body: str) -> list[dict]:
    """Parse LaTeX body into structured AST blocks (sections, boxes, envs, math, prose)."""
    blocks: list[dict] = []
    i = 0
    n = len(body)

    def flush_prose(buf: str):
        # Split on double newlines into paragraphs
        for chunk in re.split(r"\n\s*\n", buf.strip()):
            c = chunk.strip()
            if c:
                blocks.append({"type": "para", "text": c})

    buf = ""
    while i < n:
        # Check \section or \subsection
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

        # Check display math \[ ... \]
        if body.startswith("\\[", i):
            flush_prose(buf)
            buf = ""
            endm = body.find("\\]", i + 2)
            if endm == -1:
                raise ValueError("Unclosed \\[")
            blocks.append({"type": "disp_math", "math": body[i + 2 : endm].strip(), "label": None})
            i = endm + 2
            continue

        # Check \begin{env}
        m_env = re.match(r"\\begin\{([A-Za-z*]+)\}", body[i:])
        if m_env:
            env = m_env.group(1)
            end_tag = f"\\end{{{env}}}"
            pos = i + m_env.end()
            if env == "highlightbox":
                # Unwrap highlightbox transparently
                endb = body.find(end_tag, pos)
                inner = body[pos:endb]
                flush_prose(buf)
                buf = ""
                blocks.extend(split_blocks(inner))
                i = endb + len(end_tag)
                continue
            flush_prose(buf)
            buf = ""
            endb = body.find(end_tag, pos)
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
            # Scan nested equations inside env/proof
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
            items = re.split(r"\\item\b", blk["inner"])
            parsed_items = []
            for it in items[1:]:
                ch = split_blocks(it.strip())
                assign_labels(ch, state)
                parsed_items.append(ch)
            blk["items"] = parsed_items


def render_inline(text: str, state: DocState, is_html: bool, id_suffix: str = "") -> str:
    """Render inline LaTeX prose (including inline math, refs, cites, formatting)."""
    # Protect inline math spans $...$ first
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

        # Handle \texorpdfstring{A}{B} -> A
        if text.startswith("\\texorpdfstring", i):
            a1, pos = read_balanced_arg(text, i + len("\\texorpdfstring"))
            _, pos = read_balanced_arg(text, pos)
            out.append(render_inline(a1, state, is_html))
            i = pos
            continue

        # Handle \cite[opt]{keys} or \cite{keys}
        if text.startswith("\\cite", i) and not (i + 5 < n and text[i + 5].isalpha()):
            pos = i + 5
            opt, pos = read_optional_arg(text, pos)
            keys_str, pos = read_balanced_arg(text, pos)
            keys = [k.strip() for k in keys_str.split(",")]
            if is_html:
                parts = []
                for idx, k in enumerate(keys):
                    num = state.bib[k].number
                    link = f'<a class="cite-link" href="#ref-{html.escape(k)}">{num}</a>'
                    if opt and idx == len(keys) - 1:
                        link += ", " + render_inline(opt, state, True)
                    parts.append(link)
                out.append("[" + ", ".join(parts) + "]")
            else:
                parts = []
                for idx, k in enumerate(keys):
                    num = state.bib[k].number
                    link = f"[{num}](#ref-{k})"
                    if opt and idx == len(keys) - 1:
                        link += ", " + render_inline(opt, state, False)
                    parts.append(link)
                out.append("[" + ", ".join(parts) + "]")
            i = pos
            continue

        # Handle \eqref{lbl}
        if text.startswith("\\eqref", i):
            lbl, pos = read_balanced_arg(text, i + 6)
            _, num, hid = state.labels[lbl]
            if is_html:
                out.append(f'<a class="xref" href="#{hid}{id_suffix}">({num})</a>')
            else:
                out.append(f"[({num})](#{hid})")
            i = pos
            continue

        # Handle \ref{lbl}
        if text.startswith("\\ref", i):
            lbl, pos = read_balanced_arg(text, i + 4)
            _, num, hid = state.labels[lbl]
            if is_html:
                out.append(f'<a class="xref" href="#{hid}{id_suffix}">{num}</a>')
            else:
                out.append(f"[{num}](#{hid})")
            i = pos
            continue

        # Handle \emph, \textbf, \textit, \texttt
        matched_fmt = None
        for cmd in ("\\emph", "\\textbf", "\\textit", "\\texttt"):
            if text.startswith(cmd, i) and (i + len(cmd) < n and text[i + len(cmd)] == "{"):
                matched_fmt = cmd
                break
        if matched_fmt:
            arg, pos = read_balanced_arg(text, i + len(matched_fmt))
            inner = render_inline(arg, state, is_html)
            if matched_fmt == "\\emph" or matched_fmt == "\\textit":
                out.append(f"<em>{inner}</em>" if is_html else f"*{inner}*")
            elif matched_fmt == "\\textbf":
                out.append(f"<strong>{inner}</strong>" if is_html else f"**{inner}**")
            elif matched_fmt == "\\texttt":
                out.append(f"<code>{inner}</code>" if is_html else f"`{inner}`")
            i = pos
            continue

        # Handle \href{url}{txt} and \url{url}
        if text.startswith("\\href", i):
            u, pos = read_balanced_arg(text, i + 5)
            t, pos = read_balanced_arg(text, pos)
            inner = render_inline(t, state, is_html)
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

        # Simple LaTeX escapes / dashes / accents
        if text.startswith("\\H{o}", i):
            out.append("ő")
            i += 5
            continue
        if text.startswith("\\'e", i):
            out.append("é")
            i += 3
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
        if text[i] == "\\":
            if i + 1 < n and text[i + 1] in ",;! ":
                out.append(" " if text[i + 1] == " " else "")
                i += 2
                continue

        ch = text[i]
        if ch in "\r\n":
            out.append(" ")
        elif ch in "{}" and text[i : i + 2] not in ("{}",):
            # Ignore grouping braces used around \cite inside optional arguments
            pass
        else:
            out.append(html.escape(ch) if is_html else ch)
        i += 1

    res = re.sub(r" {2,}", " ", "".join(out)).strip()
    # Clean stray spaces before punctuation only outside math spans
    if is_html:
        segs = re.split(r'(<span class="math-inline">.*?</span>)', res, flags=re.S)
    else:
        segs = re.split(r"(\$.*?\$)", res, flags=re.S)
    for idx_s in range(0, len(segs), 2):
        segs[idx_s] = re.sub(r"\s+([.,;:?!])", r"\1", segs[idx_s])
    return "".join(segs)


def format_display_math(expr: str, env: str = "disp", eq_num: str | None = None, eq_id: str | None = None, is_html: bool = False, id_suffix: str = "") -> str:
    expr = expand_math_macros(expr.strip())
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
                    # Merge head onto first paragraph if possible
                    if not children_md[0].startswith(("$$", "<a", "-", "1.")):
                        children_md[0] = f"{head} {children_md[0]}"
                    else:
                        children_md.insert(0, head + "\n")
                    # Append QED square to last line
                    last = children_md[-1].rstrip()
                    children_md[-1] = last + " $\\square$\n"
                out.extend(children_md)
            elif env == "remark":
                children_md = render_blocks_md(blk["children"], state)
                if children_md:
                    children_md[0] = f"**Remark.** {children_md[0]}"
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
            out.append(
                f'<a id="{hid}"></a>\n\n'
                f'<p align="center">\n'
                f'  <img src="figures/parameter-wedge.svg" alt="Figure {blk["num"]}: Admissible parameter wedge" width="600">\n'
                f'</p>\n\n'
                f'**Figure {blk["num"]}.** {cap}\n'
            )
        elif t == "table":
            cap = render_inline(extract_caption(blk["inner"]), state, False)
            headers, rows = parse_table_rows(blk["inner"])
            hid = blk["id"]
            tbl = [
                f'<a id="{hid}"></a>\n',
                f"**Table {blk['num']}.** {cap}\n",
                "| " + " | ".join(render_inline(h, state, False) for h in headers) + " |",
                "| " + " | ".join("---" for _ in headers) + " |",
            ]
            for r in rows:
                tbl.append("| " + " | ".join(render_inline(c, state, False) for c in r) + " |")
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
                rem_title = "注。" if is_zh else "Remark."
                if children_html and children_html[0].startswith("<p>"):
                    children_html[0] = f'<p><span class="remark-title">{rem_title}</span> ' + children_html[0][3:]
                out.append('<aside class="env-remark">\n' + "\n".join(children_html) + "\n</aside>")
            else:
                cls = "env-card env-main" if blk["label"] in ("thm:main", "thm:smooth") else "env-card"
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
                items_html.append(f"<li>\n" + "\n".join(rendered) + "\n</li>")
            out.append(f"<{tag}{cls}>\n" + "\n".join(items_html) + f"\n</{tag}>")
        elif t == "figure":
            cap = render_inline(t_fn(extract_caption(blk["inner"])), state, True, id_suffix)
            svg_inline = generate_parameter_wedge_svg()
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
    paras = [p.strip() for p in re.split(r"\n\s*\n", raw) if p.strip()]
    return paras


def build_bibtex_entry() -> str:
    return """@article{yu2026pi-base-b,
  author       = {Yu, Yin-Kai},
  title        = {The base-$b$ irrationality exponent of $\\pi$ is one},
  institution  = {Institute of Physics, Chinese Academy of Sciences},
  email        = {yuyinkai@iphy.ac.cn},
  year         = {2026},
  month        = {December},
  note         = {Preprint and Lean 4 formalization},
  url          = {https://github.com/YinkaiYu/pi-base-b-irrationality-exponent}
}"""


def build_outputs() -> tuple[str, str, str]:
    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    body = preprocess_latex_body(tex)
    blocks = split_blocks(body)
    state = DocState(bib=bib)
    assign_labels(blocks, state)

    abstract_paras = extract_abstract(tex)
    svg_content = generate_parameter_wedge_svg()

    # Build Markdown
    md_parts = [
        "# The base-$b$ irrationality exponent of $\\pi$ is one\n",
        "**Yin-Kai Yu**  ",
        "*Institute of Physics, Chinese Academy of Sciences* · [yuyinkai@iphy.ac.cn](mailto:yuyinkai@iphy.ac.cn) · December 2026\n",
        f"[PDF Edition](main.pdf) · [Online HTML Reader]({PAGES_URL}) · [LaTeX Source](main.tex) · [BibTeX](refs.bib) · [Lean 4 Formalization](../lean/Main.lean)\n",
        "---\n",
        "## Abstract\n",
    ]
    for ap in abstract_paras:
        if ap.startswith("\\[") and ap.endswith("\\]"):
            md_parts.append(format_display_math(ap[2:-2], is_html=False) + "\n")
        else:
            # Handle inline \[ ... \] inside abstract paragraph
            sub_chunks = re.split(r"(\\\[.*?\\\])", ap, flags=re.S)
            for sc in sub_chunks:
                sc = sc.strip()
                if not sc:
                    continue
                if sc.startswith("\\[") and sc.endswith("\\]"):
                    md_parts.append(format_display_math(sc[2:-2], is_html=False) + "\n")
                else:
                    md_parts.append(render_inline(sc, state, False) + "\n")

    md_parts.append("**2020 Mathematics Subject Classification.** Primary 11J82; Secondary 11J70, 11K16.  \n**Keywords.** Irrationality exponent, rational approximation, $\\pi$, smooth denominators, continued fractions, base-$b$ expansion.\n")
    md_parts.append("---\n")
    md_parts.extend(render_blocks_md(blocks, state))
    md_parts.append('<a id="sec-references"></a>\n## References\n')
    ordered_bib = sorted(bib.values(), key=lambda e: e.number)
    for entry in ordered_bib:
        md_parts.append(f'<a id="ref-{entry.key}"></a>\n{entry.number}. {entry.format_markdown()}\n')
    md_content = "\n".join(md_parts).rstrip() + "\n"

    # Build HTML (bilingual EN + ZH)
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
  <title>The base-b irrationality exponent of pi is one — Yin-Kai Yu</title>
  <meta name="author" content="Yin-Kai Yu">
  <meta name="description" content="Proof that the base-b irrationality exponent of pi equals 1 for every integer b >= 2, with extensions to smooth denominators, continued fractions, and base-b digits.">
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
      --shadow: 0 8px 28px rgba(17, 34, 68, 0.08);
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
      --shadow: 0 8px 28px rgba(0, 0, 0, 0.45);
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
      max-width: 1200px;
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
    .layout {{
      max-width: 1200px;
      margin: 0 auto;
      padding: 2rem 1.25rem 4rem;
      display: grid;
      grid-template-columns: 260px minmax(0, 780px);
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
      max-width: 600px;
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
    .toc-toggle {{ display: none; }}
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
      <a class="brand" href="#top"><span class="lang-en">The base-<em>b</em> irrationality exponent of &pi; is one</span><span class="lang-zh">&pi; 的 <em>b</em> 进制无理性指数为 1</span></a>
      <div class="actions">
        <button class="btn toc-toggle" id="tocToggle" type="button"><span class="lang-en">Contents</span><span class="lang-zh">目录</span></button>
        <a class="btn btn-primary" href="main.pdf"><span class="lang-en">Download PDF</span><span class="lang-zh">下载 PDF</span></a>
        <button class="btn" id="bibBtn" type="button"><span class="lang-en">Copy BibTeX</span><span class="lang-zh">复制 BibTeX</span></button>
        <a class="btn" href="{REPO_URL}/blob/main/paper/main.md" target="_blank" rel="noopener">Markdown</a>
        <a class="btn" href="{REPO_URL}/blob/main/lean/Main.lean" target="_blank" rel="noopener">Lean 4</a>
        <a class="btn" href="{REPO_URL}" target="_blank" rel="noopener">GitHub</a>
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
          <h1>The base-<span class="math-inline">$b$</span> irrationality exponent of <span class="math-inline">$\\pi$</span> is one</h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">Institute of Physics, Chinese Academy of Sciences</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; December 2026</div>
        </header>

        <section id="abstract" class="abstract-box">
          <div class="abstract-label">Abstract</div>
          {abs_html}
        </section>

        <div class="msc-line">
          <strong>2020 Mathematics Subject Classification.</strong> Primary 11J82; Secondary 11J70, 11K16.<br>
          <strong>Keywords.</strong> Irrationality exponent, rational approximation, <span class="math-inline">$\\pi$</span>, smooth denominators, continued fractions, base-<span class="math-inline">$b$</span> expansion.
        </div>

        {body_html}
      </div>

      <div class="lang-zh">
        <header class="paper-header">
          <h1>圆周率 <span class="math-inline">$\\pi$</span> 的 <span class="math-inline">$b$</span> 进制无理性指数为 <span class="math-inline">$1$</span></h1>
          <div class="author-name">Yin-Kai Yu</div>
          <div class="author-affil">中国科学院物理研究所（Institute of Physics, Chinese Academy of Sciences）</div>
          <div class="author-meta"><a href="mailto:yuyinkai@iphy.ac.cn"><code>yuyinkai@iphy.ac.cn</code></a> &middot; 2026 年 12 月</div>
        </header>

        <section id="abstract-zh" class="abstract-box">
          <div class="abstract-label">摘要</div>
          {abs_html_zh}
        </section>

        <div class="msc-line">
          <strong>2020 数学主题分类：</strong>主分类 11J82；次分类 11J70, 11K16。<br>
          <strong>关键词：</strong>无理性指数，有理逼近，<span class="math-inline">$\\pi$</span>，光滑分母，连分数，<span class="math-inline">$b$</span> 进制展开。
        </div>

        {body_html_zh}
      </div>

      <h2 id="sec-references" class="sec-heading"><span class="lang-en">References</span><span class="lang-zh">参考文献</span></h2>
      <ol class="refs-list">
        {refs_html}
      </ol>
    </main>
  </div>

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
            "\\\\ii": "\\\\mathrm{{i}}",
            "\\\\lcm": "\\\\operatorname{{lcm}}"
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
          ? "圆周率 pi 的 b 进制无理性指数为 1 — Yin-Kai Yu"
          : "The base-b irrationality exponent of pi is one — Yin-Kai Yu";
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
          const target = document.querySelector(this.getAttribute("href"));
          if (target) {{
            target.classList.remove("flash-target");
            void target.offsetWidth;
            target.classList.add("flash-target");
          }}
        }});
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
    return svg_content, md_content, html_content


def verify_repository_consistency(svg_content: str, md_content: str, html_content: str) -> list[str]:
    """Check synchronization, citation coverage, XML/HTML validity, and Markdown links."""
    errors: list[str] = []

    for path, expected in ((SVG_PATH, svg_content), (MD_PATH, md_content), (HTML_PATH, html_content)):
        if not path.exists():
            errors.append(f"Missing generated file: {path.relative_to(ROOT)}")
        elif path.read_text(encoding="utf-8") != expected:
            errors.append(f"Out-of-sync generated file: {path.relative_to(ROOT)} (run python3 scripts/export_paper.py)")

    # Citations check across main.tex, refs.bib, and docs/references.md
    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    bib_keys = set(bib.keys())
    cite_keys = set()
    for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.split(","):
            cite_keys.add(k.strip())
    if cite_keys != bib_keys:
        errors.append(f"Citation mismatch between main.tex and refs.bib: {cite_keys ^ bib_keys}")

    if REFDOC_PATH.exists():
        refdoc = REFDOC_PATH.read_text(encoding="utf-8")
        doc_keys = set(re.findall(r"^\| `([^`]+)` \|", refdoc, re.M))
        if doc_keys != bib_keys:
            errors.append(f"Citation mismatch between docs/references.md and refs.bib: {doc_keys ^ bib_keys}")

    # SVG XML well-formedness
    try:
        ET.fromstring(svg_content)
    except ET.ParseError as exc:
        errors.append(f"Invalid SVG XML: {exc}")

    # HTML internal anchors and stray LaTeX check (outside math/script spans)
    no_script_html = re.sub(r"<script.*?</script>|<style.*?</style>|<pre.*?</pre>", "", html_content, flags=re.S)
    ids = set(re.findall(r'id="([^"]+)"', no_script_html))
    for href in re.findall(r'href="#([^"]+)"', no_script_html):
        if href not in ids:
            errors.append(f"Broken internal HTML anchor #{href}")

    no_math_html = re.sub(r"\$\$.*?\$\$|\$.*?\$", "", no_script_html, flags=re.S)
    stray = re.findall(r"\\(?:cite|ref|eqref|emph|textbf|textit|texttt|frac|sum|prod|binom)\b", no_math_html)
    if stray:
        errors.append(f"Unexpanded LaTeX commands in HTML prose: {sorted(set(stray))}")

    # Check relative Markdown links across all .md files
    md_files = [ROOT / "README.md", ROOT / "AGENTS.md", ROOT / "CONTRIBUTING.md", ROOT / "CHANGELOG.md", MD_PATH, ROOT / "research" / "README.md"]
    md_files += list((ROOT / "docs").glob("*.md"))
    for mf in md_files:
        if not mf.exists():
            continue
        txt = mf.read_text(encoding="utf-8")
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", txt):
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
    args = parser.parse_args()

    svg_content, md_content, html_content = build_outputs()

    if args.check:
        errors = verify_repository_consistency(svg_content, md_content, html_content)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        print("export_paper.py --check passed: SVG, Markdown, HTML, citations, and links are synchronized.")
        return 0

    SVG_PATH.parent.mkdir(parents=True, exist_ok=True)
    SVG_PATH.write_text(svg_content, encoding="utf-8")
    MD_PATH.write_text(md_content, encoding="utf-8")
    HTML_PATH.write_text(html_content, encoding="utf-8")
    print(f"Wrote {SVG_PATH.relative_to(ROOT)}, {MD_PATH.relative_to(ROOT)}, {HTML_PATH.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
