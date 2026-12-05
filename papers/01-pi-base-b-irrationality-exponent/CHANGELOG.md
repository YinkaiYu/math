# Changelog

All notable updates to the manuscript, synchronized readers, repository infrastructure, and verification records are documented in this file.

## [1.2.1] - 2026-12-04

- Updated bibliography links in the BibTeX, HTML, and Markdown editions.

## [1.2.0] - 2026-12-04

- Lean now covers all 12 numbered results in the manuscript. The theorem index and recorded axiom audit accompany the proofs.
- The manuscript clarifies the digit-change index range in Corollary 1.4 and describes the expanded formalization.

## [1.1.0] - 2026-12-04

### Manuscript & Typography

- Unified the monograph into a single publication-grade LaTeX source at [paper/main.tex](paper/main.tex) using an `article` + `mathpazo` (`[sc]`, 11pt, 1.08 leading) design with `microtype`, `titlesec`, `fancyhdr`, `tcolorbox`, `booktabs`, `tikz`, and `cleveref`.
- Added author metadata (`Yin-Kai Yu`, `Institute of Physics, Chinese Academy of Sciences`, `yuyinkai@iphy.ac.cn`), added Section 1.4 `AI Declaration` (documenting GPT-6.2 Astra, Gemini 4 Neon, ChatGPT review, and authorial responsibility), and switched `\bibliographystyle` from `amsplain` to `plain` so every entry in References prints full author names.
- Added visual and structural aids for readers: TikZ Figure 1 (admissible $(\theta, A)$ parameter wedge comparing the $\sqrt{\theta}$ barrier against common-base lines), a $2 \times 2$ Padé non-vanishing toy example, and Table 1 (strict parameter dependency order).
- Strengthened Section 3 and Section 5 proofs on paper: piecewise definition of $v_{j',a,\ell}$ avoiding negative powers when $j'=0$ and $a_i > \alpha_i$, guaranteed nonnegative $A_0 = \max\{0, \lceil(AH - H/w_*)/\log b\rceil\}$ in Proposition 3.3, simplified arithmetic error bound $E_{\mathrm{ar}} = \frac{\Lambda F m}{v_0} + \frac{1}{w_*}$, explicit `C > 1` in Lemma 4.1, $\varepsilon/4$ margin in Corollary 1.4(a), and a precise closing remark on Theorem 2.1 input vs Lean formalization scope.
- Expanded and verified all 27 bibliography entries in [paper/refs.bib](paper/refs.bib) against Crossref and publisher records, documented in [docs/references.md](docs/references.md).

### Synchronized Readers & GitHub Infrastructure

- Added [scripts/export_paper.py](scripts/export_paper.py) and [scripts/paper_zh.py](scripts/paper_zh.py) to generate and check synchronization of [paper/figures/parameter-wedge.svg](paper/figures/parameter-wedge.svg), [paper/main.md](paper/main.md), and the bilingual (`EN` / `中文`) [paper/main.html](paper/main.html) reader.
- Configured GitHub Actions workflows in [.github/workflows/paper.yml](../../.github/workflows/paper.yml) (export sync and verification check) and [.github/workflows/pages.yml](../../.github/workflows/pages.yml) (GitHub Pages deployment of the HTML reader and downloadable PDF/BibTeX).
- Added [CITATION.cff](CITATION.cff), [CONTRIBUTING.md](CONTRIBUTING.md), issue templates, pull request template, and updated repository documentation across [README.md](README.md), [AGENTS.md](AGENTS.md), and [docs/](docs/README.md).

### Formalization Baseline

- Preserved the pinned Lean 4.36.0 verification suite (`lean/`, `verification/axioms.txt`, `verification/provenance.json`, `scripts/check.sh`, `scripts/verify.py`) unmodified; all five exported theorems in `PiPower` depend only on standard axioms `[propext, Classical.choice, Quot.sound]`.
