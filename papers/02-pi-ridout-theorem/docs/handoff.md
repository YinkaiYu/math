# Repository Handoff

## Current Status (v1.1.0)

- **LaTeX Manuscript ([paper/main.tex](../paper/main.tex) -> [paper/main.pdf](../paper/main.pdf)):** Unified 24-page self-contained Palatino monograph; compiles with zero LaTeX warnings, zero overfull/underfull hboxes, and zero BibTeX warnings across 31 verified references in [paper/refs.bib](../paper/refs.bib).
- **Synchronized Readers:** [paper/main.md](../paper/main.md), bilingual [paper/main.html](../paper/main.html) (`EN` / `中文`), and vector figures ([dual-expansions.svg](../paper/figures/dual-expansions.svg), [changing-base-cantor.svg](../paper/figures/changing-base-cantor.svg)) are deterministically generated and verified by `python3 scripts/export_paper.py --check`.
- **Popular-Science Article:** [docs/zhihu-explainer.md](zhihu-explainer.md) provides a readable Chinese exposition grounded in undergraduate calculus and linear algebra.
- **Lean 4.36.0 Formalization & Checkers:** Untouched baseline verified via `python3 scripts/check_release.py` (927 source hashes, 64 replays, 37 axiom-audited declarations) and `python3 research/verify_block_certificate.py` ($32{,}768$ length-15 words checked).

## Maintenance Rules

- Always keep temporary TeX files (`*.aux`, `*.bbl`, `*.blg`, `*.fdb_latexmk`, `*.fls`, `*.log`, `*.out`, `*.toc`) cleaned out of `paper/` before committing.
- Never alter `lean/`, `verification/`, `scripts/check_release.py`, `scripts/verify.py`, or `research/verify_block_certificate.py` during documentation or typesetting updates.
- When editing `paper/main.tex` or `paper/refs.bib`, always run `python3 scripts/export_paper.py` followed by `python3 scripts/export_paper.py --check` before pushing.
