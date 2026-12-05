# Contributing guidelines

Thank you for contributing to **Ridout's theorem for pi**. Please follow the conventions below so the manuscript, web editions, bibliography, and Lean 4.36.0 verification stay aligned.

## Reporting issues

- **Mathematical questions or typos:** open an issue using the *Mathematical comment* template and reference exact section, theorem, or equation numbers.
- **Formalization or reproduction reports:** open an issue using the *Formalization / verification report* template and include your Lean / `lake` output or OS environment.

## Pull requests and editorial boundary

1. Treat [paper/main.tex](paper/main.tex) and [paper/refs.bib](paper/refs.bib) as the single authoritative source for all prose, mathematical statements, and citations.
2. When modifying [paper/main.tex](paper/main.tex), [paper/refs.bib](paper/refs.bib), or [docs/references.md](docs/references.md):
   - Rebuild the PDF cleanly with `latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex` inside `paper/` and confirm zero warnings and zero overfull boxes in `paper/main.log` and `paper/main.blg`.
   - Update [scripts/paper_zh.py](scripts/paper_zh.py) if any prose, heading, caption, or table cell changed.
   - Regenerate synchronized outputs via `python3 scripts/export_paper.py` and verify `python3 scripts/export_paper.py --check`.
   - Remove temporary TeX build artifacts (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) before committing.
3. Do not modify files under `lean/`, `verification/`, `scripts/check_release.py`, `scripts/verify.py`, `research/verify_block_certificate.py`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, or `NOTICE` unless your change explicitly updates the formal proof and re-runs the full Lean 4.36.0 build, kernel replay, and axiom audit documented in [docs/verification.md](docs/verification.md).
