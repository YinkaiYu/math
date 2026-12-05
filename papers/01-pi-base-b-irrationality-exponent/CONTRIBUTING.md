# Contributing Guide

Contributions to the manuscript, synchronized web/Markdown exports, documentation, and verification tooling are welcome.

## Repository Boundaries

- **Manuscript (`paper/`):** [paper/main.tex](paper/main.tex) is the authoritative mathematical source, backed by [paper/refs.bib](paper/refs.bib) and [paper/figures/](paper/figures/).
- **Synchronized web and Markdown editions:** [scripts/export_paper.py](scripts/export_paper.py) deterministically generates [paper/figures/parameter-wedge.svg](paper/figures/parameter-wedge.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) from `paper/main.tex`, `paper/refs.bib`, and `paper/main.bbl`.
- **Lean 4.36.0 formalization (`lean/`, `verification/`, `scripts/check.sh`, `scripts/verify.py`):** Keep these directories untouched during editorial, documentation, or export work. Any modification to Lean code requires running the pinned Lean 4.36.0 verification suite and updating [verification/axioms.txt](verification/axioms.txt) and [docs/verification.md](docs/verification.md).

## Editorial Standards

1. **Self-contained proofs:** Every statement in [paper/main.tex](paper/main.tex) must rest on complete mathematical reasoning on paper without appealing to Lean internals.
2. **Verified citations:** Never add unverified bibliographic entries or inferred fields to [paper/refs.bib](paper/refs.bib). Record the exact publication data and mathematical scope in [docs/references.md](docs/references.md).
3. **Synchronized readers:** Whenever `paper/main.tex` or `paper/refs.bib` changes, recompile the PDF and regenerate the SVG, Markdown, and HTML editions.

## Local Checks Before Submitting

1. Compile the PDF inside `paper/`:

   ```sh
   latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
   ```

2. Regenerate and verify the Markdown, HTML, and SVG outputs from the repository root:

   ```sh
   python scripts/export_paper.py
   python scripts/export_paper.py --check
   ```

3. Remove temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.log`, `main.out`, `main.toc`, `main.fls`, `main.fdb_latexmk`) before committing so `paper/` retains only the tracked deliverables.
4. For Lean changes (in Linux or WSL), run the full pinned build and axiom audit:

   ```sh
   bash scripts/check.sh --jobs 2
   ```
