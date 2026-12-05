# Repository guidelines

This workspace contains the manuscript, synchronized Markdown/HTML editions, and Lean 4.36.0 formalization for *Ergodic optimization and radian Gauss sums on missing-digit Cantor sets*.

## Mathematical and editorial standards

- **Paper proofs clear on paper.** Every theorem, proposition, lemma, and corollary in [paper/main.tex](paper/main.tex) is proved completely on paper without appealing to Lean code inside proofs.
- **Verified bibliography.** Maintain all 40 citations in [paper/refs.bib](paper/refs.bib) with `\bibliographystyle{plain}` and record exact publication data in [docs/references.md](docs/references.md).
- **Synchronized readers.** Keep [paper/figures/cantor-coboundary-threshold.svg](paper/figures/cantor-coboundary-threshold.svg), [paper/figures/two-saddle-gaussian.svg](paper/figures/two-saddle-gaussian.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) synchronized with [paper/main.tex](paper/main.tex), [paper/refs.bib](paper/refs.bib), and [scripts/paper_zh.py](scripts/paper_zh.py) via [scripts/export_paper.py](scripts/export_paper.py).

## Build and verification commands

Compile the PDF manuscript from `paper/`:

```sh
latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
```

Regenerate and verify synchronized exports from the paper root:

```sh
python3 scripts/export_paper.py
python3 scripts/export_paper.py --check
```

Verify recorded hashes, replays, and axiom audits:

```sh
python3 scripts/check_release.py
```

Remove temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) from `paper/` before committing.
