# Repository guidelines

This workspace contains the manuscript, synchronized Markdown/HTML editions, vector figures, and Lean 4.36.0 formalization for *Uniform Polynomial Weyl Sums and Multi-Base Equidistribution*.

## Mathematical and editorial standards

- **Paper proofs clear on paper.** Every theorem, proposition, lemma, and corollary in [paper/main.tex](paper/main.tex) is proved completely on paper without appealing to Lean code inside proofs, taking only the cited finite-type inputs (for $\pi$, algebraic irrationals, and rational logarithms), Carleman's method of moments with Cramér–Wold, and uniform integrability for the Koksma lower bound as explicit external inputs or paper-level deductions for concrete applications.
- **Economical, collision-free notation.** Introduce a symbol only when reused across multiple steps, define it before first use, and avoid overloading letters across sections.
- **Verified bibliography.** Maintain all 48 citations in [paper/refs.bib](paper/refs.bib) with `\bibliographystyle{plain}` (full author names, pure ASCII encoding) and record exact publication data in [docs/references.md](docs/references.md).
- **Synchronized readers.** Keep [paper/figures/vmvt-degree-regimes.svg](paper/figures/vmvt-degree-regimes.svg), [paper/figures/two-resolution-words.svg](paper/figures/two-resolution-words.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) synchronized with [paper/main.tex](paper/main.tex), [paper/refs.bib](paper/refs.bib), and [scripts/paper_zh.py](scripts/paper_zh.py) via [scripts/export_paper.py](scripts/export_paper.py).

## Verification boundary

Do not alter files under `lean/`, `verification/`, `scripts/verify.py`, `scripts/check_release.py`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, or `NOTICE` during editorial, export, or documentation work. Any modification to a Lean theorem or proof requires re-running the cold Lean 4.36.0 rebuild and kernel replay suite (`scripts/verify.py --replay`) and updating [verification/manifest.json](verification/manifest.json), [verification/axioms.log](verification/axioms.log), and [docs/verification.md](docs/verification.md) to match.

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

Remove temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) from `paper/` before finalizing a release commit.
