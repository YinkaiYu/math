# Repository guidelines

This workspace contains the manuscript, synchronized Markdown/HTML editions, and Lean 4.36.0 formalization for *BBP Prime Equidistribution and Barriers to Normality*.

## Mathematical and editorial standards

- **Paper proofs clear on paper.** Every theorem, proposition, lemma, and corollary in [paper/main.tex](paper/main.tex) is proved cleanly on paper, taking Bourgain and Chang's composite exponential-sum estimate (Corollary 4.5) as an explicit external analytic input where cited, without appealing to Lean code inside proofs.
- **Verified bibliography.** Maintain all 53 citations in [paper/refs.bib](paper/refs.bib) with `\bibliographystyle{plain}` (printing full author names) and record exact publication data in [docs/references.md](docs/references.md) in identical alphabetical order.
- **Synchronized readers.** Keep [paper/figures/euler-beta-crt-bands.svg](paper/figures/euler-beta-crt-bands.svg), [paper/figures/all-base-potential-barrier.svg](paper/figures/all-base-potential-barrier.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) synchronized with [paper/main.tex](paper/main.tex), [paper/refs.bib](paper/refs.bib), and [scripts/paper_zh.py](scripts/paper_zh.py) via [scripts/export_paper.py](scripts/export_paper.py).

## Verification boundary

Do not alter files under `lean/`, `verification/`, `scripts/check_release.py`, `scripts/verify.py`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, or `NOTICE` during editorial, export, or documentation work. Any change to a Lean theorem or proof requires re-running the pinned Lean 4.36.0 cold build and kernel replay suite and regenerating [verification/manifest.json](verification/manifest.json), [verification/axioms.log](verification/axioms.log), [verification/build.log](verification/build.log), [verification/replay.log](verification/replay.log), and [docs/verification.md](docs/verification.md) to match.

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
