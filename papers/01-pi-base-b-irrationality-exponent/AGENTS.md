# Repository guidelines

This repository contains the research manuscript, synchronized web/Markdown editions, and Lean 4 formalization proving that the base-$b$ irrationality exponent of $\pi$ equals $1$ for every integer $b \ge 2$, together with extensions to $S$-smooth denominators, continued-fraction convergents, and base-$b$ digit changes.

## Mathematical and editorial standards

- **Paper proofs clear on paper.** Every theorem, proposition, lemma, and corollary in [paper/main.tex](paper/main.tex) takes the cited separated-weight interpolation theorem from upstream work as an explicit external input and derives every analytic bound, the common-base arithmetic lower bound, and all applications cleanly on paper without appealing to Lean code.
- **Economical, collision-free notation.** Introduce a symbol only when it is reused across multiple steps, define it before first use, and never overload one letter with two meanings across sections.
- **Direct mathematical prose.** Motivate an object before defining it, state the intuition plainly, and follow immediately with the exact estimate. Write direct affirmative sentences without defensive hedging, internal shorthand, "not X, but Y" contrasts, or overuse of colons and semicolons.
- **Verified bibliography.** Maintain all citations in [paper/refs.bib](paper/refs.bib) with `\bibliographystyle{plain}` (printing full author names), and record exact publication data and scope in [docs/references.md](docs/references.md). Never add an unverified reference or inferred bibliographic field.
- **Synchronized readers.** Keep [paper/figures/parameter-wedge.svg](paper/figures/parameter-wedge.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) synchronized with [paper/main.tex](paper/main.tex) and [paper/refs.bib](paper/refs.bib) via [scripts/export_paper.py](scripts/export_paper.py).

## Repository layout and verification boundary

- [paper/](paper/main.tex) holds the authoritative LaTeX manuscript (`main.tex`), Crossref-verified BibTeX database (`refs.bib`), compiled PDF (`main.pdf`), synchronized Markdown (`main.md`), standalone KaTeX HTML reader (`main.html`), and vector figure (`figures/parameter-wedge.svg`).
- [lean/](lean/Main.lean) holds the Lean 4.36.0 formalization (`lean/Main.lean`, the `lean/Research*.lean` modules, and the adapted `lean/OAI/` subtree).
- [verification/](verification/axioms.txt) holds the recorded axiom audit ([axioms.txt](verification/axioms.txt)), source manifest ([provenance.json](verification/provenance.json)), and upstream diff digest list ([upstream-changes.tsv](verification/upstream-changes.tsv)).
- [scripts/](scripts/check.sh) holds the standalone Lean rebuild and axiom-audit scripts ([check.sh](scripts/check.sh), [verify.py](scripts/verify.py)) and the paper export/sync checker ([export_paper.py](scripts/export_paper.py)).
- [.github/](../../.github/workflows/paper.yml) holds CI for export synchronization and verification checks, and GitHub Pages deployment.
- [docs/](docs/README.md) and [research/](research/README.md) hold contributor documentation, reference logs, and research notes.

Do not alter files under `lean/`, `verification/`, `scripts/check.sh`, or `scripts/verify.py` during editorial, export, or documentation work. Any change to a Lean theorem or proof requires re-running the pinned Lean 4.36.0 verification suite and updating [verification/axioms.txt](verification/axioms.txt) and [docs/verification.md](docs/verification.md) to match. Remove temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) from `paper/` before committing (keep `paper/*.bbl` only during export generation).

## Build and sync commands

Compile the PDF manuscript from `paper/`:

```sh
latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
```

Regenerate and verify the Markdown, HTML, SVG, citation, and link exports from the repository root:

```sh
python scripts/export_paper.py
python scripts/export_paper.py --check
```

Rebuild and audit the Lean formalization from the repository root in Linux or WSL:

```sh
bash scripts/check.sh --jobs 2
```

See [docs/README.md](docs/README.md) for the documentation index and current handoff.
