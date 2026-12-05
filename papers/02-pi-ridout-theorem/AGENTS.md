# Repository guidelines

This repository contains the research manuscript, synchronized web/Markdown editions, Chinese popular-science explainer, and Lean 4 formalization proving the full two-sided Ridout inequality for $\pi$, continued-fraction and base-*b* digit consequences (including subword repetitions and fifteen-block template obstructions), and a sharp measure-theoretic barrier before asymptotic digit normality.

## Mathematical and editorial standards

- **Paper proofs clear on paper.** Every theorem, proposition, lemma, and corollary in [paper/main.tex](paper/main.tex) takes the cited separated-weight interpolation theorem from upstream work as an explicit external input and derives every analytic estimate, the dual multilinear row decompositions, the parameter wedge, the combinatorial digit arguments, and the changing-base Cantor construction cleanly on paper without appealing to Lean code.
- **Economical, collision-free notation.** Introduce a symbol only when it is reused across multiple steps, define it before first use, and never overload one letter with two meanings across sections.
- **Direct mathematical prose.** Motivate an object before defining it, state the intuition plainly, and follow immediately with the exact estimate. Write direct affirmative sentences without defensive hedging, internal shorthand, or overuse of colons and semicolons.
- **Verified bibliography.** Maintain all citations in [paper/refs.bib](paper/refs.bib) with `\bibliographystyle{plain}` (printing full author names), and record exact publication data and scope in [docs/references.md](docs/references.md). Never add an unverified reference or inferred bibliographic field.
- **Synchronized readers.** Keep [paper/figures/dual-expansions.svg](paper/figures/dual-expansions.svg), [paper/figures/changing-base-cantor.svg](paper/figures/changing-base-cantor.svg), [paper/main.md](paper/main.md), and [paper/main.html](paper/main.html) synchronized with [paper/main.tex](paper/main.tex), [paper/refs.bib](paper/refs.bib), and [scripts/paper_zh.py](scripts/paper_zh.py) via [scripts/export_paper.py](scripts/export_paper.py).

## Repository layout and verification boundary

- [paper/](paper/main.tex) holds the authoritative LaTeX manuscript (`main.tex`), Crossref-verified BibTeX database (`refs.bib`), compiled PDF (`main.pdf`), synchronized Markdown (`main.md`), bilingual KaTeX HTML reader (`main.html`), and vector figures (`figures/dual-expansions.svg`, `figures/changing-base-cantor.svg`).
- [lean/](lean/Main.lean) holds the Lean 4.36.0 formalization (`lean/Main.lean` and the companion `.lean` modules).
- [verification/](verification/manifest.json) holds the verification manifest ([manifest.json](verification/manifest.json)), axiom audit ([axioms.log](verification/axioms.log)), build log ([build.log](verification/build.log)), kernel replay log ([replay.log](verification/replay.log)), and upstream module list ([inherited-modules.txt](verification/inherited-modules.txt)).
- [scripts/](scripts/export_paper.py) holds the deterministic bilingual paper exporter and sync checker ([export_paper.py](scripts/export_paper.py), [paper_zh.py](scripts/paper_zh.py)) and the baseline release/replay verifiers ([check_release.py](scripts/check_release.py), [verify.py](scripts/verify.py)).
- [research/](research/verify_block_certificate.py) holds the standalone fifteen-block finite certificate checker ([verify_block_certificate.py](research/verify_block_certificate.py)) and directory notes ([README.md](research/README.md)).
- [.github/](../../.github/workflows/paper.yml) holds CI for export synchronization and verification checks, and GitHub Pages deployment.
- [docs/](docs/README.md) holds contributor documentation, verification notes, provenance logs, and the Chinese popular-science explainer ([zhihu-explainer.md](docs/zhihu-explainer.md)).

Do not alter files under `lean/`, `verification/`, `scripts/check_release.py`, `scripts/verify.py`, `research/verify_block_certificate.py`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, or `NOTICE` during editorial, export, or documentation work. Any change to a Lean theorem or proof requires re-running the pinned Lean 4.36.0 verification suite and updating [verification/manifest.json](verification/manifest.json), [verification/axioms.log](verification/axioms.log), and [docs/verification.md](docs/verification.md) to match. Remove temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) from `paper/` before committing.

## Build and sync commands

Compile the PDF manuscript from `paper/`:

```sh
latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
```

Regenerate and verify the Markdown, HTML, SVG, citation, and link exports from the repository root:

```sh
python3 scripts/export_paper.py
python3 scripts/export_paper.py --check
```

Verify the recorded release manifest, hash integrity, and finite fifteen-block enumeration from the repository root:

```sh
python3 scripts/check_release.py
python3 research/verify_block_certificate.py
```

See [docs/README.md](docs/README.md) for the documentation index and [docs/verification.md](docs/verification.md) for the full Lean 4.36.0 rebuild and kernel replay steps.
