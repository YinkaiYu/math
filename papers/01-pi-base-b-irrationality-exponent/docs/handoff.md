# Repository handoff

## Current state

- **Manuscript ([paper/main.tex](../paper/main.tex)):** Publication-grade `article` + `mathpazo` LaTeX manuscript, including TikZ Figure 1 (`fig:wedge`), Table 1 (`tab:params`), Section 1.4 AI Declaration, piecewise definition of $v_{j',a,\ell}$, nonnegative $A_0 = \max\{0, \lceil(AH - H/w_*)/\log b\rceil\}$, explicit dependency and formalization scope remark, and `\bibliographystyle{plain}` with full author names across all 27 verified entries in [paper/refs.bib](../paper/refs.bib).
- **Synchronized readers:** [scripts/export_paper.py](../scripts/export_paper.py) deterministically generates [paper/figures/parameter-wedge.svg](../paper/figures/parameter-wedge.svg), [paper/main.md](../paper/main.md), and [paper/main.html](../paper/main.html), and enforces link/citation/content synchronization via `--check`.
- **GitHub infrastructure:** GitHub Actions CI ([.github/workflows/paper.yml](../../../.github/workflows/paper.yml)), GitHub Pages deployment ([.github/workflows/pages.yml](../../../.github/workflows/pages.yml)), [CITATION.cff](../CITATION.cff), [CONTRIBUTING.md](../CONTRIBUTING.md), [CHANGELOG.md](../CHANGELOG.md), and updated documentation are in place.
- **Lean 4.36.0 verification:** See [the paper-to-Lean coverage table](verification.md#paper-to-lean-coverage) for the correspondence with the manuscript and [the audit manifest](../verification/paper-theorems.json) for the declarations checked by the build.

## Release metadata

Each Zenodo version has its own DOI. When a new archive is public, match its release tag to the version and DOI in [CITATION.cff](../CITATION.cff). Update the badge and BibTeX entry in the [repository README](../README.md) and the archive link in the [documentation index](README.md). Link to public article pages once they are available.

## Submission records

As of 4 December 2026, arXiv lists the submission under Number Theory (math.NT), with no cross-list. The Comments field reads:

> 19 pages. Lean formalization and verification instructions: https://github.com/YinkaiYu/pi-base-b-irrationality-exponent

Hexagon published [hexagon:2612.00356v3](https://hexagonmath.org/2612.00356v3). Diderot published [OA:397a54d2](https://projectdiderot.com/papers/397a54d2-9f76-4422-a766-76c1f52d7435) as version 1 with the Zenodo DOI and the tagged Lean source. When arXiv announces the paper, replace its submission status in the [documentation index](README.md) with the public article link and add that link to the [repository README](../README.md).

## Next actions for maintainers

1. **Before publishing on GitHub Pages:** Ensure GitHub Repository Settings -> Pages -> Source is set to **GitHub Actions** so [.github/workflows/pages.yml](../../../.github/workflows/pages.yml) publishes [paper/main.html](../paper/main.html) alongside downloadable `main.pdf`, `refs.bib`, and SVG figures.
2. **Whenever editing [paper/main.tex](../paper/main.tex) or [paper/refs.bib](../paper/refs.bib):**
   - Recompile inside `paper/` with `latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex`.
   - Run `python scripts/export_paper.py` and `python scripts/export_paper.py --check`.
   - Clean temporary TeX build files (`main.aux`, `main.bbl`, `main.blg`, `main.fdb_latexmk`, `main.fls`, `main.log`, `main.out`, `main.toc`) before committing.
3. **If modifying Lean code:** Re-run `bash scripts/check.sh --jobs 2` in Linux/WSL and update [verification/axioms.txt](../verification/axioms.txt) and [docs/verification.md](verification.md).
