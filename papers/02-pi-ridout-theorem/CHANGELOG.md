# Changelog

All notable changes to this repository are documented in this file.

## [1.1.0] - 2026-12-04

### Changed
- Unified and rewrote [paper/main.tex](paper/main.tex) into a self-contained 24-page Palatino manuscript (`article` + `mathpazo`, `microtype`, `tcolorbox`, `booktabs`, `cleveref`) with standalone on-paper proofs of all 16 numbered theorems, propositions, lemmas, and corollaries, Figure 1 (dual multilinear expansions and collapsed parameter wedge), Figure 2 (changing-base Cantor stage diagram), Table 1 (strict parameter dependency order), and Table 2 (six shift-relation families).
- Rebuilt [paper/refs.bib](paper/refs.bib) with 31 Crossref-verified BibTeX entries rendered under `\bibliographystyle{plain}` (zero BibTeX warnings) and documented every reference in [docs/references.md](docs/references.md).
- Added [scripts/export_paper.py](scripts/export_paper.py) and [scripts/paper_zh.py](scripts/paper_zh.py) generating synchronized SVG vector figures ([paper/figures/dual-expansions.svg](paper/figures/dual-expansions.svg), [paper/figures/changing-base-cantor.svg](paper/figures/changing-base-cantor.svg)), GitHub-readable Markdown ([paper/main.md](paper/main.md)), and an interactive bilingual (`EN` / `中文`) KaTeX web edition ([paper/main.html](paper/main.html)) with mobile TOC toggle, hover reference popovers, dark mode, and BibTeX copy modal.
- Added an accessible Chinese popular-science article in [docs/zhihu-explainer.md](docs/zhihu-explainer.md), [AGENTS.md](AGENTS.md), upgraded [README.md](README.md), [docs/README.md](docs/README.md), [docs/manuscript.md](docs/manuscript.md), [docs/handoff.md](docs/handoff.md), `.github/workflows/paper.yml`, `.github/workflows/pages.yml`, issue templates, and PR template.

### Fixed
- Eliminated fragmented multi-file LaTeX include drafts (`paper/sections/`), legacy HTML redirect shims (`index.html`, `.nojekyll`), and Table 2 column overfull warnings while preserving all Lean 4.36.0 formalization files and verification logs unchanged.

## [1.0.0] - 2026-12-04

### Added
- Initial release containing the Lean 4.36.0 formalization of the two-sided Ridout theorem for $\pi$, continued-fraction and base-*b* subword complexity bounds, fifteen-block template obstructions, and changing-base Cantor counterexamples, together with the verified release manifest ([verification/manifest.json](verification/manifest.json)), axiom audit ([verification/axioms.log](verification/axioms.log)), kernel replay logs, and standalone 15-block certificate script ([research/verify_block_certificate.py](research/verify_block_certificate.py)).
