# Manuscript Overview

The authoritative manuscript lives at [paper/main.tex](../paper/main.tex) and compiles cleanly via `pdflatex` + `bibtex` (`latexmk -pdf -bibtex`) into [paper/main.pdf](../paper/main.pdf).

## Synchronized Editions

| Format | Path | Source |
| --- | --- | --- |
| PDF Edition | [paper/main.pdf](../paper/main.pdf) | Compiled from `paper/main.tex` + `paper/refs.bib` |
| Bilingual Web Edition | [paper/main.html](../paper/main.html) | Exported via [scripts/export_paper.py](../scripts/export_paper.py) + [scripts/paper_zh.py](../scripts/paper_zh.py) |
| GitHub Markdown Edition | [paper/main.md](../paper/main.md) | Exported via [scripts/export_paper.py](../scripts/export_paper.py) |
| Vector Figure | [complexity-threshold.svg](../paper/figures/complexity-threshold.svg) | Synchronized SVG counterpart to TikZ Figure 1 |

## Section Map

1. **Section 1 (Introduction):** States Theorems 1.1–1.4 and Proposition 1.5, background literature, TikZ phase/contraction overview (Figure 1), and AI disclosure.
2. **Section 2 (Separation and the Rauzy Graph Surplus-Two Mechanism):** Establishes unconditional real-algebraic and conditional $\pi$ smooth-part separation and signed separation, the surplus-2 reduced multigraph gap-witness census ($3, 6, 6, 4$ canonical types across $|V| \le 4$, max DFS depths $4, 16, 24, 32$), the SCC component-surplus stay and window match bounds, and Theorem 1.1.
3. **Section 3 (Binary Sharpness and Quadratic Upper Complexity):** Proves Theorem 1.2 (Thue--Morse and its `0001`/`0011` binary image) and Proposition 1.5 (Hall linear bound, squarefreeness of the 5-letter ruler word $y$, and separation plus quadratic complexity $\Theta(k^2)$ of its `18`-uniform comma-free coding $z$).
4. **Section 4 (Uniform Separation from Rote and Episturmian Families):** Proves dyadic-annulus amplification, uniform separation from coded $2k + A$ words (fixed $A, k_0$) and Rote words, and the inductive squarefree bound $S(D) = 2^{D+1} - 2$ for coded $D$-letter episturmian words (Theorem 1.3(1)–(2)).
5. **Section 5 (Block Annihilators, Formal Pad\'e Bounds, and Morphic Exclusions):** Proves whole-block, constant-digit-sum, and formal Pad\'e non-degeneracy bounds and establishes Theorem 1.3(3) across all $243$ two-uniform tables (including the degree-21 whole-block certificate), Leech, Chacon, Tribonacci, fixed $(k, D)$ generalized PTM, Baum--Sweet (fixed word), and fixed-point infinitely-often disagreement for $6{,}557/6{,}561$ three-uniform tables ($6{,}525$ overlaps, $6$ deg-2, $26$ deg-9, $4$ open).
6. **Section 6 (The All-Degree Rudin--Shapiro Rank Obstruction):** Proves half-block factorization and full column rank of all rectangular $(2g+1) \times (g+1)$ half-block Rudin--Shapiro matrices over $\mathbb{Q}$ (Theorem 1.4), plus the Verification Alignment remark.
