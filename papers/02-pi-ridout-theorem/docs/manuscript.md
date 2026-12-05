# Manuscript Overview

The authoritative manuscript lives at [paper/main.tex](../paper/main.tex) and compiles cleanly via `pdflatex` + `bibtex` (`latexmk -pdf -bibtex`) into the 24-page Palatino monograph [paper/main.pdf](../paper/main.pdf).

## Synchronized Editions

| Format | Path / URL | Source |
| --- | --- | --- |
| PDF Edition | [paper/main.pdf](../paper/main.pdf) | Compiled from `paper/main.tex` + `paper/refs.bib` |
| Bilingual Web Edition | [paper/main.html](../paper/main.html) · [Live Pages](https://www.yykspace.com/pi-ridout-theorem/) | Exported via [scripts/export_paper.py](../scripts/export_paper.py) + [scripts/paper_zh.py](../scripts/paper_zh.py) |
| GitHub Markdown Edition | [paper/main.md](../paper/main.md) | Exported via [scripts/export_paper.py](../scripts/export_paper.py) |
| Vector Figures | [dual-expansions.svg](../paper/figures/dual-expansions.svg), [changing-base-cantor.svg](../paper/figures/changing-base-cantor.svg) | Synchronized SVG counterparts to TikZ Figures 1 and 2 |

## Section Map

1. **Section 1 (Introduction):** States Theorem 1.1 (`thm:main`), Corollary 1.2 (`cor:convergents`), Theorem 1.3 (`thm:first-repeat`), Theorem 1.4 (`thm:fifteen`), Corollary 1.5 (`cor:hamming`), and Theorem 1.6 (`thm:barrier`), followed by background, a visual proof overview (Figure 1), notation, and AI disclosure.
2. **Section 2 (Valuation profiles and the analytic upper bound):** Defines the prime orientation $S = S_{\mathrm{num}} \sqcup S_{\mathrm{den}}$ and limit profile $\tau \in [0, 2]$, cites the separated-weight interpolation theorem (Theorem 2.1), proves simplex asymptotics (Lemma 2.2), and extends the Cauchy analytic upper bound (Proposition 2.3) to all $\nu > 0$.
3. **Section 3 (Dual row decompositions and two-sided divisibility):** Illustrates the $2 \times 2$ mechanism, records commutative-ring determinant divisibility (Lemma 3.1), constructs dual numerator and denominator row decompositions of $\widetilde{\mathcal{M}}_H$ (Lemma 3.2), and establishes the combined Gaussian-integer arithmetic lower bound (Proposition 3.3).
4. **Section 4 (Parameter selection and proof of Theorem 1.1):** Establishes the admissible wedge (Lemma 4.1) and executes the six-stage parameter choice (Table 1), proving cancellation of $\tau$ and extending Theorem 1.1 from reduced to arbitrary unreduced fractions.
5. **Section 5 (Continued fractions, subword repetitions, and block templates):** Derives Corollary 1.2, equal-factor spacing (Lemma 5.1), infinite-descent first-repeat complexity $\limsup r_b(k)/k \ge 2$ (Theorem 1.3) and Kmošek–Shallit sharpness, and the fifteen-block shift-relation certificate (Table 2, Theorem 1.4, Corollary 1.5).
6. **Section 6 (Simultaneous Ridout bounds and extreme non-normality):** Builds the changing-base Cantor measure $\lambda$ (Figure 2), characterizes empirical measure limit sets (Lemma 6.1), proves superpolynomial two-scale measure decay (Lemma 6.2), and groups rational centers by $(s_P(|p|), s_D(q))$ to finish Theorem 1.6.
