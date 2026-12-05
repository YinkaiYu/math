# Manuscript architecture

The manuscript is written as a single LaTeX document at [paper/main.tex](../paper/main.tex) backed by the bibliography database [paper/refs.bib](../paper/refs.bib), compiling to [paper/main.pdf](../paper/main.pdf). Synchronized [paper/figures/parameter-wedge.svg](../paper/figures/parameter-wedge.svg), [paper/main.md](../paper/main.md), and [paper/main.html](../paper/main.html) editions are generated deterministically by [scripts/export_paper.py](../scripts/export_paper.py).

## Template and visual aids

- **Document design:** Standard `article` class (11pt, A4, 1.08 leading) with `mathpazo` (`[sc]`, Palatino typography), `microtype`, `titlesec`, `fancyhdr`, `tcolorbox` theorem callout boxes, `booktabs` tables, `tikz` diagrams, and `cleveref`.
- **Bibliography style:** `\bibliographystyle{plain}` prints complete author names for every entry in References.
- **Visual guides:**
  - Figure 1 (`fig:wedge` in Section 1.2) plots the admissible wedge $A^2 < \theta < A < 1$ near $(1,1)$, contrasting the $\nu = 2$ general-denominator threshold $A = (1+\theta)/2$ against the common-base boundary $A = (1+\nu\theta)/(1+\nu)$ for $\nu \in \{2.0, 1.5, 1.2\}$.
  - Section 3.1 includes a $2 \times 2$ Padé non-vanishing determinant toy calculation illustrating the low-weight label mechanism before the general divisibility lemma.
  - Table 1 (`tab:params` in Section 4) lists the strict parameter dependency order $\nu \to (\theta, A, B, C, \eta) \to (m, K) \to F \to (w_0, v_0) \to (q_i, w_i) \to H$.

## Section-by-section structure

| Section | Contents |
| --- | --- |
| Section 1 | Introduction: Theorem 1.1 ($\mu_b(\pi) = 1$), Theorem 1.2 ($S$-smooth lower bound), Corollaries 1.3 and 1.4 (continued-fraction prime factors and base-$b$ digit changes), literature context (Subsection 1.1), proof overview with Figure 1 (Subsection 1.2), notation conventions (Subsection 1.3), and AI Declaration (Subsection 1.4). |
| Section 2 | Separated-weight interpolation input (Theorem 2.1, quoted from the upstream $\mu(\pi)=2$ paper), minor $\mathcal{M}_H$ setup, and Proposition 2.2 (analytic upper bound derived via exact period shifts and Laurent's degree-collision determinant estimate). |
| Section 3 | Gaussian-integer determinant divisibility lemma (Lemma 3.1), row decomposition of the denominator-cleared matrix $\widetilde{\mathcal{M}}_H$ (Lemma 3.2, with piecewise definition of $v_{j',a,\ell}$), and Proposition 3.3 (common-base arithmetic lower bound using $A_0 = \max\{0, \lceil(AH - H/w_*)/\log b\rceil\}$ and $E_{\mathrm{ar}} = \frac{\Lambda F m}{v_0} + \frac{1}{w_*}$). |
| Section 4 | Parameter selection lemma (Lemma 4.1, including explicit $C > 1$), finite-dimensional lattice-point asymptotics (Lemma 4.2), and contradiction proof of Theorem 1.1. |
| Section 5 | $S$-smooth covering lemma (Lemma 5.1) and proofs of Theorem 1.2, Corollary 1.3, and Corollary 1.4, followed by the closing remark specifying Theorem 2.1 input and Lean formalization boundaries. |

## Conventions and hygiene

- Compile in `paper/` with `latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex`.
- Ensure zero `Overfull \hbox`, zero BibTeX warnings (`warning$ -- 0`), and zero undefined citation or reference warnings.
- Remove auxiliary TeX build artifacts after running [scripts/export_paper.py](../scripts/export_paper.py) so `paper/` keeps only `main.tex`, `refs.bib`, `main.pdf`, `main.md`, `main.html`, and `figures/parameter-wedge.svg`.
