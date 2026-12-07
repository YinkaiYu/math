<div align="center">

<h1>The base-<em>b</em> irrationality exponent of &pi; is one</h1>

**Yin-Kai Yu**  
Institute of Physics, Chinese Academy of Sciences · [`yuyinkai@iphy.ac.cn`](mailto:yuyinkai@iphy.ac.cn)

[![Online Reader](https://img.shields.io/badge/Reader-HTML-blue)](https://www.yykspace.com/pi-base-b-irrationality-exponent/)
[![arXiv:2612.06532](https://img.shields.io/badge/arXiv-2612.06532-b31b1b)](https://arxiv.org/abs/2612.06532)
[![Zenodo DOI](https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.24798489-blue)](https://doi.org/10.5281/zenodo.24798489)
[![Hexagon 2612.00356v3](https://img.shields.io/badge/Hexagon-2612.00356v3-blue)](https://hexagonmath.org/2612.00356v3)
[![Diderot preprint](https://img.shields.io/badge/Diderot-OA%3A397a54d2-blue)](https://projectdiderot.com/papers/397a54d2-9f76-4422-a766-76c1f52d7435)
[![alphaXiv AI Track](https://img.shields.io/badge/alphaXiv-AI_Track-b31b1b)](https://www.alphaxiv.org/abs/2612.pi-base-b-irrationality-exponent)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blueviolet)](lean/Main.lean)

</div>

---

## Read the Paper

| Edition | Description | Link |
| --- | --- | --- |
| **Online HTML Reader** | Bilingual (EN / 中文) KaTeX reader with sticky table of contents, light/dark theme toggle, and one-click BibTeX copy (deployed via GitHub Pages) | [`www.yykspace.com/...`](https://www.yykspace.com/pi-base-b-irrationality-exponent/) |
| **arXiv** | Preprint (`math.NT`) | [arXiv:2612.06532](https://arxiv.org/abs/2612.06532) |
| **Zenodo archive** | Manuscript and Lean source for version 1.2.1 | [Version DOI](https://doi.org/10.5281/zenodo.24798489) |
| **Hexagon** | Preprint, version 3 | [hexagon:2612.00356v3](https://hexagonmath.org/2612.00356v3) |
| **Diderot** | Preprint and AI contribution statement | [OA:397a54d2](https://projectdiderot.com/papers/397a54d2-9f76-4422-a766-76c1f52d7435) |
| **alphaXiv** | Preprint and discussion on the AI Track | [Paper page](https://www.alphaxiv.org/abs/2612.pi-base-b-irrationality-exponent) |
| **Compiled PDF** | Publication-grade Palatino (`article` + `mathpazo`) manuscript | [`paper/main.pdf`](paper/main.pdf) |
| **Synchronized Markdown** | GitHub-native MathJax edition kept in exact numbering lockstep with the PDF | [`paper/main.md`](paper/main.md) |
| **LaTeX & BibTeX Source** | Authoritative mathematical source and Crossref-verified bibliography (27 entries) | [`paper/main.tex`](paper/main.tex) · [`paper/refs.bib`](paper/refs.bib) |

---

## Overview of Results

For every integer base $b \ge 2$, the base-*b* irrationality exponent $\mu_b(\pi)$ is proved to equal $1$, which is the optimal lower bound shared by Lebesgue-almost every real number and by irrational algebraic numbers. Equivalently, for every $\varepsilon > 0$ and all sufficiently large integers $n$,

$$
\left|\pi - \frac{p}{b^n}\right| > b^{-n(1+\varepsilon)} \qquad \text{for all } p \in \mathbb{Z}.
$$

Three further consequences follow from this base-*b* theorem:

- **Uniform $S$-smooth lower bound (Theorem 1.2).** For every finite set of primes $S$ and every $\varepsilon > 0$, $|\pi - p/q| > q^{-1-\varepsilon}$ holds for all $p \in \mathbb{Z}$ and all sufficiently large $S$-smooth integers $q$.
- **Unbounded prime factors of convergent denominators (Corollary 1.3).** Whenever $p_k/q_k$ satisfies $q_k \to \infty$ and $|\pi - p_k/q_k| \le q_k^{-1-\delta}$ for some fixed $\delta > 0$, the greatest prime factor $P(q_k)$ tends to infinity. In particular, this holds for the simple continued-fraction convergents to $\pi$.
- **Superlogarithmic digit changes in every base $b \ge 2$ (Corollary 1.4).** The number $C_b(N)$ of digit changes among the first $N$ base-*b* fractional digits of $\pi$ satisfies $C_b(N)/\log N \to \infty$. In base $2$, both the count of zeros and the count of ones among the first $N$ binary digits exceed any constant multiple of $\log N$ for large $N$.

<div align="center">
<img src="paper/figures/parameter-wedge.svg" alt="Admissible parameter wedge A^2 < theta < A < 1 comparing the general-denominator nu = 2 barrier against common-base lines" width="600">
</div>

Even with $\mu(\pi) = 2$ known from the upstream separated-weight interpolation theorem on the logarithmic curve, general denominators stop at exponent $\nu > 2$ because the admissible wedge $A^2 < \theta < A < 1$ satisfies $A < \sqrt{\theta} < (1+\theta)/2$. When every approximation denominator is a power $q_i = b^{n_i}$ of a single base $b$, multilinearity forces every nonvanishing determinant expansion term to avoid repeated labels, which extracts a high power of $b$ dividing $\det \widetilde{\mathcal{M}}_H$ in $\mathbb{Z}[\mathrm{i}]$. That common-base divisibility shifts the boundary to $\nu(A - \theta) > 1 - A$, slicing across the interior of the $\sqrt{\theta}$ wedge for every $\nu > 1$.

---

## Paper-to-Lean Verification Map

All twelve numbered results in the manuscript—together with the orbit-distance characterization in the Introduction—are formalized and verified in Lean 4.36.0 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Paper statement | Lean declaration ([`lean/Main.lean`](lean/Main.lean)) |
| --- | --- |
| Introduction | `PiPower.pi_orbit_log_tendsto_zero`, `PiPower.pi_exponent_eq_one_add_orbit_limsup`, `PiPower.extendedExponent_eq_one_add_orbit_limsup` |
| Theorem 1.1 ($\mu_b(\pi) = 1$) | `PiPower.base_exponent`, `PiPower.power_bound` |
| Theorem 1.2 ($S$-smooth lower bound) | `PiPower.prime_support_bound`, `PiPower.smooth_bound` |
| Corollary 1.3 (prime factors, every $\delta > 0$ & convergents) | `PiPower.large_prime_of_approximation`, `PiPower.large_prime_of_good_approximation`, `PiPower.greatest_prime_tendsto`, `PiPower.convergent_greatest_prime_tendsto` |
| Corollary 1.4 (base-*b* digit runs & changes) | `PiPower.fractionalDigit_eq_digits`, `PiPower.pi_no_constant_digit_block`, `PiPower.pi_change_density`, `PiPower.pi_other_digit_density`, `PiPower.pi_binary_digit_density` |
| Theorem 2.1 (separated-weight interpolation) | `PiNormality.PaperInterpolation.separated_weight_interpolation` |
| Lemma 2.2 (simplex asymptotics) | `PiNormality.PaperAnalysis.simplex_asymptotics` |
| Proposition 2.3 (analytic upper bound) | `PiNormality.PaperAnalysis.analytic_upper_bound` |
| Lemma 3.1 (common-power divisibility) | `PiOrbit.Determinant.row_decomposition_dvd_det` |
| Lemma 3.2 (row decomposition) | `PiNormality.ClearedMinor.selectedMinor_row_decomposition` |
| Proposition 3.3 (arithmetic lower bound) | `PiNormality.ClearedMinor.selectedMinor_normalized_lower_exact` |
| Lemma 4.1 (parameter choice & ratio limits) | `PiNormality.PaperAnalysis.exists_rational_parameters_with_gap`, `PiNormality.PaperAnalysis.dimension_ratio_limits` |
| Lemma 5.1 ($S$-smooth covering) | `PiPower.smooth_covering` |

See the [verification guide](docs/verification.md), the [paper-to-Lean audit manifest](verification/paper-theorems.json), and the [axiom report](verification/axioms.txt) for full details.

---

## Repository Structure

| Path | Contents |
| --- | --- |
| [`paper/`](paper/main.tex) | LaTeX source (`main.tex`), verified BibTeX (`refs.bib`), PDF (`main.pdf`), Markdown (`main.md`), HTML reader (`main.html`), SVG figures (`figures/`) |
| [`lean/`](lean/Main.lean) | Lean 4.36.0 formalization (`Main.lean`, `Research*.lean`, and adapted `OAI/` subtree) |
| [`verification/`](verification/axioms.txt) | Recorded axiom audit (`axioms.txt`), provenance manifest (`provenance.json`), and upstream diff digest list (`upstream-changes.tsv`) |
| [`scripts/`](scripts/check.sh) | Lean build/audit harness (`check.sh`, `verify.py`) and deterministic paper exporter (`export_paper.py`) |
| [`docs/`](docs/README.md) | Documentation index, manuscript layout, citation audit log, verification map, and contributor handoff |
| [`research/`](research/README.md) | Standalone mathematical investigation notes |

---

## Build and Verification

### Compile the PDF manuscript

From `paper/`:

```sh
latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
```

### Synchronize and verify HTML, Markdown, SVG, and links

From the repository root:

```sh
python scripts/export_paper.py
python scripts/export_paper.py --check
```

### Rebuild and audit the Lean 4.36.0 formalization

From the repository root in Linux or WSL (requires `elan` and Lean `v4.36.0`):

```sh
bash scripts/check.sh --jobs 2
```

---

## Cite

```bibtex
@unpublished{yu2026pib,
  author        = {Yu, Yin-Kai},
  title         = {The base-$b$ irrationality exponent of $\pi$ is one},
  year          = {2026},
  eprint        = {2612.06532},
  archivePrefix = {arXiv},
  primaryClass  = {math.NT},
  note          = {Preprint and Lean 4 formalization, Institute of Physics, Chinese Academy of Sciences},
  doi           = {10.5281/zenodo.24798489},
  url           = {https://arxiv.org/abs/2612.06532}
}
```

## AI Disclosure

Initial derivations of the common-base divisibility argument and the Lean 4 formalization adapting the upstream library of $\mu(\pi) = 2$ were produced by GPT-6.2 Astra; subsequent mathematical refinement, bibliographic cross-checking, and primary manuscript drafting were assisted by Gemini 4 Neon (with pre-submission review assisted by ChatGPT). Yin-Kai Yu formulated the research topic, built the AI-automated research environment, and assumes authorial responsibility for the work. See Section 1.4 of [paper/main.tex](paper/main.tex) and [CITATION.cff](CITATION.cff).
