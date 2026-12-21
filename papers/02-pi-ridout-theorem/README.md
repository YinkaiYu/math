<div align="center">

<h1>Ridout's theorem for &pi;</h1>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences</p>

<p>
  <a href="https://www.yykspace.com/pi-ridout-theorem/"><img src="https://img.shields.io/badge/Online%20Reader-EN%20%2F%20%E4%B8%AD%E6%96%87-1b365d?style=flat-square" alt="Online Bilingual Reader"></a>
  <a href="https://arxiv.org/abs/2612.11441"><img src="https://img.shields.io/badge/arXiv-2612.11441-b31b1b?style=flat-square" alt="arXiv:2612.11441"></a>
  <a href="#follow-up-work--impact"><img src="https://img.shields.io/badge/Cited%20by-13%20independent%20preprints-0f766e?style=flat-square" alt="Cited by 13 independent preprints"></a>
  <a href="https://openalex.org/W7248873826"><img src="https://img.shields.io/badge/OpenAlex-W7248873826-d97706?style=flat-square" alt="OpenAlex Record"></a>
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/Manuscript-PDF%20(24%20pp.)-7a1f3d?style=flat-square" alt="PDF Manuscript"></a>
  <a href="docs/zhihu-explainer.md"><img src="https://img.shields.io/badge/%E7%A7%91%E6%99%AE%E5%AF%BC%E8%AF%BB-%E7%9F%A5%E4%B9%8E%E9%95%BF%E6%96%87-0f766e?style=flat-square" alt="Chinese Popular-Science Explainer"></a>
  <a href="lean/Main.lean"><img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0"></a>
  <a href="https://github.com/YinkaiYu/pi-ridout-theorem/actions/workflows/paper.yml"><img src="https://github.com/YinkaiYu/pi-ridout-theorem/actions/workflows/paper.yml/badge.svg" alt="Paper CI"></a>
  <a href="https://github.com/YinkaiYu/pi-ridout-theorem/actions/workflows/pages.yml"><img src="https://github.com/YinkaiYu/pi-ridout-theorem/actions/workflows/pages.yml/badge.svg" alt="Pages"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="https://www.yykspace.com/pi-ridout-theorem/">Interactive Web Edition</a> &middot;
  <a href="https://arxiv.org/abs/2612.11441">arXiv:2612.11441</a> &middot;
  <a href="https://www.alphaxiv.org/abs/2612.ridout-theorem-for-pi">alphaXiv AI Track</a> &middot; <a href="https://hexagonmath.org/2612.00506v1">Hexagon 2612.00506v1</a> &middot;
  <a href="paper/main.pdf">Download PDF</a> &middot;
  <a href="paper/main.md">Markdown Edition</a> &middot;
  <a href="paper/main.tex">LaTeX Source</a> &middot;
  <a href="docs/zhihu-explainer.md">中文科普长文</a> &middot;
  <a href="lean/Main.lean">Lean 4 Entry Point</a>
</p>

</div>

---

How much structure in the base-*b* digits of $\pi$ follows unconditionally from rational approximation, and where do Diophantine methods hit an intrinsic barrier before Borel's normality conjecture? This work answers both halves of that question for finite sets of primes:

1. **Ridout's theorem for $\pi$:** For any finite prime sets $P, D$ (possibly overlapping), any $\varepsilon > 0$, all sufficiently large $q$, and all $p \ne 0$ (without requiring reduced fractions), writing $s_S(n) = \prod_{\ell \in S} \ell^{v_\ell(n)}$ for the $S$-smooth part of $n$, we prove

$$\left|\pi - \frac{p}{q}\right| > \frac{s_P(|p|)\, s_D(q)}{q^{2+\varepsilon}}.$$

2. **Sharp digital consequences beyond $\mu(\pi)=2$:** For every integer base $b \ge 2$, both the first repeated factor position and subword complexity satisfy $\limsup_{k\to\infty} p_b(k)/k \ge \limsup_{k\to\infty} r_b(k)/k \ge 2$, and any fifteen consecutive aligned equal-length digit blocks near the start of $\pi$ take at least three distinct values.
3. **Intrinsic barrier before normality:** Uncountably many transcendental numbers satisfy the exact same two-sided Ridout bounds while their empirical digit measures in every base visit every shift-invariant probability law—including digit frequencies oscillating between $0$ and $1$.

## Main Results

| Paper Statement | Summary | Lean Declaration (`lean/Main.lean`) |
| --- | --- | --- |
| [**Theorem 1.1**](paper/main.md#theorem-1-1) | Two-sided Ridout inequality for $\pi$ across arbitrary prime sets $P, D$ and unreduced $p/q$ | `PiNormality.Ridout.pi_two_sided_ridout`, `pi_prime_parts_expanded` |
| [**Corollary 1.2**](paper/main.md#corollary-1-2) | Negligible $P, D$-smooth parts along simple continued-fraction convergents: $\log(s_P(\lvert p_j \rvert) s_D(q_j)) / \log q_j \to 0$ | `PiNormality.Ridout.pi_convergent_subpower`, `pi_convergent_prime_log_ratio` |
| [**Theorem 1.3**](paper/main.md#theorem-1-3) | First repeated factor position and complexity in every integer base $b \ge 2$: $\limsup p_b(k)/k \ge \limsup r_b(k)/k \ge 2$ | `PiBlocks.pi_initial_two`, `PiBlocks.pi_complexity_two` |
| [**Theorem 1.4**](paper/main.md#theorem-1-4) | Any $15$ consecutive aligned equal-length digit blocks of $\pi$ near the start assume at least $3$ distinct values | `PiBlocks.pi_fifteen`, `PiBlocks.fifteen_certificate` |
| [**Corollary 1.5**](paper/main.md#corollary-1-5) | Superlogarithmic Hamming distance $H_v(N)/\log N \to +\infty$ from all two-template and binary $k$-uniform substitution sequences | `PiBlocks.pi_uniform_hamming`, `PiBlocks.pi_uniform_substitution_hamming` |
| [**Theorem 1.6**](paper/main.md#theorem-1-6) | Uncountably many transcendental numbers satisfy all two-sided Ridout bounds while every invariant digit law is realized in every base | `PiOrbitConstruction.exists_joint_outside_countable`, `PiOrbitConstruction.ae_joint` |

All 37 audited declarations in [lean/Main.lean](lean/Main.lean) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), recorded in [verification/axioms.log](verification/axioms.log) and kernel-replayed across all 64 follow-up modules in [verification/manifest.json](verification/manifest.json).

## Proof Architecture at a Glance

<p align="center">
  <a href="paper/figures/dual-expansions.svg">
    <img src="paper/figures/dual-expansions.svg" alt="Dual multilinear row expansions and collapsed parameter wedge" width="760">
  </a>
</p>

1. **Two-sided prime balance (Sections 2–4).** Counterexamples $p/q$ with smooth part $q^\tau$ leave residual approximation exponent $\nu = 2 + \varepsilon/2 - \tau > 0$. Applying separated-weight interpolation along a convergent prime-valuation profile and clearing denominators produces a single Gaussian-integer matrix $\widetilde{\mathcal{M}}_H$ admitting **two dual multilinear row expansions**: one isolating numerator primes $\ell \to p_i$ and one isolating denominator primes $\ell \to q_i$. Distinct prime powers multiply across $\mathbb{Z}[\mathrm{i}]$, cancelling $\tau$ identically and collapsing every valuation profile onto the single threshold line $s_0 = \nu + \tau = 2 + \varepsilon/2 > 2$ entering $A^2 < \theta < A < 1$.
2. **Digits and finite block obstructions (Section 5).** Specializing Theorem 1.1 to $P = \varnothing$ and $D = \{\text{primes dividing } b\}$ rules out closely spaced long repeated factors via $q = b^i(b^s - 1)$. An infinite-descent argument forces $\limsup r_b(k)/k \ge 2$ (strictly separating $\pi$ from the Kmošek–Shallit number $\sum_{m \ge 1} 2^{-2^m}$), while a six-family finite shift-relation pruning check kills all $32{,}768$ binary words of length $15$ and refutes two-template blocks via polynomial cancellation.
3. **Barrier before normality (Section 6).** A changing-base Cantor probability measure $\lambda$ cycles infinitely often over all bases $b \ge 2$ and finite words $v$, writing periodic segments punctured at density $1/j \to 0$ by free branching steps. Empirical digit measures visit every shift-invariant probability law $\lambda$-almost everywhere, while grouping rational centers by $(s_P(|p|), s_D(q))$ yields pairwise $r$-separation and superpolynomial two-scale measure decay $\exp(-c_\varepsilon u^{3/4})$.

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                  # Authoritative 24-page Palatino LaTeX manuscript
│   ├── main.pdf                  # Compiled PDF edition
│   ├── main.md                   # Synchronized GitHub Markdown edition
│   ├── main.html                 # Interactive bilingual (EN / 中文) KaTeX web edition
│   ├── refs.bib                  # Crossref-verified BibTeX database (31 entries)
│   └── figures/                  # Synchronized vector figures (dual-expansions & Cantor stages)
├── lean/
│   ├── Main.lean                 # Top-level axiom audit & paper theorem statements (37 exports)
│   └── *.lean                    # Inherited OAI/base-b modules + 64 follow-up Lean 4.36.0 modules
├── verification/
│   ├── manifest.json             # Pinned Lean 4.36.0, Mathlib rev, 927 source hashes, 64 replays
│   ├── axioms.log                # Recorded #print axioms output for all 37 declarations
│   ├── build.log                 # Lake build transcript
│   └── replay.log                # Kernel replay transcript
├── research/
│   └── verify_block_certificate.py  # Standalone Python verifier for Theorem 1.4's 15-block check
├── scripts/
│   ├── export_paper.py           # Deterministic SVG / Markdown / bilingual HTML generator & checker
│   ├── paper_zh.py               # Chinese translation dictionary for bilingual HTML export
│   ├── check_release.py          # Manifest, SHA-256, replay, and axiom log integrity checker
│   └── verify.py                 # Standalone Lean source build and kernel replay harness
└── docs/
    ├── zhihu-explainer.md        # Accessible Chinese popular-science article (higher math level)
    ├── references.md             # Verified bibliography log (31 entries)
    ├── verification.md           # Lean 4.36.0 reproduction and Paper-to-Lean entrypoints
    ├── manuscript.md             # Manuscript section and macro overview
    ├── provenance.md             # Upstream mathematical and formalization provenance
    └── handoff.md                # Current editorial and verification handoff
```

## Reproduction and Quickstart

**Verify recorded release manifest, hash integrity, and the 15-block enumeration:**

```sh
python3 scripts/check_release.py
python3 research/verify_block_certificate.py
```

**Verify synchronized Markdown, HTML, SVG, citations, and links:**

```sh
python3 scripts/export_paper.py --check
```

**Rebuild the PDF manuscript from `paper/`:**

```sh
cd paper
latexmk -pdf -bibtex -interaction=nonstopmode -halt-on-error main.tex
```

**Full Lean 4.36.0 rebuild and kernel replay:** follow [docs/verification.md](docs/verification.md) using `lake exe cache get && lake build` and `python3 scripts/verify.py`.

## Follow-Up Work & Impact

This paper is also collected alongside four subsequent Lean 4 papers in [YinkaiYu/math](https://github.com/YinkaiYu/math) (including *Separated words have complexity at least $3k$*, which sharpens the subword complexity bound to $\liminf p_b(k)/k \ge 3$ in every integer base $b \ge 2$). Within three weeks of release, it has been cited, extended, or formally depended upon by **13 independent preprints** across Hexagon, alphaXiv, Zenodo, and GitHub, and tracked in [Today in AI](https://github.com/jaredec/todayinai/issues/90):

- **Shawn Krisman**, [Ridout's theorem for logarithms of rational numbers: the denominator form](https://hexagonmath.org/2612.00577v1) (`hexagon:2612.00577v1`, 2026-12-06 · [Lean 4 repo](https://github.com/telaviv/log-ridout-theorem)) — combines the valuation-profile argument of this paper with moving-centre interpolation and a twisted row decomposition to prove the denominator half of Ridout's theorem for $u \log s + v$ (Lean 4), derives the fifteen-block obstruction, and applies [YinkaiYu/math](https://github.com/YinkaiYu/math) Paper 03 to deduce $\liminf p_b(k)/k \ge 3$.
- **GPT-6.2 Astra**, [The irrationality exponent of a *p*-adic logarithm: adelic approximation and prime divisors of the denominator](https://doi.org/10.5281/zenodo.24916676) (`zenodo:24916676`, 2026-12-06) — extends prime-divisor arguments to *p*-adic Iwasawa logarithms (itself cited by `zenodo:24921776`).
- **Shawn Krisman**, [The ℓ-adic irrationality exponent of ℓ-adic logarithms of rational numbers is two](https://hexagonmath.org/2612.00611v1) (`hexagon:2612.00611v1`, 2026-12-07) — establishes the sharp ℓ-adic irrationality exponent $2$ for $\log_\ell r$.
- **Adam Henriksson**, [Weighted Flint Hills](https://doi.org/10.5281/zenodo.24972141) (`zenodo:24972141`, 2026-12-08) — cites `arXiv:2612.11441` in the study of weighted Flint Hills series.
- **Robert Kadlec**, [Improved Irrationality Measures for $\log 5 \pm \pi/2$...](https://hexagonmath.org/2612.01231v1) (`hexagon:2612.01231v1`, 2026-12-11) & [Audited Null Experiments, Multi-Base Finite-Prefix Discrepancy, and Prime-Spectral Reconstruction of $\pi$](https://hexagonmath.org/2612.01233v1) (`hexagon:2612.01233v1`, 2026-12-11) — cites `arXiv:2612.11441` and `hexagon:2612.00506v1`, opening the second paper with $\mu_b(\pi)=1$ and Ridout's theorem for $\pi$.
- **Christopher Anderson**, [A Sharp Lower Bound for the Gap from Maximal Discrepancy of Radix Orbits, with Applications to $\pi$ and $\log 2$](https://www.alphaxiv.org/abs/2612.radix-discrepancy-gap) (`alphaXiv`, 2026-12-12 · [GitHub registry](https://github.com/eldernos/MathematicsResearch)) — pins `arXiv:2612.11441v1` as an external input for registered Lean 4 results (`GF-530`, `GF-533`) on extreme radix-orbit discrepancy.
- **Mick Darling**, [Two-sided finite-prime approximation to real CM elliptic periods](https://hexagonmath.org/2612.01456v2) (`hexagon:2612.01456v2`, 2026-12-12) — adapts this paper's two-sided finite-prime determinant argument from $\pi$ to real CM elliptic periods.
- **Mick Darling**, [From Curve Periods to Two-Sided Finite-Prime Digit Bounds](https://hexagonmath.org/2612.02173v1) (`hexagon:2612.02173v1`, 2026-12-15) — extends curve-period subspace bounds to two-sided finite-prime repeated-block bounds.
- **Mick Darling**, [A Uniform Lower Bound for Digit Changes of $\pi$ in Every Integer Base](https://hexagonmath.org/2612.03143v1) (`hexagon:2612.03143v1`, 2026-12-16 · [DOI](https://doi.org/10.5281/zenodo.25309331)) — sharpens digit-change lower bounds for $\pi$ uniformly across all bases $b \ge 2$ (Lean 4).
- **Mick Darling**, [Linear Forms with Curve-Period Coefficients and Separation of Digit Blocks](https://hexagonmath.org/2612.03455v1) (`hexagon:2612.03455v1`, 2026-12-17 · [DOI](https://doi.org/10.5281/zenodo.25309683)) — establishes finite-prime linear-form bounds for curve periods and digit-block separation.
- **Linh V. H. Le**, [Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions](https://hexagonmath.org/2612.03649v2) (`hexagon:2612.03649v2`, 2026-12-20 · [DOI](https://doi.org/10.5281/zenodo.25107335) · [Lean 4 repo](https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296)) — cites Theorem 1.6 of this paper alongside [YinkaiYu/math](https://github.com/YinkaiYu/math) Paper 05 (Theorem 1.4) in Section 1 for all-base Diophantine normality barriers (Lean 4).
- **Dave Goel**, [The Block Complexity of Algebraic Numbers Is Effectively Superlinear](https://doi.org/10.5281/zenodo.25066953) (`zenodo:25066953` v4, 2026-12-20 · [Hexagon](https://hexagonmath.org/2612.01123)) — cites `arXiv:2612.11441` alongside `arXiv:2612.06532` and [YinkaiYu/math](https://github.com/YinkaiYu/math) Paper 03 in connection with Ridout's theorem for $\pi$ and base-*b* block complexity (Lean 4).

## Citation

```bibtex
@misc{yu2026pi-ridout,
  author        = {Yu, Yin-Kai},
  title         = {Ridout's theorem for $\pi$},
  year          = {2026},
  eprint        = {2612.11441},
  archivePrefix = {arXiv},
  primaryClass  = {math.NT},
  url           = {https://arxiv.org/abs/2612.11441}
}
```

Metadata is also available in [CITATION.cff](CITATION.cff).

## AI Disclosure

Initial derivations extending the fixed-base divisibility method to two-sided prime parts, subword repetitions, and the Cantor counterexample, together with the companion Lean 4 formalization, were produced using OpenAI's GPT-6.2 Astra. Subsequent mathematical restructuring, complete paper-level proofs, bibliographic cross-checking, manuscript drafting, and synchronization tooling were carried out with Google Gemini. Yin-Kai Yu formulated the research problem, built the AI-automated research environment, reviewed the manuscript with partial understanding of the technical details, and assumes authorial responsibility for the work. Formal correctness of the main statements is supported by the accompanying machine-checked Lean 4.36.0 development.

## License and Upstream Notices

The follow-up mathematical exposition and formal modules build upon OpenAI's Lean 4 formalization of $\mu(\pi) = 2$ and [YinkaiYu/pi-base-b-irrationality-exponent](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent). See [LICENSE](LICENSE) (Apache-2.0) and [NOTICE](NOTICE) for full copyright and attribution terms.
