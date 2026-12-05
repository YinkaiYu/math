<div align="center">

<h1>Uniform Polynomial Weyl Sums and Multi-Base Equidistribution</h1>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences</p>

<p>
  <a href="paper/main.html"><img src="https://img.shields.io/badge/Bilingual%20Reader-EN%20%2F%20%E4%B8%AD%E6%96%87-1b365d?style=flat-square" alt="Bilingual Reader"></a>
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/Manuscript-PDF%20(32%20pp.)-7a1f3d?style=flat-square" alt="PDF Manuscript"></a>
  <a href="lean/Main.lean"><img src="https://img.shields.io/badge/Lean-v4.36.0-3b5998?style=flat-square" alt="Lean 4.36.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-555555?style=flat-square" alt="License: Apache-2.0"></a>
</p>

<p>
  <a href="paper/main.html">Interactive Web Edition</a> &middot;
  <a href="paper/main.pdf">Download PDF</a> &middot;
  <a href="paper/main.md">Markdown Edition</a> &middot;
  <a href="paper/main.tex">LaTeX Source</a> &middot;
  <a href="lean/Main.lean">Lean 4 Entry Point</a>
</p>

</div>

---

For every fixed irrational $\alpha$ of finite irrationality type $\tau \ge 2$ (including $\pi$, all real algebraic irrationals, and $\log r$ for positive rationals $r \ne 1$), simultaneous Diophantine separation across high integer Taylor coefficients inside an all-degree uniform Vinogradov mean-value theorem yields a degree-independent prefactor polynomial Weyl sum bound $B^{-1}\lvert\sum_{t=1}^B e(\alpha P(t))\rvert \le C \exp(-c_\tau \log B / d^2)$ ($C = C(\alpha,\tau)$ independent of $B, d, P$) valid throughout $1 \le d \le \log B$. Averaging over integer bases $b \in \{2, \dots, B\}$, this establishes $L^1$ and in-probability equidistribution for $N = o(\sqrt{\log B})$, a complex Gaussian central limit theorem and sharp $O(N^{-1/2})$ expected discrepancy in $N^2 \log(2N) = o(\log B)$, and a two-resolution word-frequency dichotomy separating fine-alphabet sparsity from simultaneous coarse-bin normality.

## Main Results

| Paper Statement | Summary | Lean Declaration (`lean/Main.lean`) |
| --- | --- | --- |
| [**Theorem 1.1**](paper/main.md#theorem-1-1) | Degree-independent prefactor uniform polynomial Weyl bound $\le C(\alpha,\tau) \exp(-c_\tau \log B / d^2)$ for all $1 \le d \le \log B$ and height $\le B^{1/(32\lceil\tau\rceil)}$, with explicit Zeilberger–Zudilin specialization $c = 2^{-30}$, height $\le B^{1/10000}$ | `UniformVinogradov.uniform_poly_weyl_bound_explicit`, `uniform_poly_weyl_bound`, `uniform_poly_weyl_bound_zeilberger_zudilin` |
| [**Theorem 1.2**](paper/main.md#theorem-1-2) | Multi-base equidistribution in $N = o(\sqrt{\log B})$, complex Gaussian CLT moments $\to \delta_{u,v} u!$, and sharp expected discrepancy $\mathbb{E}_b[D_N(b;\alpha)] \le 100/\sqrt{N}$ in $N^2\log(2N) = o(\log B)$ | `UniformVinogradov.discrepancy_in_probability_of_finite_type`, `clt_moments_of_finite_type`, `sharp_expected_discrepancy_of_finite_type`, `koksma_weyl_lower_bound` |
| [**Theorem 1.3**](paper/main.md#theorem-1-3) | Pairwise distinct initial $N$ digits outside $O_A(N^{-A})$ bases with exact fine word-law TV distance $1 - (N - k + 1)/b^k$, plus simultaneous coarse $a$-bin word normality up to $K_t = \lfloor(\frac{1}{2}-\gamma)\log N/\log\log(N+3)\rfloor$ | `UniformVinogradov.pairwise_distinct_digits_of_finite_type`, `exact_word_law_tv_distance`, `simultaneous_coarse_bin_normality_of_finite_type` |
| [**Theorem 3.4**](paper/main.md#theorem-3-4) | All-degree uniform Vinogradov mean-value theorem $J_{s,d}(M) \le (2d)^{(2R^2+22R+13)d^3} M^{2s - D + d^2 e^{-R}}$ at $s = (R+12)d^2$ | `UniformVinogradov.jNorm_congruencing_step`, `uniform_vmvt` |
| [**Theorem 4.2**](paper/main.md#theorem-4-2) | Explicit $k$-dimensional Erdős–Turán–Koksma–Szüsz and 1D Erdős–Turán inequalities via the quartic Jackson kernel | `UniformVinogradov.erdos_turan_koksma`, `erdos_turan_koksma_hyp`, `erdos_turan_1D` |

All 69 audited declarations in [lean/Main.lean](lean/Main.lean) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), recorded in [verification/axioms.log](verification/axioms.log) and kernel-replayed from cold state across all 4 local modules (`12,312` lines) in [verification/manifest.json](verification/manifest.json).

<p align="center">
  <a href="paper/figures/vmvt-degree-regimes.svg">
    <img src="paper/figures/vmvt-degree-regimes.svg" alt="Uniform degree windows and simultaneous high-Taylor bilinear saving" width="760">
  </a>
</p>

<p align="center">
  <a href="paper/figures/two-resolution-words.svg">
    <img src="paper/figures/two-resolution-words.svg" alt="Sharp O(N^-1/2) discrepancy scale and two-resolution word dichotomy" width="760">
  </a>
</p>

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                             # 32-page Palatino LaTeX manuscript
│   ├── main.pdf                             # Compiled PDF edition
│   ├── main.md                              # Synchronized GitHub Markdown edition
│   ├── main.html                            # Interactive bilingual (EN / 中文) KaTeX reader
│   ├── refs.bib                             # Crossref/archive-verified BibTeX database (48 entries)
│   └── figures/
│       ├── vmvt-degree-regimes.svg          # Synchronized vector Figure 1
│       └── two-resolution-words.svg         # Synchronized vector Figure 2
├── lean/
│   ├── Main.lean                            # Top-level axiom audit (69 exports)
│   ├── ChebyshevPrimes.lean                 # Elementary Chebyshev prime supply & Dirichlet separation
│   ├── UniformVMVT.lean                     # Uniform-in-degree VMVT & polynomial Weyl bound
│   └── MultiBaseDiscrepancy.lean            # Self-contained ETK, CLT, dyadic chaining, word laws
├── verification/
│   ├── manifest.json                        # Cold build + replay hashes and axiom map
│   ├── axioms.log                           # Recorded #print axioms transcript (69 declarations)
│   ├── build.log                            # Cold build log
│   └── replay.log                           # Kernel replay transcript (4 modules)
├── scripts/
│   ├── export_paper.py                      # Deterministic SVG / Markdown / HTML generator & checker
│   ├── paper_zh.py                          # Chinese translation table for HTML export (331 prose entries)
│   ├── check_release.py                     # Hash, replay, and axiom log verifier
│   └── verify.py                            # Cold Lean 4.36.0 rebuild and kernel replay harness
└── docs/
    ├── README.md                            # Documentation index
    ├── manuscript.md                        # Section and export overview
    ├── verification.md                      # Lean reproduction and 69-endpoint map
    └── references.md                        # Verified bibliography log (48 entries)
```

## Verification

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

See [docs/README.md](docs/README.md) for the complete documentation index.
