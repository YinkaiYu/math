<div align="center">

<h1>Ergodic Optimization and Radian Gauss Sums on Missing-Digit Cantor Sets</h1>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences</p>

<p>
  <a href="paper/main.html"><img src="https://img.shields.io/badge/Bilingual%20Reader-EN%20%2F%20%E4%B8%AD%E6%96%87-1b365d?style=flat-square" alt="Bilingual Reader"></a>
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/Manuscript-PDF%20(35%20pp.)-7a1f3d?style=flat-square" alt="PDF Manuscript"></a>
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

For every base $b \ge 3$ and every missing digit $a \in \{0, \dots, b - 1\}$, the exact strict coboundary bandwidth on the missing-digit Cantor set $\mathcal{C}_b(a)$ equals $b - 1$; for the two edge digits $a \in \{0, b - 1\}$, an explicit degree $b - 2$ polynomial certifies weak superlogarithmic drift under $b$-adic Ridout escape, while an Ahlfors-regular $\log_b 2$ invariant measure blocks degree $b - 3$ for every digit. For the radian Gauss kernel $f_q(x) = 2\sum_{k \ge 1} e^{-\pi^2 \lambda k^2} \cos(2\pi k^2 x)$ ($q = e^{-\pi^2\lambda}$), the middle-thirds pair $(3, 1)$ is the unique pair $(b, a)$ across all bases $b \ge 3$ admitting a positive single-frequency threshold for some $q \in (0, 1)$ (whereas every other pair $(b, a) \ne (3, 1)$ has strictly negative threshold for all $q \in (0, 1)$), and for every fixed $q \in [0.718, 0.724]$ (including $\lambda = 1/30$) the uniform measure on $\mathcal{O}_{0022}$ uniquely minimizes $f_q$ on $\mathcal{C}_3(1)$.

## Main Results

| Paper Statement | Summary | Lean Declaration (`lean/Main.lean`) |
| --- | --- | --- |
| [**Theorem 1.1**](paper/main.md#theorem-1-1) | Exact strict coboundary bandwidth $b - 1$ for all digits (Fejér–cosine certificate vs. shifted grid $\Gamma_a$), edge-digit weak superlogarithmic bandwidth $b - 2$ ($a \in \{0, b - 1\}$), and Ahlfors-regular $\log_b 2$ two-sided Ridout obstruction at $b - 3$ for all digits | `CantorGauss.strict_bandwidth_lower_bound`, `strict_bandwidth_upper_bound`, `coboundary_digit_count_dichotomy`, `edge_digit_weak_poly_nonneg`, `edge_digit_weak_poly_vanish_grid` |
| [**Theorem 1.2**](paper/main.md#theorem-1-2) | Exact two-saddle $\{1, 2\}$ optimum $1/6$ ($2/5$ raw, $7/5$ uncentered) via $\mathcal{O}_{02}$ and $\mathcal{O}_{0022}$ ($A_{12} \ge 593/320$), and certified fixed $q$ Gaussian optimum $B(q)$ uniquely attained by the uniform measure on $\mathcal{O}_{0022}$ for every $q \in [0.718, 0.724]$ ($\lambda \in [0.03273, 0.03356]$, including $\lambda = 1/30$; enclosing the numerical stationary point $q_* \approx 0.721130$) | `CantorGauss.twoSaddleNorm_lower_bound`, `twoSaddleNorm_upper_bound`, `gaussian_cantor_lower_bound_certified`, `gaussian_cantor_lower_bound_lambda`, `gaussian_cantor_lower_bound_one_div_30`, `gaussian_period4_birkhoff_lower` |
| [**Theorem 1.3**](paper/main.md#theorem-1-3) | Kernel optimization on $\mathcal{C}_3(1)$ across Wiener ($\ell^1$), $L^2(\mathbb{T})$, and $L^1(\mathbb{R})$ normalizations: pure Cantor–Lebesgue Fourier ceiling $\lvert\widehat{\mu_{\mathrm{Cantor}}}(1)\rvert \in (0.3713, 0.3717)$ (improvable to $< 0.368$ via mixed measures), three-saddle $\{1, 2, 5\}$ beats $1/6$ ($\ge 0.179$), unbounded $L^2(\mathbb{T})$ stacking SNR $\sqrt{J/13}$ ($J \ge 14$ threshold), and unbounded $L^1(\mathbb{R})$ squeezing $2/(17\delta)$ | `CantorGauss.threeSaddle_coboundary_ge`, `threeSaddle_beats_one_sixth`, `cantorFourierMod_one_gt`, `cantorFourierMod_one_lt`, `l1_cantor_ceiling_finite`, `stackedTwoSaddle_snr_unbounded`, `squeezedKernel_l1_ratio_unbounded` |
| [**Theorem 1.4**](paper/main.md#theorem-1-4) | All-base uniqueness of $(b, a) = (3, 1)$ for single-frequency radian Gauss positivity for some $q \in (0, 1)$ (strictly negative for all $q \in (0, 1)$ whenever $(b, a) \ne (3, 1)$); prime $b - 1$ edge obstruction; certified base $4$ bandwidth $2$ full-Gaussian lift ($\ge \frac{1}{5}\cdot 10^{-9}$ at $q = 1/10$) for interior digits $a \in \{1, 2\}$; universal all-base $1/(b - 1)$ Wiener ceiling | `CantorGauss.allBase_radianGauss_threshold_neg`, `prime_edge_bandwidth_obstruction`, `base4_bandwidth2_lift_a1`, `base4_bandwidth2_lift_a2`, `wiener_ceiling_all_bases` |
| [**Theorem 1.5**](paper/main.md#theorem-1-5) | Companion Archimedean obstructions: one-step $\Gamma_\theta$ horocycle collapse ($\le \lfloor 1/(2y)\rfloor + 1$ steps; $\le 5$ subsequent steps at $\lambda = 1/30$ after modulo $2$ centering), self-contained smooth-chirp transport and real phase-continuity obstruction via Lemma 2.3, and Breuer–Simon strong natural boundary on $\lvert z\rvert = 1$ at $\lambda = 1/10$ for every $b \ge 2$ and every integer $h \in \mathbb{Z}_{\ge 1}$ (more generally every real $h > 0$ with $h\pi \notin \mathbb{Q}$) | Paper-only analytic obstructions (§6; self-contained via Lemma 2.3) |

All 72 audited declarations in [lean/Main.lean](lean/Main.lean) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), recorded in [verification/axioms.log](verification/axioms.log) and kernel-replayed from cold state across all 5 local modules in [verification/manifest.json](verification/manifest.json).

<p align="center">
  <a href="paper/figures/cantor-coboundary-threshold.svg">
    <img src="paper/figures/cantor-coboundary-threshold.svg" alt="Shifted grid Gamma_1 and strict versus edge weak coboundary bandwidths" width="760">
  </a>
</p>

<p align="center">
  <a href="paper/figures/two-saddle-gaussian.svg">
    <img src="paper/figures/two-saddle-gaussian.svg" alt="Wiener-normalized threshold balance and certified nonnegativity factorization" width="760">
  </a>
</p>

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                                 # 35-page Palatino LaTeX manuscript (Sections 1–6 + Appendix A)
│   ├── main.pdf                                 # Compiled PDF edition
│   ├── main.md                                  # Synchronized GitHub Markdown edition
│   ├── main.html                                # Interactive bilingual (EN / 中文) KaTeX reader
│   ├── refs.bib                                 # Crossref-verified BibTeX database (40 entries)
│   └── figures/
│       ├── cantor-coboundary-threshold.svg      # Synchronized vector Figure 1
│       └── two-saddle-gaussian.svg              # Synchronized vector Figure 2
├── lean/
│   ├── Main.lean                                # Top-level axiom audit (72 exports)
│   ├── CoboundaryBandwidth.lean                 # Exact strict/weak bandwidths & Bernstein/Fourier bounds
│   ├── GaussianOptimum.lean                     # Certified fixed-q Gaussian & two-saddle optima on C_3(1)
│   ├── TwoSaddleAndNorms.lean                   # Three-saddle improvement & Wiener / L^2 / L^1 classification
│   └── AllBaseUniqueness.lean                   # All-base uniqueness of (3,1), base-4 lift, universal ceiling
├── verification/
│   ├── manifest.json                            # Cold build + replay hashes and axiom map
│   ├── axioms.log                               # Recorded #print axioms transcript
│   ├── build.log                                # Cold build log
│   ├── replay.log                               # Kernel replay transcript (5 modules)
│   └── inherited-modules.txt                    # Inherited module boundary record (empty; standalone)
├── scripts/
│   ├── export_paper.py                          # Deterministic SVG / Markdown / HTML generator & checker
│   ├── paper_zh.py                              # Chinese translation table for HTML export
│   ├── check_release.py                         # Hash, replay, and axiom log verifier
│   └── verify.py                                # Cold Lean 4.36.0 rebuild and kernel replay harness
└── docs/
    ├── README.md                                # Documentation index
    ├── manuscript.md                            # Section, appendix, and export overview
    ├── verification.md                          # Lean reproduction and endpoint mapping
    └── references.md                            # Verified bibliography log (40 entries)
```

## Verification

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

See [docs/README.md](docs/README.md) for the complete documentation index.
