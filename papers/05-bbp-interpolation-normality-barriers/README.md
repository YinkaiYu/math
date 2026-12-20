<div align="center">

<h1>Can BBP equidistribution force normality?</h1>

<p><strong>Yin-Kai Yu</strong> &middot; Institute of Physics, Chinese Academy of Sciences</p>

<p>
  <a href="paper/main.html"><img src="https://img.shields.io/badge/Web%20Reader-HTML-1b365d?style=flat-square" alt="Web Reader"></a>
  <a href="#follow-up-work--impact"><img src="https://img.shields.io/badge/Cited%20by-1%20independent%20preprint-0f766e?style=flat-square" alt="Cited by 1 independent preprint"></a>
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/Manuscript-PDF%20(37%20pp.)-7a1f3d?style=flat-square" alt="PDF Manuscript"></a>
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

We establish the complete multi-scale modulo $p$ Chinese remainder reciprocity law for the Euler--Beta partial sums of $\pi$ and unconditional cross-base prime-component equidistribution, pinpoint exact intact-product barriers in BBP, Euler--Beta, Gauss disk, AGM, and Mahler channels, and prove via a self-contained $(c, \beta)$-potential game that transcendental badly approximable two-sided Ridout numbers with non-dense orbits in every integer base simultaneously have Hausdorff dimension $1$.

## Main Results

| Paper Statement | Summary | Lean Declaration (`lean/Main.lean`) |
| --- | --- | --- |
| [**Theorem 1.1**](paper/main.md#theorem-1-1) | Complete multi-scale modulo $p$ Euler--Beta CRT reciprocity across $2K+1 < p^2$: flat plateau ($0 \le d < m$), active prime-crossing partial binomial sum ($m \le d < p$), and first plateau | `BBPBarriers.eulerBeta_crt_reciprocity_flat`, `eulerBeta_crt_reciprocity_active`, `eulerBeta_crt_first_plateau` |
| [**Theorem 1.2**](paper/main.md#theorem-1-2) | All-base one-prime-deleted conditional cancellation and cross-base simultaneous $r$-tuple equidistribution on $\mathbb{T}^r$ (including $(2, 3)$ band disjointness; external Bourgain--Chang Cor. 4.5 + PNT on paper) | `BBPBarriers.crt_unit_lift_exists`, `eulerBeta_plateau_bands_disjoint`, `cross_base_band_disjoint_2_3`, `bourgain_chang_block_split`, `gram_conditional_cancellation`, `gram_partition_conditional_cancellation` |
| [**Theorem 1.3**](paper/main.md#theorem-1-3) | Odd-denominator BBP zero-relation $Z_n = 4H_n^{\mathrm{even}} = G_n - 1/(8n+7)$, moving-cutoff $R$-band ($p > 2K+1$) and all-band ($p \le 6K+1$) Euler--Beta zero-heads, and exact all-prime wall characterizing $x \in \mathbb{Z}[1/b]$ | `BBPBarriers.bbpHead_eq_even_add_odd`, `bbpZeroRel_bounds`, `bbpZeroRel_top_band_residue`, `bbpZeroRel_crt_numerator_coprime`, `eulerBetaZeroDiff_plateau_residue`, `allBandZeroHead_spec`, `allPrime_zeroHead_contradicts_irrational` |
| [**Theorem 1.4**](paper/main.md#theorem-1-4) | Simultaneous all-base dimension-one Diophantine barrier $\mathcal{B}_{\mathrm{all}}$ ($\mu=2$, $\mu_b=1$ from Ridout), deterministic omitted-word barrier $\mathcal{B}_{\mathrm{all}}^{\mathrm{unif}}(m)$ ($\dim_H \ge 1 - 1/m$), and paper-only Mahler $S$-number refinement of type at most $3$ | `BBPBarriers.allBaseBarrier_potentialWinning`, `allBaseBarrier_dimH_eq_one`, `allBaseBarrier_mem_props`, `allBaseUniformBarrier_dimH_ge`, `allBaseUniformBarrier_omits_all_words` |
| [**Proposition 1.5**](paper/main.md#proposition-1-5) | Gauss disk $D_4$ modulo $8$ congruence (formalized), integer-radius mean drift $-c_\square$ and scaled-disk / hyperbola barriers, AGM $2$-adic tower degree $2^{k+1}$ (with height upper bound $O(2^k)$) and continuous deformation onto $[3, 4]$, and hypertranscendence of $F_{\mathrm{PF}}(z)$ | `BBPBarriers.diskCount_mod_eight` (paper proofs for analytic companions in §5) |

All 74 audited declarations in [lean/Main.lean](lean/Main.lean) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), recorded in [verification/axioms.log](verification/axioms.log) and kernel-replayed from cold state across all 7 local modules in [verification/manifest.json](verification/manifest.json).

<p align="center">
  <a href="paper/figures/euler-beta-crt-bands.svg">
    <img src="paper/figures/euler-beta-crt-bands.svg" alt="Euler-Beta modulo p CRT reciprocity and disjoint prime bands" width="760">
  </a>
</p>

<p align="center">
  <a href="paper/figures/all-base-potential-barrier.svg">
    <img src="paper/figures/all-base-potential-barrier.svg" alt="Dyadic potential-game pruning and simultaneous all-base barrier" width="760">
  </a>
</p>

## Follow-Up Work & Impact

- **Linh V. H. Le**, [Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions](https://hexagonmath.org/2612.03649v2) (`hexagon:2612.03649v2`, 2026-12-20 · [DOI](https://doi.org/10.5281/zenodo.25107335) · [Lean 4 repo](https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296)) — cites Theorem 1.4 of this paper alongside [Ridout's theorem for $\pi$](https://arxiv.org/abs/2612.11441) (Theorem 1.6) in Section 1 for full-dimension all-base Diophantine normality barriers with strict entropy deficit across every integer base $b \ge 2$ (Lean 4).

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                              # 37-page Palatino LaTeX manuscript
│   ├── main.pdf                              # Compiled PDF edition
│   ├── main.md                               # Synchronized GitHub Markdown edition
│   ├── main.html                             # Interactive KaTeX web reader
│   ├── refs.bib                              # Crossref/arXiv-verified BibTeX database (53 entries)
│   └── figures/
│       ├── euler-beta-crt-bands.svg          # Synchronized vector Figure 1
│       └── all-base-potential-barrier.svg    # Synchronized vector Figure 2
├── lean/
│   ├── Main.lean                             # Top-level axiom audit (74 exports)
│   └── *.lean                                # 6 verified Lean 4.36.0 development modules (7,673 lines total)
├── verification/
│   ├── manifest.json                         # Cold build + replay hashes and axiom map
│   ├── axioms.log                            # Recorded #print axioms transcript
│   ├── build.log                             # Cold build log
│   └── replay.log                            # Kernel replay transcript (7 modules)
├── scripts/
│   ├── export_paper.py                       # Deterministic SVG / Markdown / HTML generator & checker
│   ├── paper_zh.py                           # Chinese translation table for HTML export
│   ├── check_release.py                      # Hash, replay, and axiom log verifier
│   └── verify.py                             # Cold Lean 4.36.0 rebuild and kernel replay harness
└── docs/
    ├── README.md                             # Documentation index
    ├── manuscript.md                         # Section and export overview
    ├── verification.md                       # Lean reproduction and 74-endpoint mapping
    └── references.md                         # Verified bibliography log (53 entries)
```

## Verification

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

See [docs/README.md](docs/README.md) for the complete documentation index.
