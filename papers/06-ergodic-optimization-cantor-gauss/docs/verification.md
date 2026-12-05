# Verification and Formalization

This repository separates the formal Lean 4.36.0 proof artifact from the standalone mathematical exposition while maintaining automated cross-checks for both.

## Recorded Release Integrity Checks

Without installing Lean, anyone can verify that all recorded hashes, replay summaries, axiom logs, paper exports, and links match:

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

Expect `check_release.py` to report `Checked 5 source hashes, 5 module replays, and 72 declaration records.`

## Full Lean 4.36.0 Rebuild and Kernel Replay

To rebuild all 5 Lean modules cold (`initial_cached == 0`) against pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [verification/manifest.json](../verification/manifest.json)) using Lean `v4.36.0` ([lean-toolchain](../lean-toolchain)):

```sh
python3 scripts/verify.py --mathlib /path/to/pinned/mathlib --out /tmp/p4_cold --jobs 3 --replay
```

## Axiom Audit and Paper-to-Lean Map

All 72 public `#print axioms` declarations in [lean/Main.lean](../lean/Main.lean) depend exclusively on `[propext, Classical.choice, Quot.sound]` ([verification/axioms.log](../verification/axioms.log)), with zero `sorry`, zero `native_decide`, and zero custom axioms:

- **Section 2 & Theorem 1.1 (`CoboundaryBandwidth.lean`, 8 declarations):**
  `coboundary_telescope`, `coboundary_digit_count_dichotomy`, `degree_reduction_coboundary`, `strict_bandwidth_lower_bound`, `strict_bandwidth_upper_bound`, `bernoulli_cantor_fourier_bound`, `edge_digit_weak_poly_nonneg`, `edge_digit_weak_poly_vanish_grid`. *(The superlogarithmic drift under $b$-adic Ridout escape, Lemma 2.3 on Ahlfors-regular two-sided Ridout measures, and the degree $b - 3$ Ahlfors-regular obstruction are proved on paper in §2.3.)*
- **Section 3 & Theorem 1.2 (`GaussianOptimum.lean`, 26 declarations):**
  `intPoly_ge_of_bernstein`, `intPoly_abs_le_of_bernstein`, `intPoly_ge_eight_panels`, `gaussianQ_gaussianLambda`, `gaussianLambda_gaussianQ`, `gaussianQ_mem_certified_of_lambda`, `lambda_mem_outer_of_gaussianQ_mem_certified`, `gaussianQ_one_div_30_mem_certified`, `twoSaddleCenteredRaw_eq_scale`, `twoSaddleNorm_period2_avg`, `twoSaddleNorm_period4_avg`, `twoSaddleNorm_upper_bound`, `twoSaddle_coboundary_identity`, `twoSaddleNorm_lower_bound`, `twoSaddleCenteredRaw_lower_bound`, `twoSaddleCenteredRaw_period2_avg`, `twoSaddleCenteredRaw_period4_avg`, `twoSaddleUncentered_lower_bound`, `twoSaddleUncentered_period2_avg`, `twoSaddleUncentered_period4_avg`, `period4_cos_avg`, `gaussObs_period4_avg`, `gaussian_cantor_lower_bound_certified`, `gaussian_cantor_lower_bound_lambda`, `gaussian_cantor_lower_bound_one_div_30`, `gaussian_period4_birkhoff_lower`. *(These match the exact polynomials and panel splits documented in Appendix A: Lean's eight-panel certificate proves $A_{12}(u) \ge 1$ while Appendix A's sharp evaluation of the same coefficients gives $593/320$; uniqueness of the uniform minimizing measure $\mu_{\mathcal{O}_{0022}}$ follows by integration on paper, and the parameter peaks $q_*$ and $q_{\mathrm{tr}}$ are numerical observations.)*
- **Section 4 & Theorem 1.3 (`TwoSaddleAndNorms.lean`, 21 declarations):**
  `twoSaddle_orbit02_avg`, `twoSaddle_orbit0022_avg`, `twoSaddle_upper_bound`, `twoSaddle_coboundary_ge`, `twoSaddleRaw_coboundary_ge`, `twoSaddleThetaPhi_coboundary_ge`, `twoSaddle_birkhoff_ge`, `threeSaddle_coboundary_ge`, `threeSaddle_beats_one_sixth`, `cantorFourierMod_one_gt`, `cantorFourierMod_one_lt`, `cantorFourierMod_sq_le_one`, `l1_cantor_ceiling_finite`, `stackedTwoSaddle_coboundary_ge`, `stackedTwoSaddle_l2_sq`, `stackedTwoSaddle_snr`, `stackedTwoSaddle_snr_unbounded`, `stackedTwoSaddle_unsigned_l2_gate1`, `squeezedKernel_saddle_values`, `squeezedKernel_l1_norm`, `squeezedKernel_l1_ratio_unbounded`. *(The declaration `l1_cantor_ceiling_finite` proves the unconditional weak inequality in Theorem 1.3(1); the mixed-measure improvement $< 0.368$ in §4.2 is proved on paper.)*
- **Section 5 & Theorem 1.4 (`AllBaseUniqueness.lean`, 17 declarations):**
  `radianGauss_primeOrbitAvg_neg`, `radianGauss_two_fifths_neg`, `radianGauss_three_fifths_neg`, `primorial_gt_cube`, `exists_odd_prime_lt_not_dvd`, `odd_prime_avoids_middle`, `two_primes_disjoint_digits`, `even_base_ge_eight_witness`, `allBase_radianGauss_threshold_neg`, `prime_edge_bandwidth_obstruction`, `base4U_ge_half`, `base4_weak_coboundary_identity`, `base4_bandwidth2_lift_a1`, `base4_bandwidth2_lift_a2`, `norm_sum_missing_digit_roots`, `baseBPerAvg_exp_eventually_le`, `wiener_ceiling_all_bases`. *(Includes the exact Weierstrass intervals and Lipschitz bound $84\lvert s\rvert$ of §5.3.)*
- **Section 6 & Theorem 1.5 (Paper-Only Companion Obstructions):**
  One-step $\Gamma_\theta$ horocycle collapse (with exact step bound $K(\tau) \le \lfloor 1/(2y)\rfloor + 1$, at most $5$ subsequent steps at $\lambda = 1/30$ after modulo $2$ centering), self-contained smooth-chirp transport and real phase-continuity obstruction (deduced from Lemma 2.3 on affine copies of $\mu_{\mathrm{Cantor}}$), and the Breuer–Simon strong natural boundary on $\lvert z\rvert = 1$ at $\lambda = 1/10$ for every integer base $b \ge 2$ and every integer $h \in \mathbb{Z}_{\ge 1}$ (more generally every real $h > 0$ with $h\pi \notin \mathbb{Q}$) are proved completely on paper in §6 and have no Lean endpoints.
