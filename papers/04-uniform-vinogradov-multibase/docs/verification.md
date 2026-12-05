# Verification and Formalization

This repository separates the formal Lean 4.36.0 proof artifact from the standalone mathematical exposition while maintaining automated integrity and synchronization checks for both.

## Recorded Release Integrity Checks

Without installing Lean, anyone can verify that all recorded SHA-256 hashes, kernel replay logs, axiom audits, synchronized figures, Markdown/HTML exports, citation numbering, and links match:

```sh
python3 scripts/check_release.py
python3 scripts/export_paper.py --check
```

Expect `check_release.py` to report `Checked 4 source hashes, 4 module replays, and 69 declaration records.`

## Full Lean 4.36.0 Rebuild and Kernel Replay

To rebuild all 4 local Lean modules cold (`initial_cached == 0`, `12,312` lines total) against pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [verification/manifest.json](../verification/manifest.json)) using Lean `v4.36.0` ([lean-toolchain](../lean-toolchain)):

```sh
python3 scripts/verify.py --mathlib /path/to/pinned/mathlib --out /tmp/p2_cold --jobs 3 --replay
```

## Axiom Audit and Paper-to-Lean Map

All 69 public `#print axioms` declarations in [lean/Main.lean](../lean/Main.lean) depend exclusively on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` ([verification/axioms.log](../verification/axioms.log)):

- **Section 2.1 (Chebyshev Prime Supply — `ChebyshevPrimes.lean`, 5 endpoints):** `primorial_le_four_pow`, `chebyshev_quad_primes_pow`, `chebyshev_primes_in_quad_interval`, `chebyshev_enough_primes`, `chebyshev_primes_log_lower`
- **Section 2.2 (Distance to $\mathbb{Z}$, Finite Type, Dirichlet, and High Taylor Separation — `ChebyshevPrimes.lean` & `UniformVMVT.lean`, 16 endpoints):** `distInt_triangle`, `FiniteIrrationalityType.distInt_lower`, `FiniteIrrationalityType.of_zeilberger_zudilin`, `dirichlet_approx`, `taylor_shift_identity`, `badTaylorShifts_card_le`, `taylorCoeff_abs_le`, `highIndices_card_lower`, `high_taylor_dirichlet_lower`, `norm_one_sub_eC_ge`, `geom_sum_eC_le_min`, `vinogradovJ_le`, `vinogradovJ_ge`, `multi_coordinate_saving`, `high_taylor_simultaneous_saving`, `saving_exponent_zeilberger_zudilin`
- **Section 3 (Uniform-in-Degree VMVT & Theorem 1.1 — `UniformVMVT.lean`, 21 endpoints):** `weighted_sum_pow_le`, `norm_sum_pow_le`, `sum_eC_vec_div_eq`, `shifted_powSum_card_le_box`, `shifted_powSum_card_le_interval`, `newton_identity`, `mod_prime_pow_perm_unique`, `congruence_lift_card_le`, `degenerate_tuples_card_le`, `nondeg_to_separated_pairs_le`, `vandermonde_prime_avoidance`, `vinogradov_congruencing_prime_bound`, `jNorm_congruencing_step`, `uniform_vmvt`, `bilinear_double_sum_bound`, `coord_weyl_sum_bound`, `weyl_shift_average_le`, `weylSavingConst_zeilberger_zudilin`, `uniform_poly_weyl_bound_explicit`, `uniform_poly_weyl_bound`, `uniform_poly_weyl_bound_zeilberger_zudilin`
- **Section 4 (Explicit ETK & Koksma Sharpness — `MultiBaseDiscrepancy.lean`, 4 endpoints):** `erdos_turan_koksma`, `erdos_turan_koksma_hyp`, `erdos_turan_1D`, `koksma_weyl_lower_bound`
- **Section 5 (Base Transfer, CLT Moments, Fourth Moments, & Sharp Chaining — `MultiBaseDiscrepancy.lean`, 10 endpoints):** `UniformPolyWeylBound.bound_bases`, `weyl_second_moment_bound`, `expected_discrepancy_erdos_turan`, `discrepancy_in_probability_sqrt_log`, `mixed_weyl_moment_shift_bound`, `clt_moments_shift_tendsto_gaussian`, `clt_moments_tendsto_gaussian`, `joint_box_discrepancy_bound`, `arcErrShift_fourth_moment_bound`, `sharp_expected_discrepancy`
- **Section 6 (Two-Resolution Word-Frequency Laws — `MultiBaseDiscrepancy.lean`, 6 endpoints):** `fejerKernel_ge_four_div_pi_sq`, `pairwise_distinct_digits_bound`, `pairwise_distinct_digits_superpoly`, `exact_word_law_tv_distance`, `expected_k_dim_orbit_discrepancy`, `simultaneous_coarse_bin_normality`
- **Unconditional `FiniteIrrationalityType` Instantiations (Theorems 1.1–1.3 — `MultiBaseDiscrepancy.lean`, 7 endpoints):** `UniformPolyWeylBound.of_finiteIrrationalityType`, `UniformPolyWeylBound.of_zeilberger_zudilin`, `discrepancy_in_probability_of_finite_type`, `clt_moments_of_finite_type`, `sharp_expected_discrepancy_of_finite_type`, `pairwise_distinct_digits_of_finite_type`, `simultaneous_coarse_bin_normality_of_finite_type`

## External Mathematical Inputs and Paper-Level Deductions

Every analytic, arithmetic, and combinatorial theorem in Sections 2–6 is proved unconditionally from `FiniteIrrationalityType` inside Lean 4.36.0. Three classical external inputs and paper-level deductions complete the concrete applications without entering the Lean axiom audit:

1. **Finite-type arithmetic inputs:** Zeilberger and Zudilin's irrationality measure $\mu(\pi) < 7.103206 < 7.11$ (or Mahler's $\mu(\pi) \le 42$, Salikhov's $\mu(\pi) < 7.6064$, or $\mu(\pi) = 2$), together with the finite-denominator minimum argument in Section 1, supplying `FiniteIrrationalityType` for $\pi$; and analogous external finite-type bounds for real algebraic irrationals and rational logarithms $\log r$ ($r \ne 1$).
2. **Method of moments and Cramér–Wold:** Carleman moment determinacy, Billingsley (*Probability and Measure*, 3rd ed., Theorem 30.2), and the Cramér–Wold device upgrading the formally verified convergence of all mixed moments ($\to \delta_{u,v} u!$) to two-dimensional weak convergence in distribution to the standard circularly symmetric complex Gaussian in Theorem 1.2(2).
3. **Uniform integrability and Koksma lower bound:** Uniform integrability from bounded second moments together with the formally verified Koksma inequality (`koksma_weyl_lower_bound`) yielding the numerical $\liminf$ lower bound $(4\sqrt{\pi})^{-1}$ in Theorem 1.2(3).
