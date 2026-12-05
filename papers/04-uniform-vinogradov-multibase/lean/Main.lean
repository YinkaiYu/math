import ChebyshevPrimes
import UniformVMVT
import MultiBaseDiscrepancy

/-!
# Paper 2 Endpoint Audit

Imports every module of the Paper 2 formalization (`ChebyshevPrimes`, `UniformVMVT`,
`MultiBaseDiscrepancy`) and prints the axiom dependencies of every main theorem.
Every endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- Elementary Chebyshev prime supply
#print axioms UniformVinogradov.primorial_le_four_pow
#print axioms UniformVinogradov.chebyshev_quad_primes_pow
#print axioms UniformVinogradov.chebyshev_primes_in_quad_interval
#print axioms UniformVinogradov.chebyshev_enough_primes
#print axioms UniformVinogradov.chebyshev_primes_log_lower

-- Nearest-integer distance, finite irrationality type, Dirichlet approximation
#print axioms UniformVinogradov.distInt_triangle
#print axioms UniformVinogradov.FiniteIrrationalityType.distInt_lower
#print axioms UniformVinogradov.FiniteIrrationalityType.of_zeilberger_zudilin
#print axioms UniformVinogradov.dirichlet_approx

-- Integer Taylor coefficients and simultaneous Diophantine separation
#print axioms UniformVinogradov.taylor_shift_identity
#print axioms UniformVinogradov.badTaylorShifts_card_le
#print axioms UniformVinogradov.taylorCoeff_abs_le
#print axioms UniformVinogradov.highIndices_card_lower
#print axioms UniformVinogradov.high_taylor_dirichlet_lower

-- Additive characters, geometric sums, Vinogradov counts, and simultaneous saving
#print axioms UniformVinogradov.norm_one_sub_eC_ge
#print axioms UniformVinogradov.geom_sum_eC_le_min
#print axioms UniformVinogradov.vinogradovJ_le
#print axioms UniformVinogradov.vinogradovJ_ge
#print axioms UniformVinogradov.multi_coordinate_saving
#print axioms UniformVinogradov.high_taylor_simultaneous_saving
#print axioms UniformVinogradov.saving_exponent_zeilberger_zudilin

-- Uniform-in-degree Vinogradov Mean-Value Theorem and polynomial Weyl sum bound (Paper 2, Theorem 5)
#print axioms UniformVinogradov.weighted_sum_pow_le
#print axioms UniformVinogradov.norm_sum_pow_le
#print axioms UniformVinogradov.sum_eC_vec_div_eq
#print axioms UniformVinogradov.shifted_powSum_card_le_box
#print axioms UniformVinogradov.shifted_powSum_card_le_interval
#print axioms UniformVinogradov.newton_identity
#print axioms UniformVinogradov.mod_prime_pow_perm_unique
#print axioms UniformVinogradov.congruence_lift_card_le
#print axioms UniformVinogradov.degenerate_tuples_card_le
#print axioms UniformVinogradov.nondeg_to_separated_pairs_le
#print axioms UniformVinogradov.vandermonde_prime_avoidance
#print axioms UniformVinogradov.vinogradov_congruencing_prime_bound
#print axioms UniformVinogradov.jNorm_congruencing_step
#print axioms UniformVinogradov.uniform_vmvt
#print axioms UniformVinogradov.bilinear_double_sum_bound
#print axioms UniformVinogradov.coord_weyl_sum_bound
#print axioms UniformVinogradov.weyl_shift_average_le
#print axioms UniformVinogradov.weylSavingConst_zeilberger_zudilin
#print axioms UniformVinogradov.uniform_poly_weyl_bound_explicit
#print axioms UniformVinogradov.uniform_poly_weyl_bound
#print axioms UniformVinogradov.uniform_poly_weyl_bound_zeilberger_zudilin

-- Self-contained Erdős–Turán (1D), Erdős–Turán–Koksma–Szüsz (k-D), and Koksma sharpness
#print axioms UniformVinogradov.erdos_turan_koksma
#print axioms UniformVinogradov.erdos_turan_koksma_hyp
#print axioms UniformVinogradov.erdos_turan_1D
#print axioms UniformVinogradov.koksma_weyl_lower_bound

-- Base-ensemble discrepancy, complex Gaussian CLT moments, and sharp O(N^{-1/2}) discrepancy (Paper 2, Theorem 6)
#print axioms UniformVinogradov.UniformPolyWeylBound.bound_bases
#print axioms UniformVinogradov.weyl_second_moment_bound
#print axioms UniformVinogradov.expected_discrepancy_erdos_turan
#print axioms UniformVinogradov.discrepancy_in_probability_sqrt_log
#print axioms UniformVinogradov.mixed_weyl_moment_shift_bound
#print axioms UniformVinogradov.clt_moments_shift_tendsto_gaussian
#print axioms UniformVinogradov.clt_moments_tendsto_gaussian
#print axioms UniformVinogradov.joint_box_discrepancy_bound
#print axioms UniformVinogradov.arcErrShift_fourth_moment_bound
#print axioms UniformVinogradov.sharp_expected_discrepancy

-- Pairwise-distinct initial N digits, exact word-law TV distance, and coarse-bin word concentration (Paper 2, Theorem 7)
#print axioms UniformVinogradov.fejerKernel_ge_four_div_pi_sq
#print axioms UniformVinogradov.pairwise_distinct_digits_bound
#print axioms UniformVinogradov.pairwise_distinct_digits_superpoly
#print axioms UniformVinogradov.exact_word_law_tv_distance
#print axioms UniformVinogradov.expected_k_dim_orbit_discrepancy
#print axioms UniformVinogradov.simultaneous_coarse_bin_normality

-- Unconditional instantiations directly from FiniteIrrationalityType and Zeilberger–Zudilin
#print axioms UniformVinogradov.UniformPolyWeylBound.of_finiteIrrationalityType
#print axioms UniformVinogradov.UniformPolyWeylBound.of_zeilberger_zudilin
#print axioms UniformVinogradov.discrepancy_in_probability_of_finite_type
#print axioms UniformVinogradov.clt_moments_of_finite_type
#print axioms UniformVinogradov.sharp_expected_discrepancy_of_finite_type
#print axioms UniformVinogradov.pairwise_distinct_digits_of_finite_type
#print axioms UniformVinogradov.simultaneous_coarse_bin_normality_of_finite_type
