import CoboundaryBandwidth
import GaussianOptimum
import TwoSaddleAndNorms
import AllBaseUniqueness

/-!
# Main Endpoint Registry: Ergodic Optimization on Missing-Digit Cantor Sets

This entry-point module imports all four Paper 4 development modules (`CoboundaryBandwidth`,
`GaussianOptimum`, `TwoSaddleAndNorms`, `AllBaseUniqueness`) and audits every exported main
theorem against Lean's core axioms `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms CantorGauss.coboundary_telescope
#print axioms CantorGauss.coboundary_digit_count_dichotomy
#print axioms CantorGauss.degree_reduction_coboundary
#print axioms CantorGauss.strict_bandwidth_lower_bound
#print axioms CantorGauss.strict_bandwidth_upper_bound
#print axioms CantorGauss.bernoulli_cantor_fourier_bound
#print axioms CantorGauss.edge_digit_weak_poly_nonneg
#print axioms CantorGauss.edge_digit_weak_poly_vanish_grid

#print axioms CantorGauss.intPoly_ge_of_bernstein
#print axioms CantorGauss.intPoly_abs_le_of_bernstein
#print axioms CantorGauss.intPoly_ge_eight_panels
#print axioms CantorGauss.gaussianQ_gaussianLambda
#print axioms CantorGauss.gaussianLambda_gaussianQ
#print axioms CantorGauss.gaussianQ_mem_certified_of_lambda
#print axioms CantorGauss.lambda_mem_outer_of_gaussianQ_mem_certified
#print axioms CantorGauss.gaussianQ_one_div_30_mem_certified
#print axioms CantorGauss.twoSaddleCenteredRaw_eq_scale
#print axioms CantorGauss.twoSaddleNorm_period2_avg
#print axioms CantorGauss.twoSaddleNorm_period4_avg
#print axioms CantorGauss.twoSaddleNorm_upper_bound
#print axioms CantorGauss.twoSaddle_coboundary_identity
#print axioms CantorGauss.twoSaddleNorm_lower_bound
#print axioms CantorGauss.twoSaddleCenteredRaw_lower_bound
#print axioms CantorGauss.twoSaddleCenteredRaw_period2_avg
#print axioms CantorGauss.twoSaddleCenteredRaw_period4_avg
#print axioms CantorGauss.twoSaddleUncentered_lower_bound
#print axioms CantorGauss.twoSaddleUncentered_period2_avg
#print axioms CantorGauss.twoSaddleUncentered_period4_avg
#print axioms CantorGauss.period4_cos_avg
#print axioms CantorGauss.gaussObs_period4_avg
#print axioms CantorGauss.gaussian_cantor_lower_bound_certified
#print axioms CantorGauss.gaussian_cantor_lower_bound_lambda
#print axioms CantorGauss.gaussian_cantor_lower_bound_one_div_30
#print axioms CantorGauss.gaussian_period4_birkhoff_lower

#print axioms CantorGauss.twoSaddle_orbit02_avg
#print axioms CantorGauss.twoSaddle_orbit0022_avg
#print axioms CantorGauss.twoSaddle_upper_bound
#print axioms CantorGauss.twoSaddle_coboundary_ge
#print axioms CantorGauss.twoSaddleRaw_coboundary_ge
#print axioms CantorGauss.twoSaddleThetaPhi_coboundary_ge
#print axioms CantorGauss.twoSaddle_birkhoff_ge
#print axioms CantorGauss.threeSaddle_coboundary_ge
#print axioms CantorGauss.threeSaddle_beats_one_sixth
#print axioms CantorGauss.cantorFourierMod_one_gt
#print axioms CantorGauss.cantorFourierMod_one_lt
#print axioms CantorGauss.cantorFourierMod_sq_le_one
#print axioms CantorGauss.l1_cantor_ceiling_finite
#print axioms CantorGauss.stackedTwoSaddle_coboundary_ge
#print axioms CantorGauss.stackedTwoSaddle_l2_sq
#print axioms CantorGauss.stackedTwoSaddle_snr
#print axioms CantorGauss.stackedTwoSaddle_snr_unbounded
#print axioms CantorGauss.stackedTwoSaddle_unsigned_l2_gate1
#print axioms CantorGauss.squeezedKernel_saddle_values
#print axioms CantorGauss.squeezedKernel_l1_norm
#print axioms CantorGauss.squeezedKernel_l1_ratio_unbounded

#print axioms CantorGauss.radianGauss_primeOrbitAvg_neg
#print axioms CantorGauss.radianGauss_two_fifths_neg
#print axioms CantorGauss.radianGauss_three_fifths_neg
#print axioms CantorGauss.primorial_gt_cube
#print axioms CantorGauss.exists_odd_prime_lt_not_dvd
#print axioms CantorGauss.odd_prime_avoids_middle
#print axioms CantorGauss.two_primes_disjoint_digits
#print axioms CantorGauss.even_base_ge_eight_witness
#print axioms CantorGauss.allBase_radianGauss_threshold_neg
#print axioms CantorGauss.prime_edge_bandwidth_obstruction
#print axioms CantorGauss.base4U_ge_half
#print axioms CantorGauss.base4_weak_coboundary_identity
#print axioms CantorGauss.base4_bandwidth2_lift_a1
#print axioms CantorGauss.base4_bandwidth2_lift_a2
#print axioms CantorGauss.norm_sum_missing_digit_roots
#print axioms CantorGauss.baseBPerAvg_exp_eventually_le
#print axioms CantorGauss.wiener_ceiling_all_bases
