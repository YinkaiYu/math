import RidoutApplications
import DigitSemantics
import KempnerSeparation
import OrbitJoint

open Filter
open scoped BigOperators

/-- The main statement expanded against Mathlib's π, factorization and real exponentiation. -/
theorem pi_prime_parts_expanded (P D : Finset ℕ) (hP : ∀ l ∈ P, l.Prime)
    (hD : ∀ l ∈ D, l.Prime) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ p : ℤ, p ≠ 0 →
      ((∏ l ∈ P, l ^ p.natAbs.factorization l : ℕ) : ℝ) *
      ((∏ l ∈ D, l ^ q.factorization l : ℕ) : ℝ) * (q : ℝ) ^ (-(2+ε)) <
      |_root_.Real.pi - (p : ℝ)/q| :=
  eventually_atTop.mp (PiNormality.Ridout.pi_two_sided_ridout P D hP hD he)

#print axioms pi_prime_parts_expanded
#print axioms PiNormality.Ridout.pi_two_sided_ridout
#print axioms PiNormality.Ridout.pi_two_sided_reduced
#print axioms PiNormality.Ridout.pi_one_sided_ridout
#print axioms PiNormality.Ridout.pi_large_smooth_part
#print axioms PiNormality.Ridout.pi_convergent_subpower
#print axioms PiNormality.Ridout.pi_convergent_prime_log_ratio
#print axioms PiNormality.MixedComparison.cofinal_full_rank
#print axioms PiNormality.Ridout.normalized_bilateral_minor
#print axioms PiBlocks.fifteen_certificate
#print axioms PiBlocks.pi_fifteen
#print axioms PiBlocks.pi_initial_two
#print axioms PiBlocks.pi_complexity_two
#print axioms PiBlocks.digit_eq_mathlib
#print axioms PiBlocks.pi_variable_period
#print axioms PiBlocks.pi_template_window
#print axioms PiBlocks.pi_uniform_hamming
#print axioms PiBlocks.pi_uniform_substitution_hamming
#print axioms PiOrbitPacking.ae_all
#print axioms PiBlocks.sparse_power_complexity
#print axioms PiBlocks.Kempner.ofDigits_word_eq
#print axioms PiBlocks.Kempner.number_digits
#print axioms PiBlocks.Kempner.eventually_firstRepeat_number
#print axioms PiBlocks.Kempner.number_complexity_bound
#print axioms PiOrbitPacking.grid_pair_bound
#print axioms PiOrbitPacking.thinPacking_of_slices
#print axioms PiOrbitConstruction.mission_cuts
#print axioms PiOrbitConstruction.mission_thin_packing
#print axioms PiOrbitConstruction.mission_ae_bilateral
#print axioms PiOrbitPacking.UniformGridTree.singleton_zero
#print axioms PiOrbitDynamics.periodic_cylinder_density
#print axioms PiOrbitDynamics.stationary_of_empirical_weak
#print axioms PiOrbitConstruction.ae_mission_stationary_cylinders
#print axioms PiOrbitConstruction.ae_mission_all_weak_limits
#print axioms PiOrbitConstruction.ae_mission_extreme_digits
#print axioms PiOrbitConstruction.ae_joint
#print axioms PiOrbitConstruction.exists_joint_outside_countable
