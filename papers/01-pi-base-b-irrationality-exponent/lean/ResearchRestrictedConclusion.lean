import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixGeometry
import ResearchRestrictedArithmetic
import ResearchRestrictedAnalysis
import ResearchRestrictedExponent
import ResearchScaledOrbit

open Filter

namespace PiNormality.RestrictedComparison

/-- For a fixed integer base, all approximations to π with exponent above one
fail at sufficiently late powers of that base. -/
theorem pi_power_denominator_lower_bound (b : ℕ) (hb : 2 ≤ b) :
    PowerDenominatorLowerBound b :=
  powerDenominatorLowerBound_of_aggregates hb
    OAI.PiExponent.AdmissibleMatrixInterpolation.globalInterpolation
    (PiNormality.RestrictedAnalysis.analyticAggregate b) (arithmeticAggregate hb)

theorem pi_power_denominator_exponent (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi = 1 :=
  PiNormality.RestrictedExponent.eq_one_of_eventual_bound (by omega) Real.pi
    (pi_power_denominator_lower_bound b hb)

theorem pi_scaled_orbit_distance {b H : ℕ} (hb : 2 ≤ b) (hH : 0 < H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b : ℝ) ^ (-(ε * n)) < |(b : ℝ) ^ n * ((H : ℝ) * Real.pi) - (p : ℝ)| :=
  PiNormality.SmoothDenominators.scaled_orbit_distance pi_power_denominator_lower_bound hb hH hε

end PiNormality.RestrictedComparison

