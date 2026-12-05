import MixedEndpoint
import MixedGeometry

open Filter
namespace PiNormality.Ridout

/-- The one-sided, finite-prime Ridout inequality for π, for all integer
numerators and all sufficiently large denominators, including unreduced fractions. -/
theorem pi_one_sided_ridout (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (primePart S q : ℝ) * (q : ℝ)^(-(2+ε)) < |Real.pi - (p : ℝ)/q| :=
  MixedComparison.denominator_bound_of_interpolation MixedComparison.cofinal_full_rank S hS hε

/-- If a denominator has a smooth divisor of relative logarithmic size at least
θ, its approximation exponent is bounded by 2 − θ. The bound is uniform in q and p. -/
theorem pi_large_smooth_part (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ)^θ ≤ (primePart S q : ℝ) →
      ∀ p : ℤ, (q : ℝ)^(-(2-θ+ε)) < |Real.pi - (p : ℝ)/q| := by
  filter_upwards [pi_one_sided_ridout S hS hε, eventually_ge_atTop (1 : ℕ)] with q hq hq1
  intro hpart p
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  calc
    (q : ℝ)^(-(2-θ+ε)) = (q : ℝ)^θ * (q : ℝ)^(-(2+ε)) := by
      rw [← Real.rpow_add hq0]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpart (Real.rpow_nonneg hq0.le _)
    _ < _ := hq p

end PiNormality.Ridout
