import OAI.NumberTheory.PiExponent.LocalAlgebra.Dimension
import OAI.NumberTheory.PiExponent.Approximation.Parameters

open Filter OAI.PiExponent
namespace PiNormality.Ridout

/-- The vertical scale required to bound the extra numerator labels by the
same collision estimate as the denominator labels. -/
def NumDimensionMargin {s : ℝ} (P : Parameters s) (m : ℕ) : Prop :=
  2 ≤ dimensionV P.theta P.B P.C m

theorem eventually_NumDimensionMargin {s : ℝ} (P : Parameters s) :
    ∀ᶠ m : ℕ in atTop, NumDimensionMargin P m := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt P.one_lt_C).eventually_ge_atTop 2,
      (tendsto_pow_atTop_atTop_of_one_lt P.one_lt_C_theta_div_B).eventually_ge_atTop 2] with m hc hg
  exact hg.trans (dimensionV_geometric_lower P.theta P.B P.C P.theta_pos P.B_pos m hc)

end PiNormality.Ridout
