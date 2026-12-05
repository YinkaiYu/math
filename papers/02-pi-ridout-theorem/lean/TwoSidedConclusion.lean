import TwoSidedEndpoint
import MixedGeometry

open Filter
namespace PiNormality.Ridout

/-- π satisfies the two-sided prime-part bound for every pair of finite sets
of primes and all sufficiently large reduced denominators. -/
theorem pi_two_sided_reduced (P D : Finset ℕ) (hP : ∀ l∈P, Nat.Prime l)
    (hD : ∀ l∈D, Nat.Prime l) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p.natAbs.Coprime q →
      (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) < |Real.pi-(p:ℝ)/q| :=
  two_sided_of_interpolation MixedComparison.cofinal_full_rank P D hP hD hε

end PiNormality.Ridout
