import TwoSidedConclusion
import UnreducedRidout
import ResearchPiConvergents

open Filter
open scoped Topology
namespace PiNormality.Ridout

/-- Two-sided finite-prime approximation for π at every sufficiently large
denominator, including all nonreduced presentations with nonzero numerator. -/
theorem pi_two_sided_ridout (P D : Finset ℕ)
    (hP : ∀ l ∈ P, Nat.Prime l) (hD : ∀ l ∈ D, Nat.Prime l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p ≠ 0 →
      (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) < |Real.pi-(p:ℝ)/q| :=
  all_fractions_of_reduced irrational_pi hε P D (pi_two_sided_reduced P D hP hD hε)

/-- In the actual reduced convergents to π the product of any two fixed
prime parts is subpolynomial in the denominator. -/
theorem pi_convergent_subpower (P D : Finset ℕ)
    (hP : ∀ l ∈ P, Nat.Prime l) (hD : ∀ l ∈ D, Nat.Prime l) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop, let r := Real.pi.convergent k
      (primePart P r.num.natAbs:ℝ)*(primePart D r.den:ℝ) < (r.den:ℝ)^ε := by
  have hev := (Convergents.den_tendsto irrational_pi).eventually (pi_two_sided_reduced P D hP hD hε)
  filter_upwards [hev] with k hk
  let r := Real.pi.convergent k
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have h := (hk r.num r.reduced).trans_le (Convergents.error_le irrational_pi k)
  change _ < (r.den:ℝ)^ε
  apply (lt_of_mul_lt_mul_right (a := (r.den:ℝ)^(-(2+ε))) _ (Real.rpow_nonneg hp.le _))
  rw [← Real.rpow_add hp, show ε + -(2+ε) = -(2:ℝ) by ring]
  exact h

/-- The fraction of the logarithmic denominator height supplied by any fixed
set of places, counting both numerator and denominator, tends to zero. -/
theorem pi_convergent_prime_log_ratio (P D : Finset ℕ)
    (hP : ∀ l ∈ P, Nat.Prime l) (hD : ∀ l ∈ D, Nat.Prime l) :
    Tendsto (fun k => let r := Real.pi.convergent k
      Real.log ((primePart P r.num.natAbs:ℝ)*(primePart D r.den:ℝ))/Real.log r.den) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [pi_convergent_subpower P D hP hD hε,
    (Convergents.den_tendsto irrational_pi).eventually_ge_atTop 2] with k hk hq
  let r := Real.pi.convergent k
  have h1 : 1<(r.den:ℝ) := by exact_mod_cast hq
  have hlog := Real.log_pos h1
  have hparts (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) (n : ℕ) : 1 ≤ (primePart S n:ℝ) := by
    have hpos : 0 < primePart S n := Finset.prod_pos fun l hl => pow_pos (hS l hl).pos _
    exact_mod_cast hpos
  have H := one_le_mul_of_one_le_of_one_le (hparts P hP r.num.natAbs) (hparts D hD r.den)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Real.log_nonneg H) hlog.le)]
  apply (div_lt_iff₀ hlog).mpr
  have hlt := Real.log_lt_log (zero_lt_one.trans_le H) hk
  rwa [Real.log_rpow (zero_lt_one.trans h1)] at hlt

end PiNormality.Ridout
