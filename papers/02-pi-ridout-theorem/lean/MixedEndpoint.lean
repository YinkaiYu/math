import MixedArithmetic
import MixedProfile
import MixedMargin

open Filter OAI OAI.PiExponent PiNormality.MixedParameters
open scoped Topology
namespace PiNormality.MixedComparison

/-- Counterexamples to the proposed inequality force the surjective π determinant
to violate its arithmetic and analytic bounds. -/
theorem denominator_bound_of_interpolation
    (geometry : ∀ {b : Profile} {ν : ℝ} (d : FixedData b ν) (L : ℝ),
      ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin)
    (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (Ridout.primePart S q : ℝ) * (q : ℝ) ^ (-(2+ε)) < |Real.pi - (p : ℝ) / q| := by
  classical
  by_contra hf
  have bad : ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, |Real.pi - (p : ℝ) / q| ≤
      (Ridout.primePart S q : ℝ) * (q : ℝ) ^ (-(2+ε)) := by
    rw [eventually_atTop] at hf
    push Not at hf
    exact hf
  obtain ⟨t, ht, ht1, hseq⟩ := Ridout.counterexample_profile hε S hS bad
  let s := 2 + ε / 2
  let ν := s - ∑ l ∈ S, t l
  have hν : 1 < ν := by dsimp [ν,s]; linarith
  obtain ⟨P⟩ := exists_parameters s (by dsimp [s]; linarith)
  let a := (P.A : ℝ) * (1 - P.eta)
  have ha : 0 ≤ a := mul_nonneg P.A_pos.le (sub_nonneg.mpr P.eta_lt_one.le)
  have ha1 : a ≤ 1 :=
    (mul_le_of_le_one_right P.A_pos.le (by linarith only [P.eta_pos])).trans P.A_lt_one.le
  obtain ⟨δ, hδ, hg, hU⟩ := Ridout.profile_margin S t s a P.theta ht1
    ha ha1 P.theta_pos.le P.theta_lt_one.le P.gap_pos
  let lo := fun l => max 0 (t l - δ)
  let hi := fun l => t l + δ
  let b := denominatorProfile S lo hi
  have hL0 (l : ℕ) (_ : l ∈ S) : 0 ≤ lo l := le_max_left _ _
  have hU0 : 0 ≤ b.upper := Finset.sum_nonneg (fun l hl => add_nonneg (ht l hl) hδ.le)
  have hgap : 0 < (ν + b.lower) * ((P.A : ℝ) * (1 - P.eta)) -
      (ν + b.upper - 1) * P.theta - 1 := (half_pos P.gap_pos).trans hg
  have cofinal (Q : ℕ) : ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧ b.accepts p q := by
    obtain ⟨q,hq,p,_,happ,hpr⟩ := hseq δ hδ Q
    exact ⟨p,q,hq,happ,hpr⟩
  obtain ⟨d⟩ := exists_data b ν Arithmetic.lcmConstant collisionConstant
    (by linarith) Arithmetic.lcmConstant_pos PiNormality.RestrictedComparison.collisionConstant_pos
    P (Eventually.of_forall (fun _ => True.intro)) hgap cofinal
  exact incompatible_with_cofinal_rank d hν hU hU0 (Finset.sum_nonneg hL0)
    (denominator_minor_lower S hS lo hi hL0 d) (geometry d)

end PiNormality.MixedComparison
