import Mathlib

open scoped BigOperators
namespace PiNormality.Ridout

/-- Thickening finitely many valuation coordinates preserves a fixed fraction
of the strict interpolation gap; this also applies to the empty prime set. -/
theorem profile_margin (S : Finset ℕ) (t : ℕ → ℝ) (s a θ : ℝ)
    (hτ : (∑ l ∈ S, t l) ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hg : 0 < s*(a-θ)-(1-θ)) :
    ∃ δ > (0:ℝ),
      (s*(a-θ)-(1-θ))/2 <
        (s - (∑ l ∈ S, t l) + ∑ l ∈ S, max 0 (t l-δ))*a -
        (s - (∑ l ∈ S, t l) + (∑ l ∈ S, (t l+δ)) - 1)*θ - 1 ∧
      (∑ l ∈ S, (t l+δ)) ≤ 5/4 := by
  let g := s*(a-θ)-(1-θ)
  let e := min (g/8) (1/4)
  have he : 0 < e := lt_min (by dsimp [g]; linarith) (by norm_num)
  let δ := e / ((S.card:ℝ)+1)
  have hd : 0 < δ := div_pos he (by positivity)
  have hde : (S.card:ℝ)*δ ≤ e := by
    have heq : δ*((S.card:ℝ)+1) = e := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hL : (∑ l ∈ S, t l) - e ≤ ∑ l ∈ S, max 0 (t l-δ) := by
    have hh := Finset.sum_le_sum (s := S) (fun l _ => le_max_right (0:ℝ) (t l-δ))
    rw [Finset.sum_sub_distrib] at hh
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    linarith
  have hU : (∑ l ∈ S, (t l+δ)) ≤ (∑ l ∈ S, t l) + e := by
    simpa [Finset.sum_add_distrib] using add_le_add_left hde (∑ l ∈ S, t l)
  have he1 : e ≤ 1/4 := min_le_right _ _
  have heg : e ≤ g/8 := min_le_left _ _
  refine ⟨δ,hd,?_,by linarith⟩
  have h₁ := mul_le_mul_of_nonneg_right hL ha
  have h₂ := mul_le_mul_of_nonneg_right hU hθ
  have h₃ := mul_le_mul_of_nonneg_left ha' he.le
  have h₄ := mul_le_mul_of_nonneg_left hθ' he.le
  dsimp [g] at heg
  linarith

end PiNormality.Ridout
