import MixedNumDimension
import Mathlib

open OAI.PiExponent
namespace PiNormality.Ridout

/-- Thickening each coordinate retains the shape gap and keeps the total
width below one. The latter gives a nonnegative correction in the collision
case even for profiles with total mass exceeding one. -/
theorem twoSided_margin (S : Finset ℕ) (t : ℕ → ℝ) (s a θ : ℝ)
    (ha : 0≤a) (ha' : a≤1) (hθ : 0≤θ) (hθ' : θ≤1)
    (hg : 0<s*(a-θ)-(1-θ)) :
    ∃ δ > (0:ℝ),
      0 < (s-(∑ l∈S,t l)+∑ l∈S,max 0 (t l-δ))*a -
        (s-(∑ l∈S,t l)+(∑ l∈S,(t l+δ))-1)*θ-1 ∧
      (∑ l∈S,(t l+δ)) ≤ (∑ l∈S,max 0 (t l-δ))+1 ∧
      (∑ l∈S,t l) ≤ ∑ l∈S,(t l+δ) := by
  let g := s*(a-θ)-(1-θ)
  let e := min (g/8) (1/4)
  have he : 0<e := lt_min (by dsimp [g]; linarith) (by norm_num)
  let δ := e/((S.card:ℝ)+1)
  have hd : 0<δ := div_pos he (by positivity)
  have hde : (S.card:ℝ)*δ ≤ e := by
    have heq : δ*((S.card:ℝ)+1)=e := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hL : (∑ l∈S,t l)-e ≤ ∑ l∈S,max 0 (t l-δ) := by
    have hh := Finset.sum_le_sum (s:=S) (fun l _ => le_max_right (0:ℝ) (t l-δ))
    rw [Finset.sum_sub_distrib] at hh
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    linarith
  have hU : (∑ l∈S,(t l+δ)) ≤ (∑ l∈S,t l)+e := by
    simpa [Finset.sum_add_distrib] using add_le_add_left hde (∑ l∈S,t l)
  have he1 : e ≤ 1/4 := min_le_right _ _
  have heg : e ≤ g/8 := min_le_left _ _
  refine ⟨δ,hd,?_,by linarith,Finset.sum_le_sum (fun l _ => by linarith)⟩
  have h₁ := mul_le_mul_of_nonneg_right hL ha
  have h₂ := mul_le_mul_of_nonneg_right hU hθ
  have h₃ := mul_le_mul_of_nonneg_left ha' he.le
  have h₄ := mul_le_mul_of_nonneg_left hθ' he.le
  dsimp [g] at heg
  linarith

theorem twoSided_row_floor {s : ℝ} (P : Parameters s) {lo hi x : ℝ}
    (hl : 0≤lo) (hu : hi≤lo+1) (hx : 0≤x) (hxθ : x≤P.theta) :
    -(1/4:ℝ) ≤ (P.A:ℝ)*(1-P.eta)*lo + (1-hi)*x := by
  have hs : 0<s := by
    have hprod : 0<s*((P.A:ℝ)-P.theta) := (sub_pos.mpr P.theta_lt_one).trans P.approximation_gap
    exact pos_of_mul_pos_left hprod (sub_pos.mpr P.theta_lt_A).le
  have hgap : (P.theta:ℝ) < (P.A:ℝ)*(1-P.eta) := by
    have hpos := P.gap_pos
    have hprod : 0<s*((P.A:ℝ)*(1-P.eta)-P.theta) := by linarith [P.theta_lt_one]
    exact sub_pos.mp (pos_of_mul_pos_right hprod hs.le)
  have hr := mul_le_mul_of_nonneg_right (hxθ.trans hgap.le) hl
  have hz := mul_nonneg (sub_nonneg.mpr hu) hx
  linarith

end PiNormality.Ridout
