import TwoSidedFactors

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedMinor

namespace PiNormality.Ridout

/-- A lower bound for the actual nonzero minor, retaining the transverse row mass.
Each prime may act on the numerator or the denominator. -/
theorem normalized_bilateral_minor {m K : ℕ} {w0 v0 θ F H A η wmin : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H) (hF : 0 ≤ F)
    (hA : 0 ≤ A) (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (useNum : ℕ → Bool) (n : ℕ → Fin m → ℕ)
    (hp : ∀ l ∈ S, useNum l=true → ∃ u : Fin m → ℤ, ∀ i, p i=(l:ℤ)^(n l i)*u i)
    (hden : ∀ l ∈ S, useNum l=false → ∃ u : Fin m → ℕ, ∀ i, q i=l^(n l i)*u i) (lo hi : ℕ → ℝ)
    (hlo0 : ∀ l ∈ S, 0 ≤ lo l)
    (hlo : ∀ l ∈ S, ∀ i, lo l * logWeights q i ≤ (n l i : ℝ)*Real.log l)
    (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l * logWeights q i)
    (cap : ℕ) (hN : (numCheap (logWeights q) v0 H (A*H)).card ≤ cap)
    (hD : (cheap K (logWeights q) w0 H (A*H)).card ≤ cap)
    (hcount : (cap:ℝ) ≤ η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    -1 + (1 - η) * A * (∑ l ∈ S, lo l) +
      (1 - ∑ l ∈ S, hi l) * meanRowWeight K v0 θ q H -
      (PiNormality.TaylorDenominator.logConstant * F * m / v0 + θ / wmin) ≤
    Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
      ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  let R := Fintype.card (Row K v0 θ (logWeights q) H)
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let E := PiNormality.TaylorDenominator.logConstant * F * m / v0
  let x := meanRowWeight K v0 θ q H
  have hw (i : Fin m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hR : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have he := twoSided_selectedMinor_lower (U := A * H) p q hq hw0 hv0 hθ
    selection S hS useNum n hp hden lo hi hlo0 hlo hhi cap hN hD hdet
  have hkeep : (1 - η) * R ≤ ((R - cap : ℕ) : ℝ) := by
    have hdiff : (R : ℝ) - cap ≤ ((R - cap : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - cap) + cap)
    linarith
  have hK' := mul_le_mul_of_nonneg_right hkeep
    (mul_nonneg (mul_nonneg hA hH.le) (Finset.sum_nonneg hlo0))
  have hlogD : Real.log D ≤ H * E := by
    simpa [D, denominator, truncationOrders, E] using
      PiNormality.TaylorDenominator.log_product_le Finset.univ (logWeights q) F v0 H hF hv0 hH.le (fun i _ => hw i)
  have hD' := mul_le_mul_of_nonneg_left hlogD hR.le
  have hC : columnCost q selection ≤ (R : ℝ) * H := selected_column_log_cost_le q hq hw0 selection
  have hrow : rowWeightedSum K v0 θ q H - (R : ℝ)*H*θ/wmin ≤ rowCost K v0 θ q H :=
    all_row_log_cost_lower q hq hv0 hθ hmin hwmin
  have hmass : betaMass K v0 θ H (logWeights q) = rowWeightedSum K v0 θ q H := by
    simp only [betaMass, rowWeightedSum, mul_comm]
  have hmean : (R : ℝ) * H * x = rowWeightedSum K v0 θ q H := by
    unfold x meanRowWeight
    change _ * (_ / ((R : ℝ) * H)) = _
    rw [mul_div_cancel₀ _ (mul_pos hR hH).ne']
  rw [hmass, ← hmean] at he
  rw [← hmean] at hrow
  change ((R - cap : ℕ) : ℝ) * (A * H) * _ - (R : ℝ) * H * x * _ -
    (R : ℝ) * Real.log D + rowCost K v0 θ q H - columnCost q selection ≤ _ at he
  apply (le_div_iff₀ (mul_pos hR hH)).mpr
  change (-1 + (1 - η) * A * _ + (1 - _) * x - (E + θ / wmin)) * ((R : ℝ) * H) ≤ _
  ring_nf at he hK' hD' hC hrow ⊢
  linarith only [he, hK', hD', hC, hrow]

end PiNormality.Ridout
