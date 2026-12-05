import MixedFactors

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedMinor

namespace PiNormality.Ridout

/-- A lower bound for the actual nonzero minor, retaining the transverse row mass.
The two sums can be chosen independently for every finite family of primes. -/
theorem normalized_mixed_minor {m K : ℕ} {w0 v0 θ F H A η wmin : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H) (hF : 0 ≤ F)
    (hA : 0 ≤ A) (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (hn : ∀ l ∈ S, ∀ i, l^(n l i) ∣ q i) (lo hi : ℕ → ℝ)
    (hlo0 : ∀ l ∈ S, 0 ≤ lo l)
    (hlo : ∀ l ∈ S, ∀ i, lo l * logWeights q i ≤ (n l i : ℝ)*Real.log l)
    (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l * logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) *
      (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    -1 + (1 - η) * A * (∑ l ∈ S, lo l) +
      (1 - ∑ l ∈ S, hi l) * meanRowWeight K v0 θ q H -
      (PiNormality.TaylorDenominator.logConstant * F * m / v0 + θ / wmin) ≤
    Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
      ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  let R := Fintype.card (Row K v0 θ (logWeights q) H)
  let B := cheap K (logWeights q) w0 H (A * H)
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let E := PiNormality.TaylorDenominator.logConstant * F * m / v0
  let x := meanRowWeight K v0 θ q H
  have hw (i : Fin m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hR : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have he := mixed_selectedMinor_lower (U := A * H) p q hq hw0
    selection S hS n hn lo hi hlo0 hlo hhi hdet
  have hB : (B.card : ℝ) ≤ η * R := (by exact_mod_cast cheap_card K (logWeights q) w0 H (A * H) :
    (B.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ)).trans hcount
  have hkeep : (1 - η) * R ≤ ((R - B.card : ℕ) : ℝ) := by
    have hdiff : (R : ℝ) - B.card ≤ ((R - B.card : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - B.card) + B.card)
    linarith
  have hK' := mul_le_mul_of_nonneg_right hkeep
    (mul_nonneg (mul_nonneg hA hH.le) (Finset.sum_nonneg hlo0))
  have hD : Real.log D ≤ H * E := by
    simpa [D, denominator, truncationOrders, E] using
      PiNormality.TaylorDenominator.log_product_le Finset.univ (logWeights q) F v0 H hF hv0 hH.le (fun i _ => hw i)
  have hD' := mul_le_mul_of_nonneg_left hD hR.le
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
  change ((R - B.card : ℕ) : ℝ) * (A * H) * _ - (R : ℝ) * H * x * _ -
    (R : ℝ) * Real.log D + rowCost K v0 θ q H - columnCost q selection ≤ _ at he
  apply (le_div_iff₀ (mul_pos hR hH)).mpr
  change (-1 + (1 - η) * A * _ + (1 - _) * x - (E + θ / wmin)) * ((R : ℝ) * H) ≤ _
  ring_nf at he hK' hD' hC hrow ⊢
  linarith only [he, hK', hD', hC, hrow]

/-- Both branches of the analytic upper estimate are incompatible with the
mixed lower estimate when the total errors fit inside the two explicit gaps. -/
theorem mixed_gap_contradiction {ν θ a x τlo τhi c E₁ E₂ V : ℝ}
    (hcoef : 0 ≤ ν + τhi - 1) (hx : x ≤ θ)
    (hgap : E₁ + E₂ < (ν + τlo) * a - (ν + τhi - 1) * θ - 1)
    (hcollision : E₁ + E₂ < c - 1 + a * τlo + (1 - τhi) * x)
    (hl : -1 + a * τlo + (1 - τhi) * x - E₁ ≤ V)
    (hu : V ≤ E₂ + max (-c) (-ν * (a - x))) : False := by
  rcases le_total (-c) (-ν * (a - x)) with h | h
  · rw [max_eq_right h] at hu
    nlinarith only [hl, hu, hgap, mul_nonneg hcoef (sub_nonneg.mpr hx)]
  · rw [max_eq_left h] at hu
    linarith only [hl, hu, hcollision]

end PiNormality.Ridout
