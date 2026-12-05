import ResearchRestrictedParameters
import OAI.NumberTheory.PiExponent.Approximation.MatrixCounting

/-! Terminal implications for power-denominator approximations, with the analytic,
interpolation, and improved arithmetic inputs stated separately. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

noncomputable def collisionConstant : ℝ := Real.log 2 / 4

theorem collisionConstant_pos : 0 < collisionConstant := by
  unfold collisionConstant
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

abbrev FixedData (b : ℕ) (nu : ℝ) := Data b nu Arithmetic.lcmConstant collisionConstant

noncomputable def finiteNumerators {b : ℕ} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℤ :=
  fun i => d.p i.val

noncomputable def finiteDenominators {b : ℕ} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℕ :=
  fun i => d.q i.val

theorem finiteDenominators_two_le {b : ℕ} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    2 ≤ finiteDenominators d i := (d.approximations i.val).1

theorem logWeights_eq {b : ℕ} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    MatrixArithmetic.logWeights (finiteDenominators d) i = d.x (i.val + 1) :=
  (d.x_log i.val).symm

abbrev Row {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H

abbrev Column {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights (finiteDenominators d)) H

noncomputable def actualMatrix {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :
    Matrix (Row d H) (Column d H) ℂ :=
  InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)

noncomputable def actualMinor {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) (finiteDenominators d) selection

noncomputable def actualMean {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta (finiteDenominators d) H

noncomputable def actualRowCount {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights (finiteDenominators d))
    ((d.base.A : ℝ) * H)).card

noncomputable def collisionRate {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  collisionConstant * d.base.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def collisionLimit {b : ℕ} {nu : ℝ} (d : FixedData b nu) : ℝ :=
  collisionConstant *
    (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m))

theorem actualMean_bounds {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean d H ∧ actualMean d H ≤ (d.base.theta : ℝ) := by
  exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta (finiteDenominators d)
      (finiteDenominators_two_le d) (Nat.zero_lt_of_lt d.K_pos)
      d.v0_pos d.base.theta_pos hH⟩

def GlobalInterpolationStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin

def AnalyticAggregateStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
        (actualMinor d H selection).det ≠ 0 →
        Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
          d.analyticError + error H +
            max (-collisionRate d H)
              (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H))

theorem tendsto_collisionRate {b : ℕ} {nu : ℝ} (d : FixedData b nu) :
    Tendsto (collisionRate d) atTop (𝓝 (collisionLimit d)) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.base.theta := by exact_mod_cast d.base.theta_pos
  have hA : 0 < d.base.A := by exact_mod_cast d.base.A_pos
  have hh := MatrixCounting.tendsto_collisionRatio d.K d.v0 d.base.theta d.base.A
    (finiteDenominators d) hv ht hA (finiteDenominators_two_le d)
    collisionConstant d.base.eta
  have he : collisionConstant * d.base.eta ^ 2 * (d.K : ℝ) *
      (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m) =
        collisionLimit d := by
    unfold collisionLimit
    ring
  rw [he] at hh
  exact hh

def ArithmeticAggregateStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
        (actualMinor d H selection).det ≠ 0 →
          -(1 - (d.base.A : ℝ) * (1 - d.base.eta)) - d.arithmeticError - error H ≤
            Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H)

theorem determinant_bounds_inconsistent (nu theta x mean ear ean erra errn col value : ℝ)
    (hnu : 0 ≤ nu) (hx : 0 ≤ x) (hmean : mean ≤ theta)
    (hgap : ear + ean + erra + errn < nu * (x-theta) - (1-x))
    (hcol : 1 + ear + ean + erra + errn < col)
    (hlo : -(1-x)-ear-erra ≤ value)
    (hhi : value ≤ ean+errn+max (-col) (-nu*(x-mean))) : False := by
  rcases le_total (-col) (-nu*(x-mean)) with h | h
  · rw [max_eq_right h] at hhi
    nlinarith only [hhi,hlo,hgap,mul_nonneg hnu (sub_nonneg.mpr hmean)]
  · rw [max_eq_left h] at hhi
    linarith only [hhi,hlo,hcol,hx]

theorem no_fixed_data {b : ℕ}
    (geometry : GlobalInterpolationStatement b) (analytic : AnalyticAggregateStatement b)
    (arithmetic : ArithmeticAggregateStatement b)
    (nu : ℝ) (hnu : 1 < nu) (d : FixedData b nu) : False := by
  classical
  obtain ⟨erra, hear, hlower⟩ := arithmetic nu hnu d
  obtain ⟨errn, hen, hupper⟩ := analytic nu hnu d
  let x : ℝ := (d.base.A : ℝ) * (1 - d.base.eta)
  have hx : 0 < x := mul_pos d.base.A_pos (sub_pos.mpr d.base.eta_lt_one)
  have hsum : Tendsto (fun H : ℝ => d.arithmeticError + d.analyticError + erra H + errn H)
      atTop (𝓝 (d.arithmeticError + d.analyticError + 0 + 0)) :=
    (tendsto_const_nhds.add hear).add hen
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + d.analyticError + erra H + errn H <
        nu * (x - d.base.theta) - (1 - x) :=
    hsum.eventually (Iio_mem_nhds (by simpa [x] using d.error_sum_lt_gap))
  have hdiff : Tendsto (fun H : ℝ =>
      collisionRate d H - (1 + d.arithmeticError + d.analyticError + erra H + errn H))
      atTop (𝓝 (collisionLimit d - (1 + d.arithmeticError + d.analyticError + 0 + 0))) :=
    (tendsto_collisionRate d).sub ((tendsto_const_nhds.add hear).add hen)
  have hlarge : ∀ᶠ H : ℝ in atTop,
      0 < collisionRate d H - (1 + d.arithmeticError + d.analyticError + erra H + errn H) := by
    apply hdiff.eventually (Ioi_mem_nhds ?_)
    have hlim := d.collision_exceeds_error_sum
    change 1 + d.arithmeticError + d.analyticError < collisionLimit d at hlim
    linarith
  have hcontra : ∀ᶠ H : ℝ in atTop, ¬ Function.Surjective (actualMatrix d H).mulVecLin := by
    filter_upwards [hsmall,hlarge,hupper,hlower,eventually_gt_atTop (0 : ℝ)]
      with H hsm hlg hhi hlo hH
    intro hsurj
    obtain ⟨sel, _, hdet⟩ := InterpolationMatrix.exists_full_row_minor_of_surjective
      (actualMatrix d H) hsurj
    have hd : (actualMinor d H sel).det ≠ 0 := hdet
    exact determinant_bounds_inconsistent nu d.base.theta x (actualMean d H)
      d.arithmeticError d.analyticError (erra H) (errn H) (collisionRate d H) _
      (by linarith) hx.le (actualMean_bounds d H hH).2 hsm (by linarith) (hlo sel hd) (hhi sel hd)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontra
  obtain ⟨H, hH, hsurj⟩ := geometry nu hnu d L
  exact hL H hH hsurj

/-- All sufficiently late powers in base b avoid every exponent nu above one. -/
def PowerDenominatorLowerBound (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ᶠ e : ℕ in atTop, ∀ p : ℤ,
    ((b ^ e : ℕ) : ℝ) ^ (-nu) < |Real.pi - (p : ℝ) / (b ^ e : ℕ)|

theorem powerDenominatorLowerBound_of_aggregates {b : ℕ} (hb : 2 ≤ b)
    (geometry : GlobalInterpolationStatement b) (analytic : AnalyticAggregateStatement b)
    (arithmetic : ArithmeticAggregateStatement b) : PowerDenominatorLowerBound b := by
  intro nu hnu
  by_contra h
  rw [Filter.eventually_atTop] at h
  push Not at h
  have hc : ∀ N : ℕ, ∃ e : ℕ, ∃ p : ℤ, N ≤ e ∧
      |Real.pi - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-nu) := by
    intro N
    obtain ⟨e, he, p, hp⟩ := h N
    exact ⟨e,p,he,hp⟩
  obtain ⟨d⟩ := exists_data b nu Arithmetic.lcmConstant collisionConstant hnu
    Arithmetic.lcmConstant_pos collisionConstant_pos (cofinal_power_denominators hb hc)
  exact no_fixed_data geometry analytic arithmetic nu hnu d

end PiNormality.RestrictedComparison
