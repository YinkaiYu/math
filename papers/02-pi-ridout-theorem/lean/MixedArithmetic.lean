import MixedComparison
import MixedMinor
import ResearchCheapTags

open Filter OAI OAI.PiExponent PiNormality.MixedParameters
open scoped Topology

namespace PiNormality.MixedComparison

noncomputable def denominatorProfile (S : Finset ℕ) (lo hi : ℕ → ℝ) : Profile where
  accepts _ q := ∀ l ∈ S,
    lo l * (⌈Real.log q⌉₊ : ℝ) ≤ (q.factorization l : ℝ) * Real.log l ∧
      (q.factorization l : ℝ) * Real.log l ≤ hi l * (⌈Real.log q⌉₊ : ℝ)
  lower := ∑ l ∈ S, lo l
  upper := ∑ l ∈ S, hi l

def MinorLower {b : Profile} {ν : ℝ} (d : FixedData b ν) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ sel : Row d H → Column d H, (actualMinor d H sel).det ≠ 0 →
    -1 + ((d.base.A : ℝ) * (1 - d.base.eta)) * b.lower +
      (1 - b.upper) * actualMean d H - d.arithmeticError ≤
      Real.log ‖(actualMinor d H sel).det‖ / ((actualRowCount d H : ℝ) * H)

theorem denominator_minor_lower (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime)
    (lo hi : ℕ → ℝ) (hl0 : ∀ l ∈ S, 0 ≤ lo l) {ν : ℝ}
    (d : FixedData (denominatorProfile S lo hi) ν) : MinorLower d := by
  classical
  have hlim : 1 < collisionLimit d := by
    change 1 < collisionConstant * _
    linarith only [d.collision_margin]
  have hrate := (tendsto_collisionRate d).eventually (Ioi_mem_nhds hlim)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcost : 0 ≤ (Arithmetic.lcmConstant * d.F0 * (d.m : ℝ) + 2 * Real.log 2) /
      (d.v0 : ℝ) := div_nonneg (add_nonneg (mul_nonneg
        (mul_nonneg Arithmetic.lcmConstant_pos.le d.F0_pos.le) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) hlog)) d.v0_pos.le
  have hK := ClearedMinor.horizontal_of_margin d.w0_pos hcost d.epsilon_le_half d.dimension_margin
  have hc1 : collisionConstant ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold collisionConstant PiNormality.RestrictedComparison.collisionConstant
    linarith
  have hwm (i : Fin d.m) : d.wstar ≤ MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact d.wstar_lower i
  have hconst : PiNormality.TaylorDenominator.logConstant ≤ Arithmetic.lcmConstant := by
    unfold PiNormality.TaylorDenominator.logConstant Arithmetic.lcmConstant
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at *
    linarith
  have hmain := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst d.F0_pos.le)
      (Nat.cast_nonneg d.m)) d.v0_pos.le
  have hsum : 0 ≤ Arithmetic.lcmConstant * ∑ i : Fin d.m, 1 / d.x (i.val + 1) :=
    mul_nonneg Arithmetic.lcmConstant_pos.le (Finset.sum_nonneg (fun i _ =>
      div_nonneg zero_le_one (zero_le_one.trans (d.x_one_le _))))
  have hceil : (d.base.theta : ℝ) / d.wstar ≤ 1 / d.wstar :=
    div_le_div_of_nonneg_right d.base.theta_lt_one.le d.wstar_pos.le
  filter_upwards [hrate, eventually_ge_atTop (d.w0 : ℝ)] with H hr hH
  intro sel hdet
  have hcount := ClearedMinor.cheap_count_of_collision (K := d.K)
    (M := actualRowCount d H) (N := lowIndexCount d H) d.w0_pos hH hK hc1
    d.base.eta_pos.le d.base.eta_lt_one.le
    (le_of_lt (show 1 < collisionRate d H from hr))
  let q := finiteDenominators d
  have hsmall := PiNormality.Ridout.normalized_mixed_minor
    (finiteNumerators d) q (finiteDenominators_two_le d) d.w0_pos
    (Nat.zero_lt_of_lt d.K_pos) d.v0_pos d.base.theta_pos (d.w0_pos.trans_le hH)
    d.F0_pos.le d.base.A_pos.le d.wstar_pos hwm sel S hS
    (fun l i => (q i).factorization l) (fun l _ i => Nat.ordProj_dvd _ _)
    lo hi hl0 (fun l hl i => ((d.profile_mem i.val) l hl).1)
    (fun l hl i => ((d.profile_mem i.val) l hl).2) hcount hdet
  change -1 + _ * (∑ l ∈ S, lo l) + (1 - ∑ l ∈ S, hi l) *
    MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta q H - d.arithmeticError ≤ _
  unfold Data.arithmeticError
  change _ ≤ Real.log ‖(MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) q sel).det‖ / (_ * H)
  change _ ≤ Real.log ‖(MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) q sel).det‖ / ((actualRowCount d H : ℝ) * H) at hsmall
  ring_nf at hsmall hmain hsum hceil ⊢
  linarith only [hsmall, hsum, hmain, hceil]

/-- The determinant comparison common to any joint condition on numerator and denominator. -/
theorem incompatible_with_rank_and_row_floor {b : Profile} {ν : ℝ} (d : FixedData b ν)
    (hν : 0 ≤ ν) (hcoef : 0 ≤ ν + b.upper - 1)
    (row_floor : ∀ x : ℝ, 0 ≤ x → x ≤ (d.base.theta : ℝ) →
      -(1/4 : ℝ) ≤ ((d.base.A : ℝ) * (1 - d.base.eta)) * b.lower + (1 - b.upper) * x)
    (lower : MinorLower d)
    (rank : ∀ L, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin) : False := by
  classical
  let a := (d.base.A : ℝ) * (1 - d.base.eta)
  have hs : Tendsto (fun H : ℝ => d.arithmeticError + d.analyticError + analyticRemainder d H)
      atTop (𝓝 (d.arithmeticError + d.analyticError + 0)) :=
    tendsto_const_nhds.add (tendsto_analyticRemainder d)
  have hsmall := hs.eventually (Iio_mem_nhds (show d.arithmeticError + d.analyticError + 0 <
      (ν + b.lower) * a - (ν + b.upper - 1) * d.base.theta - 1 by
    simpa [a] using d.error_sum_lt_gap))
  have hehalf : d.arithmeticError + d.analyticError < 1 / 2 := by
    rw [d.error_sum_eq]
    linarith only [d.initial_margin, d.dimension_margin, d.weight_margin, d.epsilon_le_half]
  have hcol : 2 < collisionLimit d := d.collision_margin
  have hlarge := ((tendsto_collisionRate d).sub hs).eventually
    (Ioi_mem_nhds (show 5 / 4 < collisionLimit d - (d.arithmeticError + d.analyticError + 0) by
      linarith))
  have hevent : ∀ᶠ H : ℝ in atTop, ¬ Function.Surjective (actualMatrix d H).mulVecLin := by
    filter_upwards [lower, hsmall, hlarge, eventually_gt_atTop (0 : ℝ)] with H hl hgap hc hH
    intro hsurj
    obtain ⟨sel, _, hdet⟩ := InterpolationMatrix.exists_full_row_minor_of_surjective
      (actualMatrix d H) hsurj
    have hd : (actualMinor d H sel).det ≠ 0 := hdet
    have hu := actual_minor_analytic_bound d (by linarith : 0 ≤ ν) hH sel hd
    obtain ⟨hx0, hx⟩ := actualMean_bounds d H hH
    have hweight := row_floor _ hx0 hx
    apply PiNormality.Ridout.mixed_gap_contradiction
      (ν := ν) (θ := d.base.theta) (a := a) (x := actualMean d H)
      (τlo := b.lower) (τhi := b.upper) (c := collisionRate d H)
      (E₁ := d.arithmeticError) (E₂ := d.analyticError + analyticRemainder d H)
      (V := Real.log ‖(actualMinor d H sel).det‖ / ((actualRowCount d H : ℝ) * H))
      hcoef hx
    · change d.arithmeticError + d.analyticError + analyticRemainder d H < _ at hgap
      linarith only [hgap]
    · change 5/4 < collisionRate d H -
        (d.arithmeticError + d.analyticError + analyticRemainder d H) at hc
      change -(1/4 : ℝ) ≤ a * b.lower + (1 - b.upper) * actualMean d H at hweight
      linarith only [hc, hweight]
    · exact hl sel hd
    · exact hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  obtain ⟨H, hH, hr⟩ := rank N
  exact hN H hH hr

theorem incompatible_with_cofinal_rank {b : Profile} {ν : ℝ} (d : FixedData b ν)
    (hν : 1 < ν) (hU : b.upper ≤ 5 / 4) (hU0 : 0 ≤ b.upper) (hL0 : 0 ≤ b.lower)
    (lower : MinorLower d)
    (rank : ∀ L, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin) : False := by
  apply incompatible_with_rank_and_row_floor d (by linarith) (by linarith) _ lower rank
  intro x hx hxθ
  have hx1 := hxθ.trans d.base.theta_lt_one.le
  have ha := mul_nonneg (mul_nonneg d.base.A_pos.le (sub_nonneg.mpr d.base.eta_lt_one.le)) hL0
  nlinarith only [mul_nonneg (show 0 ≤ 5/4 - b.upper by linarith) hx, hx1, ha]

end PiNormality.MixedComparison
