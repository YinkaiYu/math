import ResearchCheapTags
import ResearchRestrictedComparison

open Filter OAI OAI.PiExponent PiNormality.RestrictedParameters
open scoped Topology

namespace PiNormality.RestrictedComparison

theorem arithmeticAggregate {b : ℕ} (hb : 2 ≤ b) : ArithmeticAggregateStatement b := by
  classical
  intro ν _ d
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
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
    unfold collisionConstant
    linarith
  let n (i : Fin d.m) : ℕ := (d.q_power i.val).choose
  have hqn (i : Fin d.m) : finiteDenominators d i = b ^ n i := (d.q_power i.val).choose_spec
  have hwm (i : Fin d.m) : d.wstar ≤ MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact d.wstar_lower i
  filter_upwards [hrate, eventually_ge_atTop (d.w0 : ℝ)] with H hr hH
  intro sel hdet
  have hcount := ClearedMinor.cheap_count_of_collision (K := d.K)
    (M := actualRowCount d H) (N := lowIndexCount d H) d.w0_pos hH hK hc1
    d.base.eta_pos.le d.base.eta_lt_one.le
    (le_of_lt (show 1 < collisionRate d H from hr))
  have hlo := ClearedMinor.selectedMinor_normalized_lower
    (finiteNumerators d) b hb n (finiteDenominators d) hqn (finiteDenominators_two_le d)
    d.w0_pos (Nat.zero_lt_of_lt d.K_pos) d.v0_pos d.base.theta_pos (d.w0_pos.trans_le hH)
    d.F0_pos.le d.base.A_pos.le d.wstar_pos hwm hcount sel hdet
  simp_rw [logWeights_eq] at hlo
  change -(1 - (d.base.A : ℝ) * (1 - d.base.eta)) - d.arithmeticError - 0 ≤ _
  unfold actualMinor actualRowCount Data.arithmeticError
  linarith only [hlo]

end PiNormality.RestrictedComparison
