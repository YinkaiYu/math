import MixedArithmetic
import TwoSidedMinor
import MixedNumDimension

open Filter OAI OAI.PiExponent PiNormality.MixedParameters
open scoped Topology

namespace PiNormality.MixedComparison

def sideFactor (useNum : ℕ → Bool) (l : ℕ) (p : ℤ) (q : ℕ) : ℕ :=
  if useNum l then p.natAbs.factorization l else q.factorization l

noncomputable def bilateralProfile (S : Finset ℕ) (useNum : ℕ → Bool) (lo hi : ℕ → ℝ) : Profile where
  accepts p q := ∀ l ∈ S,
    lo l * (⌈Real.log q⌉₊ : ℝ) ≤ (sideFactor useNum l p q : ℝ) * Real.log l ∧
      (sideFactor useNum l p q : ℝ) * Real.log l ≤ hi l * (⌈Real.log q⌉₊ : ℝ)
  lower := ∑ l ∈ S, lo l
  upper := ∑ l ∈ S, hi l
  dimension _ P m := PiNormality.Ridout.NumDimensionMargin P m

theorem bilateral_minor_lower (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime)
    (useNum : ℕ → Bool) (lo hi : ℕ → ℝ) (hl0 : ∀ l ∈ S, 0 ≤ lo l) {ν : ℝ}
    (d : FixedData (bilateralProfile S useNum lo hi) ν) : MinorLower d := by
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
  filter_upwards [hrate, eventually_ge_atTop (d.w0 : ℝ), eventually_ge_atTop (d.v0 : ℝ)] with H hr hH hHv
  intro sel hdet
  have hcount := ClearedMinor.cheap_count_of_collision (K := d.K)
    (M := actualRowCount d H) (N := lowIndexCount d H) d.w0_pos hH hK hc1
    d.base.eta_pos.le d.base.eta_lt_one.le
    (le_of_lt (show 1 < collisionRate d H from hr))
  let q := finiteDenominators d
  let p := finiteNumerators d
  let v (l : ℕ) (i : Fin d.m) := sideFactor useNum l (p i) (q i)
  have num (l : ℕ) (_ : l ∈ S) (hn : useNum l = true) :
      ∃ u : Fin d.m → ℤ, ∀ i, p i = (l:ℤ)^(v l i)*u i := by
    have dvd' (i : Fin d.m) : (l:ℤ)^(v l i) ∣ p i := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa [v,sideFactor,hn] using Nat.ordProj_dvd (p i).natAbs l
    choose u hu using dvd'
    exact ⟨u,hu⟩
  have den (l : ℕ) (_ : l ∈ S) (hn : useNum l = false) :
      ∃ u : Fin d.m → ℕ, ∀ i, q i = l^(v l i)*u i := by
    have dvd' (i : Fin d.m) : l^(v l i) ∣ q i := by
      simpa [v,sideFactor,hn] using Nat.ordProj_dvd (q i) l
    choose u hu using dvd'
    exact ⟨u,hu⟩
  let N := (PiNormality.Ridout.numCheap (MatrixArithmetic.logWeights q) d.v0 H (d.base.A*H)).card
  let D := (ClearedMinor.cheap d.K (MatrixArithmetic.logWeights q) d.w0 H (d.base.A*H)).card
  have hv : 2 ≤ (d.v0 : ℝ) := by rw [d.v0_eq]; exact d.dimension_ok
  have hnum : (N:ℝ) ≤ d.base.eta*(actualRowCount d H : ℝ) :=
    PiNormality.Ridout.numCheap_count_of_collision (MatrixArithmetic.logWeights q)
      d.v0_pos hHv hv hc1 d.base.eta_pos.le d.base.eta_lt_one.le hr.le
  have hden : (D:ℝ) ≤ d.base.eta*(actualRowCount d H : ℝ) :=
    (by exact_mod_cast ClearedMinor.cheap_card d.K (MatrixArithmetic.logWeights q) d.w0 H (d.base.A*H) :
      (D:ℝ) ≤ ((d.K*(⌊H/(d.w0:ℝ)⌋₊+1)*
        (realWeightedSimplex (MatrixArithmetic.logWeights q) (d.base.A*H)).card : ℕ):ℝ)).trans hcount
  have hcap : ((max N D : ℕ):ℝ) ≤ d.base.eta*(actualRowCount d H : ℝ) := by
    simpa only [Nat.cast_max] using max_le hnum hden
  have hsmall := PiNormality.Ridout.normalized_bilateral_minor
    p q (finiteDenominators_two_le d) d.w0_pos
    (Nat.zero_lt_of_lt d.K_pos) d.v0_pos d.base.theta_pos (d.w0_pos.trans_le hH)
    d.F0_pos.le d.base.A_pos.le d.wstar_pos hwm sel S hS useNum v num den
    lo hi hl0 (fun l hl i => ((d.profile_mem i.val) l hl).1)
    (fun l hl i => ((d.profile_mem i.val) l hl).2)
    (max N D) (le_max_left ..) (le_max_right ..) hcap hdet
  change -1 + _ * (∑ l ∈ S, lo l) + (1 - ∑ l ∈ S, hi l) *
    MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta q H - d.arithmeticError ≤ _
  unfold Data.arithmeticError
  change _ ≤ Real.log ‖(MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) q sel).det‖ / (_ * H)
  change _ ≤ Real.log ‖(MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) q sel).det‖ / ((actualRowCount d H : ℝ) * H) at hsmall
  ring_nf at hsmall hmain hsum hceil ⊢
  linarith only [hsmall, hsum, hmain, hceil]

end PiNormality.MixedComparison
