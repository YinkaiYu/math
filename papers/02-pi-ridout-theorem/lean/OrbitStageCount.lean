import OrbitGeometryStages
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators
namespace PiOrbitPacking

/-- The visible part of one stage. The first visible digit has index start+1,
and its base conversion, when crossed, costs switchCost in log width. -/
structure StageSlice where
  stage : ℕ
  base : ℕ
  start : ℕ
  length : ℕ
  switchCost : ℝ

def StageSlice.free (s : StageSlice) : ℕ :=
  ((Finset.Ioc s.start (s.start+s.length)).filter (fun n => s.stage∣n)).card

noncomputable def StageSlice.entropy (s : StageSlice) : ℝ := s.free*Real.log s.base

noncomputable def StageSlice.shrink (s : StageSlice) : ℝ := s.switchCost+s.length*Real.log s.base

/-- Exact periodic free-position count for a piece beginning and ending at
arbitrary digit indices, including empty pieces. -/
theorem StageSlice.free_eq (s : StageSlice) :
    s.free=(s.start+s.length)/s.stage - s.start/s.stage := by
  let A := (Finset.Ioc 0 s.start).filter fun n => s.stage∣n
  let B := (Finset.Ioc s.start (s.start+s.length)).filter fun n => s.stage∣n
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    simp only [A,B,Finset.mem_filter,Finset.mem_Ioc] at h₁ h₂
    omega
  have he : A∪B=(Finset.Ioc 0 (s.start+s.length)).filter fun n => s.stage∣n := by
    ext i
    simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_Ioc]
    omega
  have h : A.card+B.card=(s.start+s.length)/s.stage := calc
    _ = (A∪B).card := (Finset.card_union_of_disjoint hd).symm
    _ = _ := he ▸ Nat.Ioc_filter_dvd_card_eq_div _ _
  have ha : A.card=s.start/s.stage := Nat.Ioc_filter_dvd_card_eq_div _ _
  change B.card=_
  omega

private theorem StageSlice.length_le (s : StageSlice) (hs : 0<s.stage) :
    s.length ≤ (s.free+1)*s.stage := by
  have he := Nat.mod_add_div (s.start+s.length) s.stage
  have hf := Nat.mod_add_div s.start s.stage
  have hmod := Nat.mod_lt (s.start+s.length) hs
  have hdiv : s.start/s.stage ≤ (s.start+s.length)/s.stage := Nat.div_le_div_right (Nat.le_add_right s.start s.length)
  have h := Nat.sub_add_cancel hdiv
  rw [←s.free_eq] at h
  have hp := congrArg (fun n => s.stage*n) h
  simp only [Nat.mul_add] at hp
  rw [Nat.add_mul,one_mul,Nat.mul_comm s.free s.stage]
  omega

/-- At most one free digit of loss per partially traversed stage, and at most
one grid conversion. Summation permits both end stages to be cut internally. -/
theorem slice_entropy_lower {ι : Type*} (I : Finset ι) (S : ι → StageSlice)
    (J : ℕ) (B : ℝ) (hJ : 1≤J) (hB : 0≤B) (hcard : I.card≤J)
    (hs : ∀ i∈I, 1≤(S i).stage ∧ (S i).stage≤J ∧ 2≤(S i).base ∧
      Real.log (S i).base≤B ∧ (S i).switchCost≤B) :
    (∑ i∈I, (S i).shrink)/(J:ℝ)-2*J*B ≤ ∑ i∈I, (S i).entropy := by
  have hj0 : 0<(J:ℝ) := by exact_mod_cast hJ
  have hj1 : (1:ℝ)≤J := by exact_mod_cast hJ
  have one (i : ι) (hi : i∈I) :
      (S i).shrink ≤ J*(S i).entropy + ((J:ℝ)+1)*B := by
    obtain ⟨hp,hp',hb,hb',hcost⟩ := hs i hi
    have hlen : ((S i).length:ℝ)≤(((S i).free:ℝ)+1)*J := by
      exact_mod_cast ((S i).length_le hp).trans (Nat.mul_le_mul_left _ hp')
    have hlog := Real.log_nonneg (show 1≤((S i).base:ℝ) by exact_mod_cast (show 1≤(S i).base by omega))
    have ha := mul_le_mul_of_nonneg_right hlen hlog
    have hbb := mul_le_mul_of_nonneg_left hb' hj0.le
    dsimp [StageSlice.shrink,StageSlice.entropy]
    nlinarith
  have hh := Finset.sum_le_sum one
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hh
  have hi : (I.card:ℝ)≤J := by exact_mod_cast hcard
  have hc := mul_le_mul_of_nonneg_right hi (show 0≤((J:ℝ)+1)*B by positivity)
  have hjb := mul_le_mul_of_nonneg_right hj1 (show 0≤(J:ℝ)*B by positivity)
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hj0).mpr
  nlinarith only [hh,hc,hjb]

/-- Comparing crossing depths to requested coarse and fine logarithmic
scales costs at most one upward overshoot at the coarse end. -/
theorem slice_entropy_at_scales {ι : Type*} (I : Finset ι) (S : ι → StageSlice)
    (J : ℕ) (B t t' tcoarse tfine : ℝ) (hJ : 1≤J) (hB : 0≤B)
    (hcard : I.card≤J) (hs : ∀ i∈I, 1≤(S i).stage ∧ (S i).stage≤J ∧ 2≤(S i).base ∧
      Real.log (S i).base≤B ∧ (S i).switchCost≤B)
    (hco : tcoarse≤t+B) (hfi : t'≤tfine)
    (hw : tfine-tcoarse=∑ i∈I, (S i).shrink) :
    (t'-t)/(J:ℝ)-3*J*B ≤ ∑ i∈I,(S i).entropy := by
  have h := slice_entropy_lower I S J B hJ hB hcard hs
  rw [←hw] at h
  have hj0 : 0<(J:ℝ) := by exact_mod_cast hJ
  have h' : (t'-t-tfine+tcoarse)/(J:ℝ)≤B := by
    apply (div_le_iff₀ hj0).mpr
    have hj1 : (1:ℝ)≤J := by exact_mod_cast hJ
    nlinarith [mul_le_mul_of_nonneg_left hj1 hB]
  have hJB := mul_le_mul_of_nonneg_right (show (1:ℝ)≤J by exact_mod_cast hJ) hB
  rw [add_div,sub_div,sub_div] at h'
  rw [sub_div] at h ⊢
  linarith

end PiOrbitPacking
