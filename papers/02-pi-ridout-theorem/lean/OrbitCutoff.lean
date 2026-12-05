import OrbitScheduleProgram
import Mathlib

open Filter
namespace PiOrbitConstruction

noncomputable abbrev denAt := gridDen missionProgram
noncomputable abbrev layerWidth (n : ℕ) := (denAt n : ℝ)⁻¹

theorem located_bounds (n : ℕ) :
    (stageFrame (stageAt n)).level ≤ n ∧ n < (stageFrame (stageAt n + 1)).level := by
  refine ⟨?_,by unfold stageAt; exact Nat.find_spec (p:=fun s => n < (stageFrame (s+1)).level) _⟩
  cases he : stageAt n with
  | zero => exact Nat.zero_le _
  | succ s =>
    by_contra! h
    have le : stageAt n ≤ s := Nat.find_min' _ h
    omega

theorem stageAt_mono : Monotone stageAt := by
  intro i j hij
  have h := (located_bounds j).2
  exact Nat.find_min' _ (hij.trans_lt h)

theorem den_step (n : ℕ) : 2*denAt n ≤ denAt (n+1) ∧
    denAt (n+1) ≤ 2*(stageAt n+3)*denAt n := by
  let s := stageAt n
  have hOp : denAt (n+1)=(missionProgram n).nextDen (denAt n) := rfl
  have H := base_bounds s
  have hd := gridDen_pos missionProgram n
  have hloc := located_bounds n
  change (stageFrame s).level≤n ∧ n<(stageFrame (s+1)).level at hloc
  by_cases hh : n=(stageFrame s).level
  · have hs : missionProgram n=.switch (stageBase s) H.1 := by conv_lhs => rw [hh,mission_switch]
    rw [hOp,hs]
    have hx := switched_scale H.1 hd
    change 2*denAt n ≤ switchedDen (stageBase s) (denAt n) ∧ _ ≤ 2*(s+3)*denAt n
    exact ⟨hx.1,hx.2.le.trans (by nlinarith [Nat.mul_le_mul_right (denAt n) H.2])⟩
  · let t := n-((stageFrame s).level+1)
    have hnt : n=(stageFrame s).level+1+t := by dsimp [t];omega
    rw [stage_level_succ] at hloc
    have hs : missionProgram n=digitOp s t := by conv_lhs => rw [hnt,mission_digit _ _ (by omega)]
    have step : denAt (n+1)=denAt n*stageBase s := by
      rw [hOp,hs];unfold digitOp;split <;> rfl
    rw [step]
    change _ ∧ _ ≤ 2*(s+3)*denAt n
    constructor <;> nlinarith [Nat.mul_le_mul_right (denAt n) H.1,Nat.mul_le_mul_right (denAt n) H.2]

theorem den_strict : StrictMono denAt := strictMono_nat_of_lt_succ fun n => by
  have h := (den_step n).1
  have hp : 0<denAt n := gridDen_pos _ _
  omega

private theorem exists_cut (t : ℝ) (ht : 0<t) : ∃ n : ℕ, layerWidth n ≤ t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
  have hp : 0<(denAt n:ℝ) := by exact_mod_cast gridDen_pos missionProgram n
  have h : (1:ℝ)/t ≤ denAt n := hn.le.trans (by exact_mod_cast den_strict.id_le n)
  rw [one_div] at h
  exact ⟨n,(inv_le_comm₀ hp ht).mpr h⟩

noncomputable def cutoff (t : ℝ) (ht : 0<t) := Nat.find (exists_cut t ht)

private theorem cut_width (t : ℝ) (ht : 0<t) (ht₂ : t≤2) :
    let n := cutoff t ht
    layerWidth n≤t ∧ t≤(2*(stageAt n+3):ℕ)*layerWidth n := by
  let n := cutoff t ht
  refine ⟨Nat.find_spec (exists_cut t ht),?_⟩
  change t≤((2*(stageAt n+3):ℕ):ℝ)*layerWidth n
  cases he : n with
  | zero =>
    have h₀ : stageAt 0=0 := stageAt_eq (s:=0) (by rfl) (by exact stage_strict (by decide : 0<1))
    simpa [layerWidth,gridDen,h₀] using (ht₂.trans (by norm_num : (2:ℝ)≤6))
  | succ m =>
    have hprev : t<layerWidth m := lt_of_not_ge (Nat.find_min (exists_cut t ht) (show m<cutoff t ht by change m<n;omega))
    have hp : 0<(denAt m:ℝ) := by exact_mod_cast gridDen_pos missionProgram m
    have hq : 0<(denAt (m+1):ℝ) := by exact_mod_cast gridDen_pos missionProgram (m+1)
    have hz := (den_step m).2
    have hz' : (denAt (m+1):ℝ) ≤ ((2*(stageAt (m+1)+3):ℕ):ℝ)*denAt m := by
      exact_mod_cast hz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (stageAt_mono (Nat.le_succ _)) _)))
    apply hprev.le.trans
    unfold layerWidth
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ hp hq,one_mul]
    exact hz'

private theorem cube_stage_level (s : ℕ) :
    (∑ i∈Finset.range (s+1), i^3) ≤ (stageFrame s).level := by
  induction s with
  | zero => simp [stageFrame]
  | succ s ih =>
    rw [Finset.sum_range_succ,stage_level_succ]
    have h : (s+1)^3 ≤ stageM s := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem pow_le_den (n : ℕ) : 2^n≤denAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ ih).trans (den_step n).1

private theorem shell_log {u : ℕ} {r ε : ℝ} (hr : (1:ℝ)/(4*((2:ℝ)^u)^2)≤r) :
    -Real.log (4*r*(((2:ℝ)^u)^(-ε))) ≤ (2+ε)*u*Real.log 2 := by
  have hp : 0<(2:ℝ)^u := by positivity
  have hr' : 0<r := lt_of_lt_of_le (by positivity) hr
  have hl := Real.log_le_log (by positivity : 0<(1:ℝ)/(4*((2:ℝ)^u)^2)) hr
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hr'.ne',
    Real.log_rpow hp,Real.log_pow]
  push_cast at hl ⊢
  linarith

private theorem first_cut_depth (n : ℕ) {δ : ℝ} (hd : 0<δ) (hn : n=cutoff δ hd) :
    (n:ℝ)*Real.log 2 ≤ max 0 (-Real.log δ) + Real.log 2 := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  cases n with
  | zero => simp; positivity
  | succ k =>
    have hprev : δ<layerWidth k := lt_of_not_ge (Nat.find_min (exists_cut δ hd) (by rw [←hn];omega : k<cutoff δ hd))
    have hden : 0<(denAt k:ℝ) := by exact_mod_cast gridDen_pos missionProgram k
    have H := Real.log_lt_log hd hprev
    change _<Real.log ((denAt k:ℝ)⁻¹) at H
    rw [Real.log_inv] at H
    have pow_le : (2:ℝ)^k≤denAt k := by exact_mod_cast pow_le_den k
    have L := Real.log_le_log (by positivity) pow_le
    rw [Real.log_pow] at L
    rw [Nat.cast_succ]
    linarith [le_max_right (0:ℝ) (-Real.log δ)]

/-- First intersections with the coarse radius and the smaller shell radius,
using layers of the actual staged probability measure. -/
theorem mission_cuts (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℝ,
    (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∃ lo hi : ℕ, lo≤hi ∧
      let J := stageAt hi+1
      let δ := 4*r*(((2:ℝ)^u)^(-ε))
      Real.log 2*(∑ i∈Finset.range J,(i:ℝ)^3) ≤ C*((u+3:ℕ):ℝ) ∧
        (missionTree.layer lo).width≤r ∧
        r≤((4*(J+2)+1:ℕ):ℝ)*(missionTree.layer lo).width ∧
        (missionTree.layer hi).width≤δ ∧ δ≤((2*(J+2):ℕ):ℝ)*(missionTree.layer hi).width := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(3+ε)*Real.log 2,by positivity,?_⟩
  have ht : Tendsto (fun u : ℕ => (2:ℝ)^u) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [((tendsto_rpow_neg_atTop hε).comp ht).eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with u hu
  intro r hr hr'
  let δ := 4*r*(((2:ℝ)^u)^(-ε))
  have hr0 : 0<r := lt_of_lt_of_le (by positivity) hr
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδr : δ≤r := by
    change (((2:ℝ)^u)^(-ε))<1/4 at hu
    dsimp [δ]; nlinarith [mul_lt_mul_of_pos_left hu hr0]
  let lo := cutoff r hr0
  let hi := cutoff δ hδ
  have hc := cut_width r hr0 hr'
  have hf := cut_width δ hδ (hδr.trans hr')
  have hle : lo≤hi := Nat.find_min' (exists_cut r hr0) (hf.1.trans hδr)
  refine ⟨lo,hi,hle,?_,hc.1,?_,hf.1,hf.2⟩
  · have hlevel := (cube_stage_level (stageAt hi)).trans (located_bounds hi).1
    have hl : (∑ i∈Finset.range (stageAt hi+1),(i:ℝ)^3) ≤ hi := by exact_mod_cast hlevel
    have hh := first_cut_depth hi hδ rfl
    have hlog : -Real.log δ ≤ (2+ε)*u*Real.log 2 := shell_log hr
    have hmax : max 0 (-Real.log δ) ≤ (2+ε)*u*Real.log 2 := max_le (by positivity) hlog
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl h2.le,Nat.cast_nonneg (α:=ℝ) u,mul_nonneg hε.le h2.le]
  · change r ≤ _*layerWidth lo
    apply hc.2.trans
    refine mul_le_mul_of_nonneg_right ?_ (by unfold layerWidth; positivity)
    exact_mod_cast (by have := stageAt_mono hle; omega : 2*(stageAt lo+3)≤4*(stageAt hi+1+2)+1)

end PiOrbitConstruction
