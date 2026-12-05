import OrbitStageCountBridge

open MeasureTheory
open scoped BigOperators
namespace PiOrbitPacking

/-- Operation-by-operation record of stage switches and copied/free digits.
All bounds here concern single operations of the actual interval tree. -/
structure StageLevels (μ : Measure ℝ) where
  layer : ℕ → GridLayer μ
  level : ℕ → ℕ
  base : ℕ → ℕ
  digits : ℕ → ℕ
  level_zero : level 0=0
  level_next : ∀ s, level (s+1)=level s+1+digits s
  base_bounds : ∀ s, 2 ≤ base s ∧ base s ≤ (s + 1) + 2
  digits_big : ∀ s, (s+1)^3≤digits s
  root_width : (layer 0).width=1
  switch_upper : ∀ s, 2*(layer (level s+1)).width ≤ (layer (level s)).width
  switch_lower : ∀ s, (layer (level s)).width≤(2*(base s):ℕ)*(layer (level s+1)).width
  switch_count : ∀ s, (layer (level s+1)).cells.card=(layer (level s)).cells.card
  digit_width : ∀ s h, h<digits s →
    (layer (level s+1+(h+1))).width*(base s)=(layer (level s+1+h)).width
  digit_count : ∀ s h, h<digits s →
    (layer (level s+1+(h+1))).cells.card=(layer (level s+1+h)).cells.card*
      (if (s+1)∣(h+1) then base s else 1)

namespace StageLevels
variable {μ : Measure ℝ} (T : StageLevels μ)

theorem level_strict : StrictMono T.level :=
  strictMono_nat_of_lt_succ (fun s => by rw [T.level_next]; omega)

theorem owner (n : ℕ) : ∃ s : ℕ, T.level s≤n ∧ n<T.level (s+1) := by
  induction n with
  | zero => exact ⟨0,T.level_zero.le,by simpa only [T.level_zero] using T.level_strict (show 0<1 by decide)⟩
  | succ n ih =>
    obtain ⟨s,hl,hr⟩ := ih
    by_cases h : n+1<T.level (s+1)
    · exact ⟨s,by omega,h⟩
    · exact ⟨s+1,by omega,by have ht : T.level (s+1)<T.level (s+1+1) := T.level_strict (by omega); omega⟩

private noncomputable def scost (s : ℕ) : ℝ :=
  Real.log (T.layer (T.level s)).width - Real.log (T.layer (T.level s+1)).width

private theorem scost_le (s : ℕ) : T.scost s≤Real.log (2*T.base s:ℕ) := by
  have h := Real.log_le_log (T.layer _).width_pos (T.switch_lower s)
  rw [Real.log_mul (by have := (T.base_bounds s).1; positivity) (T.layer _).width_pos.ne'] at h
  dsimp [scost]
  linarith

private theorem digit_depth (s h : ℕ) (hh : h≤T.digits s) :
    Real.log (T.layer (T.level s+1+h)).width =
      Real.log (T.layer (T.level s+1)).width - h*Real.log (T.base s) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hb : (T.base s:ℝ)≠0 := by exact_mod_cast (show T.base s≠0 by have := T.base_bounds s; omega)
    have he := congrArg Real.log (T.digit_width s h (by omega))
    rw [Real.log_mul (T.layer _).width_pos.ne' hb,ih (by omega)] at he
    push_cast
    linarith

private theorem digit_branches (s h : ℕ) (hh : h≤T.digits s) :
    (T.layer (T.level s+1+h)).cells.card=(T.layer (T.level s)).cells.card*(T.base s)^(h/(s+1)) := by
  induction h with
  | zero => simp [T.switch_count]
  | succ h ih =>
    rw [T.digit_count s h (by omega),ih (by omega)]
    by_cases hd : s+1∣h+1
    · rw [ite_eq_left hd,Nat.succ_div_of_dvd hd,pow_succ,Nat.mul_assoc]
    · rw [ite_eq_right hd,Nat.succ_div_of_not_dvd hd,Nat.mul_one]

private def used (s n : ℕ) : ℕ := n-(T.level s+1)
private noncomputable def paid (s n : ℕ) : ℝ := if T.level s<n then T.scost s else 0

private theorem local_count (s n : ℕ) (hn : T.level s≤n) (hn' : n≤T.level (s+1)) :
    (T.layer n).cells.card=(T.layer (T.level s)).cells.card*(T.base s)^(T.used s n/(s+1)) := by
  rw [T.level_next] at hn'
  by_cases eq : n=T.level s
  · simp [eq,used]
  · have hn'' : T.level s+1+(T.used s n)=n := by dsimp [used]; omega
    simpa only [hn''] using T.digit_branches s (T.used s n) (by dsimp [used]; omega)

private theorem local_depth (s n : ℕ) (hn : T.level s≤n) (hn' : n≤T.level (s+1)) :
    Real.log (T.layer (T.level s)).width-Real.log (T.layer n).width=
      T.paid s n+(T.used s n)*Real.log (T.base s) := by
  rw [T.level_next] at hn'
  by_cases eq : n=T.level s
  · simp [eq,paid,used]
  · have hn'' : T.level s+1+(T.used s n)=n := by dsimp [used]; omega
    have h := T.digit_depth s (T.used s n) (by dsimp [used]; omega)
    rw [hn''] at h
    rw [paid,ite_eq_left (by omega)]
    dsimp [scost]
    linarith

noncomputable def piece (s a b : ℕ) : StageSlice :=
  ⟨s+1,T.base s,T.used s a,T.used s b - T.used s a,T.paid s b - T.paid s a⟩

theorem piece_spec (s a b : ℕ) (h1 : T.level s≤a) (h2 : a≤b) (h3 : b≤T.level (s+1)) :
    let p := T.piece s a b
    p.stage=s+1 ∧ p.base=T.base s ∧
    p.switchCost≤Real.log (2*T.base s:ℕ) ∧
    Real.log (T.layer a).width-Real.log (T.layer b).width=p.shrink ∧
    (T.layer b).cells.card=(T.layer a).cells.card*p.base^p.free := by
  let p := T.piece s a b
  have hu : T.used s a≤T.used s b := Nat.sub_le_sub_right h2 _
  have hlen : p.start+p.length=T.used s b := by dsimp [p,piece]; omega
  have hratio : T.used s a/(s+1)≤T.used s b/(s+1) := Nat.div_le_div_right hu
  have hfree : T.used s a/(s+1)+p.free=T.used s b/(s+1) := by
    rw [p.free_eq,hlen]
    change _+(T.used s b/(s+1)-T.used s a/(s+1))=_
    omega
  change p.stage=_ ∧ p.base=_ ∧ _ ∧ _ ∧ _
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · have hn := Real.log_nonneg (show (1:ℝ)≤(2*T.base s:ℕ) by exact_mod_cast (show 1≤2*T.base s by have := T.base_bounds s; omega))
    dsimp only [p,piece,paid]
    split_ifs with hb ha ha <;> linarith [T.scost_le s]
  · have h₁ := T.local_depth s a h1 (h2.trans h3)
    have h₂ := T.local_depth s b (h1.trans h2) h3
    dsimp only [p,piece,StageSlice.shrink]
    rw [Nat.cast_sub hu]
    linarith
  · rw [T.local_count s a h1 (h2.trans h3),T.local_count s b (h1.trans h2) h3,
      show p.base=T.base s from rfl,Nat.mul_assoc,←pow_add,hfree]

end StageLevels
end PiOrbitPacking
