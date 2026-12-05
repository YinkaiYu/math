import OrbitStageCountLevels

open MeasureTheory
open scoped BigOperators
namespace PiOrbitPacking.StageLevels
variable {μ : Measure ℝ} (T : StageLevels μ)

def clip (s n : ℕ) := max (T.level s) (min n (T.level (s+1)))

private theorem clip_delta (g : ℕ → ℝ) (s n : ℕ) :
    g (T.clip s n)-g (T.level s)=g (min n (T.level (s+1)))-g (min n (T.level s)) := by
  have h := (T.level_strict (show s<s+1 by omega)).le
  unfold clip
  rcases le_total n (T.level s) with h'|h'
  · rw [min_eq_left h',min_eq_left (h'.trans h),max_eq_left h']; simp
  · rw [min_eq_right h',max_eq_right (le_min h' h)]

private theorem running (g : ℕ → ℝ) (a b J : ℕ) :
    (∑ s∈Finset.range J,(g (T.clip s b)-g (T.clip s a))) =
      g (min b (T.level J))-g (min a (T.level J)) := by
  induction J with
  | zero => simp [T.level_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    linarith only [T.clip_delta g j a,T.clip_delta g j b]

noncomputable def slices (a b : ℕ) (s : ℕ) : StageSlice :=
  T.piece s (T.clip s a) (T.clip s b)

theorem slices_spec (a b : ℕ) (hab : a≤b) (s : ℕ) :
    let p := T.slices a b s
    p.stage=s+1 ∧ p.base=T.base s ∧ p.switchCost≤Real.log (2*T.base s:ℕ) ∧
    Real.log (T.layer (T.clip s a)).width-Real.log (T.layer (T.clip s b)).width=p.shrink ∧
    (T.layer (T.clip s b)).cells.card=(T.layer (T.clip s a)).cells.card*p.base^p.free := by
  apply T.piece_spec
  · exact le_max_left _ _
  · exact max_le_max_left _ (min_le_min_right _ hab)
  · exact max_le ((T.level_strict (by omega)).le) (min_le_right _ _)

theorem log_ratio_of_slices (a b J : ℕ) (hab : a≤b) (hlim : b≤T.level J) :
    Real.log ((T.layer a).width/(T.layer b).width)=
      ∑ s : Fin J, (T.slices a b s).shrink := by
  rw [Real.log_div (T.layer _).width_pos.ne' (T.layer _).width_pos.ne',Fin.sum_univ_eq_sum_range (fun i => (T.slices a b i).shrink)]
  have h := T.running (fun n => -Real.log (T.layer n).width) a b J
  simp only [min_eq_left hlim,min_eq_left (hab.trans hlim),neg_sub_neg] at h
  apply h.symm.trans
  exact Finset.sum_congr rfl (fun s _ => (T.slices_spec a b hab s).2.2.2.1)

theorem card_of_slices (a b J : ℕ) (hab : a≤b) (hlim : b≤T.level J) :
    (T.layer b).cells.card=(T.layer a).cells.card*∏ s : Fin J, (T.slices a b s).base^(T.slices a b s).free := by
  let S := T.slices a b
  have hn (s : ℕ) : 0<(S s).base := (T.slices_spec a b hab s).2.1 ▸ (by have := T.base_bounds s; omega)
  have hh := T.running (fun n => Real.log (T.layer n).cells.card) a b J
  simp only [min_eq_left hlim,min_eq_left (hab.trans hlim)] at hh
  have he (s : ℕ) : Real.log (T.layer (T.clip s b)).cells.card -
      Real.log (T.layer (T.clip s a)).cells.card = ((S s).free:ℝ)*Real.log (S s).base := by
    rw [(T.slices_spec a b hab s).2.2.2.2,Nat.cast_mul,Nat.cast_pow,Real.log_mul
      (by exact_mod_cast (T.layer _).nonempty.card_pos.ne')
      (pow_ne_zero _ (by exact_mod_cast (hn s).ne')),Real.log_pow]
    ring
  simp_rw [he] at hh
  rw [Fin.prod_univ_eq_prod_range (fun i => (T.slices a b i).base^(T.slices a b i).free)]
  apply Nat.cast_injective (R:=ℝ)
  apply Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; exact_mod_cast (T.layer b).nonempty.card_pos)
    (by apply Set.mem_Ioi.mpr; exact_mod_cast (Nat.mul_pos (T.layer a).nonempty.card_pos (Finset.prod_pos (s:=Finset.range J) (fun s _ => pow_pos (hn s) (S s).free))))
  rw [Nat.cast_mul,Nat.cast_prod,Real.log_mul (by exact_mod_cast (T.layer a).nonempty.card_pos.ne')
    (Finset.prod_ne_zero_iff.mpr (fun s _ => by exact_mod_cast (Nat.pow_pos (hn s)).ne')),
    Real.log_prod (fun s _ => by exact_mod_cast (Nat.pow_pos (hn s)).ne')]
  simp only [Nat.cast_pow,Real.log_pow]
  dsimp only [S] at hh
  linarith only [hh]

end PiOrbitPacking.StageLevels
