import OrbitTreeMeasure
import OrbitGridSwitch

open MeasureTheory Filter Set

namespace PiOrbitConstruction

inductive GridOp where
  | switch (b : ℕ) (hb : 2≤b)
  | fixed (b : ℕ) (hb : 2≤b) (a : Fin b)
  | free (b : ℕ) (hb : 2≤b)

namespace GridOp

def branches : GridOp → ℕ
  | .switch _ _ => 1
  | .fixed _ _ _ => 1
  | .free b _ => b

theorem branches_pos (op : GridOp) : 0 < op.branches := by
  cases op <;> simp [branches]; omega

def nextDen : GridOp → ℕ → ℕ
  | .switch b _, d => switchedDen b d
  | .fixed b _ _, d => d*b
  | .free b _, d => d*b

theorem nextDen_pos (op : GridOp) {d : ℕ} (hd : 0<d) : 0 < op.nextDen d := by
  cases op with
  | switch b hb => exact lt_of_lt_of_le (by omega) (switched_scale hb hd).1
  | fixed b hb a => exact Nat.mul_pos hd (by omega)
  | free b hb => exact Nat.mul_pos hd (by omega)

noncomputable def nextLabel : (op : GridOp) → ℕ → ℤ → Fin op.branches → ℤ
  | .switch b _, d, i, _ => switchedLabel d (switchedDen b d) i
  | .fixed b _ a, _, i, _ => childLabel b i a
  | .free b _, _, i, j => childLabel b i j

theorem nextLabel_injective (op : GridOp) {d : ℕ} (hd : 0<d) :
    Function.Injective (fun p : ℤ × Fin op.branches => op.nextLabel d p.1 p.2) := by
  cases op with
  | switch b hb =>
    rintro ⟨i,a⟩ ⟨j,c⟩ eq
    exact Prod.ext ((switch_strictMono hd (switched_scale hb hd).1).injective eq)
      (Subsingleton.elim (α:=Fin 1) a c)
  | fixed b hb z =>
    rintro ⟨i,a⟩ ⟨j,c⟩ eq
    have h : (i,z)=(j,z) := child_injective (by omega : 0<b) eq
    exact Prod.ext (show i=j from congrArg (fun t : ℤ×Fin b => t.1) h) (Subsingleton.elim (α:=Fin 1) a c)
  | free b hb => exact child_injective (by omega : 0<b)

theorem nextLabel_subset (op : GridOp) {d : ℕ} (hd : 0<d) (i : ℤ) (j : Fin op.branches) :
    cell (op.nextDen d) (op.nextLabel d i j) ⊆ cell d i := by
  cases op with
  | switch b hb => exact switch_subset hd (switched_scale hb hd).1 i
  | fixed b hb z => exact digit_subset (by omega : 0<b) hd i z
  | free b hb => exact digit_subset (by omega : 0<b) hd i j

end GridOp

variable (prog : ℕ → GridOp)

def gridDen : ℕ → ℕ
  | 0 => 1
  | n+1 => (prog n).nextDen (gridDen n)

def gridCount : ℕ → ℕ
  | 0 => 1
  | n+1 => gridCount n * (prog n).branches

noncomputable def gridLabel : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, j =>
    (prog n).nextLabel (gridDen prog n) (gridLabel n (j/(prog n).branches))
      ⟨j % (prog n).branches, Nat.mod_lt _ (prog n).branches_pos⟩

theorem gridDen_pos (n : ℕ) : 0 < gridDen prog n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact (prog n).nextDen_pos ih

theorem gridCount_pos (n : ℕ) : 0 < gridCount prog n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (prog n).branches_pos

theorem gridLabel_injective (n : ℕ) : Set.InjOn (gridLabel prog n) (Iio (gridCount prog n)) := by
  induction n with
  | zero =>
    intro i hi j hj _
    change i<1 at hi
    change j<1 at hj
    omega
  | succ n ih =>
    intro i hi j hj eq
    let b := (prog n).branches
    have hb : 0<b := (prog n).branches_pos
    let parts := fun i : ℕ => (gridLabel prog n (i/b), (⟨i%b,Nat.mod_lt i hb⟩ : Fin b))
    have same : parts i=parts j := (prog n).nextLabel_injective (gridDen_pos prog n) eq
    have divEq : i/b=j/b := ih ((Nat.div_lt_iff_lt_mul hb).mpr hi)
      ((Nat.div_lt_iff_lt_mul hb).mpr hj) (congrArg Prod.fst same)
    have modEq : i%b=j%b := congrArg (fun a : ℤ×Fin b => a.2.val) same
    have h := Nat.div_add_mod i b
    rw [divEq,modEq,Nat.div_add_mod] at h
    exact h.symm

theorem gridCount_tendsto (hfree : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (prog n).branches) :
    Tendsto (gridCount prog) atTop atTop := by
  have mono : Monotone (gridCount prog) := monotone_nat_of_le_succ fun n =>
    Nat.le_mul_of_pos_right _ (prog n).branches_pos
  apply mono.tendsto_atTop_atTop
  intro K
  induction K with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn,hb⟩ := hfree m
    have hlo := hm.trans (mono hn)
    have hdouble := Nat.mul_le_mul_left (gridCount prog n) hb
    have hpos := gridCount_pos prog n
    refine ⟨n+1,?_⟩
    change K+1 ≤ gridCount prog n*(prog n).branches
    omega

/-- The root is [0,1] and each program instruction gives one ranked
refinement, including switches between incommensurable bases. -/
noncomputable def programTree (hfree : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (prog n).branches) :
    PiOrbitPacking.UniformGridTree where
  count := gridCount prog
  branch n := (prog n).branches
  width n := (gridDen prog n : ℝ)⁻¹
  label := gridLabel prog
  count_pos := gridCount_pos prog
  branch_pos n := (prog n).branches_pos
  width_pos n := inv_pos.mpr (by exact_mod_cast gridDen_pos prog n)
  count_succ _ := rfl
  injective := gridLabel_injective prog
  nest n j _ := by
    let op := prog n
    let digit : Fin op.branches := ⟨j%op.branches,Nat.mod_lt _ op.branches_pos⟩
    have h := op.nextLabel_subset (gridDen_pos prog n) (gridLabel prog n (j/op.branches)) digit
    have hp : 0 < (gridDen prog (n+1):ℝ) := by exact_mod_cast gridDen_pos prog _
    have origin : (gridLabel prog (n+1) j:ℝ)/gridDen prog (n+1) ≤
        ((gridLabel prog (n+1) j:ℝ)+1)/gridDen prog (n+1) :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    exact (by simpa only [div_eq_mul_inv] using (Set.Icc_subset_Icc_iff origin).mp h)
  grows := gridCount_tendsto prog hfree

variable (hfree : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (prog n).branches)

@[simp] theorem program_layer_width (n : ℕ) :
    ((programTree prog hfree).layer n).width = (gridDen prog n : ℝ)⁻¹ := rfl

@[simp] theorem program_layer_card (n : ℕ) :
    ((programTree prog hfree).layer n).cells.card = gridCount prog n :=
  (programTree prog hfree).layer_card n

theorem program_ae_unit :
    ∀ᵐ x ∂(programTree prog hfree).measure, x∈Icc (0:ℝ) 1 := by
  apply (programTree prog hfree).ae_mem_interval
  intro j hj
  norm_num [programTree,gridLabel,gridDen]

end PiOrbitConstruction
