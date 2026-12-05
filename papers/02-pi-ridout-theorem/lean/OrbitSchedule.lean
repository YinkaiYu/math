import Mathlib

namespace PiOrbitConstruction

/-! Every base and nonempty finite periodic template is scheduled cofinally,
with the stage number bounding the size of the base. -/

abbrev Job := ℕ × List ℕ

def rawJob (j : ℕ) : Job :=
  ((Encodable.decode (α:=Job) (Nat.unpair j).1)).getD (0,[])

def stageBase (s : ℕ) : ℕ := min (rawJob s).1 (s+1) + 2
def stageLen (s : ℕ) : ℕ := max 1 (rawJob s).2.length

theorem base_bounds (s : ℕ) : 2 ≤ stageBase s ∧ stageBase s ≤ (s+1)+2 := by
  unfold stageBase; omega
theorem stageLen_pos (s : ℕ) : 0<stageLen s := by unfold stageLen; omega

def stageLetter (s n : ℕ) : Fin (stageBase s) :=
  ⟨((rawJob s).2[n % stageLen s]?.getD 0) % stageBase s,
    Nat.mod_lt _ (by have := base_bounds s; omega)⟩

/-- A prescribed nonempty period word is copied at arbitrarily late stages.
The equality of letters is expressed in the ambient natural numbers. -/
theorem schedule_cofinal {b l : ℕ} (hb : 2≤b) (hl : 0<l) (v : Fin l → Fin b) (N : ℕ) :
    ∃ s ≥ N, stageBase s = b ∧ stageLen s = l ∧
      ∀ n : ℕ, (stageLetter s n).val = (v ⟨n%l,Nat.mod_lt n hl⟩).val := by
  let job : Job := (b-2,List.ofFn (fun i : Fin l => (v i).val))
  let s := Nat.pair (Encodable.encode job) (max N b)
  have hs : max N b ≤ s := Nat.right_le_pair _ _
  have hjob : rawJob s = job := by
    unfold rawJob s
    rw [Nat.unpair_pair]
    exact congrArg (fun o : Option Job => o.getD (0,[])) (Encodable.encodek job)
  have hbase : stageBase s = b := by simp only [stageBase,hjob,job]; omega
  have hlen : stageLen s = l := by simp only [stageLen,hjob,job,List.length_ofFn]; omega
  refine ⟨s,by omega,hbase,hlen,?_⟩
  intro n
  have hn : n%l<l := Nat.mod_lt _ hl
  simp [stageLetter,hjob,job,hlen,hbase,hn,Nat.mod_eq_of_lt (v _).isLt]

end PiOrbitConstruction
