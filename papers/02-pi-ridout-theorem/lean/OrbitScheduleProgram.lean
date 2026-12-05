import OrbitGridProgram
import OrbitSchedule

open Filter
namespace PiOrbitConstruction

structure Frame where
  level : ℕ
  den : ℕ

def nextFrame (s : ℕ) (f : Frame) : Frame :=
  let b := stageBase s
  let k := Nat.clog b (2*f.den)
  let m := (s+1)^3*(k+stageLen s+1)
  ⟨f.level+1+m,b^(k+m)⟩

def stageFrame : ℕ → Frame
  | 0 => ⟨0,1⟩
  | s+1 => nextFrame s (stageFrame s)

def stageK (s : ℕ) := Nat.clog (stageBase s) (2*(stageFrame s).den)
def stageM (s : ℕ) := (s+1)^3*(stageK s+stageLen s+1)

theorem stage_level_succ (s : ℕ) : (stageFrame (s+1)).level=(stageFrame s).level+1+stageM s := rfl
theorem stage_den_succ (s : ℕ) : (stageFrame (s+1)).den=(stageBase s)^(stageK s+stageM s) := rfl

theorem stage_strict : StrictMono (fun s => (stageFrame s).level) :=
  strictMono_nat_of_lt_succ fun s => by change _ < (stageFrame (s+1)).level; rw [stage_level_succ]; omega

private theorem located (n : ℕ) : ∃ s : ℕ, n < (stageFrame (s+1)).level :=
  ⟨n,stage_strict.id_le (n+1)⟩

noncomputable def stageAt (n : ℕ) := Nat.find (located n)

theorem stageAt_eq {n s : ℕ} (h : (stageFrame s).level≤n) (hh : n<(stageFrame (s+1)).level) :
    stageAt n = s := by
  apply Nat.le_antisymm (Nat.find_min' (located n) hh)
  by_contra! lt
  change stageAt n < s at lt
  have old := Nat.find_spec (located n)
  change n<(stageFrame (stageAt n +1)).level at old
  have le : (stageFrame (stageAt n+1)).level ≤ (stageFrame s).level := stage_strict.monotone (show stageAt n + 1 ≤ s by omega)
  omega

def digitOp (s t : ℕ) : GridOp :=
  if (s+1) ∣ t+1 then .free (stageBase s) (base_bounds s).1
  else .fixed (stageBase s) (base_bounds s).1 (stageLetter s t)

noncomputable def missionProgram (n : ℕ) : GridOp :=
  let s := stageAt n
  if n=(stageFrame s).level then .switch (stageBase s) (base_bounds s).1
  else digitOp s (n-((stageFrame s).level+1))

theorem mission_switch (s : ℕ) :
    missionProgram (stageFrame s).level=.switch (stageBase s) (base_bounds s).1 := by
  have he := stageAt_eq (n:=(stageFrame s).level) (s:=s) le_rfl (stage_strict (Nat.lt_succ_self s))
  simp [missionProgram,he]

theorem mission_digit (s t : ℕ) (ht : t<stageM s) :
    missionProgram ((stageFrame s).level+1+t)=digitOp s t := by
  have he := stageAt_eq (s:=s) (show (stageFrame s).level≤(stageFrame s).level+1+t by omega)
    (by rw [stage_level_succ];omega)
  simp [missionProgram,he,show (stageFrame s).level+1+t≠(stageFrame s).level by omega]

theorem stageM_large (s : ℕ) : s+1 ≤ stageM s := by
  unfold stageM
  have h₁ : 1 ≤ (s+1)^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) 2)
  have h₂ : 1 ≤ stageK s+stageLen s+1 := by omega
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (s+1) h₁, Nat.mul_le_mul_left ((s+1)^2*(s+1)) h₂]

theorem mission_free : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (missionProgram n).branches := by
  intro N
  refine ⟨(stageFrame N).level+1+N,by omega,?_⟩
  rw [mission_digit N N (by have := stageM_large N; omega)]
  simp [digitOp,GridOp.branches,(base_bounds N).1]

noncomputable def missionTree := programTree missionProgram mission_free

private theorem base_step (s t d : ℕ) : (digitOp s t).nextDen d=d*stageBase s := by
  unfold digitOp;split <;> rfl

theorem digit_den_formula (s : ℕ) (h : gridDen missionProgram (stageFrame s).level=(stageFrame s).den)
    (t : ℕ) (ht : t ≤ stageM s) :
    gridDen missionProgram ((stageFrame s).level+1+t) = (stageBase s)^(stageK s+t) := by
  induction t with
  | zero => simp [gridDen,mission_switch,h,GridOp.nextDen,switchedDen,stageK]
  | succ t ih =>
    rw [show (stageFrame s).level+1+(t+1) = ((stageFrame s).level+1+t)+1 by omega,
      gridDen,mission_digit _ _ (by omega),base_step, ih (by omega),show stageK s+(t+1) = (stageK s+t)+1 by omega,pow_succ]

theorem mission_frame_den (s : ℕ) :
    gridDen missionProgram (stageFrame s).level=(stageFrame s).den := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stage_level_succ,stage_den_succ]; exact digit_den_formula s ih _ le_rfl

theorem mission_digit_den (s t : ℕ) (ht : t ≤ stageM s) :
    gridDen missionProgram ((stageFrame s).level+1+t)=(stageBase s)^(stageK s+t) :=
  digit_den_formula s (mission_frame_den s) t ht

end PiOrbitConstruction
