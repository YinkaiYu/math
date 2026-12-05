import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace PiBlocks

def Match {α : Type*} (w : ℕ → α) (i j k : ℕ) : Prop :=
  ∀ h < k, w (i+h) = w (j+h)

/-- Uniform sublinear excess of the common prefix over the distance between
two starts in an initial interval, with the scale explicitly quantified. -/
def Separated {α : Type*} (w : ℕ → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ i j L : ℕ, i < j → j ≤ 4*k →
    L ≤ k+1 → Match w i j L → (L:ℝ) ≤ ((j-i:ℕ):ℝ) + ε*k

private theorem hasRepeat {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    ∃ j, ∃ i < j, Match w i j k := by
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (fun f : Fin k => w (n+f)))
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨j,i,h,fun t ht => congrFun hij ⟨t,ht⟩⟩
  · exact ⟨i,j,h,fun t ht => congrFun hij.symm ⟨t,ht⟩⟩

/-- First starting position whose k-word already occurred at an earlier start. -/
noncomputable def firstRepeat {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : ℕ := by
  classical exact Nat.find (hasRepeat w k)

private theorem first_spec {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    ∃ i < firstRepeat w k, Match w i (firstRepeat w k) k := by
  classical exact Nat.find_spec (hasRepeat w k)

theorem first_le {α : Type*} [Finite α] {w : ℕ → α} {i j k : ℕ}
    (h : i < j) (hm : Match w i j k) : firstRepeat w k ≤ j := by
  classical exact Nat.find_min' (hasRepeat w k) ⟨i,h,hm⟩

private noncomputable def source {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :=
  Classical.choose (first_spec w k)

private theorem source_spec {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    source w k < firstRepeat w k ∧ Match w (source w k) (firstRepeat w k) k :=
  Classical.choose_spec (first_spec w k)

private theorem first_step {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    firstRepeat w k ≤ firstRepeat w (k+1) := by
  obtain ⟨hi,hm⟩ := source_spec w (k+1)
  exact first_le hi fun t ht => hm t (by omega)

private theorem same_source {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ)
    (hs : firstRepeat w k = firstRepeat w (k+1)) : source w k = source w (k+1) := by
  obtain ⟨hi,ho⟩ := source_spec w k
  obtain ⟨hj,hn⟩ := source_spec w (k+1)
  have hm (t : ℕ) (ht : t<k) : w (source w k+t) = w (source w (k+1)+t) := by
    rw [ho t ht,hs,hn t (by omega)]
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have := first_le h hm; omega
  · have := first_le h (fun t ht => (hm t ht).symm); omega

private theorem jump {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) (E : ℝ)
    (hE : 0 ≤ E) (hs : firstRepeat w k < firstRepeat w (k+1))
    (hrcap : (firstRepeat w (k+1):ℝ) < 2*k-2*E)
    (sep : ∀ i j L : ℕ, i<j → j≤4*k → L≤k+1 → Match w i j L →
      (L:ℝ) ≤ ((j-i:ℕ):ℝ) + E) : source w (k+1) < source w k := by
  let i := source w k
  let j := source w (k+1)
  let r := firstRepeat w k
  let s := firstRepeat w (k+1)
  obtain ⟨hi,ho⟩ := source_spec w k
  obtain ⟨hj,hn⟩ := source_spec w (k+1)
  change i<r at hi
  change j<s at hj
  change Match w i r k at ho
  change Match w j s (k+1) at hn
  change r<s at hs
  change (s:ℝ)<2*k-2*E at hrcap
  change j < i
  have hcapR : (s:ℝ) ≤ 2*k := by linarith
  have hcap : s ≤ 2*k := by exact_mod_cast hcapR
  have hOld := sep i r k hi (by omega) (by omega) ho
  have hNew := sep j s (k+1) hj (by omega) (by omega) hn
  rw [Nat.cast_sub hi.le] at hOld
  rw [Nat.cast_sub hj.le,Nat.cast_add_one] at hNew
  by_contra! hji
  let X := s-r
  let Y := j-i
  have hx : r+X=s := by dsimp [X]; omega
  have hy : i+Y=j := by dsimp [Y]; omega
  have hxR : (r:ℝ)+X=s := by exact_mod_cast hx
  have hyR : (i:ℝ)+Y=j := by exact_mod_cast hy
  have xu : (X:ℝ) + E < k := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have yu : (Y:ℝ) + E < k := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have xk : X<k := by exact_mod_cast (show (X:ℝ)<k by linarith)
  have yk : Y<k := by exact_mod_cast (show (Y:ℝ)<k by linarith)
  rcases lt_trichotomy X Y with h|h|h
  · have hm : Match w (i+X) j (k-X) := by
      intro n hN
      calc
        w (i+X+n) = w (r+(X+n)) := by rw [Nat.add_assoc,ho _ (by omega)]
        _ = w (j+n) := by rw [←Nat.add_assoc,hx]; exact (hn n (by omega)).symm
    have hz := sep (i+X) j (k-X) (by omega) (by omega) (by omega) hm
    rw [Nat.cast_sub xk.le,Nat.cast_sub (by omega : i+X ≤ j),Nat.cast_add] at hz
    linarith
  · have hm : Match w i r (k+1) := by
      intro n hn'
      by_cases hlt : n<k
      · exact ho n hlt
      · have nn : n=k := by omega
        have hi' : i+n=j+(n-Y) := by omega
        have hr' : r+n=s+(n-Y) := by omega
        rw [hi',hr']
        exact hn _ (by omega)
    have := first_le hi hm
    change s ≤ r at this
    omega
  · have hm : Match w (r+Y) s (k-Y) := by
      intro n hN
      calc
        w (r+Y+n) = w (i+(Y+n)) := by rw [Nat.add_assoc,←ho _ (by omega)]
        _ = w (s+n) := by rw [←Nat.add_assoc,hy]; exact hn n (by omega)
    have hz := sep (r+Y) s (k-Y) (by omega) (by omega) (by omega) hm
    rw [Nat.cast_sub yk.le,Nat.cast_sub (by omega : r+Y ≤ s),Nat.cast_add] at hz
    linarith

/-- Given uniform sublinear excess, the initial nonrepetition complexity is at
least (2-δ)k for arbitrarily large k, for every δ>0. -/
theorem initial_two {α : Type*} [Finite α] {w : ℕ → α} (h : Separated w)
    (δ : ℝ) (hd : 0<δ) (K : ℕ) : ∃ k ≥ K, (2-δ)*k < firstRepeat w k := by
  by_contra! hsmall
  let ε := min (δ/8) (1/4)
  have he : 0<ε := by dsimp [ε]; positivity
  have heu : ε≤δ/8 := min_le_left _ _
  have hev : ε≤1/4 := min_le_right _ _
  obtain ⟨A,hA⟩ := h ε he
  obtain ⟨T,hT⟩ := exists_nat_gt (4/δ)
  let M := max K (max A T)
  have dd (k : ℕ) (hk : M≤k) : 4 < δ*k := by
    have hkT : T≤k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have := (div_lt_iff₀ hd).mp (hT.trans_le (by exact_mod_cast hkT : (T:ℝ)≤k))
    linarith
  have step (k : ℕ) (hk : M≤k) : source w (k+1) ≤ source w k ∧
      (firstRepeat w k < firstRepeat w (k+1) → source w (k+1) < source w k) := by
    by_cases eq : firstRepeat w k = firstRepeat w (k+1)
    · exact ⟨(same_source w k eq).symm.le,by omega⟩
    have hj : firstRepeat w k < firstRepeat w (k+1) := lt_of_le_of_ne (first_step w k) eq
    have hs := hsmall (k+1) (show K≤k+1 from (le_max_left _ _).trans (hk.trans (by omega)))
    rw [Nat.cast_add_one] at hs
    have hur := mul_le_mul_of_nonneg_right heu (Nat.cast_nonneg (α:=ℝ) k)
    have cap : (firstRepeat w (k+1):ℝ)<2*k-2*(ε*k) := by nlinarith [dd k hk]
    have hz := jump w k (ε*k) (by positivity) hj cap (hA k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)))
    exact ⟨hz.le,fun _ => hz⟩
  let P := fun n : ℕ => ∃ k ≥ M, source w k = n
  have hex : ∃ n, P n := ⟨source w M,M,le_rfl,rfl⟩
  classical
  obtain ⟨J,hMJ,hJ⟩ := Nat.find_spec hex
  have const (k : ℕ) (hk : J≤k) : source w k=Nat.find hex ∧ firstRepeat w k=firstRepeat w J := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨hJ,rfl⟩
    | succ k hk ih =>
      obtain ⟨hle,strict⟩ := step k (hMJ.trans hk)
      have hmin := Nat.find_min' hex (show P (source w (k+1)) from ⟨k+1,by omega,rfl⟩)
      have hs : firstRepeat w k=firstRepeat w (k+1) := by
        by_contra ne
        have := strict (lt_of_le_of_ne (first_step w k) ne)
        omega
      exact ⟨by omega,hs.symm.trans ih.2⟩
  let k := 2*(firstRepeat w J)+J+1
  have hJk : J≤k := by dsimp [k]; omega
  obtain ⟨_,hq⟩ := const k hJk
  obtain ⟨hi,hm⟩ := source_spec w k
  have sep := hA k ((le_max_left _ _).trans ((le_max_right _ _).trans (hMJ.trans hJk)))
    (source w k) (firstRepeat w k) k hi (by dsimp [k] at *; omega) (by omega) hm
  rw [Nat.cast_sub hi.le,hq] at sep
  have hev' := mul_le_mul_of_nonneg_right hev (Nat.cast_nonneg (α:=ℝ) k)
  have bound : 2*(firstRepeat w J:ℝ)<k := by exact_mod_cast (show 2*firstRepeat w J<k by dsimp [k]; omega)
  linarith [Nat.cast_nonneg (α:=ℝ) (source w k)]

end PiBlocks
