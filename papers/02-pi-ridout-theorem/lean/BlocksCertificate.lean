import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Algebra.Ring.Int.Defs

namespace PiBlocks

/-- The difference of two translated block sums that is relevant to a two-word coding. -/
def Rule (w : ℕ → ℤ) (a k l : ℕ) : Prop :=
  ∀ j ≤ k + l, w (a+j+k+l) + w (a+j+k) = w (a+j+l) + w (a+j)

/-- The six shifted difference operators used by the finite certificate. -/
def pairs : List (ℕ × ℕ) := [(1,0),(2,0),(3,0),(1,2),(1,4),(6,0)]

private def digit (w : List Bool) (i : ℕ) : ℕ := (w[i]?.getD false).toNat

private def ends (w : List Bool) (k l : ℕ) : Bool :=
  let d := k+l
  let a := w.length - (2*d+1)
  decide (2*d+1 ≤ w.length) && (List.range (d+1)).all (fun j =>
    digit w (a+j+k+l) + digit w (a+j+k) == digit w (a+j+l) + digit w (a+j))

private def survives (w : List Bool) : Bool :=
  !(pairs.any fun p => ends w p.1 p.2)

private def survivors : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => ((survivors n).flatMap (fun w => [w++[false],w++[true]])).filter survives

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exhausted : survivors 15 = [] := by decide

private def bitsUpTo (f : ℕ → Bool) (n : ℕ) := (List.range n).map f

private theorem digit_bitsUpTo (f : ℕ → Bool) {i n : ℕ} (h : i < n) :
    digit (bitsUpTo f n) i = (f i).toNat := by
  simp [digit, bitsUpTo, h]

private theorem witness {n : ℕ} {f : ℕ → Bool} (hw : survives (bitsUpTo f n) = false) :
    ∃ a k l : ℕ, (k,l) ∈ pairs ∧ a+2*(k+l)<n ∧ Rule (fun j => ((f j).toNat : ℤ)) a k l := by
  have h : pairs.any (fun p => ends (bitsUpTo f n) p.1 p.2) = true := by
    simpa [survives] using hw
  obtain ⟨⟨k,l⟩, hmem, hends⟩ := List.any_eq_true.mp h
  have hends' : 2*(k+l)+1 ≤ n ∧ ∀ j < k+l+1,
      digit (bitsUpTo f n) (n-(2*(k+l)+1)+j+k+l) + digit (bitsUpTo f n) (n-(2*(k+l)+1)+j+k) =
      digit (bitsUpTo f n) (n-(2*(k+l)+1)+j+l) + digit (bitsUpTo f n) (n-(2*(k+l)+1)+j) := by
    simpa [ends, bitsUpTo, List.all_eq_true] using hends
  refine ⟨n-(2*(k+l)+1), k, l, hmem, by omega, ?_⟩
  intro j hj
  have hrel := hends'.2 j (by omega)
  rw [digit_bitsUpTo f (by omega), digit_bitsUpTo f (by omega), digit_bitsUpTo f (by omega),
    digit_bitsUpTo f (by omega)] at hrel
  dsimp only
  omega

private theorem cover_or_survive (f : ℕ → Bool) (n : ℕ) :
    (∃ a k l : ℕ, (k,l) ∈ pairs ∧ a+2*(k+l)<n ∧ Rule (fun j => ((f j).toNat : ℤ)) a k l) ∨
    bitsUpTo f n ∈ survivors n := by
  induction n with
  | zero => right; simp [bitsUpTo, survivors]
  | succ n ih =>
    rcases ih with ⟨a,k,l,hm,hn,hr⟩ | hs
    · exact Or.inl ⟨a,k,l,hm,by omega,hr⟩
    by_cases h : survives (bitsUpTo f (n+1)) = true
    · right
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨bitsUpTo f n,hs,?_⟩,h⟩
      cases hf : f n <;> simp [bitsUpTo, List.range_succ, hf]
    · exact Or.inl (witness (by simpa using h))

/-- A fifteen-block stretch over two arbitrary integer templates has a short
shift relation. The finite exhaustion is checked by the kernel. -/
theorem fifteen_certificate (w : ℕ → ℤ) (u v : ℤ)
    (hw : ∀ j < 15, w j = u ∨ w j = v) :
    ∃ a k l : ℕ, (k,l) ∈ pairs ∧ a+2*(k+l)<15 ∧ Rule w a k l := by
  let f : ℕ → Bool := fun j => decide (w j = v)
  have rep (j : ℕ) (hj : j<15) : w j = u + (v-u)*(f j).toNat := by
    by_cases hv : w j = v
    · simp [f, hv] <;> omega
    · have hu := (hw j hj).resolve_right hv
      simp only [f, hv, decide_false, Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero]
      exact hu
  obtain ⟨a,k,l,hm,hn,hr⟩ | hbad := cover_or_survive f 15
  · refine ⟨a,k,l,hm,hn,?_⟩
    intro j hj
    have big := congrArg (fun z : ℤ => (v-u)*z) (hr j hj)
    rw [rep _ (by omega),rep _ (by omega),rep _ (by omega),rep _ (by omega)]
    simp only [mul_add] at big
    omega
  · simp [exhausted] at hbad

theorem pair_bounds {k l : ℕ} (h : (k,l) ∈ pairs) : 1 ≤ k ∧ k+l ≤ 6 := by
  simp [pairs] at h
  omega

end PiBlocks
