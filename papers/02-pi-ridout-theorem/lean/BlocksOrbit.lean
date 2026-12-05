import BlocksCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace PiBlocks

/-- The integer represented by the j-th nonoverlapping t-digit block after
i radix-b digits, with initial zeros allowed. -/
noncomputable def block (x : ℝ) (b i t j : ℕ) : ℤ :=
  ⌊x * (b:ℝ)^(i+(j+1)*t)⌋ - (b^t : ℕ) * ⌊x * (b:ℝ)^(i+j*t)⌋

private def diff (F : ℕ → ℤ) (a k l j : ℕ) : ℤ :=
  F (a+j+k+l)+F (a+j+k)-F (a+j+l)-F (a+j)

private theorem iterate (F : ℕ → ℤ) (B : ℤ) {a k l : ℕ}
    (h : Rule (fun j => F (j+1)-B*F j) a k l) :
    ∀ j ≤ k+l+1, diff F a k l j = B^j * diff F a k l 0 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hr := h j (by omega)
    dsimp only at hr
    have hs : diff F a k l (j+1) = B * diff F a k l j := by
      unfold diff
      rw [show a+(j+1)+k+l=a+j+k+l+1 by omega,show a+(j+1)+k=a+j+k+1 by omega,
          show a+(j+1)+l=a+j+l+1 by omega, show a+(j+1)=a+j+1 by omega]
      linear_combination hr
    rw [hs, ih (by omega), pow_succ]
    ring

private theorem rounding (x : ℝ) (B : ℕ) (a k l j : ℕ) :
    let F := fun n => ⌊x*(B:ℝ)^n⌋
    |x*(B:ℝ)^a*((B:ℝ)^k-1)*((B:ℝ)^l+1)*(B:ℝ)^j - (diff F a k l j : ℝ)| ≤ 2 := by
  intro F
  have h0 (n : ℕ) : (F n : ℝ) ≤ x*(B:ℝ)^n := Int.floor_le _
  have h1 (n : ℕ) : x*(B:ℝ)^n < (F n : ℝ)+1 := Int.lt_floor_add_one _
  have hid : x*(B:ℝ)^a*((B:ℝ)^k-1)*((B:ℝ)^l+1)*(B:ℝ)^j =
      x*(B:ℝ)^(a+j+k+l)+x*(B:ℝ)^(a+j+k)-x*(B:ℝ)^(a+j+l)-x*(B:ℝ)^(a+j) := by
    simp only [pow_add]; ring
  rw [hid,abs_le]
  simp only [diff,Int.cast_add,Int.cast_sub]
  constructor <;> linarith [h0 (a+j+k+l),h0 (a+j+k),h0 (a+j+l),h0 (a+j),
    h1 (a+j+k+l),h1 (a+j+k),h1 (a+j+l),h1 (a+j)]

/-- The short integer relation among actual radix blocks yields the indicated
rational approximation, with no Diophantine hypothesis. -/
theorem block_approx (x : ℝ) {b i t a k l : ℕ} (hb : 2 ≤ b)
    (h : Rule (block x b i t) a k l) :
    let B := b^t
    let q := b^(i+a*t) * ((B^k-1)*(B^l+1))
    ∃ p : ℤ, |x*(q:ℝ)-p| *(B:ℝ)^(k+l+1) ≤ 2 := by
  intro B q
  let y := x*(b:ℝ)^i
  let F := fun n : ℕ => ⌊y*(B:ℝ)^n⌋
  have hB : 0<B := pow_pos (by omega) _
  have hF (j : ℕ) : F j = ⌊x*(b:ℝ)^(i+j*t)⌋ := by
    dsimp [F,y,B]; rw [Nat.cast_pow,← pow_mul, Nat.mul_comm t j,pow_add,mul_assoc]
  have eqw (j : ℕ) : F (j+1)-(B:ℤ)*F j=block x b i t j := by rw [hF,hF]; rfl
  have hr : Rule (fun j => F (j+1)-(B:ℤ)*F j) a k l := by
    simpa only [eqw] using h
  let L := k+l+1
  have itr := iterate F (B:ℤ) hr L (by rfl)
  have irr : (diff F a k l L : ℝ) = (B:ℝ)^L * (diff F a k l 0 : ℝ) := by exact_mod_cast itr
  have hround := rounding y B a k l L
  change |y*(B:ℝ)^a*((B:ℝ)^k-1)*((B:ℝ)^l+1)*(B:ℝ)^L-(diff F a k l L : ℝ)| ≤ 2 at hround
  rw [irr] at hround
  have qR : (q:ℝ)=(b:ℝ)^i*(B:ℝ)^a*((B:ℝ)^k-1)*((B:ℝ)^l+1) := by
    dsimp [q]
    push_cast [Nat.cast_sub (show 1 ≤ B^k from Nat.one_le_pow _ _ hB)]
    simp [B,pow_add,pow_mul,Nat.mul_comm a t]
    ring
  refine ⟨diff F a k l 0, ?_⟩
  have hp : 0 ≤ (B:ℝ)^L := by positivity
  change |x*(q:ℝ)-(diff F a k l 0:ℝ)| *(B:ℝ)^L ≤ 2
  rw [← abs_of_nonneg hp, ← abs_mul,qR]
  convert hround using 2 <;> dsimp [y] <;> ring

end PiBlocks
