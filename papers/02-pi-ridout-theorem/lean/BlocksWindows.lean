import BlocksFifteen
import ResearchDigitChanges

open Filter
open scoped Topology
namespace PiBlocks

/-- The integer value of a word in positions i,...,i+t-1. -/
def wordValue (b : ℕ) (w : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | t+1 => (b:ℤ)*wordValue b w i t + w (i+t)

/-- On every aligned scale k^j the comparison sequence uses at most two templates. -/
def TwoTemplates (b k : ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ j : ℕ, ∃ A B : ℤ, ∀ m : ℕ,
    wordValue b w (m*k^j) (k^j) = A ∨ wordValue b w (m*k^j) (k^j) = B

private theorem word_congr {b i t : ℕ} {w f : ℕ → ℤ} (h : ∀ j < t, w (i+j)=f (i+j)) :
    wordValue b w i t = wordValue b f i t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [wordValue,ih (fun j hj => h j (by omega)),h t (by omega)]

private theorem pi_word (b i t : ℕ) :
    wordValue b (PiPower.fractionalDigit Real.pi b) i t =
      ⌊(b:ℝ)^(i+t)*Real.pi⌋ - (b:ℤ)^t*⌊(b:ℝ)^i*Real.pi⌋ := by
  induction t with
  | zero => simp [wordValue]
  | succ t ih =>
    rw [wordValue,ih,PiPower.fractionalDigit,show i+(t+1)=i+t+1 by omega,pow_succ (b:ℤ)]
    ring

private theorem block_hit {b k t a : ℕ} (_hb : 2≤b) (j : ℕ) (ht : t=k^j)
    (gap : ∀ A B : ℤ, ∃ m<15, block Real.pi b (a*t) t m ≠ A ∧ block Real.pi b (a*t) t m ≠ B)
    (w : ℕ → ℤ) (hw : TwoTemplates b k w) :
    ∃ n, a*t ≤ n ∧ n+1 ≤ a*t+15*t ∧ PiPower.fractionalDigit Real.pi b n ≠ w n := by
  obtain ⟨A,B,h⟩ := hw j
  obtain ⟨m,hm,ha,hb'⟩ := gap A B
  by_contra! bad
  have hm' : (m+1)*t ≤ 15*t := Nat.mul_le_mul_right _ (by omega)
  have eq := word_congr (b:=b) (i:=(a+m)*t) (t:=t)
    (w:=PiPower.fractionalDigit Real.pi b) (f:=w) (fun l hl => bad _ (by nlinarith) (by nlinarith))
  rw [pi_word] at eq
  have id : block Real.pi b (a*t) t m = wordValue b w ((a+m)*t) t := by
    convert eq using 1
    unfold block
    push_cast
    simp only [mul_comm Real.pi, Nat.add_mul, Nat.one_mul]
    congr 3; ring
  have h' := h (a+m)
  rw [← ht] at h'
  exact h'.elim (fun hv => ha (id.trans hv)) (fun hv => hb' (id.trans hv))

/-- A mismatch is forced in every sufficiently late multiplicative interval,
uniformly over the whole class of comparison sequences. -/
theorem template_window_of_smooth {b k : ℕ} (hb : 2≤b) (mixed : SmoothPartBound Real.pi b) (hk : 2≤k) {r : ℝ} (hr : 1<r) :
    ∃ M : ℕ, 0<M ∧ ∀ n≥M, ∀ w, TwoTemplates b k w →
      ∃ m, n ≤ m ∧ ((m+1:ℕ):ℝ) ≤ r*n ∧ PiPower.fractionalDigit Real.pi b m ≠ w m := by
  obtain ⟨L,hL⟩ := exists_nat_gt (16/(r-1))
  have hL0 : 0<L := by
    have hpos : (0:ℝ)<16/(r-1) := by positivity
    exact_mod_cast hpos.trans hL
  obtain ⟨T,hT⟩ := fifteen_blocks hb mixed (L*k+1)
  let j0 := T
  let M := L*k^j0
  have hk0 : 1<k := by omega
  refine ⟨M,Nat.mul_pos hL0 (pow_pos (by omega) _),?_⟩
  intro n hn w hw
  have hnm : k^j0 ≤ n/L := (Nat.le_div_iff_mul_le hL0).mpr (by simpa [M,Nat.mul_comm] using hn)
  have hj : j0 ≤ Nat.log k (n/L) := Nat.le_log_of_pow_le hk0 hnm
  let j := Nat.log k (n/L)
  let t := k^j
  have htp : 0<t := pow_pos (by omega) _
  have ht : T≤t := (Nat.le_of_lt (show T < k^T from Nat.lt_pow_self (by omega : 1<k))).trans
    (Nat.pow_le_pow_right (by omega) hj)
  have hnLp : 0<n/L := (pow_pos (by omega : 0<k) _).trans_le hnm
  have tlo : t ≤ n/L := Nat.pow_log_le_self _ hnLp.ne'
  have thi : n/L < t*k := by simpa [t,j,pow_succ] using Nat.lt_pow_succ_log_self hk0 (n/L)
  have tn : t*L ≤ n := (Nat.le_div_iff_mul_le hL0).mp tlo
  have nt : n < t*k*L := (Nat.div_lt_iff_lt_mul hL0).mp thi
  let a := n/t+1
  have hnle : n ≤ a*t := (Nat.lt_div_mul_add htp).le.trans_eq (by simp [a,Nat.add_mul])
  have ha : a*t ≤ n+t := by
    dsimp [a]; rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n t) t
  have hi : a*t ≤ (L*k+1)*t := by nlinarith
  have gap := hT t ht (a*t) hi
  obtain ⟨m,hm,hm',hne⟩ := block_hit hb j rfl gap w hw
  change m+1 ≤ a*t+15*t at hm'
  refine ⟨m,hnle.trans hm,?_,hne⟩
  have h1 : ((m+1:ℕ):ℝ) ≤ (n:ℝ)+16*t := by exact_mod_cast (by omega : m+1 ≤ n+16*t)
  have h2 : 16 < (L:ℝ)*(r-1) := (div_lt_iff₀ (by linarith)).mp hL
  have h3 : (t:ℝ)*L ≤ n := by exact_mod_cast tn
  have h4 := mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
  have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hr.le)
  linarith only [h1,h4,h5]

end PiBlocks
