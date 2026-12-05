import BlockMismatches

namespace PiBlocks

/-- The finite-alphabet digit in the complexity statements is exactly Mathlib's
digit of the fractional part, with position zero the first fractional digit. -/
theorem digit_eq_mathlib (x : ℝ) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    digit x hb n = Real.digits (Int.fract x) b n := by
  apply Fin.ext
  change (⌊x*(b:ℝ)^(n+1)⌋ - (b:ℤ)*⌊x*(b:ℝ)^n⌋).toNat = _
  have hd := PiPower.fractionalDigit_eq_digits x hb n
  unfold PiPower.fractionalDigit at hd
  rw [mul_comm x _, mul_comm x _, hd, Int.toNat_natCast]

/-- A periodic word starting at n with period t and length L has at most
epsilon*n+(2+epsilon)*t digits for all sufficiently large n+t. -/
theorem pi_variable_period {b : ℕ} [NeZero b] (hb : 2 ≤ b) {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ n t L : ℕ, 0<t → N≤n+t →
      (∀ j : ℕ, j+t<L → Real.digits (Int.fract Real.pi) b (n+j) =
                         Real.digits (Int.fract Real.pi) b (n+j+t)) →
      (L:ℝ) ≤ ε*n+(2+ε)*t := by
  obtain ⟨N,h⟩ := roughly_separated hb (pi_smooth hb) he
  refine ⟨N,fun n t L ht hN hp => ?_⟩
  by_cases hLt : t≤L
  · have hm : Match (digit Real.pi hb) n (n+t) (L-t) := by
      intro j hj
      rw [digit_eq_mathlib,digit_eq_mathlib,show n+t+j=n+j+t by omega]
      exact hp j (by omega)
    have hl := h n t (L-t) ht hN hm
    rw [Nat.cast_sub hLt] at hl
    linarith
  · have hl : (L:ℝ) ≤ t := by exact_mod_cast (by omega : L≤t)
    nlinarith only [hl, mul_nonneg he.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
      mul_nonneg he.le (Nat.cast_nonneg t : 0 ≤ (t:ℝ)),Nat.cast_nonneg t (α:=ℝ)]

end PiBlocks
