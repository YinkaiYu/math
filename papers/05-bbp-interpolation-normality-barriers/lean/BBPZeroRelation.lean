/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Module: `BBPZeroRelation.lean`

Exact four-character mod-8 splitting `H_n = H_n^{even} + H_n^{odd}` of the BBP head, the genuine
`2`-integral degree-7 BBP zero-relation `Z_n = 4 H_n^{even}` with exact polynomial forcing,
positive pairing, the logarithmic zero limit `16^{-n} H_n^{even} → 0`, the sharp decay
`-3 / (32 n^2) < Z_n < 0`, the exact top-band prime residue `p Z_n ≡ 16^n c_p(n) (mod p)`
with `c_p(n) ∈ {4, 8}`, and the repaired Astra R4 combined CRT numerator
(`neon_s2` Thms 1.1 & 2.1, `neon_r2` Thm 1.3).
-/
import BBPFormula
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open scoped BigOperators
open MeasureTheory Filter Topology

namespace BBPBarriers

/-! ### Characters modulo 8 -/

/-- `χ_8(m) = (2/m)`: `1, -1, -1, 1` on `m ≡ 1, 3, 5, 7 (mod 8)`. -/
def chi8Mod8 (m : ℕ) : ℤ :=
  if m % 8 = 1 ∨ m % 8 = 7 then 1 else if m % 8 = 3 ∨ m % 8 = 5 then -1 else 0

/-- `χ_{-4}(m) = (-1/m)`: `1, -1, 1, -1` on `m ≡ 1, 3, 5, 7 (mod 8)`. -/
def chiNeg4Mod8 (m : ℕ) : ℤ :=
  if m % 8 = 1 ∨ m % 8 = 5 then 1 else if m % 8 = 3 ∨ m % 8 = 7 then -1 else 0

/-- `χ_{-8}(m) = (-2/m)`: `1, 1, -1, -1` on `m ≡ 1, 3, 5, 7 (mod 8)`. -/
def chiNeg8Mod8 (m : ℕ) : ℤ :=
  if m % 8 = 1 ∨ m % 8 = 3 then 1 else if m % 8 = 5 ∨ m % 8 = 7 then -1 else 0

/-- On odd integers, `chi8Mod8` agrees with Mathlib's `χ₈`. -/
theorem chi8Mod8_eq_chi8 {p : ℕ} (hp_odd : p % 2 = 1) : chi8Mod8 p = ZMod.χ₈ p := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  unfold chi8Mod8
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [h, hp_odd]

/-! ### The character heads -/

/-- `j`-th term of the `χ_8` / `χ_{-8}` sums, `χ(2j+1) / (2j+1) * 2 * (1/2)^j`. -/
def evenTermA (j : ℕ) : ℚ := (chi8Mod8 (2 * j + 1) : ℚ) / (2 * (j : ℚ) + 1) * 2 * (1 / 2) ^ j

def oddTermA (j : ℕ) : ℚ := (chiNeg8Mod8 (2 * j + 1) : ℚ) / (2 * (j : ℚ) + 1) * 2 * (1 / 2) ^ j

def oddTermB (j : ℕ) : ℚ := (chiNeg4Mod8 (2 * j + 1) : ℚ) / (2 * (j : ℚ) + 1) * (1 / 4) ^ j

/-- `j`-th term `r^j / (2j+1)` of the odd logarithmic series `∑ r^j/(2j+1) = ∫_0^1 du/(1 - r u^2)`. -/
def logTerm (r : ℚ) (j : ℕ) : ℚ := r ^ j / (2 * (j : ℚ) + 1)

/-- Even-character BBP head `H_n^{even}` (`neon_s2` Eq. (1.1)). -/
def bbpEvenHead (n : ℕ) : ℚ :=
  (16 : ℚ) ^ n * (∑ j ∈ Finset.range (4 * n + 3), evenTermA j -
    ∑ j ∈ Finset.range (2 * n + 2), logTerm (1 / 4) j -
    (∑ j ∈ Finset.range (n + 1), logTerm (1 / 16) j) / 2)

/-- Odd-character BBP head `H_n^{odd}` (`neon_s2` Eq. (1.2)). -/
def bbpOddHead (n : ℕ) : ℚ :=
  (16 : ℚ) ^ n * (∑ j ∈ Finset.range (4 * n + 3), oddTermA j +
    ∑ j ∈ Finset.range (2 * n + 2), oddTermB j)

/-- One-step forcing `a^{even}(n)` (`neon_s2` Eq. (1.3)). -/
def bbpEvenTerm (n : ℕ) : ℚ :=
  4 / (8 * (n : ℚ) - 1) + 2 / (8 * (n : ℚ) + 1) - 1 / (4 * (n : ℚ) + 1) -
    1 / (8 * (n : ℚ) + 3) - (1 / 2) / (2 * (n : ℚ) + 1) - (1 / 2) / (8 * (n : ℚ) + 5) -
    (1 / 4) / (4 * (n : ℚ) + 3)

/-- One-step forcing `a^{odd}(n)` (`neon_s2` Eq. (1.4)). -/
def bbpOddTerm (n : ℕ) : ℚ :=
  -4 / (8 * (n : ℚ) - 1) + 2 / (8 * (n : ℚ) + 1) + 1 / (4 * (n : ℚ) + 1) +
    1 / (8 * (n : ℚ) + 3) - (1 / 2) / (8 * (n : ℚ) + 5) - (1 / 4) / (4 * (n : ℚ) + 3)

theorem bbpEvenHead_zero : bbpEvenHead 0 = -1 / 60 := by
  norm_num [bbpEvenHead, evenTermA, logTerm, chi8Mod8, Finset.sum_range_succ]

theorem bbpOddHead_zero : bbpOddHead 0 = 63 / 20 := by
  norm_num [bbpOddHead, oddTermA, oddTermB, chiNeg8Mod8, chiNeg4Mod8, Finset.sum_range_succ]

theorem bbpEvenTerm_add_bbpOddTerm (n : ℕ) : bbpEvenTerm n + bbpOddTerm n = bbpTerm n := by
  have hsum : bbpEvenTerm n + bbpOddTerm n =
      4 / (8 * (n : ℚ) + 1) - (1 / 2) / (2 * (n : ℚ) + 1) - 1 / (8 * (n : ℚ) + 5) -
        (1 / 2) / (4 * (n : ℚ) + 3) := by
    unfold bbpEvenTerm bbpOddTerm; ring
  have e1 : (2 : ℚ) / (8 * (n : ℚ) + 4) = (1 / 2) / (2 * (n : ℚ) + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have e2 : (1 : ℚ) / (8 * (n : ℚ) + 6) = (1 / 2) / (4 * (n : ℚ) + 3) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [hsum]
  unfold bbpTerm
  rw [e1, e2]

/-- Powers used in the head recurrences. -/
private theorem half_pow_four_mul_add (n k : ℕ) :
    (1 / 2 : ℚ) ^ (4 * n + k) = (1 / 16 : ℚ) ^ n * (1 / 2) ^ k := by
  rw [pow_add, pow_mul]; norm_num

private theorem quarter_pow_two_mul_add (n k : ℕ) :
    (1 / 4 : ℚ) ^ (2 * n + k) = (1 / 16 : ℚ) ^ n * (1 / 4) ^ k := by
  rw [pow_add, pow_mul]; norm_num

private theorem sixteen_pow_mul_inv (n : ℕ) : (16 : ℚ) ^ n * (1 / 16 : ℚ) ^ n = 1 := by
  rw [← mul_pow]; norm_num

private theorem chi_val {f : ℕ → ℤ} {m : ℕ} {v : ℤ} (h : f m = v) : (f m : ℚ) = v := by
  rw [h]

theorem bbpEvenHead_succ (n : ℕ) :
    bbpEvenHead (n + 1) = 16 * bbpEvenHead n + bbpEvenTerm (n + 1) := by
  have hA : ∑ j ∈ Finset.range (4 * (n + 1) + 3), evenTermA j =
      ∑ j ∈ Finset.range (4 * n + 3), evenTermA j + evenTermA (4 * n + 3) +
        evenTermA (4 * n + 3 + 1) + evenTermA (4 * n + 3 + 1 + 1) +
        evenTermA (4 * n + 3 + 1 + 1 + 1) := by
    rw [show 4 * (n + 1) + 3 = 4 * n + 3 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hB : ∑ j ∈ Finset.range (2 * (n + 1) + 2), logTerm (1 / 4) j =
      ∑ j ∈ Finset.range (2 * n + 2), logTerm (1 / 4) j + logTerm (1 / 4) (2 * n + 2) +
        logTerm (1 / 4) (2 * n + 2 + 1) := by
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hC : ∑ j ∈ Finset.range (n + 1 + 1), logTerm (1 / 16) j =
      ∑ j ∈ Finset.range (n + 1), logTerm (1 / 16) j + logTerm (1 / 16) (n + 1) :=
    Finset.sum_range_succ _ _
  have c0 : chi8Mod8 (2 * (4 * n + 3) + 1) = 1 := by unfold chi8Mod8; split_ifs <;> omega
  have c1 : chi8Mod8 (2 * (4 * n + 3 + 1) + 1) = 1 := by unfold chi8Mod8; split_ifs <;> omega
  have c2 : chi8Mod8 (2 * (4 * n + 3 + 1 + 1) + 1) = -1 := by unfold chi8Mod8; split_ifs <;> omega
  have c3 : chi8Mod8 (2 * (4 * n + 3 + 1 + 1 + 1) + 1) = -1 := by
    unfold chi8Mod8; split_ifs <;> omega
  have hblock : (16 : ℚ) ^ (n + 1) * (evenTermA (4 * n + 3) + evenTermA (4 * n + 3 + 1) +
      evenTermA (4 * n + 3 + 1 + 1) + evenTermA (4 * n + 3 + 1 + 1 + 1) -
      logTerm (1 / 4) (2 * n + 2) - logTerm (1 / 4) (2 * n + 2 + 1) -
      logTerm (1 / 16) (n + 1) / 2) = bbpEvenTerm (n + 1) := by
    unfold evenTermA logTerm bbpEvenTerm
    rw [chi_val c0, chi_val c1, chi_val c2, chi_val c3,
      show 4 * n + 3 + 1 = 4 * n + 4 by ring, show 4 * n + 3 + 1 + 1 = 4 * n + 5 by ring,
      show 4 * n + 3 + 1 + 1 + 1 = 4 * n + 6 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring,
      half_pow_four_mul_add, half_pow_four_mul_add, half_pow_four_mul_add, half_pow_four_mul_add,
      quarter_pow_two_mul_add, quarter_pow_two_mul_add, pow_succ (1 / 16 : ℚ) n, pow_succ]
    have hT := sixteen_pow_mul_inv n
    set T : ℚ := (16 : ℚ) ^ n
    set S : ℚ := (1 / 16 : ℚ) ^ n
    push_cast
    have hx : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have d1 : (8 * (n : ℚ) + 7) ≠ 0 := by positivity
    have d2 : (8 * (n : ℚ) + 9) ≠ 0 := by positivity
    have d3 : (8 * (n : ℚ) + 11) ≠ 0 := by positivity
    have d4 : (8 * (n : ℚ) + 13) ≠ 0 := by positivity
    have d5 : (4 * (n : ℚ) + 5) ≠ 0 := by positivity
    have d6 : (4 * (n : ℚ) + 7) ≠ 0 := by positivity
    have d7 : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
    have r1 : 2 * (4 * (n : ℚ) + 3) + 1 = 8 * (n : ℚ) + 7 := by ring
    have r2 : 2 * (4 * (n : ℚ) + 4) + 1 = 8 * (n : ℚ) + 9 := by ring
    have r3 : 2 * (4 * (n : ℚ) + 5) + 1 = 8 * (n : ℚ) + 11 := by ring
    have r4 : 2 * (4 * (n : ℚ) + 6) + 1 = 8 * (n : ℚ) + 13 := by ring
    have r5 : 2 * (2 * (n : ℚ) + 2) + 1 = 4 * (n : ℚ) + 5 := by ring
    have r6 : 2 * (2 * (n : ℚ) + 3) + 1 = 4 * (n : ℚ) + 7 := by ring
    have r7 : 2 * ((n : ℚ) + 1) + 1 = 2 * (n : ℚ) + 3 := by ring
    have r1' : 8 * ((n : ℚ) + 1) - 1 = 8 * (n : ℚ) + 7 := by ring
    have r2' : 8 * ((n : ℚ) + 1) + 1 = 8 * (n : ℚ) + 9 := by ring
    have r3' : 8 * ((n : ℚ) + 1) + 3 = 8 * (n : ℚ) + 11 := by ring
    have r4' : 8 * ((n : ℚ) + 1) + 5 = 8 * (n : ℚ) + 13 := by ring
    have r5' : 4 * ((n : ℚ) + 1) + 1 = 4 * (n : ℚ) + 5 := by ring
    have r6' : 4 * ((n : ℚ) + 1) + 3 = 4 * (n : ℚ) + 7 := by ring
    have hS : S = 1 / T := by
      have hT0 : T ≠ 0 := by positivity
      field_simp; linarith
    rw [hS, r1, r2, r3, r4, r5, r6, r7, r1', r2', r3', r4', r5', r6']
    have hT0 : T ≠ 0 := by positivity
    field_simp
    ring
  unfold bbpEvenHead
  rw [hA, hB, hC]
  linear_combination hblock

theorem bbpOddHead_succ (n : ℕ) :
    bbpOddHead (n + 1) = 16 * bbpOddHead n + bbpOddTerm (n + 1) := by
  have hA : ∑ j ∈ Finset.range (4 * (n + 1) + 3), oddTermA j =
      ∑ j ∈ Finset.range (4 * n + 3), oddTermA j + oddTermA (4 * n + 3) +
        oddTermA (4 * n + 3 + 1) + oddTermA (4 * n + 3 + 1 + 1) +
        oddTermA (4 * n + 3 + 1 + 1 + 1) := by
    rw [show 4 * (n + 1) + 3 = 4 * n + 3 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hB : ∑ j ∈ Finset.range (2 * (n + 1) + 2), oddTermB j =
      ∑ j ∈ Finset.range (2 * n + 2), oddTermB j + oddTermB (2 * n + 2) +
        oddTermB (2 * n + 2 + 1) := by
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have c0 : chiNeg8Mod8 (2 * (4 * n + 3) + 1) = -1 := by unfold chiNeg8Mod8; split_ifs <;> omega
  have c1 : chiNeg8Mod8 (2 * (4 * n + 3 + 1) + 1) = 1 := by unfold chiNeg8Mod8; split_ifs <;> omega
  have c2 : chiNeg8Mod8 (2 * (4 * n + 3 + 1 + 1) + 1) = 1 := by
    unfold chiNeg8Mod8; split_ifs <;> omega
  have c3 : chiNeg8Mod8 (2 * (4 * n + 3 + 1 + 1 + 1) + 1) = -1 := by
    unfold chiNeg8Mod8; split_ifs <;> omega
  have e0 : chiNeg4Mod8 (2 * (2 * n + 2) + 1) = 1 := by unfold chiNeg4Mod8; split_ifs <;> omega
  have e1 : chiNeg4Mod8 (2 * (2 * n + 2 + 1) + 1) = -1 := by
    unfold chiNeg4Mod8; split_ifs <;> omega
  have hblock : (16 : ℚ) ^ (n + 1) * (oddTermA (4 * n + 3) + oddTermA (4 * n + 3 + 1) +
      oddTermA (4 * n + 3 + 1 + 1) + oddTermA (4 * n + 3 + 1 + 1 + 1) +
      oddTermB (2 * n + 2) + oddTermB (2 * n + 2 + 1)) = bbpOddTerm (n + 1) := by
    unfold oddTermA oddTermB bbpOddTerm
    rw [chi_val c0, chi_val c1, chi_val c2, chi_val c3, chi_val e0, chi_val e1,
      show 4 * n + 3 + 1 = 4 * n + 4 by ring, show 4 * n + 3 + 1 + 1 = 4 * n + 5 by ring,
      show 4 * n + 3 + 1 + 1 + 1 = 4 * n + 6 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring,
      half_pow_four_mul_add, half_pow_four_mul_add, half_pow_four_mul_add, half_pow_four_mul_add,
      quarter_pow_two_mul_add, quarter_pow_two_mul_add, pow_succ]
    have hT := sixteen_pow_mul_inv n
    set T : ℚ := (16 : ℚ) ^ n
    set S : ℚ := (1 / 16 : ℚ) ^ n
    push_cast
    have d1 : (8 * (n : ℚ) + 7) ≠ 0 := by positivity
    have d2 : (8 * (n : ℚ) + 9) ≠ 0 := by positivity
    have d3 : (8 * (n : ℚ) + 11) ≠ 0 := by positivity
    have d4 : (8 * (n : ℚ) + 13) ≠ 0 := by positivity
    have d5 : (4 * (n : ℚ) + 5) ≠ 0 := by positivity
    have d6 : (4 * (n : ℚ) + 7) ≠ 0 := by positivity
    have r1 : 2 * (4 * (n : ℚ) + 3) + 1 = 8 * (n : ℚ) + 7 := by ring
    have r2 : 2 * (4 * (n : ℚ) + 4) + 1 = 8 * (n : ℚ) + 9 := by ring
    have r3 : 2 * (4 * (n : ℚ) + 5) + 1 = 8 * (n : ℚ) + 11 := by ring
    have r4 : 2 * (4 * (n : ℚ) + 6) + 1 = 8 * (n : ℚ) + 13 := by ring
    have r5 : 2 * (2 * (n : ℚ) + 2) + 1 = 4 * (n : ℚ) + 5 := by ring
    have r6 : 2 * (2 * (n : ℚ) + 3) + 1 = 4 * (n : ℚ) + 7 := by ring
    have r1' : 8 * ((n : ℚ) + 1) - 1 = 8 * (n : ℚ) + 7 := by ring
    have r2' : 8 * ((n : ℚ) + 1) + 1 = 8 * (n : ℚ) + 9 := by ring
    have r3' : 8 * ((n : ℚ) + 1) + 3 = 8 * (n : ℚ) + 11 := by ring
    have r4' : 8 * ((n : ℚ) + 1) + 5 = 8 * (n : ℚ) + 13 := by ring
    have r5' : 4 * ((n : ℚ) + 1) + 1 = 4 * (n : ℚ) + 5 := by ring
    have r6' : 4 * ((n : ℚ) + 1) + 3 = 4 * (n : ℚ) + 7 := by ring
    have hT0 : T ≠ 0 := by positivity
    have hS : S = 1 / T := by field_simp; linarith
    rw [hS, r1, r2, r3, r4, r5, r6, r1', r2', r3', r4', r5', r6']
    field_simp
    ring
  unfold bbpOddHead
  rw [hA, hB]
  linear_combination hblock

/-- **Exact four-character mod-8 splitting (`neon_s2` Thm 1.1(1)):** `H_n = H_n^{even} + H_n^{odd}`. -/
theorem bbpHead_eq_even_add_odd (n : ℕ) : bbpHead n = bbpEvenHead n + bbpOddHead n := by
  induction n with
  | zero => rw [bbpHead_zero, bbpEvenHead_zero, bbpOddHead_zero]; norm_num
  | succ n ih =>
      rw [bbpHead_succ, bbpEvenHead_succ, bbpOddHead_succ, ih,
        ← bbpEvenTerm_add_bbpOddTerm (n + 1)]
      ring

/-! ### The zero-relation `Z_n = 4 H_n^{even}` -/

/-- Genuine `2`-integral degree-7 BBP zero-relation `Z_n = 4 H_n^{even}`. -/
def bbpZeroRel (n : ℕ) : ℚ := 4 * bbpEvenHead n

/-- One-step forcing `z(n) = 4 a^{even}(n)`. -/
def bbpZeroStep (n : ℕ) : ℚ := 4 * bbpEvenTerm n

theorem bbpZeroRel_zero : bbpZeroRel 0 = -1 / 15 := by
  unfold bbpZeroRel; rw [bbpEvenHead_zero]; norm_num

theorem bbpZeroRel_succ (n : ℕ) :
    bbpZeroRel (n + 1) = 16 * bbpZeroRel n + bbpZeroStep (n + 1) := by
  unfold bbpZeroRel bbpZeroStep; rw [bbpEvenHead_succ]; ring

/-- Exact degree-5 / degree-7 rational form of `z(n)` (`neon_s2` Eq. (2.1)). -/
theorem bbpZeroStep_eq_poly {n : ℕ} (hn : 1 ≤ n) :
    bbpZeroStep n =
      (184320 * (n : ℚ) ^ 5 + 385536 * (n : ℚ) ^ 4 + 299328 * (n : ℚ) ^ 3 +
        105144 * (n : ℚ) ^ 2 + 15918 * (n : ℚ) + 723) /
      ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 3) * (8 * (n : ℚ) + 5) *
        (4 * (n : ℚ) + 1) * (4 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1)) := by
  unfold bbpZeroStep bbpEvenTerm
  have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 8 * (n : ℚ) - 1 ≠ 0 := by linarith
  have h2 : 8 * (n : ℚ) + 1 ≠ 0 := by linarith
  have h4 : 8 * (n : ℚ) + 3 ≠ 0 := by linarith
  have h6 : 8 * (n : ℚ) + 5 ≠ 0 := by linarith
  have h8 : 4 * (n : ℚ) + 1 ≠ 0 := by linarith
  have h9 : 4 * (n : ℚ) + 3 ≠ 0 := by linarith
  have h10 : 2 * (n : ℚ) + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `z(n)` has odd reduced denominator for `n ≥ 1`. -/
theorem bbpZeroStep_den_odd {n : ℕ} (hn : 1 ≤ n) : Odd (bbpZeroStep n).den := by
  set D : ℕ := (8 * n - 1) * (8 * n + 1) * (8 * n + 3) * (8 * n + 5) *
    (4 * n + 1) * (4 * n + 3) * (2 * n + 1)
  have hDodd : Odd D := by
    dsimp only [D]
    refine Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact ⟨4 * n - 1, by omega⟩
    · exact ⟨4 * n, by omega⟩
    · exact ⟨4 * n + 1, by omega⟩
    · exact ⟨4 * n + 2, by omega⟩
    · exact ⟨2 * n, by omega⟩
    · exact ⟨2 * n + 1, by omega⟩
    · exact ⟨n, by omega⟩
  have hsub : ((8 * n - 1 : ℕ) : ℚ) = 8 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdvd : (bbpZeroStep n).den ∣ D := by
    apply rat_den_dvd_div_nat hDodd.pos
      (a := (184320 * n ^ 5 + 385536 * n ^ 4 + 299328 * n ^ 3 +
        105144 * n ^ 2 + 15918 * n + 723 : ℕ))
    rw [bbpZeroStep_eq_poly hn]
    dsimp only [D]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub]
    push_cast
    ring
  exact hDodd.of_dvd_nat hdvd

/-- `Z_n` has odd reduced denominator for every `n`. -/
theorem bbpZeroRel_den_odd (n : ℕ) : Odd (bbpZeroRel n).den := by
  induction n with
  | zero =>
      rw [bbpZeroRel_zero]
      have h : ((-1 : ℚ) / 15).den ∣ 15 :=
        rat_den_dvd_div_nat (by norm_num) (a := -1) (by norm_num)
      exact (show Odd 15 by decide).of_dvd_nat h
  | succ n ih =>
      rw [bbpZeroRel_succ]
      have h1 : Odd ((16 : ℚ) * bbpZeroRel n).den := ih.of_dvd_nat (den_sixteen_mul_dvd _)
      exact (h1.mul (bbpZeroStep_den_odd (Nat.succ_pos n))).of_dvd_nat (Rat.add_den_dvd _ _)

/-- Positive pairing `0 < a^{even}(n) < 45 / (128 n^2)` for `n ≥ 1` (`neon_s2` Thm 2.1(1)). -/
theorem bbpEvenTerm_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < bbpEvenTerm n ∧ bbpEvenTerm n < 45 / (128 * (n : ℚ) ^ 2) := by
  have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 8 * (n : ℚ) - 1 > 0 := by linarith
  have h2 : 8 * (n : ℚ) + 1 > 0 := by linarith
  have h3 : 8 * (n : ℚ) + 2 > 0 := by linarith
  have h4 : 8 * (n : ℚ) + 3 > 0 := by linarith
  have h5 : 8 * (n : ℚ) + 4 > 0 := by linarith
  have h6 : 8 * (n : ℚ) + 5 > 0 := by linarith
  have h7 : 8 * (n : ℚ) + 6 > 0 := by linarith
  have h8 : 4 * (n : ℚ) + 1 > 0 := by linarith
  have h9 : 4 * (n : ℚ) + 3 > 0 := by linarith
  have h10 : 2 * (n : ℚ) + 1 > 0 := by linarith
  have hpair : bbpEvenTerm n =
      2 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 2)) +
      (4 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 3)) +
       10 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 4)) +
       3 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 5)) +
       (7 / 2) / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 6))) := by
    unfold bbpEvenTerm
    field_simp
    ring
  rw [hpair]
  have hn2 : (0 : ℚ) < 64 * (n : ℚ) ^ 2 := by positivity
  constructor
  · positivity
  · have hb1 : 2 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 2)) < 2 / (64 * (n : ℚ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hn2 (by nlinarith)
    have hb2 : 4 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 3)) < 4 / (64 * (n : ℚ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hn2 (by nlinarith)
    have hb3 : 10 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 4)) < 10 / (64 * (n : ℚ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hn2 (by nlinarith)
    have hb4 : 3 / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 5)) < 3 / (64 * (n : ℚ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hn2 (by nlinarith)
    have hb5 : (7 / 2) / ((8 * (n : ℚ) - 1) * (8 * (n : ℚ) + 6)) < (7 / 2) / (64 * (n : ℚ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hn2 (by nlinarith)
    have hsum : 2 / (64 * (n : ℚ) ^ 2) + (4 / (64 * (n : ℚ) ^ 2) + 10 / (64 * (n : ℚ) ^ 2) +
        3 / (64 * (n : ℚ) ^ 2) + (7 / 2) / (64 * (n : ℚ) ^ 2)) = 45 / (128 * (n : ℚ) ^ 2) := by
      field_simp; ring
    linarith

/-! ### The logarithmic zero limit `16^{-n} H_n^{even} → 0` -/

/-- `∑_{j<N} r^j / (2j+1) = ∫_0^1 ∑_{j<N} r^j u^{2j} du`. -/
theorem sum_odd_moments_eq_integral (r : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j / (2 * (j : ℝ) + 1) =
      ∫ u in (0 : ℝ)..1, ∑ j ∈ Finset.range N, r ^ j * u ^ (2 * j) := by
  rw [intervalIntegral.integral_finsetSum (f := fun j u => r ^ j * u ^ (2 * j))
    (fun j _ => (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_pow_unit]
  push_cast
  ring

/-- `∑_{j<N} r^j/(2j+1) → ∫_0^1 du / (1 - r u^2)` for `0 < r < 1`. -/
theorem tendsto_logSeries {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, r ^ j / (2 * (j : ℝ) + 1)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, 1 / (1 - r * u ^ 2))) := by
  have hden : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - r * u ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith
  have hcont : ContinuousOn (fun u : ℝ => 1 / (1 - r * u ^ 2)) (Set.uIcc 0 1) :=
    continuousOn_const.div
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
      (fun u hu => (hden u hu).ne')
  have hbd : ∀ N : ℕ, |(∫ u in (0 : ℝ)..1, 1 / (1 - r * u ^ 2)) -
      ∑ j ∈ Finset.range N, r ^ j / (2 * (j : ℝ) + 1)| ≤ r ^ N / (1 - r) := by
    intro N
    have hcs : Continuous (fun u : ℝ => ∑ j ∈ Finset.range N, r ^ j * u ^ (2 * j)) :=
      continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow (2 * j)))
    rw [sum_odd_moments_eq_integral,
      ← intervalIntegral.integral_sub hcont.intervalIntegrable (hcs.intervalIntegrable 0 1)]
    have hsub : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        1 / (1 - r * u ^ 2) - ∑ j ∈ Finset.range N, r ^ j * u ^ (2 * j) =
          (r * u ^ 2) ^ N / (1 - r * u ^ 2) := by
      intro u hu
      have hd := (hden u hu).ne'
      have hgs := geom_sum_mul (r * u ^ 2) N
      have heq : ∑ j ∈ Finset.range N, r ^ j * u ^ (2 * j) =
          ∑ j ∈ Finset.range N, (r * u ^ 2) ^ j := by
        apply Finset.sum_congr rfl; intro j _; rw [mul_pow, ← pow_mul]
      have hS : ∑ j ∈ Finset.range N, (r * u ^ 2) ^ j = (1 - (r * u ^ 2) ^ N) / (1 - r * u ^ 2) := by
        rw [eq_div_iff hd]; linear_combination -hgs
      rw [heq, hS]
      ring
    rw [intervalIntegral.integral_congr hsub]
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖(r * u ^ 2) ^ N / (1 - r * u ^ 2)‖ ≤ r ^ N / (1 - r) := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hu2' : 0 ≤ u ^ 2 := sq_nonneg u
      have hru : r * u ^ 2 ≤ r := by nlinarith
      have hru0 : 0 ≤ r * u ^ 2 := by positivity
      have hval : 0 ≤ (r * u ^ 2) ^ N / (1 - r * u ^ 2) :=
        div_nonneg (pow_nonneg hru0 N) (by linarith)
      rw [Real.norm_of_nonneg hval]
      exact div_le_div₀ (pow_nonneg hr0.le N) (pow_le_pow_left₀ hru0 hru N)
        (by linarith) (by linarith)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa [Real.norm_eq_abs] using hnorm
  have hzero : Tendsto (fun N : ℕ => r ^ N / (1 - r)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).div_const (1 - r)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun N => ?_) hzero
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hbd N

/-- `∫_0^1 du / (1 - u^2/4) = log 3`. -/
theorem integral_inv_quarter : ∫ u in (0 : ℝ)..1, 1 / (1 - 1 / 4 * u ^ 2) = Real.log 3 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.log (2 + s) - Real.log (2 - s))
        (1 / (1 - 1 / 4 * u ^ 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h1 : 2 + u ≠ 0 := by linarith [hu.1]
    have h2 : 2 - u ≠ 0 := by linarith [hu.2]
    have h3 : 1 - 1 / 4 * u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hd := (((hasDerivAt_id' u).const_add 2).log h1).sub (((hasDerivAt_id' u).const_sub 2).log h2)
    convert hd using 1
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
    ring
  have hcont : ContinuousOn (fun u : ℝ => 1 / (1 - 1 / 4 * u ^ 2)) (Set.uIcc 0 1) := by
    refine continuousOn_const.div
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn (fun u hu => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    show (1 : ℝ) - 1 / 4 * u ^ 2 ≠ 0
    nlinarith [hu.1, hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

/-- `∫_0^1 du / (1 - u^2/16) = 2 (log 5 - log 3)`. -/
theorem integral_inv_sixteenth :
    ∫ u in (0 : ℝ)..1, 1 / (1 - 1 / 16 * u ^ 2) = 2 * (Real.log 5 - Real.log 3) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => 2 * (Real.log (4 + s) - Real.log (4 - s)))
        (1 / (1 - 1 / 16 * u ^ 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h1 : 4 + u ≠ 0 := by linarith [hu.1]
    have h2 : 4 - u ≠ 0 := by linarith [hu.2]
    have h3 : 1 - 1 / 16 * u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hd := ((((hasDerivAt_id' u).const_add 4).log h1).sub
      (((hasDerivAt_id' u).const_sub 4).log h2)).const_mul 2
    convert hd using 1
    rw [div_sub_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff h3 (mul_ne_zero h1 h2)]
    ring
  have hcont : ContinuousOn (fun u : ℝ => 1 / (1 - 1 / 16 * u ^ 2)) (Set.uIcc 0 1) := by
    refine continuousOn_const.div
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn (fun u hu => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    show (1 : ℝ) - 1 / 16 * u ^ 2 ≠ 0
    nlinarith [hu.1, hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

/-- `∫_0^1 (8 - 4u^2) / (4 + u^4) du = log 5`. -/
theorem integral_log_five : ∫ u in (0 : ℝ)..1, (8 - 4 * u ^ 2) / (4 + u ^ 4) = Real.log 5 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + 2 * s + 2) - Real.log (s ^ 2 - 2 * s + 2))
        ((8 - 4 * u ^ 2) / (4 + u ^ 4)) u := by
    intro u _
    have h1 : u ^ 2 + 2 * u + 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (u + 1)])
    have h2 : u ^ 2 - 2 * u + 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (u - 1)])
    have h3 : 4 + u ^ 4 ≠ 0 := ne_of_gt (by positivity)
    have hp1 : HasDerivAt (fun s : ℝ => s ^ 2 + 2 * s + 2) (2 * u + 2) u := by
      have h := ((hasDerivAt_pow 2 u).add ((hasDerivAt_id' u).const_mul 2)).add_const 2
      convert h using 1; push_cast; ring
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * s + 2) (2 * u - 2) u := by
      have h := ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id' u).const_mul 2)).add_const 2
      convert h using 1; push_cast; ring
    have hd := (hp1.log h1).sub (hp2.log h2)
    convert hd using 1
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
    ring
  have hcont : ContinuousOn (fun u : ℝ => (8 - 4 * u ^ 2) / (4 + u ^ 4)) (Set.uIcc 0 1) :=
    (by fun_prop : Continuous (fun u : ℝ => 8 - 4 * u ^ 2)).continuousOn.div (by fun_prop)
      (fun u _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

/-- The block polynomial `B(u) = 2 - u^2 - u^4/2 + u^6/4`. -/
noncomputable def evenBlockPoly (u : ℝ) : ℝ := 2 - u ^ 2 - u ^ 4 / 2 + u ^ 6 / 4

/-- Four consecutive `χ_8` terms are a moment of `B(u)`. -/
theorem evenTermA_block (k : ℕ) :
    ∑ r ∈ Finset.range 4, (evenTermA (4 * k + r) : ℝ) =
      ∫ u in (0 : ℝ)..1, evenBlockPoly u * (u ^ 8 / 16) ^ k := by
  have c0 : chi8Mod8 (2 * (4 * k + 0) + 1) = 1 := by unfold chi8Mod8; split_ifs <;> omega
  have c1 : chi8Mod8 (2 * (4 * k + 1) + 1) = -1 := by unfold chi8Mod8; split_ifs <;> omega
  have c2 : chi8Mod8 (2 * (4 * k + 2) + 1) = -1 := by unfold chi8Mod8; split_ifs <;> omega
  have c3 : chi8Mod8 (2 * (4 * k + 3) + 1) = 1 := by unfold chi8Mod8; split_ifs <;> omega
  have hexp : ∀ u : ℝ, evenBlockPoly u * (u ^ 8 / 16) ^ k =
      (2 * u ^ (8 * k) - u ^ (8 * k + 2) - 1 / 2 * u ^ (8 * k + 4) + 1 / 4 * u ^ (8 * k + 6)) *
        ((16 : ℝ) ^ k)⁻¹ := by
    intro u
    unfold evenBlockPoly
    rw [div_pow, ← pow_mul, pow_add, pow_add, pow_add]
    field_simp
  simp_rw [hexp]
  rw [intervalIntegral.integral_mul_const]
  have hci : ∀ m : ℕ, IntervalIntegrable (fun u : ℝ => u ^ m) volume 0 1 := fun m =>
    (continuous_pow m).intervalIntegrable 0 1
  have i1 : IntervalIntegrable (fun u : ℝ => 2 * u ^ (8 * k)) volume 0 1 := (hci _).const_mul 2
  have i2 : IntervalIntegrable (fun u : ℝ => 2 * u ^ (8 * k) - u ^ (8 * k + 2)) volume 0 1 :=
    i1.sub (hci _)
  have i3 : IntervalIntegrable
      (fun u : ℝ => 2 * u ^ (8 * k) - u ^ (8 * k + 2) - 1 / 2 * u ^ (8 * k + 4)) volume 0 1 :=
    i2.sub ((hci _).const_mul _)
  rw [intervalIntegral.integral_add i3 ((hci _).const_mul _),
    intervalIntegral.integral_sub i2 ((hci _).const_mul _), intervalIntegral.integral_sub i1 (hci _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow_unit, integral_pow_unit, integral_pow_unit, integral_pow_unit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold evenTermA
  rw [chi_val c0, chi_val c1, chi_val c2, chi_val c3]
  push_cast
  rw [show 4 * k + 0 = 4 * k by ring, pow_add, pow_add, pow_add, pow_mul]
  have h16 : ((1 / 2 : ℝ) ^ 4) ^ k = ((16 : ℝ) ^ k)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [h16]
  ring

theorem evenTermA_sum_four_mul (m : ℕ) :
    ∑ j ∈ Finset.range (4 * m), (evenTermA j : ℝ) =
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range m, evenBlockPoly u * (u ^ 8 / 16) ^ k := by
  have hcont : ∀ k : ℕ, Continuous (fun u : ℝ => evenBlockPoly u * (u ^ 8 / 16) ^ k) := by
    intro k; unfold evenBlockPoly; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hcont k).intervalIntegrable 0 1)]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add, ih, evenTermA_block,
        Finset.sum_range_succ]

/-- `∑_{j<4n+3} χ_8(2j+1)/(2j+1) * 2 * (1/2)^j → log 5`. -/
theorem tendsto_evenTermA_sum :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ)) atTop
      (𝓝 (Real.log 5)) := by
  have hpoly : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      evenBlockPoly u / (1 - u ^ 8 / 16) = (8 - 4 * u ^ 2) / (4 + u ^ 4) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    have hd1 : 1 - u ^ 8 / 16 ≠ 0 := ne_of_gt (by linarith)
    have hd2 : 4 + u ^ 4 ≠ 0 := ne_of_gt (by positivity)
    unfold evenBlockPoly
    rw [div_eq_div_iff hd1 hd2]
    ring
  have hbd4 : ∀ m : ℕ,
      |∑ j ∈ Finset.range (4 * m), (evenTermA j : ℝ) - Real.log 5| ≤ 2 / (16 : ℝ) ^ m := by
    intro m
    rw [evenTermA_sum_four_mul, ← integral_log_five]
    have hcont_s : Continuous (fun u : ℝ =>
        ∑ k ∈ Finset.range m, evenBlockPoly u * (u ^ 8 / 16) ^ k) := by
      apply continuous_finsetSum; intro k _; unfold evenBlockPoly; fun_prop
    have hcont_l : Continuous (fun u : ℝ => (8 - 4 * u ^ 2) / (4 + u ^ 4)) :=
      (by fun_prop : Continuous (fun u : ℝ => 8 - 4 * u ^ 2)).div (by fun_prop)
        (fun u => by positivity)
    rw [← intervalIntegral.integral_sub (hcont_s.intervalIntegrable 0 1)
      (hcont_l.intervalIntegrable 0 1)]
    have hsub : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        (∑ k ∈ Finset.range m, evenBlockPoly u * (u ^ 8 / 16) ^ k) -
          (8 - 4 * u ^ 2) / (4 + u ^ 4) = -((8 - 4 * u ^ 2) / (4 + u ^ 4)) * (u ^ 8 / 16) ^ m := by
      intro u hu
      have hp := hpoly u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
      have hd1 : 1 - u ^ 8 / 16 ≠ 0 := ne_of_gt (by linarith)
      have hgs := geom_sum_mul (u ^ 8 / 16) m
      have hS : ∑ k ∈ Finset.range m, (u ^ 8 / 16) ^ k =
          (1 - (u ^ 8 / 16) ^ m) / (1 - u ^ 8 / 16) := by
        rw [eq_div_iff hd1]; linear_combination -hgs
      rw [← Finset.mul_sum, hS, ← hp]
      ring
    rw [intervalIntegral.integral_congr hsub]
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖-((8 - 4 * u ^ 2) / (4 + u ^ 4)) * (u ^ 8 / 16) ^ m‖ ≤ 2 / (16 : ℝ) ^ m := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu.2
      have hu2' : 0 ≤ u ^ 2 := sq_nonneg u
      have hu4 : 0 ≤ u ^ 4 := by positivity
      have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu.2
      have hq0 : 0 ≤ (8 - 4 * u ^ 2) / (4 + u ^ 4) := div_nonneg (by linarith) (by positivity)
      have hq2 : (8 - 4 * u ^ 2) / (4 + u ^ 4) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hx0 : 0 ≤ u ^ 8 / 16 := by positivity
      have hp : (u ^ 8 / 16) ^ m ≤ 1 / (16 : ℝ) ^ m := by
        rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ hx0 (by linarith) m
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hq0, Real.norm_of_nonneg (pow_nonneg hx0 m)]
      calc (8 - 4 * u ^ 2) / (4 + u ^ 4) * (u ^ 8 / 16) ^ m ≤ 2 * (1 / (16 : ℝ) ^ m) :=
            mul_le_mul hq2 hp (pow_nonneg hx0 m) (by norm_num)
        _ = 2 / (16 : ℝ) ^ m := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa [Real.norm_eq_abs] using hnorm
  have hlast : ∀ n : ℕ, |(evenTermA (4 * n + 3) : ℝ)| ≤ 1 / (16 : ℝ) ^ n := by
    intro n
    have c3 : chi8Mod8 (2 * (4 * n + 3) + 1) = 1 := by unfold chi8Mod8; split_ifs <;> omega
    unfold evenTermA
    rw [chi_val c3]
    push_cast
    rw [pow_add, pow_mul]
    have h16 : ((1 / 2 : ℝ) ^ 4) ^ n = 1 / (16 : ℝ) ^ n := by
      rw [one_div, one_div, ← inv_pow]; norm_num
    rw [h16]
    have hpos : (0 : ℝ) < 1 / (16 : ℝ) ^ n := by positivity
    have hd : (1 : ℝ) ≤ 2 * (4 * (n : ℝ) + 3) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) n; linarith
    rw [abs_of_nonneg (by positivity)]
    have h1 : 1 / (2 * (4 * (n : ℝ) + 3) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hd
    calc 1 / (2 * (4 * (n : ℝ) + 3) + 1) * 2 * (1 / (16 : ℝ) ^ n * (1 / 2) ^ 3)
        = (1 / (2 * (4 * (n : ℝ) + 3) + 1)) * (1 / (16 : ℝ) ^ n) / 4 := by ring
      _ ≤ 1 * (1 / (16 : ℝ) ^ n) / 4 := by gcongr
      _ ≤ 1 / (16 : ℝ) ^ n := by linarith
  have hbd : ∀ n : ℕ,
      |∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ) - Real.log 5| ≤ 3 / (16 : ℝ) ^ n := by
    intro n
    have hsplit : ∑ j ∈ Finset.range (4 * (n + 1)), (evenTermA j : ℝ) =
        ∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ) + (evenTermA (4 * n + 3) : ℝ) := by
      rw [show 4 * (n + 1) = 4 * n + 3 + 1 by ring, Finset.sum_range_succ]
    have h4 := hbd4 (n + 1)
    rw [hsplit] at h4
    have hl := hlast n
    have h16 : 2 / (16 : ℝ) ^ (n + 1) ≤ 2 / (16 : ℝ) ^ n := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    calc |∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ) - Real.log 5|
        = |(∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ) + (evenTermA (4 * n + 3) : ℝ) -
            Real.log 5) - (evenTermA (4 * n + 3) : ℝ)| := by ring_nf
      _ ≤ |∑ j ∈ Finset.range (4 * n + 3), (evenTermA j : ℝ) + (evenTermA (4 * n + 3) : ℝ) -
            Real.log 5| + |(evenTermA (4 * n + 3) : ℝ)| := abs_sub _ _
      _ ≤ 2 / (16 : ℝ) ^ n + 1 / (16 : ℝ) ^ n := add_le_add (h4.trans h16) hl
      _ = 3 / (16 : ℝ) ^ n := by ring
  have hzero : Tendsto (fun n : ℕ => 3 / (16 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).const_mul 3
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hbd n) hzero

/-- **Logarithmic zero-relation:** `16^{-n} H_n^{even} → log 5 - log 3 - log(5/3) = 0`. -/
theorem tendsto_bbpEvenHead_div_pow_zero :
    Tendsto (fun n : ℕ => (bbpEvenHead n : ℝ) / (16 : ℝ) ^ n) atTop (𝓝 0) := by
  have hl4 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 * n + 2), (1 / 4 : ℝ) ^ j /
      (2 * (j : ℝ) + 1)) atTop (𝓝 (Real.log 3)) := by
    have h := (tendsto_logSeries (r := 1 / 4) (by norm_num) (by norm_num)).comp
      (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 2)) tendsto_id)
    rw [integral_inv_quarter] at h
    exact h
  have hl16 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (1 / 16 : ℝ) ^ j /
      (2 * (j : ℝ) + 1)) atTop (𝓝 (2 * (Real.log 5 - Real.log 3))) := by
    have h := (tendsto_logSeries (r := 1 / 16) (by norm_num) (by norm_num)).comp
      (tendsto_atTop_mono (fun n => (by omega : n ≤ n + 1)) tendsto_id)
    rw [integral_inv_sixteenth] at h
    exact h
  have hcomb := (tendsto_evenTermA_sum.sub hl4).sub (hl16.div_const 2)
  have h0 : Real.log 5 - Real.log 3 - 2 * (Real.log 5 - Real.log 3) / 2 = 0 := by ring
  rw [h0] at hcomb
  refine hcomb.congr (fun n => ?_)
  unfold bbpEvenHead logTerm
  push_cast
  have h16 : (16 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- **Sharp decay of the zero-relation (`neon_s2` Thm 2.1):** `-3/(32 n^2) < Z_n < 0` for `n ≥ 1`. -/
theorem bbpZeroRel_bounds {n : ℕ} (hn : 1 ≤ n) :
    -(3 / (32 * (n : ℝ) ^ 2)) < (bbpZeroRel n : ℝ) ∧ (bbpZeroRel n : ℝ) < 0 := by
  have htelesc : ∀ m : ℕ, (bbpZeroRel n : ℝ) =
      (bbpZeroRel (n + m) : ℝ) / (16 : ℝ) ^ m -
        ∑ j ∈ Finset.range m, (bbpZeroStep (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, show n + (m + 1) = (n + m) + 1 by ring,
          bbpZeroRel_succ (n + m)]
        push_cast
        rw [show n + 1 + m = n + m + 1 by ring, pow_succ]
        have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        ring
  have hrem_zero : Tendsto (fun m : ℕ => (bbpZeroRel (n + m) : ℝ) / (16 : ℝ) ^ m) atTop (𝓝 0) := by
    have hshift := tendsto_bbpEvenHead_div_pow_zero.comp (tendsto_add_atTop_nat n)
    have hmul := hshift.const_mul (4 * (16 : ℝ) ^ n)
    rw [mul_zero] at hmul
    refine hmul.congr (fun m => ?_)
    simp only [Function.comp_apply]
    unfold bbpZeroRel
    push_cast
    rw [show m + n = n + m by ring, pow_add]
    have h16n : (16 : ℝ) ^ n ≠ 0 := by positivity
    have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  set A : ℝ := 45 / (32 * (n : ℝ) ^ 2)
  set s : ℝ := (bbpZeroStep (n + 1) : ℝ)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstep_bd : ∀ j : ℕ, 0 < (bbpZeroStep (n + 1 + j) : ℝ) ∧ (bbpZeroStep (n + 1 + j) : ℝ) < A := by
    intro j
    have ⟨hpos, hlt⟩ := bbpEvenTerm_bounds (n := n + 1 + j) (by omega)
    have hposR : ((0 : ℚ) : ℝ) < (bbpEvenTerm (n + 1 + j) : ℝ) := Rat.cast_lt.mpr hpos
    have hltR : (bbpEvenTerm (n + 1 + j) : ℝ) <
        ((45 / (128 * ((n + 1 + j : ℕ) : ℚ) ^ 2) : ℚ) : ℝ) := Rat.cast_lt.mpr hlt
    push_cast at hposR hltR
    have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1 + (j : ℝ)) ^ 2 := by
      have := Nat.cast_nonneg (α := ℝ) j
      exact pow_le_pow_left₀ hn0.le (by linarith) 2
    have hdiv : 45 / (128 * ((n : ℝ) + 1 + (j : ℝ)) ^ 2) ≤ 45 / (128 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hA : A = 4 * (45 / (128 * (n : ℝ) ^ 2)) := by
      simp only [A]; field_simp; ring
    unfold bbpZeroStep
    push_cast
    constructor <;> linarith
  have hsA : s < A := (hstep_bd 0).2
  have hs0 : 0 < s := (hstep_bd 0).1
  have hnn : ∀ j : ℕ, 0 ≤ (bbpZeroStep (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) := fun j =>
    div_nonneg (hstep_bd j).1.le (by positivity)
  have hsum_lo : ∀ m : ℕ, 1 ≤ m →
      s / 16 ≤ ∑ j ∈ Finset.range m, (bbpZeroStep (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) := by
    intro m hm
    have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (fun j _ => hnn j) h0mem
    simpa [s] using hle
  have hsum_hi : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (bbpZeroStep (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) ≤
        s / 16 + A / 240 := by
    intro m
    induction m with
    | zero => simp; positivity
    | succ m ih =>
        -- strengthen: the tail beyond the first term is at most `A * (1/240)(1 - 16^{-m})`
        have key : ∀ q : ℕ, ∑ j ∈ Finset.range (q + 1),
            (bbpZeroStep (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) ≤
              s / 16 + A / 240 * (1 - (1 / 16 : ℝ) ^ q) := by
          intro q
          induction q with
          | zero => simp [s]
          | succ q ihq =>
              rw [Finset.sum_range_succ]
              have hq := (hstep_bd (q + 1)).2
              have hterm : (bbpZeroStep (n + 1 + (q + 1)) : ℝ) / (16 : ℝ) ^ (q + 1 + 1) ≤
                  A / (16 : ℝ) ^ (q + 2) :=
                div_le_div_of_nonneg_right hq.le (by positivity)
              have hgeo : A / 240 * (1 - (1 / 16 : ℝ) ^ q) + A / (16 : ℝ) ^ (q + 2) =
                  A / 240 * (1 - (1 / 16 : ℝ) ^ (q + 1)) := by
                rw [one_div_pow, one_div_pow, show q + 2 = (q + 1) + 1 by ring, pow_succ, pow_succ]
                have : (16 : ℝ) ^ q ≠ 0 := by positivity
                field_simp
                ring
              linarith
        have hk := key m
        have hpow : 0 ≤ (1 / 16 : ℝ) ^ m := by positivity
        have hA0 : 0 ≤ A := by positivity
        nlinarith
  have hε_pos : 0 < (A - s) / 16 := div_pos (by linarith) (by norm_num)
  have hδ_pos : 0 < s / 16 := div_pos hs0 (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hrem_zero) _ (lt_min hε_pos hδ_pos)
  set m := max M₁ 1
  have hrem := hM₁ m (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_lt] at hrem
  have hmin1 := min_le_left ((A - s) / 16) (s / 16)
  have hmin2 := min_le_right ((A - s) / 16) (s / 16)
  have hlo := hsum_lo m (le_max_right _ _)
  have hhi := hsum_hi m
  have htel := htelesc m
  have hkey : 3 / (32 * (n : ℝ) ^ 2) = A / 16 + A / 240 := by
    simp only [A]; field_simp; ring
  constructor <;> nlinarith

/-! ### The top-band residue -/

private theorem pow_two_not_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : ¬(p ∣ 2 ^ k) :=
  fun hd => by
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)
    have := hp.two_le; omega

/-- A term `p * (c / ((2j+1) 2^e))` with `p ∤ 2j+1` reduces to `0` mod `p`. -/
private theorem term_vanish {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ) (j e : ℕ)
    (hnd : ¬(p ∣ (2 * j + 1))) :
    pInt p ((p : ℚ) * ((c : ℚ) / (((2 * j + 1) * 2 ^ e : ℕ) : ℚ))) ∧
    ((((p : ℚ) * ((c : ℚ) / (((2 * j + 1) * 2 ^ e : ℕ) : ℚ))) : ℚ) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hd_nd : ¬(p ∣ ((2 * j + 1) * 2 ^ e)) := fun hd =>
    (hp.dvd_mul.mp hd).elim hnd (pow_two_not_dvd hp hp2 e)
  exact pInt_nat_mul_zero (pInt_div_nat (by positivity) hd_nd)

/-- The pole term `p * (c / (p 2^e)) = c / 2^e`. -/
private theorem term_pole {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ) (e : ℕ) :
    pInt p ((p : ℚ) * ((c : ℚ) / ((p * 2 ^ e : ℕ) : ℚ))) ∧
    ((((p : ℚ) * ((c : ℚ) / ((p * 2 ^ e : ℕ) : ℚ))) : ℚ) : ZMod p) =
      (c : ZMod p) / (2 : ZMod p) ^ e := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (p : ℚ) * ((c : ℚ) / ((p * 2 ^ e : ℕ) : ℚ)) = (c : ℚ) / ((2 ^ e : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [heq]
  refine ⟨pInt_div_nat (by positivity) (pow_two_not_dvd hp hp2 e), ?_⟩
  rw [ratCast_zmod_div_nat (by positivity) (pow_two_not_dvd hp hp2 e)]
  push_cast; rfl

/-- `p ∤ 2j+1` whenever `2j+1 < 3p` and `2j+1 ≠ p`. -/
private theorem odd_not_dvd {p j : ℕ} (hlt : 2 * j + 1 < 3 * p) (hne : 2 * j + 1 ≠ p) :
    ¬(p ∣ (2 * j + 1)) := by
  rintro ⟨t, ht⟩
  have ht3 : t < 3 := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases t <;> omega

/-- **Exact top-band prime residue of `Z_n = 4 H_n^{even}` (`neon_r2` Thm 1.3(1)):**
for an odd prime `p` with `4N + 3 < p`, `2p ≤ 9N`, and `N ≤ n < 9N/8`,
`p Z_n ≡ 16^n * (if p ≤ 4n+3 then 4 else 8) (mod p)`. -/
theorem bbpZeroRel_top_band_residue {p N n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hplo : 4 * N + 3 < p) (hphi : 2 * p ≤ 9 * N) (hnlo : N ≤ n) (hnhi : 8 * n < 9 * N) :
    pInt p ((p : ℚ) * bbpZeroRel n) ∧
    (((p : ℚ) * bbpZeroRel n : ℚ) : ZMod p) =
      (16 : ZMod p) ^ n * (if p ≤ 4 * n + 3 then (4 : ZMod p) else (8 : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  set j₀ := (p - 1) / 2 with hj₀
  have hj₀_eq : 2 * j₀ + 1 = p := by omega
  -- Termwise integral representatives.
  let f1 : ℕ → ℚ := fun j =>
    (p : ℚ) * (((8 * 16 ^ n * chi8Mod8 (2 * j + 1) : ℤ) : ℚ) / (((2 * j + 1) * 2 ^ j : ℕ) : ℚ))
  let f2 : ℕ → ℚ := fun j =>
    (p : ℚ) * (((4 * 16 ^ n : ℤ) : ℚ) / (((2 * j + 1) * 2 ^ (2 * j) : ℕ) : ℚ))
  let f3 : ℕ → ℚ := fun j =>
    (p : ℚ) * (((2 * 16 ^ n : ℤ) : ℚ) / (((2 * j + 1) * 2 ^ (4 * j) : ℕ) : ℚ))
  have hsplit : (p : ℚ) * bbpZeroRel n =
      ∑ j ∈ Finset.range (4 * n + 3), f1 j - ∑ j ∈ Finset.range (2 * n + 2), f2 j -
        ∑ j ∈ Finset.range (n + 1), f3 j := by
    have e1 : ∑ j ∈ Finset.range (4 * n + 3), f1 j =
        (p : ℚ) * 4 * 16 ^ n * ∑ j ∈ Finset.range (4 * n + 3), evenTermA j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      simp only [f1, evenTermA]
      have hd : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_pow, one_pow]
      field_simp
      ring
    have e2 : ∑ j ∈ Finset.range (2 * n + 2), f2 j =
        (p : ℚ) * 4 * 16 ^ n * ∑ j ∈ Finset.range (2 * n + 2), logTerm (1 / 4) j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      simp only [f2, logTerm]
      have hd : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_pow, one_pow, pow_mul]
      field_simp
      ring
    have e3 : ∑ j ∈ Finset.range (n + 1), f3 j =
        (p : ℚ) * 4 * 16 ^ n * ((∑ j ∈ Finset.range (n + 1), logTerm (1 / 16) j) / 2) := by
      rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      simp only [f3, logTerm]
      have hd : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_pow, one_pow, pow_mul]
      field_simp
      ring
    rw [e1, e2, e3]
    unfold bbpZeroRel bbpEvenHead
    ring
  -- First sum: unique pole at `j₀`.
  have hS1 : pInt p (∑ j ∈ Finset.range (4 * n + 3), f1 j) ∧
      ((∑ j ∈ Finset.range (4 * n + 3), f1 j : ℚ) : ZMod p) = 8 * (16 : ZMod p) ^ n := by
    have hmem : j₀ ∈ Finset.range (4 * n + 3) := Finset.mem_range.mpr (by omega)
    have hrest : ∀ j ∈ (Finset.range (4 * n + 3)).erase j₀, pInt p (f1 j) ∧ ((f1 j : ℚ) : ZMod p) = 0 := by
      intro j hj
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hjlt : j < 4 * n + 3 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      exact term_vanish hp2 _ j j (odd_not_dvd (by omega) (by omega))
    have hpole : pInt p (f1 j₀) ∧ ((f1 j₀ : ℚ) : ZMod p) = 8 * (16 : ZMod p) ^ n := by
      have hf : f1 j₀ = (p : ℚ) * (((8 * 16 ^ n * chi8Mod8 p : ℤ) : ℚ) / ((p * 2 ^ j₀ : ℕ) : ℚ)) := by
        simp only [f1]; rw [hj₀_eq]
      rw [hf]
      obtain ⟨hI, hc⟩ := term_pole hp2 (8 * 16 ^ n * chi8Mod8 p) j₀
      refine ⟨hI, ?_⟩
      rw [hc]
      have hleg : (2 : ZMod p) ^ j₀ = (chi8Mod8 p : ZMod p) := by
        rw [chi8Mod8_eq_chi8 hp_odd, ← legendreSym.at_two hp2, legendreSym.eq_pow,
          show p / 2 = j₀ by omega]
        push_cast; rfl
      have hchi_ne : (chi8Mod8 p : ZMod p) ≠ 0 := by rw [← hleg]; exact pow_ne_zero j₀ h2ne
      rw [hleg]
      push_cast
      field_simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have hsumI := pInt_sum hp _ _ (fun j hj => (hrest j hj).1)
    refine ⟨pInt_add hp hpole.1 hsumI, ?_⟩
    rw [ratCast_zmod_add hpole.1 hsumI, ratCast_zmod_sum _ _ (fun j hj => (hrest j hj).1),
      Finset.sum_eq_zero (fun j hj => (hrest j hj).2), add_zero, hpole.2]
  -- Second sum: pole at `j₀` iff `p ≤ 4n+3`.
  have hS2 : pInt p (∑ j ∈ Finset.range (2 * n + 2), f2 j) ∧
      ((∑ j ∈ Finset.range (2 * n + 2), f2 j : ℚ) : ZMod p) =
        if p ≤ 4 * n + 3 then 4 * (16 : ZMod p) ^ n else 0 := by
    have hgen : ∀ j < 2 * n + 2, j ≠ j₀ → pInt p (f2 j) ∧ ((f2 j : ℚ) : ZMod p) = 0 := fun j hjlt hjne =>
      term_vanish hp2 _ j (2 * j) (odd_not_dvd (by omega) (by omega))
    by_cases hle : p ≤ 4 * n + 3
    · simp only [hle, ↓reduceIte]
      have hmem : j₀ ∈ Finset.range (2 * n + 2) := Finset.mem_range.mpr (by omega)
      have hpole : pInt p (f2 j₀) ∧ ((f2 j₀ : ℚ) : ZMod p) = 4 * (16 : ZMod p) ^ n := by
        have hf : f2 j₀ = (p : ℚ) * (((4 * 16 ^ n : ℤ) : ℚ) / ((p * 2 ^ (2 * j₀) : ℕ) : ℚ)) := by
          simp only [f2]; rw [hj₀_eq]
        rw [hf]
        obtain ⟨hI, hc⟩ := term_pole hp2 (4 * 16 ^ n) (2 * j₀)
        refine ⟨hI, ?_⟩
        rw [hc, show 2 * j₀ = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h2ne, div_one]
        push_cast; rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∀ j ∈ (Finset.range (2 * n + 2)).erase j₀, pInt p (f2 j) ∧ ((f2 j : ℚ) : ZMod p) = 0 :=
        fun j hj => hgen j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
      have hsumI := pInt_sum hp _ _ (fun j hj => (hrest j hj).1)
      refine ⟨pInt_add hp hpole.1 hsumI, ?_⟩
      rw [ratCast_zmod_add hpole.1 hsumI, ratCast_zmod_sum _ _ (fun j hj => (hrest j hj).1),
        Finset.sum_eq_zero (fun j hj => (hrest j hj).2), add_zero, hpole.2]
    · simp only [hle, ↓reduceIte]
      have hall : ∀ j ∈ Finset.range (2 * n + 2), pInt p (f2 j) ∧ ((f2 j : ℚ) : ZMod p) = 0 :=
        fun j hj => hgen j (Finset.mem_range.mp hj) (by have := Finset.mem_range.mp hj; omega)
      refine ⟨pInt_sum hp _ _ (fun j hj => (hall j hj).1), ?_⟩
      rw [ratCast_zmod_sum _ _ (fun j hj => (hall j hj).1)]
      exact Finset.sum_eq_zero (fun j hj => (hall j hj).2)
  -- Third sum: no pole.
  have hS3 : pInt p (∑ j ∈ Finset.range (n + 1), f3 j) ∧
      ((∑ j ∈ Finset.range (n + 1), f3 j : ℚ) : ZMod p) = 0 := by
    have hall : ∀ j ∈ Finset.range (n + 1), pInt p (f3 j) ∧ ((f3 j : ℚ) : ZMod p) = 0 := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      exact term_vanish hp2 _ j (4 * j) (odd_not_dvd (by omega) (by omega))
    refine ⟨pInt_sum hp _ _ (fun j hj => (hall j hj).1), ?_⟩
    rw [ratCast_zmod_sum _ _ (fun j hj => (hall j hj).1)]
    exact Finset.sum_eq_zero (fun j hj => (hall j hj).2)
  have hneg : ∀ {x : ℚ}, pInt p x → pInt p (-x) ∧ ((-x : ℚ) : ZMod p) = -(x : ZMod p) := by
    intro x hx
    refine ⟨?_, by rw [Rat.cast_neg]⟩
    unfold pInt; rw [Rat.den_neg_eq_den]; exact hx
  rw [hsplit, sub_eq_add_neg, sub_eq_add_neg]
  have h12 : pInt p (∑ j ∈ Finset.range (4 * n + 3), f1 j + -∑ j ∈ Finset.range (2 * n + 2), f2 j) :=
    pInt_add hp hS1.1 (hneg hS2.1).1
  refine ⟨pInt_add hp h12 (hneg hS3.1).1, ?_⟩
  rw [ratCast_zmod_add h12 (hneg hS3.1).1, ratCast_zmod_add hS1.1 (hneg hS2.1).1,
    (hneg hS2.1).2, (hneg hS3.1).2, hS1.2, hS2.2, hS3.2]
  split_ifs <;> ring

/-- **Repaired Astra R4 combined CRT numerator (`neon_r2` Thm 1.3, `neon_r7` audit):**
for distinct odd primes `p ≠ q`, `0 < |h| < min(p, q)`, and `c_p, c_q ∈ {4, 8}`, the
numerator `A = h (c_p q - c_q p)` is coprime to `pq` and
`e_p(h c_p 16^n) * conj(e_q(h c_q 16^n)) = e_{pq}(A 16^n)`. -/
theorem bbpZeroRel_crt_numerator_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    {h : ℤ} (hh0 : h ≠ 0) (hhp : h.natAbs < p) (hhq : h.natAbs < q)
    {cp cq : ℤ} (hcp : cp = 4 ∨ cp = 8) (hcq : cq = 4 ∨ cq = 8) :
    let A : ℤ := h * (cp * (q : ℤ) - cq * (p : ℤ))
    IsCoprime A ((p * q : ℕ) : ℤ) ∧
    ∀ n : ℕ, addCharMod p (h * cp * (16 : ℤ) ^ n) *
        starRingEnd ℂ (addCharMod q (h * cq * (16 : ℤ) ^ n)) =
      addCharMod (p * q) (A * (16 : ℤ) ^ n) := by
  intro A
  have hcop_prime : ∀ (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hhr : h.natAbs < r)
      (s : ℕ) (hrs : r ≠ s) (hs : s.Prime) (c : ℤ) (hc : c = 4 ∨ c = 8),
      IsCoprime (h * c * (s : ℤ)) (r : ℤ) := by
    intro r hr hr2 hhr s hrs hs c hc
    have hprimeZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    rw [isCoprime_comm, Prime.coprime_iff_not_dvd hprimeZ]
    intro hd
    rcases hprimeZ.dvd_or_dvd hd with hhc | hsd
    · rcases hprimeZ.dvd_or_dvd hhc with hhd | hcd
      · have := Nat.le_of_dvd (Int.natAbs_pos.mpr hh0) (Int.ofNat_dvd_left.mp hhd)
        omega
      · have hnat : r ∣ c.natAbs := Int.ofNat_dvd_left.mp hcd
        rcases hc with rfl | rfl
        · have : r ∣ 2 ^ 2 := by simpa using hnat
          have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow this)
          have := hr.two_le; omega
        · have : r ∣ 2 ^ 3 := by simpa using hnat
          have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow this)
          have := hr.two_le; omega
    · have hnat : r ∣ s := Int.ofNat_dvd.mp hsd
      exact hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp hnat)
  have hcop_p : IsCoprime A (p : ℤ) := by
    have hbase := hcop_prime p hp hp2 hhp q hpq hq cp hcp
    have hdiff : A = h * cp * (q : ℤ) + (p : ℤ) * (-(h * cq)) := by simp only [A]; ring
    rw [hdiff]
    exact hbase.add_mul_left_left (-(h * cq))
  have hcop_q : IsCoprime A (q : ℤ) := by
    have hbase := hcop_prime q hq hq2 hhq p hpq.symm hp cq hcq
    have hneg : IsCoprime (-(h * cq * (p : ℤ))) (q : ℤ) := hbase.neg_left
    have hdiff : A = -(h * cq * (p : ℤ)) + (q : ℤ) * (h * cp) := by simp only [A]; ring
    rw [hdiff]
    exact hneg.add_mul_left_left (h * cp)
  refine ⟨by rw [Nat.cast_mul]; exact hcop_p.mul_right hcop_q, ?_⟩
  intro n
  unfold addCharMod
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  simp only [A]
  push_cast
  field_simp
  ring

end BBPBarriers
