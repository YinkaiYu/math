import Separation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

open Filter BigOperators
namespace ComplexityThreshold

/-!
# Complete 243/243 Three-Letter 2-Uniform Exclusion, Block-Coefficient Ridout,
  Formal Padé Bounds, 6,557/6,561 3-Uniform, and Named Substitution Families

This module formalizes Paper 1 Theorem 1.4 and companion exclusion results under the
denominator-only Ridout hypothesis `SmoothPartBound x b`:
1. General block-coefficient Ridout bound (`block_ridout_bound`) and constant-digit-sum
   bound (`constant_digit_sum_bound`).
2. Formal Padé / Hankel non-degeneracy bound (`pade_bound`).
3. The 46-letter quadratic block-coefficient certificate `certF` and its non-vanishing
   and exclusion theorems (`certF_vanish`, `certF_poly_ne_zero`, `certF_no_block_match`).
4. Complete 243/243 three-letter 2-uniform orbit-closure exclusion (`complete_243_uniform_hamming`).
5. 6,557/6,561 three-letter 3-uniform (including 72/72 column-bijective) fixed-point
   exclusion, plus Leech 13-uniform, generalized Prouhet–Thue–Morse, Baum–Sweet and
   general `k`-uniform periodic sinks, Binary Chacon, and Tribonacci.
-/

/-! ## Section 1: Base-`b` Prefix/Tail Algebra, Block Ridout, Constant-Digit-Sum, and Padé Bounds -/

private noncomputable def prefB (x : ℝ) (b n : ℕ) : ℤ :=
  ⌊x * (b : ℝ) ^ n⌋

private noncomputable def tailB (x : ℝ) (b n : ℕ) : ℝ :=
  x * (b : ℝ) ^ n - (prefB x b n : ℝ)

/-- Integer value of the `t`-digit base-`b` block of `x` starting at zero-based index `m`. -/
noncomputable def blockVal (x : ℝ) (b m t : ℕ) : ℤ :=
  prefB x b (m + t) - (b : ℤ) ^ t * prefB x b m

private theorem prefB_step_range (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ prefB x b (n + 1) - (b : ℤ) * prefB x b n ∧
      prefB x b (n + 1) - (b : ℤ) * prefB x b n < b := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (x * (b : ℝ) ^ n)) hbR.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x * (b : ℝ) ^ n)) hbR
  have h0 : (b : ℤ) * prefB x b n ≤ prefB x b (n + 1) := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [prefB]
    rw [pow_succ]
    linarith only [hlo]
  have h1 : prefB x b (n + 1) < (b : ℤ) * prefB x b n + b := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [prefB]
    rw [pow_succ]
    linarith only [hhi]
  omega

private theorem digit_val_eq_prefB_sub (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ((digit x hb n).val : ℤ) = prefB x b (n + 1) - (b : ℤ) * prefB x b n := by
  dsimp [digit]
  rw [Int.toNat_of_nonneg]
  · rfl
  · change 0 ≤ prefB x b (n + 1) - (b : ℤ) * prefB x b n
    exact (prefB_step_range x hb n).1

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem abs_q_mul_sub (x : ℝ) {q : ℝ} (hq : 0 < q) (p : ℝ) :
    |q * x - p| = q * |x - p / q| := by
  symm
  calc q * |x - p / q| = |q| * |x - p / q| := by rw [abs_of_pos hq]
    _ = |q * (x - p / q)| := (abs_mul _ _).symm
    _ = |q * x - p| := by rw [mul_sub, mul_div_cancel₀ _ hq.ne']

private theorem tailB_nonneg (x : ℝ) (b n : ℕ) : 0 ≤ tailB x b n :=
  Int.fract_nonneg (x * (b : ℝ) ^ n)

private theorem tailB_lt_one (x : ℝ) (b n : ℕ) : tailB x b n < 1 :=
  Int.fract_lt_one (x * (b : ℝ) ^ n)

private theorem abs_tailB_le_one (x : ℝ) (b n : ℕ) : |tailB x b n| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [tailB_nonneg x b n], (tailB_lt_one x b n).le⟩

private theorem b_mul_tailB (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (b : ℝ) * tailB x b n = ((digit x hb n).val : ℝ) + tailB x b (n + 1) := by
  have hd : ((digit x hb n).val : ℝ) = (prefB x b (n + 1) : ℝ) - (b : ℝ) * (prefB x b n : ℝ) := by
    exact_mod_cast digit_val_eq_prefB_sub x hb n
  dsimp [tailB]
  rw [hd, pow_succ]
  ring

private theorem block_mul_tailB (x : ℝ) (b m t : ℕ) :
    (b : ℝ) ^ t * tailB x b m = (blockVal x b m t : ℝ) + tailB x b (m + t) := by
  dsimp [tailB, blockVal]
  push_cast
  rw [pow_add]
  ring

theorem blockVal_range (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (m t : ℕ) :
    0 ≤ blockVal x b m t ∧ blockVal x b m t < (b : ℤ) ^ t := by
  have hbt : (0 : ℝ) < (b : ℝ) ^ t := pow_pos (by exact_mod_cast (show 0 < b by omega)) t
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (x * (b : ℝ) ^ m)) hbt.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x * (b : ℝ) ^ m)) hbt
  have h0 : (b : ℤ) ^ t * prefB x b m ≤ prefB x b (m + t) := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [prefB]
    rw [pow_add]
    linarith only [hlo]
  have h1 : prefB x b (m + t) < (b : ℤ) ^ t * prefB x b m + (b : ℤ) ^ t := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [prefB]
    rw [pow_add]
    linarith only [hhi]
  dsimp [blockVal]
  omega

theorem blockVal_eq_sum_digits (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (m t : ℕ) :
    blockVal x b m t =
      ∑ r ∈ Finset.range t, ((digit x hb (m + r)).val : ℤ) * (b : ℤ) ^ (t - 1 - r) := by
  induction t with
  | zero => simp [blockVal]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ r ∈ Finset.range t,
        ((digit x hb (m + r)).val : ℤ) * (b : ℤ) ^ (t + 1 - 1 - r) =
        (b : ℤ) * ∑ r ∈ Finset.range t,
          ((digit x hb (m + r)).val : ℤ) * (b : ℤ) ^ (t - 1 - r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r < t := Finset.mem_range.mp hr
      have hexp : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit, ← ih]
    have hlast : t + 1 - 1 - t = 0 := by omega
    rw [hlast, pow_zero, mul_one, digit_val_eq_prefB_sub x hb (m + t)]
    dsimp [blockVal]
    rw [show m + (t + 1) = m + t + 1 by omega, pow_succ]
    ring

/-- Equal digit blocks of length `t` have equal integer `blockVal`. -/
theorem blockVal_congr {x : ℝ} {b : ℕ} (hb : 2 ≤ b) {m₁ m₂ t : ℕ}
    (h : ∀ r < t, digit x hb (m₁ + r) = digit x hb (m₂ + r)) :
    blockVal x b m₁ t = blockVal x b m₂ t := by
  rw [blockVal_eq_sum_digits x hb m₁ t, blockVal_eq_sum_digits x hb m₂ t]
  apply Finset.sum_congr rfl
  intro r hr
  rw [h r (Finset.mem_range.mp hr)]

/-- **General Block-Coefficient Ridout Bound (`block_ridout_bound`).**
Suppose `c : Fin (g + 1) → ℤ` annihilates `R` consecutive shifts of `t`-digit blocks
starting at `i`, with `P(B) = ∑ v, c v * (b^t)^v ≠ 0` and `q = b^i * |P(B)| ≥ Q₀`.
Then `SmoothPartBound x b` at precision `ε > 0` forces
`R * t < g * t + ε * (i + g * t) + (2 + ε) * log_b (∑ |c v|)`. -/
theorem block_ridout_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε : 0 < ε) {Q₀ : ℕ}
    (hQ₀ : ∀ q ≥ Q₀, ∀ k : ℕ, b ^ k ∣ q → ∀ p : ℤ,
      (b : ℝ) ^ k * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|)
    {g R i t : ℕ} (_ht : 1 ≤ t) (c : Fin (g + 1) → ℤ)
    (hvan : ∀ j < R, ∑ v : Fin (g + 1), c v * blockVal x b (i + (j + v.val) * t) t = 0)
    (hP : ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val ≠ 0)
    (hq_ge : Q₀ ≤ b ^ i * (∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val).natAbs) :
    let S : ℝ := ∑ v : Fin (g + 1), |(c v : ℝ)|
    ((R * t : ℕ) : ℝ) <
      ((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) + (2 + ε) * (Real.log S / Real.log b) := by
  intro S
  set P : ℤ := ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val
  set q : ℕ := b ^ i * P.natAbs
  have hb1 : 1 < b := by omega
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb1
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hPpos : 0 < P.natAbs := Int.natAbs_pos.mpr hP
  have hqpos : 0 < q := Nat.mul_pos (pow_pos (by omega) i) hPpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  -- Step 1: iterate B * T_j = A_j + T_{j+1} for R steps
  have hiter : ∀ r ≤ R,
      ((b : ℝ) ^ t) ^ r * (∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t)) =
        ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + (r + v.val) * t) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hprev := ih (by omega)
      rw [pow_succ, mul_assoc, mul_comm ((b : ℝ) ^ t), ← mul_assoc, mul_comm _ ((b : ℝ) ^ t)]
      rw [hprev, Finset.mul_sum]
      have hstep : ∑ v : Fin (g + 1), (b : ℝ) ^ t * ((c v : ℝ) * tailB x b (i + (r + v.val) * t)) =
          (∑ v : Fin (g + 1), (c v : ℝ) * (blockVal x b (i + (r + v.val) * t) t : ℝ)) +
            ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + (r + 1 + v.val) * t) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        have hmul := block_mul_tailB x b (i + (r + v.val) * t) t
        have hidx : i + (r + v.val) * t + t = i + (r + 1 + v.val) * t := by ring
        rw [hidx] at hmul
        linear_combination (c v : ℝ) * hmul
      rw [hstep]
      have hzr : (∑ v : Fin (g + 1), (c v : ℝ) * (blockVal x b (i + (r + v.val) * t) t : ℝ)) = 0 := by
        exact_mod_cast hvan r (by omega)
      rw [hzr, zero_add]
  have hR := hiter R le_rfl
  -- Step 2: express linear combination of tails as b^i * P * x - p0
  set p0 : ℤ := ∑ v : Fin (g + 1), c v * prefB x b (i + v.val * t)
  have hlin : ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t) =
      (b : ℝ) ^ i * (P : ℝ) * x - (p0 : ℝ) := by
    have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
      dsimp [P]; push_cast; rfl
    have h2 : (p0 : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * (prefB x b (i + v.val * t) : ℝ) := by
      dsimp [p0]; push_cast; rfl
    rw [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [tailB]
    rw [pow_add, pow_mul]
    ring
  -- Step 3: bound |b^i * P * x - p0| ≤ S / b^(R * t)
  have htail_bd : |∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + (R + v.val) * t)| ≤ S := by
    calc |∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + (R + v.val) * t)|
        ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * tailB x b (i + (R + v.val) * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| := by
          apply Finset.sum_le_sum
          intro v _
          rw [abs_mul]
          calc |(c v : ℝ)| * |tailB x b (i + (R + v.val) * t)|
              ≤ |(c v : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_tailB_le_one _ _ _) (abs_nonneg _)
            _ = |(c v : ℝ)| := mul_one _
  have hS_pos : 0 < S := by
    have hPabs : (0 : ℝ) < |(P : ℝ)| := abs_pos.mpr (by exact_mod_cast hP)
    have hPle : |(P : ℝ)| ≤ S * ((b : ℝ) ^ t) ^ g := by
      have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
        dsimp [P]; push_cast; rfl
      rw [h1, Finset.sum_mul]
      calc |∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val|
          ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * ((b : ℝ) ^ t) ^ v.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| * ((b : ℝ) ^ t) ^ g := by
            apply Finset.sum_le_sum
            intro v _
            rw [abs_mul, abs_of_pos (pow_pos (pow_pos hb0 t) v.val)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ (one_le_pow₀ hbR.le) (Nat.le_of_lt_succ v.isLt)
    have hbg : (0 : ℝ) < ((b : ℝ) ^ t) ^ g := pow_pos (pow_pos hb0 t) g
    nlinarith
  have hbtR_pos : (0 : ℝ) < (b : ℝ) ^ (R * t) := pow_pos hb0 (R * t)
  -- Choose p = ± p0 matching sign of P so that q * x - p = ± (b^i * P * x - p0)
  let p : ℤ := if 0 ≤ P then p0 else -p0
  have hqx_eq : |(q : ℝ) * x - (p : ℝ)| = |(b : ℝ) ^ i * (P : ℝ) * x - (p0 : ℝ)| := by
    have hqcast : (q : ℝ) = (b : ℝ) ^ i * |(P : ℝ)| := by
      dsimp [q]
      rw [Nat.cast_mul, Nat.cast_pow, natAbs_cast_real]
    rw [hqcast]
    by_cases hPs : 0 ≤ P
    · have hPsR : (0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPs
      simp only [p, hPs, ↓reduceIte, abs_of_nonneg hPsR]
    · have hPsR : (P : ℝ) < 0 := by exact_mod_cast (not_le.mp hPs)
      simp only [p, hPs, ↓reduceIte, abs_of_neg hPsR, Int.cast_neg]
      rw [← abs_neg]
      congr 1; ring
  have happrox : |x - (p : ℝ) / q| ≤ S / ((q : ℝ) * (b : ℝ) ^ (R * t)) := by
    have h1 : (b : ℝ) ^ (R * t) * |(q : ℝ) * x - (p : ℝ)| ≤ S := by
      rw [hqx_eq, ← hlin]
      have hpow : (b : ℝ) ^ (R * t) = ((b : ℝ) ^ t) ^ R := by rw [← pow_mul, mul_comm]
      rw [hpow, ← abs_of_pos (pow_pos (pow_pos hb0 t) R), ← abs_mul, hR]
      exact htail_bd
    have h2 : |(q : ℝ) * x - (p : ℝ)| = (q : ℝ) * |x - (p : ℝ) / q| :=
      abs_q_mul_sub x hqR (p : ℝ)
    rw [h2] at h1
    rw [le_div_iff₀ (mul_pos hqR hbtR_pos)]
    linarith
  -- Step 4: apply SmoothPartBound at q ≥ Q₀ with b^i ∣ q
  have hlow := hQ₀ q hq_ge i (dvd_mul_right (b ^ i) P.natAbs) p
  have hcomb : (b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε)) < S / ((q : ℝ) * (b : ℝ) ^ (R * t)) :=
    hlow.trans_le happrox
  have hlog : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) <
      Real.log (S / ((q : ℝ) * (b : ℝ) ^ (R * t))) :=
    Real.log_lt_log (by positivity) hcomb
  -- Upper bound q ≤ S * b^(i + g * t)
  have hq_le : (q : ℝ) ≤ S * (b : ℝ) ^ (i + g * t) := by
    have hqcast : (q : ℝ) = (b : ℝ) ^ i * |(P : ℝ)| := by
      dsimp [q]; rw [Nat.cast_mul, Nat.cast_pow, natAbs_cast_real]
    have hPle : |(P : ℝ)| ≤ S * ((b : ℝ) ^ t) ^ g := by
      have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
        dsimp [P]; push_cast; rfl
      rw [h1, Finset.sum_mul]
      calc |∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val|
          ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * ((b : ℝ) ^ t) ^ v.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| * ((b : ℝ) ^ t) ^ g := by
            apply Finset.sum_le_sum
            intro v _
            rw [abs_mul, abs_of_pos (pow_pos (pow_pos hb0 t) v.val)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ (one_le_pow₀ hbR.le) (Nat.le_of_lt_succ v.isLt)
    have hgt : ((b : ℝ) ^ t) ^ g = (b : ℝ) ^ (g * t) := by rw [← pow_mul, mul_comm]
    calc (q : ℝ) = (b : ℝ) ^ i * |(P : ℝ)| := hqcast
      _ ≤ (b : ℝ) ^ i * (S * ((b : ℝ) ^ t) ^ g) :=
          mul_le_mul_of_nonneg_left hPle (pow_nonneg hb0.le i)
      _ = S * (b : ℝ) ^ (i + g * t) := by rw [hgt, pow_add]; ring
  have hlq : Real.log (q : ℝ) ≤ Real.log S + ((i + g * t : ℕ) : ℝ) * Real.log b := by
    calc Real.log (q : ℝ) ≤ Real.log (S * (b : ℝ) ^ (i + g * t)) := Real.log_le_log hqR hq_le
      _ = Real.log S + ((i + g * t : ℕ) : ℝ) * Real.log b := by
          rw [Real.log_mul hS_pos.ne' (pow_pos hb0 _).ne', Real.log_pow]
  have hl_lhs : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) =
      (i : ℝ) * Real.log b - (2 + ε) * Real.log q := by
    rw [Real.log_mul (pow_pos hb0 i).ne' (Real.rpow_pos_of_pos hqR _).ne',
      Real.log_pow, Real.log_rpow hqR]
    ring
  have hl_rhs : Real.log (S / ((q : ℝ) * (b : ℝ) ^ (R * t))) =
      Real.log S - Real.log q - ((R * t : ℕ) : ℝ) * Real.log b := by
    rw [Real.log_div hS_pos.ne' (mul_pos hqR hbtR_pos).ne',
      Real.log_mul hqR.ne' hbtR_pos.ne', Real.log_pow]
    ring
  rw [hl_lhs, hl_rhs] at hlog
  have h1e : (1 + ε) * Real.log q ≤
      (1 + ε) * Real.log S + (1 + ε) * ((i + g * t : ℕ) : ℝ) * Real.log b := by
    have := mul_le_mul_of_nonneg_left hlq (by linarith : 0 ≤ 1 + ε)
    linarith
  have hcast : ((i + g * t : ℕ) : ℝ) * Real.log b =
      (i : ℝ) * Real.log b + ((g * t : ℕ) : ℝ) * Real.log b := by push_cast; ring
  have hfinal : ((R * t : ℕ) : ℝ) * Real.log b <
      (((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) +
        (2 + ε) * (Real.log S / Real.log b)) * Real.log b := by
    have hrew : (((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) +
        (2 + ε) * (Real.log S / Real.log b)) * Real.log b =
        ((g * t : ℕ) : ℝ) * Real.log b + ε * ((i + g * t : ℕ) : ℝ) * Real.log b +
          (2 + ε) * Real.log S := by
      field_simp
    have h1e' : (1 + ε) * Real.log q ≤
        (1 + ε) * Real.log S + ((i : ℝ) * Real.log b + ((g * t : ℕ) : ℝ) * Real.log b) +
          ε * ((i + g * t : ℕ) : ℝ) * Real.log b := by
      linarith [h1e, hcast]
    linarith [hlog, h1e', hrew]
  exact lt_of_mul_lt_mul_right hfinal hlogb.le

/-- **Constant-Digit-Sum Ridout Bound (`constant_digit_sum_bound`).**
Suppose `c : Fin (g + 1) → ℤ` and `K : ℤ` satisfy
`∑ v, c v * digit x hb (i + v * t + r) = K` for all `0 ≤ r < L`, with `P(B) ≠ 0`
and `Q = (b - 1) * b^i * |P(B)| ≥ Q₀`. Then `SmoothPartBound x b` forces
`L < g * t + ε * (i + g * t) + (1 + ε) * log_b((b - 1) * S) + log_b((b - 1) * S + |K|)`. -/
theorem constant_digit_sum_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε : 0 < ε) {Q₀ : ℕ}
    (hQ₀ : ∀ q ≥ Q₀, ∀ k : ℕ, b ^ k ∣ q → ∀ p : ℤ,
      (b : ℝ) ^ k * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|)
    {g L i t : ℕ} (c : Fin (g + 1) → ℤ) (K : ℤ)
    (hconst : ∀ r < L, ∑ v : Fin (g + 1), c v * ((digit x hb (i + v.val * t + r)).val : ℤ) = K)
    (hP : ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val ≠ 0)
    (hq_ge : Q₀ ≤ (b - 1) * b ^ i * (∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val).natAbs) :
    let S : ℝ := ∑ v : Fin (g + 1), |(c v : ℝ)|
    let M : ℝ := ((b - 1 : ℕ) : ℝ) * S + |(K : ℝ)|
    (L : ℝ) <
      ((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) +
        (1 + ε) * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) +
        Real.log M / Real.log b := by
  intro S M
  set P : ℤ := ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val
  set q : ℕ := (b - 1) * b ^ i * P.natAbs
  have hb1 : 1 < b := by omega
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb1
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
  have hbm1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hPpos : 0 < P.natAbs := Int.natAbs_pos.mpr hP
  have hqpos : 0 < q := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) i)) hPpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  -- Step 1: define G(k) = (b - 1) * ∑ v, c v * tailB(i + v*t + k) - K and prove b^k * G(0) = G(k)
  let G : ℕ → ℝ := fun k =>
    ((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + k)) - (K : ℝ)
  have hG_step : ∀ k < L, (b : ℝ) * G k = G (k + 1) := by
    intro k hk
    dsimp [G]
    have hsum : (b : ℝ) * ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + k) =
        (K : ℝ) + ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + (k + 1)) := by
      rw [Finset.mul_sum]
      have h1 : ∑ v : Fin (g + 1), (b : ℝ) * ((c v : ℝ) * tailB x b (i + v.val * t + k)) =
          (∑ v : Fin (g + 1), (c v : ℝ) * ((digit x hb (i + v.val * t + k)).val : ℝ)) +
            ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        have hbt := b_mul_tailB x hb (i + v.val * t + k)
        have hidx : i + v.val * t + k + 1 = i + v.val * t + (k + 1) := by omega
        rw [hidx] at hbt
        linear_combination (c v : ℝ) * hbt
      rw [h1]
      have hK : (∑ v : Fin (g + 1), (c v : ℝ) * ((digit x hb (i + v.val * t + k)).val : ℝ)) =
          (K : ℝ) := by exact_mod_cast hconst k hk
      rw [hK]
    rw [hbm1_eq]
    linear_combination ((b : ℝ) - 1) * hsum
  have hG_iter : ∀ k ≤ L, (b : ℝ) ^ k * G 0 = G k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_comm ((b : ℝ) ^ k) (b : ℝ), mul_assoc, ih (by omega)]
      exact hG_step k (by omega)
  have hGL := hG_iter L le_rfl
  -- Step 2: bound |G L| ≤ M and identify G 0 = (b - 1) * b^i * P * x - p0
  have hGL_bd : |G L| ≤ M := by
    dsimp [G, M]
    calc |((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + L)) - (K : ℝ)|
        ≤ |((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + L))| +
            |(K : ℝ)| := abs_sub _ _
      _ ≤ ((b - 1 : ℕ) : ℝ) * S + |(K : ℝ)| := by
          gcongr
          rw [abs_mul, abs_of_pos hbm1_pos]
          apply mul_le_mul_of_nonneg_left _ hbm1_pos.le
          calc |∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t + L)|
              ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * tailB x b (i + v.val * t + L)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ S := by
                apply Finset.sum_le_sum
                intro v _
                rw [abs_mul]
                calc |(c v : ℝ)| * |tailB x b (i + v.val * t + L)|
                    ≤ |(c v : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_tailB_le_one _ _ _) (abs_nonneg _)
                  _ = |(c v : ℝ)| := mul_one _
  set p0 : ℤ := ((b - 1 : ℕ) : ℤ) * (∑ v : Fin (g + 1), c v * prefB x b (i + v.val * t)) + K
  have hG0 : G 0 = ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i * (P : ℝ) * x - (p0 : ℝ) := by
    dsimp [G]
    have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
      dsimp [P]; push_cast; rfl
    have h2 : (p0 : ℝ) = ((b - 1 : ℕ) : ℝ) *
        (∑ v : Fin (g + 1), (c v : ℝ) * (prefB x b (i + v.val * t) : ℝ)) + (K : ℝ) := by
      dsimp [p0]; push_cast; rfl
    have hlin : ∑ v : Fin (g + 1), (c v : ℝ) * tailB x b (i + v.val * t) =
        (b : ℝ) ^ i * (P : ℝ) * x -
          ∑ v : Fin (g + 1), (c v : ℝ) * (prefB x b (i + v.val * t) : ℝ) := by
      rw [h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [tailB]
      rw [pow_add, pow_mul]
      ring
    rw [hlin, h2]
    ring
  have hS_pos : 0 < S := by
    have hPabs : (0 : ℝ) < |(P : ℝ)| := abs_pos.mpr (by exact_mod_cast hP)
    have hPle : |(P : ℝ)| ≤ S * ((b : ℝ) ^ t) ^ g := by
      have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
        dsimp [P]; push_cast; rfl
      rw [h1, Finset.sum_mul]
      calc |∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val|
          ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * ((b : ℝ) ^ t) ^ v.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| * ((b : ℝ) ^ t) ^ g := by
            apply Finset.sum_le_sum
            intro v _
            rw [abs_mul, abs_of_pos (pow_pos (pow_pos hb0 t) v.val)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ (one_le_pow₀ hbR.le) (Nat.le_of_lt_succ v.isLt)
    have hbg : (0 : ℝ) < ((b : ℝ) ^ t) ^ g := pow_pos (pow_pos hb0 t) g
    nlinarith
  have hbm1S_pos : 0 < ((b - 1 : ℕ) : ℝ) * S := mul_pos hbm1_pos hS_pos
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [abs_nonneg (K : ℝ)]
  -- Choose p = ± p0 matching sign of P
  let p : ℤ := if 0 ≤ P then p0 else -p0
  have hqx_eq : |(q : ℝ) * x - (p : ℝ)| = |G 0| := by
    rw [hG0]
    have hqcast : (q : ℝ) = ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i * |(P : ℝ)| := by
      dsimp [q]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, natAbs_cast_real]
    rw [hqcast]
    by_cases hPs : 0 ≤ P
    · have hPsR : (0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPs
      simp only [p, hPs, ↓reduceIte, abs_of_nonneg hPsR]
    · have hPsR : (P : ℝ) < 0 := by exact_mod_cast (not_le.mp hPs)
      simp only [p, hPs, ↓reduceIte, abs_of_neg hPsR, Int.cast_neg]
      rw [← abs_neg]
      congr 1; ring
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := pow_pos hb0 L
  have happrox : |x - (p : ℝ) / q| ≤ M / ((q : ℝ) * (b : ℝ) ^ L) := by
    have h1 : (b : ℝ) ^ L * |(q : ℝ) * x - (p : ℝ)| ≤ M := by
      rw [hqx_eq, ← abs_of_pos hbL_pos, ← abs_mul, hGL]
      exact hGL_bd
    have h2 : |(q : ℝ) * x - (p : ℝ)| = (q : ℝ) * |x - (p : ℝ) / q| :=
      abs_q_mul_sub x hqR (p : ℝ)
    rw [h2] at h1
    rw [le_div_iff₀ (mul_pos hqR hbL_pos)]
    linarith
  have hdvd : b ^ i ∣ q := by
    refine ⟨(b - 1) * P.natAbs, ?_⟩
    dsimp [q]; ring
  have hlow := hQ₀ q hq_ge i hdvd p
  have hcomb : (b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε)) < M / ((q : ℝ) * (b : ℝ) ^ L) :=
    hlow.trans_le happrox
  have hlog : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) <
      Real.log (M / ((q : ℝ) * (b : ℝ) ^ L)) :=
    Real.log_lt_log (by positivity) hcomb
  have hq_le : (q : ℝ) ≤ (((b - 1 : ℕ) : ℝ) * S) * (b : ℝ) ^ (i + g * t) := by
    have hqcast : (q : ℝ) = ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i * |(P : ℝ)| := by
      dsimp [q]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, natAbs_cast_real]
    have hPle : |(P : ℝ)| ≤ S * ((b : ℝ) ^ t) ^ g := by
      have h1 : (P : ℝ) = ∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val := by
        dsimp [P]; push_cast; rfl
      rw [h1, Finset.sum_mul]
      calc |∑ v : Fin (g + 1), (c v : ℝ) * ((b : ℝ) ^ t) ^ v.val|
          ≤ ∑ v : Fin (g + 1), |(c v : ℝ) * ((b : ℝ) ^ t) ^ v.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| * ((b : ℝ) ^ t) ^ g := by
            apply Finset.sum_le_sum
            intro v _
            rw [abs_mul, abs_of_pos (pow_pos (pow_pos hb0 t) v.val)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ (one_le_pow₀ hbR.le) (Nat.le_of_lt_succ v.isLt)
    have hgt : ((b : ℝ) ^ t) ^ g = (b : ℝ) ^ (g * t) := by rw [← pow_mul, mul_comm]
    have hmul_pos : 0 ≤ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i :=
      mul_nonneg hbm1_pos.le (pow_nonneg hb0.le i)
    calc (q : ℝ) = ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i * |(P : ℝ)| := hqcast
      _ ≤ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ i * (S * ((b : ℝ) ^ t) ^ g) :=
          mul_le_mul_of_nonneg_left hPle hmul_pos
      _ = (((b - 1 : ℕ) : ℝ) * S) * (b : ℝ) ^ (i + g * t) := by rw [hgt, pow_add]; ring
  have hlq : Real.log (q : ℝ) ≤
      Real.log (((b - 1 : ℕ) : ℝ) * S) + ((i + g * t : ℕ) : ℝ) * Real.log b := by
    calc Real.log (q : ℝ)
        ≤ Real.log ((((b - 1 : ℕ) : ℝ) * S) * (b : ℝ) ^ (i + g * t)) := Real.log_le_log hqR hq_le
      _ = Real.log (((b - 1 : ℕ) : ℝ) * S) + ((i + g * t : ℕ) : ℝ) * Real.log b := by
          rw [Real.log_mul hbm1S_pos.ne' (pow_pos hb0 _).ne', Real.log_pow]
  have hl_lhs : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) =
      (i : ℝ) * Real.log b - (2 + ε) * Real.log q := by
    rw [Real.log_mul (pow_pos hb0 i).ne' (Real.rpow_pos_of_pos hqR _).ne',
      Real.log_pow, Real.log_rpow hqR]
    ring
  have hl_rhs : Real.log (M / ((q : ℝ) * (b : ℝ) ^ L)) =
      Real.log M - Real.log q - (L : ℝ) * Real.log b := by
    rw [Real.log_div hM_pos.ne' (mul_pos hqR hbL_pos).ne',
      Real.log_mul hqR.ne' hbL_pos.ne', Real.log_pow]
    ring
  rw [hl_lhs, hl_rhs] at hlog
  have h1e : (1 + ε) * Real.log q ≤
      (1 + ε) * Real.log (((b - 1 : ℕ) : ℝ) * S) +
        (1 + ε) * ((i + g * t : ℕ) : ℝ) * Real.log b := by
    have := mul_le_mul_of_nonneg_left hlq (by linarith : 0 ≤ 1 + ε)
    linarith
  have hcast : ((i + g * t : ℕ) : ℝ) * Real.log b =
      (i : ℝ) * Real.log b + ((g * t : ℕ) : ℝ) * Real.log b := by push_cast; ring
  have hfinal : (L : ℝ) * Real.log b <
      (((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) +
        (1 + ε) * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) +
        Real.log M / Real.log b) * Real.log b := by
    have hrew : (((g * t : ℕ) : ℝ) + ε * ((i + g * t : ℕ) : ℝ) +
        (1 + ε) * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) +
        Real.log M / Real.log b) * Real.log b =
        ((g * t : ℕ) : ℝ) * Real.log b + ε * ((i + g * t : ℕ) : ℝ) * Real.log b +
          (1 + ε) * Real.log (((b - 1 : ℕ) : ℝ) * S) + Real.log M := by
      field_simp
    have h1e' : (1 + ε) * Real.log q ≤
        (1 + ε) * Real.log (((b - 1 : ℕ) : ℝ) * S) +
          ((i : ℝ) * Real.log b + ((g * t : ℕ) : ℝ) * Real.log b) +
          ε * ((i + g * t : ℕ) : ℝ) * Real.log b := by
      linarith [h1e, hcast]
    linarith [hlog, h1e', hrew]
  exact lt_of_mul_lt_mul_right hfinal hlogb.le

/-- **Formal Padé / Hankel Non-Degeneracy Bound (`pade_bound`, Theorem 2.3).**
If `P(z) = ∑_{n ≤ d} P_n z^n` and `Q(z) = ∑_{j ≤ e} Q_j z^j` (`e ≤ d`) satisfy the
formal power-series relation `Q(z) * F_b(z) - P(z) = O(z^L)` where
`F_b(z) = ∑_{m ≥ 0} d_m z^{m+1}`, with `Q_hat = b^d * Q(1/b) ≠ 0` and `|Q_hat| ≥ Q₀`,
then `SmoothPartBound x b` forces
`L < d + e + 1 + η * d + (2 + η) * log_b(‖Q‖₁)`. -/
theorem pade_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    {η : ℝ} (hη : 0 < η) {Q₀ : ℕ}
    (hQ₀ : ∀ q ≥ Q₀, ∀ k : ℕ, b ^ k ∣ q → ∀ p : ℤ,
      (b : ℝ) ^ k * (q : ℝ) ^ (-(2 + η)) < |x - (p : ℝ) / q|)
    {d e L : ℕ} (hed : e ≤ d) (_hL1 : 1 ≤ L)
    (P : Fin (d + 1) → ℤ) (Q : Fin (e + 1) → ℤ)
    (hpade : ∀ n < L,
      (∑ j : Fin (e + 1),
        if j.val < n then Q j * ((digit x hb (n - 1 - j.val)).val : ℤ) else 0) =
      if h : n ≤ d then P ⟨n, Nat.lt_succ_of_le h⟩ else 0)
    (hQne : ∑ j : Fin (e + 1), Q j * (b : ℤ) ^ (d - j.val) ≠ 0)
    (hQge : Q₀ ≤ (∑ j : Fin (e + 1), Q j * (b : ℤ) ^ (d - j.val)).natAbs) :
    let Qnorm : ℝ := ∑ j : Fin (e + 1), |(Q j : ℝ)|
    (L : ℝ) < (d : ℝ) + (e : ℝ) + 1 + η * (d : ℝ) + (2 + η) * (Real.log Qnorm / Real.log b) := by
  intro Qnorm
  set Qhat : ℤ := ∑ j : Fin (e + 1), Q j * (b : ℤ) ^ (d - j.val)
  have hb1 : 1 < b := by omega
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb1
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hQnorm_ge1 : (1 : ℝ) ≤ Qnorm := by
    have h1 : (1 : ℕ) ≤ ∑ j : Fin (e + 1), (Q j).natAbs := by
      by_contra h0
      push Not at h0
      have hz : ∑ j : Fin (e + 1), (Q j).natAbs = 0 := by omega
      have hall : ∀ j : Fin (e + 1), Q j = 0 := by
        intro j
        have := Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      apply hQne
      dsimp [Qhat]
      simp [hall]
    have hcast : ((∑ j : Fin (e + 1), (Q j).natAbs : ℕ) : ℝ) = Qnorm := by
      dsimp [Qnorm]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact natAbs_cast_real (Q j)
    rw [← hcast]
    exact_mod_cast h1
  have hQnorm_pos : 0 < Qnorm := by linarith
  have hlogQ_nn : 0 ≤ Real.log Qnorm := Real.log_nonneg hQnorm_ge1
  by_cases hLd : L ≤ d
  · have hLdR : (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast hLd
    have hdiv_nn : 0 ≤ Real.log Qnorm / Real.log b := div_nonneg hlogQ_nn hlogb.le
    nlinarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) d]
  · push Not at hLd
    -- Finite telescoping identity: for each j ≤ e < L,
    -- b^(d - j) * (x - ⌊x⌋) = ∑_{n = j+1}^{L-1} d_{n-1-j} * b^(d - n) + b^(d + 1 - L) * tailB(x, L - 1 - j)
    have htele : ∀ j : Fin (e + 1),
        (b : ℝ) ^ (d - j.val) * (x - (prefB x b 0 : ℝ)) =
          (∑ n ∈ Finset.range L,
            if j.val < n then
              ((digit x hb (n - 1 - j.val)).val : ℝ) * (b : ℝ) ^ ((d : ℤ) - (n : ℤ))
            else 0) +
          (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) * tailB x b (L - 1 - j.val) := by
      intro j
      have hjL : j.val + 1 ≤ L := by omega
      set m := L - 1 - j.val
      have hm_eq : m + j.val + 1 = L := by omega
      have hbv := blockVal_eq_sum_digits x hb 0 m
      have hbvR : (prefB x b m : ℝ) - (b : ℝ) ^ m * (prefB x b 0 : ℝ) =
          ∑ r ∈ Finset.range m, ((digit x hb r).val : ℝ) * (b : ℝ) ^ (m - 1 - r) := by
        have h' : (blockVal x b 0 m : ℝ) =
            ∑ r ∈ Finset.range m, ((digit x hb (0 + r)).val : ℝ) * (b : ℝ) ^ (m - 1 - r) := by
          exact_mod_cast hbv
        simpa [blockVal] using h'
      have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 m
      have hx0 : x - (prefB x b 0 : ℝ) =
          ((prefB x b m : ℝ) - (b : ℝ) ^ m * (prefB x b 0 : ℝ) + tailB x b m) / (b : ℝ) ^ m := by
        dsimp [tailB]
        field_simp
        ring
      rw [hx0, hbvR]
      have hscale : (b : ℝ) ^ (d - j.val) *
          ((∑ r ∈ Finset.range m, ((digit x hb r).val : ℝ) * (b : ℝ) ^ (m - 1 - r)) +
            tailB x b m) / (b : ℝ) ^ m =
          (∑ r ∈ Finset.range m,
            ((digit x hb r).val : ℝ) * (b : ℝ) ^ ((d : ℤ) - ((r + j.val + 1 : ℕ) : ℤ))) +
          (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) * tailB x b m := by
        rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
        congr 1
        · apply Finset.sum_congr rfl
          intro r hr
          have hr' : r < m := Finset.mem_range.mp hr
          have hpow1 : (b : ℝ) ^ (d - j.val) = (b : ℝ) ^ ((d - j.val : ℕ) : ℤ) := (zpow_natCast _ _).symm
          have hpow2 : (b : ℝ) ^ (m - 1 - r) = (b : ℝ) ^ ((m - 1 - r : ℕ) : ℤ) := (zpow_natCast _ _).symm
          have hpow3 : (b : ℝ) ^ m = (b : ℝ) ^ ((m : ℕ) : ℤ) := (zpow_natCast _ _).symm
          rw [hpow1, hpow2, hpow3]
          have hcomb : (b : ℝ) ^ ((d - j.val : ℕ) : ℤ) *
              (((digit x hb r).val : ℝ) * (b : ℝ) ^ ((m - 1 - r : ℕ) : ℤ)) /
              (b : ℝ) ^ ((m : ℕ) : ℤ) =
              ((digit x hb r).val : ℝ) *
                ((b : ℝ) ^ ((d - j.val : ℕ) : ℤ) * (b : ℝ) ^ ((m - 1 - r : ℕ) : ℤ) *
                  ((b : ℝ) ^ ((m : ℕ) : ℤ))⁻¹) := by ring
          have hj_le_d : j.val ≤ d := by have := j.isLt; omega
          rw [hcomb, ← zpow_add₀ hb0.ne', ← zpow_neg, ← zpow_add₀ hb0.ne']
          congr 2
          omega
        · have hpow1 : (b : ℝ) ^ (d - j.val) = (b : ℝ) ^ ((d - j.val : ℕ) : ℤ) := (zpow_natCast _ _).symm
          have hpow3 : (b : ℝ) ^ m = (b : ℝ) ^ ((m : ℕ) : ℤ) := (zpow_natCast _ _).symm
          rw [hpow1, hpow3]
          have hcomb : (b : ℝ) ^ ((d - j.val : ℕ) : ℤ) * tailB x b m / (b : ℝ) ^ ((m : ℕ) : ℤ) =
              ((b : ℝ) ^ ((d - j.val : ℕ) : ℤ) * ((b : ℝ) ^ ((m : ℕ) : ℤ))⁻¹) * tailB x b m := by ring
          have hj_le_d : j.val ≤ d := by have := j.isLt; omega
          rw [hcomb, ← zpow_neg, ← zpow_add₀ hb0.ne']
          congr 2
          omega
      rw [mul_div_assoc', hscale]
      congr 1
      -- Reindex sum over r < m to sum over n ∈ range L with j < n
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n - 1 - j.val) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
        omega
      · intro r hr
        have hr' : r < m := Finset.mem_range.mp hr
        refine ⟨r + j.val + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        have hidx : n - 1 - j.val + j.val + 1 = n := by omega
        rw [hidx]
    -- Multiply by Q j and sum over j : Fin (e + 1)
    set P0 : ℤ := ∑ n : Fin (d + 1), P n * (b : ℤ) ^ (d - n.val)
    set Phat : ℤ := P0 + prefB x b 0 * Qhat
    have herr_id : (Qhat : ℝ) * x - (Phat : ℝ) =
        (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) *
          ∑ j : Fin (e + 1), (Q j : ℝ) * tailB x b (L - 1 - j.val) := by
      have hQsum : (Qhat : ℝ) * (x - (prefB x b 0 : ℝ)) =
          ∑ j : Fin (e + 1), (Q j : ℝ) * ((b : ℝ) ^ (d - j.val) * (x - (prefB x b 0 : ℝ))) := by
        have hQc : (Qhat : ℝ) = ∑ j : Fin (e + 1), (Q j : ℝ) * (b : ℝ) ^ (d - j.val) := by
          dsimp [Qhat]; push_cast; rfl
        rw [hQc, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _; ring
      have hswap : (∑ j : Fin (e + 1), (Q j : ℝ) *
            ∑ n ∈ Finset.range L,
              if j.val < n then
                ((digit x hb (n - 1 - j.val)).val : ℝ) * (b : ℝ) ^ ((d : ℤ) - (n : ℤ))
              else 0) = (P0 : ℝ) := by
        trans (∑ n ∈ Finset.range L,
          (∑ j : Fin (e + 1),
            if j.val < n then (Q j : ℝ) * ((digit x hb (n - 1 - j.val)).val : ℝ) else 0) *
            (b : ℝ) ^ ((d : ℤ) - (n : ℤ)))
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        · have hterm : ∀ n ∈ Finset.range L,
              (∑ j : Fin (e + 1),
                if j.val < n then (Q j : ℝ) * ((digit x hb (n - 1 - j.val)).val : ℝ) else 0) *
                (b : ℝ) ^ ((d : ℤ) - (n : ℤ)) =
              if h : n ≤ d then (P ⟨n, Nat.lt_succ_of_le h⟩ : ℝ) * (b : ℝ) ^ (d - n) else 0 := by
            intro n hn
            have hpR : (∑ j : Fin (e + 1),
                if j.val < n then (Q j : ℝ) * ((digit x hb (n - 1 - j.val)).val : ℝ) else 0) =
                if h : n ≤ d then (P ⟨n, Nat.lt_succ_of_le h⟩ : ℝ) else 0 := by
              have hZ := hpade n (Finset.mem_range.mp hn)
              have hcast : ((∑ j : Fin (e + 1),
                  if j.val < n then Q j * ((digit x hb (n - 1 - j.val)).val : ℤ) else 0 : ℤ) : ℝ) =
                  ((if h : n ≤ d then P ⟨n, Nat.lt_succ_of_le h⟩ else 0 : ℤ) : ℝ) := by
                exact_mod_cast hZ
              split_ifs at hcast ⊢ with h
              · push_cast at hcast; exact hcast
              · push_cast at hcast; exact hcast
            rw [hpR]
            split_ifs with h
            · have hzn : ((d : ℤ) - (n : ℤ)) = ((d - n : ℕ) : ℤ) := by omega
              rw [hzn, zpow_natCast]
            · simp
          rw [Finset.sum_congr rfl hterm]
          have hsub : Finset.range (d + 1) ⊆ Finset.range L :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [← Fin.sum_univ_eq_sum_range (fun n =>
                if h : n ≤ d then (P ⟨n, Nat.lt_succ_of_le h⟩ : ℝ) * (b : ℝ) ^ (d - n) else 0)]
            dsimp [P0]
            push_cast
            apply Finset.sum_congr rfl
            intro n _
            have hn : n.val ≤ d := Nat.le_of_lt_succ n.isLt
            simp [hn]
          · intro n _ hnot
            have hnd : ¬ n ≤ d := by
              simp only [Finset.mem_range] at hnot; omega
            simp [hnd]
      have hcombine : (Qhat : ℝ) * (x - (prefB x b 0 : ℝ)) =
          (P0 : ℝ) + (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) *
            ∑ j : Fin (e + 1), (Q j : ℝ) * tailB x b (L - 1 - j.val) := by
        rw [hQsum]
        simp_rw [htele, mul_add]
        rw [Finset.sum_add_distrib, hswap, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _; ring
      have hPhatR : (Phat : ℝ) = (P0 : ℝ) + (prefB x b 0 : ℝ) * (Qhat : ℝ) := by
        dsimp [Phat]; push_cast; ring
      linarith [hcombine, hPhatR]
    -- Apply SmoothPartBound with q = Qhat.natAbs and k = d - e
    set q : ℕ := Qhat.natAbs
    have hqpos : 0 < q := Int.natAbs_pos.mpr hQne
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hdvd : b ^ (d - e) ∣ q := by
      have hdvdZ : ((b : ℤ) ^ (d - e)) ∣ Qhat := by
        dsimp [Qhat]
        apply Finset.dvd_sum
        intro j _
        apply dvd_mul_of_dvd_right
        exact pow_dvd_pow (b : ℤ) (by omega : d - e ≤ d - j.val)
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [q] using this
    let p : ℤ := if 0 ≤ Qhat then Phat else -Phat
    have hqx_eq : |(q : ℝ) * x - (p : ℝ)| = |(Qhat : ℝ) * x - (Phat : ℝ)| := by
      have hqcast : (q : ℝ) = |(Qhat : ℝ)| := by dsimp [q]; exact natAbs_cast_real Qhat
      rw [hqcast]
      by_cases hQs : 0 ≤ Qhat
      · have hQsR : (0 : ℝ) ≤ (Qhat : ℝ) := by exact_mod_cast hQs
        simp only [p, hQs, ↓reduceIte, abs_of_nonneg hQsR]
      · have hQsR : (Qhat : ℝ) < 0 := by exact_mod_cast (not_le.mp hQs)
        simp only [p, hQs, ↓reduceIte, abs_of_neg hQsR, Int.cast_neg]
        rw [← abs_neg]
        congr 1; ring
    have happrox : |x - (p : ℝ) / q| ≤
        Qnorm * (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) / (q : ℝ) := by
      have herr_bd : |(Qhat : ℝ) * x - (Phat : ℝ)| ≤
          Qnorm * (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) := by
        rw [herr_id, abs_mul, abs_of_pos (zpow_pos hb0 _), mul_comm]
        apply mul_le_mul_of_nonneg_right _ (zpow_pos hb0 _).le
        calc |∑ j : Fin (e + 1), (Q j : ℝ) * tailB x b (L - 1 - j.val)|
            ≤ ∑ j : Fin (e + 1), |(Q j : ℝ) * tailB x b (L - 1 - j.val)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ Qnorm := by
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
              calc |(Q j : ℝ)| * |tailB x b (L - 1 - j.val)|
                  ≤ |(Q j : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_tailB_le_one _ _ _) (abs_nonneg _)
                _ = |(Q j : ℝ)| := mul_one _
      have h2 : |(q : ℝ) * x - (p : ℝ)| = (q : ℝ) * |x - (p : ℝ) / q| :=
        abs_q_mul_sub x hqR (p : ℝ)
      rw [← hqx_eq, h2] at herr_bd
      exact (le_div_iff₀ hqR).mpr (by linarith)
    have hlow := hQ₀ q hQge (d - e) hdvd p
    have hcomb : (b : ℝ) ^ (d - e) * (q : ℝ) ^ (-(2 + η)) <
        Qnorm * (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) / (q : ℝ) :=
      hlow.trans_le happrox
    have hlog : Real.log ((b : ℝ) ^ (d - e) * (q : ℝ) ^ (-(2 + η))) <
        Real.log (Qnorm * (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) / (q : ℝ)) :=
      Real.log_lt_log (by positivity) hcomb
    have hq_le : (q : ℝ) ≤ Qnorm * (b : ℝ) ^ d := by
      have hqcast : (q : ℝ) = |(Qhat : ℝ)| := by dsimp [q]; exact natAbs_cast_real Qhat
      have h1 : (Qhat : ℝ) = ∑ j : Fin (e + 1), (Q j : ℝ) * (b : ℝ) ^ (d - j.val) := by
        dsimp [Qhat]; push_cast; rfl
      rw [hqcast, h1, Finset.sum_mul]
      calc |∑ j : Fin (e + 1), (Q j : ℝ) * (b : ℝ) ^ (d - j.val)|
          ≤ ∑ j : Fin (e + 1), |(Q j : ℝ) * (b : ℝ) ^ (d - j.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (e + 1), |(Q j : ℝ)| * (b : ℝ) ^ d := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul, abs_of_pos (pow_pos hb0 _)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ hbR.le (Nat.sub_le d j.val)
    have hlq : Real.log (q : ℝ) ≤ Real.log Qnorm + (d : ℝ) * Real.log b := by
      calc Real.log (q : ℝ) ≤ Real.log (Qnorm * (b : ℝ) ^ d) := Real.log_le_log hqR hq_le
        _ = Real.log Qnorm + (d : ℝ) * Real.log b := by
            rw [Real.log_mul hQnorm_pos.ne' (pow_pos hb0 d).ne', Real.log_pow]
    have hl_lhs : Real.log ((b : ℝ) ^ (d - e) * (q : ℝ) ^ (-(2 + η))) =
        ((d - e : ℕ) : ℝ) * Real.log b - (2 + η) * Real.log q := by
      rw [Real.log_mul (pow_pos hb0 _).ne' (Real.rpow_pos_of_pos hqR _).ne',
        Real.log_pow, Real.log_rpow hqR]
      ring
    have hl_rhs : Real.log (Qnorm * (b : ℝ) ^ ((d : ℤ) + 1 - (L : ℤ)) / (q : ℝ)) =
        Real.log Qnorm + ((d : ℝ) + 1 - (L : ℝ)) * Real.log b - Real.log q := by
      rw [Real.log_div (mul_pos hQnorm_pos (zpow_pos hb0 _)).ne' hqR.ne',
        Real.log_mul hQnorm_pos.ne' (zpow_pos hb0 _).ne', Real.log_zpow]
      push_cast
      ring
    rw [hl_lhs, hl_rhs] at hlog
    have hde : ((d - e : ℕ) : ℝ) * Real.log b = (d : ℝ) * Real.log b - (e : ℝ) * Real.log b := by
      rw [Nat.cast_sub hed]; ring
    have h1e : (1 + η) * Real.log q ≤
        (1 + η) * Real.log Qnorm + (d : ℝ) * Real.log b + η * (d : ℝ) * Real.log b := by
      have := mul_le_mul_of_nonneg_left hlq (by linarith : 0 ≤ 1 + η)
      linarith
    have hfinal : (L : ℝ) * Real.log b <
        ((d : ℝ) + (e : ℝ) + 1 + η * (d : ℝ) + (2 + η) * (Real.log Qnorm / Real.log b)) *
          Real.log b := by
      have hrew : ((d : ℝ) + (e : ℝ) + 1 + η * (d : ℝ) +
          (2 + η) * (Real.log Qnorm / Real.log b)) * Real.log b =
          (d : ℝ) * Real.log b + (e : ℝ) * Real.log b + Real.log b + η * (d : ℝ) * Real.log b +
            (2 + η) * Real.log Qnorm := by
        field_simp
      linarith [hlog, h1e, hde, hrew]
    exact lt_of_mul_lt_mul_right hfinal hlogb.le

/-! ### Hamming Distance and Superlogarithmic Dyadic / Geometric Packing Helpers -/

/-- Number of mismatches between `w` and `v` in `[0, N)`. -/
def hammingCount {α : Type*} [DecidableEq α] (w v : ℕ → α) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => w n ≠ v n)).card

/-- Number of mismatches between `w` and `v` in `[a, b)`. -/
def hammingInterval {α : Type*} [DecidableEq α] (w v : ℕ → α) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun n => w n ≠ v n)).card

theorem hammingCount_mono {α : Type*} [DecidableEq α] (w v : ℕ → α) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    hammingCount w v N₁ ≤ hammingCount w v N₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem hammingInterval_pos_of_ne {α : Type*} [DecidableEq α] (w v : ℕ → α) {a b n : ℕ}
    (ha : a ≤ n) (hb : n < b) (hne : w n ≠ v n) :
    1 ≤ hammingInterval w v a b := by
  have hmem : n ∈ (Finset.Ico a b).filter (fun m => w m ≠ v m) := by
    simp [Finset.mem_filter, Finset.mem_Ico, ha, hb, hne]
  exact Finset.card_pos.mpr ⟨n, hmem⟩

theorem hammingCount_ge_sum_disjoint {α : Type*} [DecidableEq α] (w v : ℕ → α)
    {N m : ℕ} (a b : Fin m → ℕ)
    (hsub : ∀ k, b k ≤ N)
    (hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Finset.Ico (a k₁) (b k₁)) (Finset.Ico (a k₂) (b k₂))) :
    ∑ k : Fin m, hammingInterval w v (a k) (b k) ≤ hammingCount w v N := by
  have hdisjF : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun k => (Finset.Ico (a k) (b k)).filter (fun n => w n ≠ v n)) := by
    intro k₁ _ k₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj k₁ k₂ hne)
  dsimp only [hammingInterval, hammingCount]
  rw [← Finset.card_biUnion hdisjF]
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨k, _, hnk⟩
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hnk ⊢
  exact ⟨lt_of_lt_of_le hnk.1.2 (hsub k), hnk.2⟩

/-- **Dyadic-annulus upgrade to uniform superlogarithmic Hamming divergence.**
If for every `M ≥ 1` there is `N₀` such that every `v ∈ S` has at least `M` mismatches
against `w` in `[N, 2N)` for all `N ≥ N₀`, then `hammingCount w v N ≥ C * log N`
uniformly over `v ∈ S` for all large `N`. -/
theorem superlog_hamming_of_dyadic_hits {α : Type*} [DecidableEq α]
    (w : ℕ → α) (S : Set (ℕ → α))
    (hdyad : ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ v ∈ S,
      M ≤ hammingInterval w v N (2 * N)) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ v ∈ S, C * Real.log N ≤ (hammingCount w v N : ℝ) := by
  intro C
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 1 * Real.log 2 + 1)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < M := by
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have : (0 : ℝ) < max C 1 * Real.log 2 := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hlog2
      linarith
    exact_mod_cast this.le
  obtain ⟨N₀, hN₀⟩ := hdyad (2 * M) (by omega)
  let r₀ := max N₀ 1
  have hr₀_pos : 1 ≤ r₀ := le_max_right _ _
  -- Choose threshold K₀ so that for N ≥ 2^(K₀), at least K₀ / 2 dyadic annuli fit
  let K₀ := 2 * r₀ + 4
  refine ⟨2 ^ K₀, fun N hN v hv => ?_⟩
  -- Let k be the largest integer with 2^k ≤ N, so N < 2^(k+1) and k ≥ K₀
  let k := Nat.log 2 N
  have hk_ge : K₀ ≤ k := by
    dsimp [k]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by decide)
      omega)).mpr hN
  have h2k_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by decide)
    omega)
  have hN_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  -- Sum over disjoint annuli [2^r, 2^(r+1)) for r₀ ≤ r < k
  have hcount_ge : (k - r₀) * (2 * M) ≤ hammingCount w v N := by
    let m := k - r₀
    let a : Fin m → ℕ := fun j => 2 ^ (r₀ + j.val)
    let b : Fin m → ℕ := fun j => 2 ^ (r₀ + j.val + 1)
    have hsub : ∀ j : Fin m, b j ≤ N := by
      intro j
      dsimp [b]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r₀ + j.val + 1 ≤ k)).trans h2k_le
    have hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint (Finset.Ico (a j₁) (b j₁)) (Finset.Ico (a j₂) (b j₂)) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle : b j₁ ≤ a j₂ :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      · have hle : b j₂ ≤ a j₁ :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
    have hsum := hammingCount_ge_sum_disjoint w v a b hsub hdisj
    have hterm : ∀ j : Fin m, 2 * M ≤ hammingInterval w v (a j) (b j) := by
      intro j
      have hge : N₀ ≤ a j := by
        dsimp [a]
        have h1 : r₀ ≤ 2 ^ r₀ := (Nat.lt_pow_self (by decide : 1 < 2)).le
        have h2 : 2 ^ r₀ ≤ 2 ^ (r₀ + j.val) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : N₀ ≤ r₀ := le_max_left _ _
        omega
      have h2a : b j = 2 * a j := by dsimp [a, b]; rw [pow_succ]; ring
      rw [h2a]
      exact hN₀ (a j) hge v hv
    calc (k - r₀) * (2 * M) = ∑ _j : Fin m, (2 * M) := by simp [m]
      _ ≤ ∑ j : Fin m, hammingInterval w v (a j) (b j) := Finset.sum_le_sum fun j _ => hterm j
      _ ≤ hammingCount w v N := hsum
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 0 < N by omega)
  have hlogN : Real.log (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
          apply Real.log_le_log hNpos
          exact_mod_cast hN_lt.le
      _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
  have hkr : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k - r₀ : ℕ) : ℝ) := by
    have : k + 1 ≤ 2 * (k - r₀) := by omega
    exact_mod_cast this
  have hcountR : ((k - r₀ : ℕ) : ℝ) * (2 * (M : ℝ)) ≤ (hammingCount w v N : ℝ) := by
    exact_mod_cast hcount_ge
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC_le : C ≤ max C 1 := le_max_left _ _
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM_gt : max C 1 * Real.log 2 < (M : ℝ) := by linarith
  have h1 : C * Real.log (N : ℝ) ≤ max C 1 * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hC_le (Real.log_nonneg (by
      have : 1 ≤ 2 ^ K₀ := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast (show 1 ≤ N by omega)))
  have h2 : max C 1 * Real.log (N : ℝ) ≤ max C 1 * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogN hC1_pos.le
  have h3 : max C 1 * (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  nlinarith

/-- **Geometric-block upgrade to superlogarithmic Hamming divergence** (for Baum–Sweet
and general `k`-uniform periodic sinks). -/
theorem superlog_hamming_of_geom_blocks {α : Type*} [DecidableEq α]
    (w v : ℕ → α) {a K : ℕ} (ha : 1 ≤ a) (hK : 2 ≤ K) (hdisj_cond : a + 1 ≤ a * K)
    (hblocks : ∀ M : ℕ, 1 ≤ M → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      M ≤ hammingInterval w v (a * K ^ m) ((a + 1) * K ^ m)) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, C * Real.log N ≤ (hammingCount w v N : ℝ) := by
  intro C
  have hKR : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos hKR
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 1 * Real.log K + 1)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < M := by
      have : (0 : ℝ) < max C 1 * Real.log K :=
        mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hlogK
      linarith
    exact_mod_cast this.le
  obtain ⟨m₀, hm₀⟩ := hblocks (2 * M) (by omega)
  let r₀ := max m₀ 1
  -- Pick s₀ so that (a + 1) * K^(s + 1) ≤ K^(s + a + 2) and s + a + 2 ≤ 2 * (s - r₀)
  let s₀ := 2 * r₀ + a + 4
  refine ⟨(a + 1) * K ^ s₀, fun N hN => ?_⟩
  -- Let s = Nat.log K (N / (a + 1)), so (a + 1) * K^s ≤ N < (a + 1) * K^(s + 1)
  let Q := N / (a + 1)
  have hQ_ge : K ^ s₀ ≤ Q := by
    dsimp [Q]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mpr (by simpa [mul_comm] using hN)
  have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos (by omega) s₀) hQ_ge
  let s := Nat.log K Q
  have hs_ge : s₀ ≤ s := (Nat.le_log_iff_pow_le (by omega : 1 < K) hQ_pos.ne').mpr hQ_ge
  have hKs_le : K ^ s ≤ Q := Nat.pow_log_le_self K hQ_pos.ne'
  have hQ_lt : Q < K ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < K) Q
  have hN_lt : N < (a + 1) * K ^ (s + 1) := by
    have hdiv : N < (Q + 1) * (a + 1) := by
      dsimp [Q]
      have := Nat.lt_div_mul_add (a := N) (b := a + 1) (by omega)
      linarith
    have h1 : Q + 1 ≤ K ^ (s + 1) := hQ_lt
    calc N < (Q + 1) * (a + 1) := hdiv
      _ ≤ K ^ (s + 1) * (a + 1) := Nat.mul_le_mul_right _ h1
      _ = (a + 1) * K ^ (s + 1) := mul_comm _ _
  -- Collect mismatches across m ∈ [r₀, s) (total s - r₀ disjoint blocks)
  have hcount_ge : (s - r₀) * (2 * M) ≤ hammingCount w v N := by
    let num := s - r₀
    let A : Fin num → ℕ := fun j => a * K ^ (r₀ + j.val)
    let B : Fin num → ℕ := fun j => (a + 1) * K ^ (r₀ + j.val)
    have hsub : ∀ j : Fin num, B j ≤ N := by
      intro j
      dsimp [B]
      have h1 : K ^ (r₀ + j.val) ≤ K ^ s :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (a + 1) * K ^ s ≤ N := by
        have := Nat.mul_le_mul_left (a + 1) hKs_le
        have hdm : (a + 1) * Q ≤ N := Nat.mul_div_le N (a + 1)
        exact this.trans hdm
      exact (Nat.mul_le_mul_left (a + 1) h1).trans h2
    have hdisj : ∀ j₁ j₂ : Fin num, j₁ ≠ j₂ →
        Disjoint (Finset.Ico (A j₁) (B j₁)) (Finset.Ico (A j₂) (B j₂)) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_Ico] at hx₁ hx₂
      dsimp only [A, B] at hx₁ hx₂
      have hstep_le : ∀ m₁ m₂, m₁ < m₂ → (a + 1) * K ^ m₁ ≤ a * K ^ m₂ := by
        intro m₁ m₂ hlt
        calc (a + 1) * K ^ m₁ ≤ (a * K) * K ^ m₁ := Nat.mul_le_mul_right _ hdisj_cond
          _ = a * K ^ (m₁ + 1) := by rw [pow_succ]; ring
          _ ≤ a * K ^ m₂ := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) hlt)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := hstep_le (r₀ + j₁.val) (r₀ + j₂.val) (by omega); omega
      · have := hstep_le (r₀ + j₂.val) (r₀ + j₁.val) (by omega); omega
    have hsum := hammingCount_ge_sum_disjoint w v A B hsub hdisj
    calc (s - r₀) * (2 * M) = ∑ _j : Fin num, (2 * M) := by simp [num]
      _ ≤ ∑ j : Fin num, hammingInterval w v (A j) (B j) := by
          apply Finset.sum_le_sum
          intro j _
          exact hm₀ (r₀ + j.val) ((le_max_left m₀ 1).trans (by omega))
      _ ≤ hammingCount w v N := hsum
  have ha1_le : a + 1 ≤ K ^ (a + 1) := (Nat.lt_pow_self (by omega : 1 < K)).le
  have hN_pow : N ≤ K ^ (s + a + 2) := by
    calc N ≤ (a + 1) * K ^ (s + 1) := hN_lt.le
      _ ≤ K ^ (a + 1) * K ^ (s + 1) := Nat.mul_le_mul_right _ ha1_le
      _ = K ^ (s + a + 2) := by rw [← pow_add, show a + 1 + (s + 1) = s + a + 2 by omega]
  have hNpos_nat : 1 ≤ N := by
    have : 1 ≤ K ^ s₀ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : Real.log (N : ℝ) ≤ ((s + a + 2 : ℕ) : ℝ) * Real.log K := by
    calc Real.log (N : ℝ) ≤ Real.log ((K : ℝ) ^ (s + a + 2)) := by
          apply Real.log_le_log hNpos; exact_mod_cast hN_pow
      _ = ((s + a + 2 : ℕ) : ℝ) * Real.log K := Real.log_pow _ _
  have hsr : ((s + a + 2 : ℕ) : ℝ) ≤ 2 * ((s - r₀ : ℕ) : ℝ) := by
    have : s + a + 2 ≤ 2 * (s - r₀) := by omega
    exact_mod_cast this
  have hcountR : ((s - r₀ : ℕ) : ℝ) * (2 * (M : ℝ)) ≤ (hammingCount w v N : ℝ) := by
    exact_mod_cast hcount_ge
  have hC_le : C ≤ max C 1 := le_max_left _ _
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM_gt : max C 1 * Real.log K < (M : ℝ) := by linarith
  have h1 : C * Real.log (N : ℝ) ≤ max C 1 * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hC_le (Real.log_nonneg (by exact_mod_cast hNpos_nat))
  have h2 : max C 1 * Real.log (N : ℝ) ≤ max C 1 * (((s + a + 2 : ℕ) : ℝ) * Real.log K) :=
    mul_le_mul_of_nonneg_left hlogN hC1_pos.le
  have h3 : max C 1 * (((s + a + 2 : ℕ) : ℝ) * Real.log K) ≤ ((s + a + 2 : ℕ) : ℝ) * (M : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (s + a + 2)]
  nlinarith

/-! ## Section 2: The 46-Letter Quadratic Block-Coefficient Certificate `F` -/

/-- The 46-letter factor `F = w[42, 88)` of the exceptional 3-letter 2-uniform substitution
`0 ↦ 01, 1 ↦ 20, 2 ↦ 10`. -/
def certFVal : ℕ → Fin 3
  | 0 | 8 | 14 | 20 | 28 | 32 | 40 => 2
  | 2 | 5 | 7 | 10 | 13 | 17 | 19 | 22 | 25 | 27 | 31 | 34 | 37 | 39 | 42 | 45 => 1
  | _ => 0

def certF (i : Fin 46) : Fin 3 := certFVal i.val

/-- Block-value-dependent degree-`21` coefficients for `certF` (`X = A₁ - A₀`, `Y = A₂ - A₀`). -/
def certFCoeff (X Y : ℤ) (v : Fin 22) : ℤ :=
  match v.val with
  | 0 => X
  | 1 => -Y
  | 3 => X - Y
  | 4 => -X
  | 5 => X
  | 15 => Y - X
  | 16 => X
  | 17 => -X
  | 20 => -X
  | 21 => Y
  | _ => 0

/-- Linear decomposition of `certFCoeff X Y v = certFX v * X + certFY v * Y`. -/
def certFX (v : Fin 22) : ℤ :=
  match v.val with
  | 0 | 3 | 5 | 16 => 1
  | 4 | 15 | 17 | 20 => -1
  | _ => 0

def certFY (v : Fin 22) : ℤ :=
  match v.val with
  | 15 | 21 => 1
  | 1 | 3 => -1
  | _ => 0

private theorem certFCoeff_eq (X Y : ℤ) (v : Fin 22) :
    certFCoeff X Y v = certFX v * X + certFY v * Y := by
  fin_cases v <;> simp [certFCoeff, certFX, certFY] <;> ring

private theorem certF_quad_identities :
    (∑ v : Fin 22, certFX v = 0) ∧
    (∑ v : Fin 22, certFY v = 0) ∧
    (∀ j : Fin 25,
      (∑ v : Fin 22, certFX v * (if certF ⟨j.val + v.val, by omega⟩ = 1 then (1 : ℤ) else 0) = 0) ∧
      (∑ v : Fin 22, certFY v * (if certF ⟨j.val + v.val, by omega⟩ = 2 then (1 : ℤ) else 0) = 0) ∧
      (∑ v : Fin 22, (certFX v * (if certF ⟨j.val + v.val, by omega⟩ = 2 then (1 : ℤ) else 0) +
                      certFY v * (if certF ⟨j.val + v.val, by omega⟩ = 1 then (1 : ℤ) else 0)) = 0)) := by
  decide

theorem certF_sum_coeff_zero (X Y : ℤ) :
    ∑ v : Fin 22, certFCoeff X Y v = 0 := by
  obtain ⟨hX, hY, _⟩ := certF_quad_identities
  simp_rw [certFCoeff_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hX, hY]
  ring

/-- Universal quadratic annihilation across all `25` consecutive shifts of `certF`
for arbitrary integer block values `A₀, A₁, A₂`. -/
theorem certF_vanish (A0 A1 A2 : ℤ) (j : Fin 25) :
    let val : Fin 3 → ℤ := fun a => match a.val with | 0 => A0 | 1 => A1 | _ => A2
    ∑ v : Fin 22, certFCoeff (A1 - A0) (A2 - A0) v *
      val (certF ⟨j.val + v.val, by omega⟩) = 0 := by
  intro val
  set X : ℤ := A1 - A0
  set Y : ℤ := A2 - A0
  obtain ⟨hX0, hY0, hquad⟩ := certF_quad_identities
  obtain ⟨hXX, hYY, hXY⟩ := hquad j
  have hval : ∀ a : Fin 3,
      val a = A0 + (if a = 1 then (1 : ℤ) else 0) * X + (if a = 2 then (1 : ℤ) else 0) * Y := by
    intro a; fin_cases a <;> simp [val, X, Y]
  have hterm : ∀ v : Fin 22,
      certFCoeff X Y v * val (certF ⟨j.val + v.val, by omega⟩) =
        certFX v * (X * A0) + certFY v * (Y * A0) +
        (certFX v * (if certF ⟨j.val + v.val, by omega⟩ = 1 then (1 : ℤ) else 0)) * (X * X) +
        (certFY v * (if certF ⟨j.val + v.val, by omega⟩ = 2 then (1 : ℤ) else 0)) * (Y * Y) +
        (certFX v * (if certF ⟨j.val + v.val, by omega⟩ = 2 then (1 : ℤ) else 0) +
         certFY v * (if certF ⟨j.val + v.val, by omega⟩ = 1 then (1 : ℤ) else 0)) * (X * Y) := by
    intro v
    rw [certFCoeff_eq, hval]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hX0, hY0, hXX, hYY, hXY]
  ring

/-- Sum of absolute values of `certFCoeff (A1 - A0) (A2 - A0)` is bounded by `12 * B`. -/
theorem certF_coeff_l1_le {B : ℕ} (_hB : 2 ≤ B) {A0 A1 A2 : ℤ}
    (h0 : 0 ≤ A0 ∧ A0 < B) (h1 : 0 ≤ A1 ∧ A1 < B) (h2 : 0 ≤ A2 ∧ A2 < B) :
    ∑ v : Fin 22, |(certFCoeff (A1 - A0) (A2 - A0) v : ℝ)| ≤ 12 * (B : ℝ) := by
  have hX : |((A1 - A0 : ℤ) : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le]; push_cast
    have h0R : (0 : ℝ) ≤ A0 ∧ (A0 : ℝ) < B := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    have h1R : (0 : ℝ) ≤ A1 ∧ (A1 : ℝ) < B := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    constructor <;> linarith
  have hY : |((A2 - A0 : ℤ) : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le]; push_cast
    have h0R : (0 : ℝ) ≤ A0 ∧ (A0 : ℝ) < B := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    have h2R : (0 : ℝ) ≤ A2 ∧ (A2 : ℝ) < B := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    constructor <;> linarith
  have hXY : |(((A1 - A0) - (A2 - A0) : ℤ) : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le]; push_cast
    have h1R : (0 : ℝ) ≤ A1 ∧ (A1 : ℝ) < B := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have h2R : (0 : ℝ) ≤ A2 ∧ (A2 : ℝ) < B := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    constructor <;> linarith
  have hYX : |(((A2 - A0) - (A1 - A0) : ℤ) : ℝ)| ≤ (B : ℝ) := by
    rw [show (((A2 - A0) - (A1 - A0) : ℤ) : ℝ) = -(((A1 - A0) - (A2 - A0) : ℤ) : ℝ) by push_cast; ring,
      abs_neg]
    exact hXY
  have hBnn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.zero_add, certFCoeff, Int.cast_zero, Int.cast_neg, abs_zero, abs_neg]
  have hsub : |((A1 : ℝ) - (A0 : ℝ))| ≤ (B : ℝ) := by simpa using hX
  have hsub2 : |((A2 : ℝ) - (A0 : ℝ))| ≤ (B : ℝ) := by simpa using hY
  have hsub3 : |((A1 : ℝ) - (A0 : ℝ) - ((A2 : ℝ) - (A0 : ℝ)))| ≤ (B : ℝ) := by simpa using hXY
  have hsub4 : |((A2 : ℝ) - (A0 : ℝ) - ((A1 : ℝ) - (A0 : ℝ)))| ≤ (B : ℝ) := by simpa using hYX
  push_cast
  linarith

/-- Non-vanishing of `P(B) = ∑_{v=0}^{21} c_v B^v` for `certF` whenever `(X, Y) ≠ (0, 0)`
and `0 ≤ A₀, A₁, A₂ < B`, `B ≥ 2`. Handles both `Y ≠ 0` (degree 21) and `Y = 0, X ≠ 0` (degree 20). -/
theorem certF_poly_ne_zero {B : ℕ} (hB : 2 ≤ B) {A0 A1 A2 : ℤ}
    (h0 : 0 ≤ A0 ∧ A0 < B) (h1 : 0 ≤ A1 ∧ A1 < B) (h2 : 0 ≤ A2 ∧ A2 < B)
    (hne : A1 - A0 ≠ 0 ∨ A2 - A0 ≠ 0) :
    ∑ v : Fin 22, certFCoeff (A1 - A0) (A2 - A0) v * (B : ℤ) ^ v.val ≠ 0 := by
  set X : ℤ := A1 - A0
  set Y : ℤ := A2 - A0
  have hBZ : (2 : ℤ) ≤ B := by exact_mod_cast hB
  have hXbd : |X| ≤ (B : ℤ) - 1 := by
    rw [abs_le]; dsimp [X]; omega
  have hYbd : |Y| ≤ (B : ℤ) - 1 := by
    rw [abs_le]; dsimp [Y]; omega
  have hXYbd : |X - Y| ≤ (B : ℤ) - 1 := by
    rw [abs_le]; dsimp [X, Y]; omega
  have hYXbd : |Y - X| ≤ (B : ℤ) - 1 := by
    rw [show Y - X = -(X - Y) by ring, abs_neg]; exact hXYbd
  have hexpand : ∑ v : Fin 22, certFCoeff X Y v * (B : ℤ) ^ v.val =
      Y * (B : ℤ) ^ 21 +
        (-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 + (Y - X) * (B : ℤ) ^ 15 +
          X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 + (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X) := by
    simp [Fin.sum_univ_succ, certFCoeff]
    ring
  rw [hexpand]
  by_cases hY0 : Y = 0
  · have hXne : X ≠ 0 := by rcases hne with h | h; exact h; exact absurd hY0 h
    rw [hY0]
    have hfac : (0 : ℤ) * (B : ℤ) ^ 21 +
        (-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 + (0 - X) * (B : ℤ) ^ 15 +
          X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 + (X - 0) * (B : ℤ) ^ 3 - 0 * (B : ℤ) + X) =
        -X * ((B : ℤ) ^ 20 + (B : ℤ) ^ 17 - (B : ℤ) ^ 16 + (B : ℤ) ^ 15 -
          (B : ℤ) ^ 5 + (B : ℤ) ^ 4 - (B : ℤ) ^ 3 - 1) := by ring
    rw [hfac]
    have hpos : (0 : ℤ) < (B : ℤ) ^ 20 + (B : ℤ) ^ 17 - (B : ℤ) ^ 16 + (B : ℤ) ^ 15 -
        (B : ℤ) ^ 5 + (B : ℤ) ^ 4 - (B : ℤ) ^ 3 - 1 := by
      have h1 : (B : ℤ) ^ 16 ≤ (B : ℤ) ^ 17 := by
        rw [pow_succ]; nlinarith [pow_pos (by omega : (0 : ℤ) < B) 16]
      have h2 : (B : ℤ) ^ 5 + (B : ℤ) ^ 3 + 1 < (B : ℤ) ^ 15 := by
        have hB2 : (2 : ℤ) ^ 10 ≤ (B : ℤ) ^ 10 := pow_le_pow_left₀ (by omega) hBZ 10
        have hB5 : (32 : ℤ) ≤ (B : ℤ) ^ 5 := by
          calc (32 : ℤ) = 2 ^ 5 := by norm_num
            _ ≤ (B : ℤ) ^ 5 := pow_le_pow_left₀ (by omega) hBZ 5
        have hB3 : (B : ℤ) ^ 3 ≤ (B : ℤ) ^ 5 :=
          pow_le_pow_right₀ (by omega) (by decide : 3 ≤ 5)
        have hB15 : (B : ℤ) ^ 15 = (B : ℤ) ^ 5 * (B : ℤ) ^ 10 := by rw [← pow_add]
        nlinarith
      nlinarith [pow_pos (by omega : (0 : ℤ) < B) 20, pow_pos (by omega : (0 : ℤ) < B) 4]
    exact mul_ne_zero (neg_ne_zero.mpr hXne) hpos.ne'
  · -- Case Y ≠ 0: leading term |Y| * B^21 ≥ B^21 strictly exceeds lower tail (< B^21)
    have hY1 : (1 : ℤ) ≤ |Y| := Int.one_le_abs hY0
    have htail_lt : |-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 +
        (Y - X) * (B : ℤ) ^ 15 + X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 +
        (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X| < (B : ℤ) ^ 21 := by
      have htri : |-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 +
          (Y - X) * (B : ℤ) ^ 15 + X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 +
          (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X| ≤
          |X| * (B : ℤ) ^ 20 + |X| * (B : ℤ) ^ 17 + |X| * (B : ℤ) ^ 16 +
          |Y - X| * (B : ℤ) ^ 15 + |X| * (B : ℤ) ^ 5 + |X| * (B : ℤ) ^ 4 +
          |X - Y| * (B : ℤ) ^ 3 + |Y| * (B : ℤ) + |X| := by
        have hposp : ∀ k : ℕ, (0 : ℤ) ≤ (B : ℤ) ^ k := fun k => pow_nonneg (by omega) k
        have hrew : -X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 +
            (Y - X) * (B : ℤ) ^ 15 + X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 +
            (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X =
            (-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15) + (X * (B : ℤ) ^ 5) + (-X * (B : ℤ) ^ 4) +
            ((X - Y) * (B : ℤ) ^ 3) + (-Y * (B : ℤ)) + X := by ring
        rw [hrew]
        have ha : ∀ a b : ℤ, |a + b| ≤ |a| + |b| := abs_add_le
        have hm : ∀ a : ℤ, ∀ k : ℕ, |a * (B : ℤ) ^ k| = |a| * (B : ℤ) ^ k := fun a k => by
          rw [abs_mul, abs_of_nonneg (hposp k)]
        have hmn : ∀ a : ℤ, ∀ k : ℕ, |-a * (B : ℤ) ^ k| = |a| * (B : ℤ) ^ k := fun a k => by
          rw [show -a * (B : ℤ) ^ k = -(a * (B : ℤ) ^ k) by ring, abs_neg, hm]
        have h1' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15) + (X * (B : ℤ) ^ 5) + (-X * (B : ℤ) ^ 4) +
            ((X - Y) * (B : ℤ) ^ 3) + (-Y * (B : ℤ))) X
        have h2' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15) + (X * (B : ℤ) ^ 5) + (-X * (B : ℤ) ^ 4) +
            ((X - Y) * (B : ℤ) ^ 3)) (-Y * (B : ℤ))
        have h3' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15) + (X * (B : ℤ) ^ 5) + (-X * (B : ℤ) ^ 4)) ((X - Y) * (B : ℤ) ^ 3)
        have h4' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15) + (X * (B : ℤ) ^ 5)) (-X * (B : ℤ) ^ 4)
        have h5' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16) +
            ((Y - X) * (B : ℤ) ^ 15)) (X * (B : ℤ) ^ 5)
        have h6' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17) + (X * (B : ℤ) ^ 16))
            ((Y - X) * (B : ℤ) ^ 15)
        have h7' := ha ((-X * (B : ℤ) ^ 20) + (-X * (B : ℤ) ^ 17)) (X * (B : ℤ) ^ 16)
        have h8' := ha (-X * (B : ℤ) ^ 20) (-X * (B : ℤ) ^ 17)
        have hm1 : |-Y * (B : ℤ)| = |Y| * (B : ℤ) := by
          have := hmn Y 1; simp only [pow_one] at this; exact this
        linarith [h1', h2', h3', h4', h5', h6', h7', h8',
          hmn X 20, hmn X 17, hm X 16, hm (Y - X) 15, hm X 5, hmn X 4, hm (X - Y) 3, hm1]
      have hsum_le : |X| * (B : ℤ) ^ 20 + |X| * (B : ℤ) ^ 17 + |X| * (B : ℤ) ^ 16 +
          |Y - X| * (B : ℤ) ^ 15 + |X| * (B : ℤ) ^ 5 + |X| * (B : ℤ) ^ 4 +
          |X - Y| * (B : ℤ) ^ 3 + |Y| * (B : ℤ) + |X| ≤
          ((B : ℤ) - 1) * ((B : ℤ) ^ 20 + (B : ℤ) ^ 17 + (B : ℤ) ^ 16 + (B : ℤ) ^ 15 +
            (B : ℤ) ^ 5 + (B : ℤ) ^ 4 + (B : ℤ) ^ 3 + (B : ℤ) + 1) := by
        have hposp : ∀ k : ℕ, (0 : ℤ) ≤ (B : ℤ) ^ k := fun k => pow_nonneg (by omega) k
        nlinarith [hposp 20, hposp 17, hposp 16, hposp 15, hposp 5, hposp 4, hposp 3]
      have hgeom : ((B : ℤ) - 1) * ((B : ℤ) ^ 20 + (B : ℤ) ^ 17 + (B : ℤ) ^ 16 + (B : ℤ) ^ 15 +
          (B : ℤ) ^ 5 + (B : ℤ) ^ 4 + (B : ℤ) ^ 3 + (B : ℤ) + 1) < (B : ℤ) ^ 21 := by
        -- Expand: (B - 1) * (B^20 + B^17 + B^16 + B^15 + B^5 + B^4 + B^3 + B + 1)
        -- = B^21 - B^20 + B^18 - B^15 + B^6 - B^3 + B^2 - 1 < B^21 since B^20 > B^18 + B^6 + B^2
        have h1 : (B : ℤ) ^ 18 + (B : ℤ) ^ 6 + (B : ℤ) ^ 2 ≤ (B : ℤ) ^ 20 := by
          have ha : (B : ℤ) ^ 2 ≤ (B : ℤ) ^ 6 := pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 6)
          have hb' : (B : ℤ) ^ 6 ≤ (B : ℤ) ^ 18 := pow_le_pow_right₀ (by omega) (by decide : 6 ≤ 18)
          have hc : 4 * (B : ℤ) ^ 18 ≤ (B : ℤ) ^ 20 := by
            rw [show (20 : ℕ) = 2 + 18 by rfl, pow_add]
            exact mul_le_mul_of_nonneg_right (by nlinarith : (4 : ℤ) ≤ (B : ℤ) ^ 2)
              (pow_nonneg (by omega) 18)
          have hpos18 : (0 : ℤ) ≤ (B : ℤ) ^ 18 := pow_nonneg (by omega) 18
          linarith
        have h2 : (B : ℤ) ^ 15 ≥ 0 := pow_nonneg (by omega) 15
        have h3 : (B : ℤ) ^ 3 ≥ 0 := pow_nonneg (by omega) 3
        linarith [show ((B : ℤ) - 1) * ((B : ℤ) ^ 20 + (B : ℤ) ^ 17 + (B : ℤ) ^ 16 +
            (B : ℤ) ^ 15 + (B : ℤ) ^ 5 + (B : ℤ) ^ 4 + (B : ℤ) ^ 3 + (B : ℤ) + 1) =
            (B : ℤ) ^ 21 - (B : ℤ) ^ 20 + (B : ℤ) ^ 18 - (B : ℤ) ^ 15 +
            (B : ℤ) ^ 6 - (B : ℤ) ^ 3 + (B : ℤ) ^ 2 - 1 by ring]
      linarith
    intro hzero
    have heq : Y * (B : ℤ) ^ 21 = -(-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 +
        (Y - X) * (B : ℤ) ^ 15 + X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 +
        (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X) := by linarith
    have habs : |Y| * (B : ℤ) ^ 21 = |-X * (B : ℤ) ^ 20 - X * (B : ℤ) ^ 17 + X * (B : ℤ) ^ 16 +
        (Y - X) * (B : ℤ) ^ 15 + X * (B : ℤ) ^ 5 - X * (B : ℤ) ^ 4 +
        (X - Y) * (B : ℤ) ^ 3 - Y * (B : ℤ) + X| := by
      rw [← abs_of_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ B) 21), ← abs_mul, heq, abs_neg]
    have hge : (B : ℤ) ^ 21 ≤ |Y| * (B : ℤ) ^ 21 := by
      nlinarith [pow_pos (by omega : (0 : ℤ) < B) 21]
    linarith

/-- **Exclusion of any 46-block `certF` template match at large scale (`certF_no_block_match`).**
Uniformly over all block templates `blk : Fin 3 → Fin t → Fin b` (and all letter permutations
`perm : Fin 3 → Fin 3`), once `t` is large enough with `i ≤ C_i * t` and `i ≥ t`, `digit x hb`
cannot agree with the `46 * t`-digit inflated `certF` pattern starting at `i`. -/
theorem certF_no_block_match {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (C_i : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i : ℕ, t ≤ i → i ≤ C_i * t →
      ∀ (blk : Fin 3 → Fin t → Fin b),
        ¬ (∀ (k : Fin 46) (r : Fin t),
            digit x hb (i + k.val * t + r.val) = blk (certF k) r) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  -- Pick ε small enough that ε * (C_i + 23) ≤ 1/2 (leaving gap 25 - 23 - 1/2 = 3/2 > 0)
  let ε : ℝ := 1 / (2 * ((C_i + 24 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hbound ε hε)
  -- Also grab Separated threshold for the degenerate case A₀ = A₁ = A₂ (45*t match at shift t)
  obtain ⟨N_sep, hsep⟩ := separated_of_smoothPartBound hb hbound (1 / ((C_i + 2 : ℕ) : ℝ)) (by positivity)
  obtain ⟨T_log, hT_log⟩ := exists_nat_gt (3 * (Real.log 12 / Real.log b) + 4)
  refine ⟨max (max Q₀ N_sep) (max T_log 2), fun t ht i hi_lo hi_hi blk hmatch => ?_⟩
  have ht1 : 1 ≤ t := by omega
  -- Extract the three block values A₀, A₁, A₂ directly from indices 1 (0), 2 (1), 0 (2) of certF
  -- Note certF 0 = 2, certF 1 = 0, certF 2 = 1!
  set A0 : ℤ := blockVal x b (i + 1 * t) t
  set A1 : ℤ := blockVal x b (i + 2 * t) t
  set A2 : ℤ := blockVal x b (i + 0 * t) t
  have hblk_val : ∀ k : Fin 46,
      blockVal x b (i + k.val * t) t =
        match (certF k).val with | 0 => A0 | 1 => A1 | _ => A2 := by
    intro k
    have hcv : (certF k).val = 0 ∨ (certF k).val = 1 ∨ (certF k).val = 2 := by
      have := (certF k).isLt; omega
    rcases hcv with h0 | h1 | h2
    · rw [h0]
      apply blockVal_congr hb
      intro r hr
      rw [hmatch k ⟨r, hr⟩, hmatch ⟨1, by decide⟩ ⟨r, hr⟩]
      congr 1; ext; simpa [certF, certFVal] using h0
    · rw [h1]
      apply blockVal_congr hb
      intro r hr
      rw [hmatch k ⟨r, hr⟩, hmatch ⟨2, by decide⟩ ⟨r, hr⟩]
      congr 1; ext; simpa [certF, certFVal] using h1
    · rw [h2]
      apply blockVal_congr hb
      intro r hr
      rw [hmatch k ⟨r, hr⟩, hmatch ⟨0, by decide⟩ ⟨r, hr⟩]
      congr 1; ext; simpa [certF, certFVal] using h2
  by_cases hdeg : A1 - A0 = 0 ∧ A2 - A0 = 0
  · -- Degenerate case: all three block values coincide, so all 46 blocks have identical digits!
    -- Wait: equal blockVal in [0, b^t) implies equal digits — even simpler: equal A_a ⇒ Match at shift t of length 45*t?
    -- Actually, we can prove directly: blockVal m₁ t = blockVal m₂ t ⇒ ∀ r < t, digit m₁+r = digit m₂+r,
    -- OR even faster: A_0 = A_1 = A_2 means blk 0 = blk 1 = blk 2? Wait: just prove blockVal_inj!
    -- Even better: for c = (1, -1) (g = 1, R = 45, S = 2, P(B) = 1 - B ≠ 0), block_ridout_bound kills it in 5 lines!
    let c1 : Fin 2 → ℤ := fun v => if v.val = 0 then 1 else -1
    have hvan1 : ∀ j < 45, ∑ v : Fin 2, c1 v * blockVal x b (i + (j + v.val) * t) t = 0 := by
      intro j hj
      rw [Fin.sum_univ_two]
      simp only [c1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      have h1 := hblk_val ⟨j, by omega⟩
      have h2 := hblk_val ⟨j + 1, by omega⟩
      simp only [Nat.add_zero] at *
      rw [h1, h2]
      have hA1 : A1 = A0 := by omega
      have hA2 : A2 = A0 := by omega
      have hall0 : ∀ a : Fin 3, (match a.val with | 0 => A0 | 1 => A1 | _ => A2) = A0 := by
        intro a; fin_cases a <;> simp [hA1, hA2]
      rw [hall0, hall0]; ring
    have hP1 : ∑ v : Fin 2, c1 v * ((b : ℤ) ^ t) ^ v.val ≠ 0 := by
      rw [Fin.sum_univ_two]
      simp only [c1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, pow_zero, pow_one]
      have hbt2 : (2 : ℤ) ≤ (b : ℤ) ^ t := by
        calc (2 : ℤ) ≤ b := by exact_mod_cast hb
          _ = (b : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (b : ℤ) ^ t := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) ht1
      omega
    have hq1 : Q₀ ≤ b ^ i * (∑ v : Fin 2, c1 v * ((b : ℤ) ^ t) ^ v.val).natAbs := by
      have hPpos : 1 ≤ (∑ v : Fin 2, c1 v * ((b : ℤ) ^ t) ^ v.val).natAbs := Int.natAbs_pos.mpr hP1
      have hbi : Q₀ ≤ b ^ i := by
        have h1 : Q₀ ≤ i := by omega
        have h2 : i ≤ 2 ^ i := (Nat.lt_pow_self (by decide : 1 < 2)).le
        have h3 : 2 ^ i ≤ b ^ i := Nat.pow_le_pow_left hb i
        omega
      calc Q₀ ≤ b ^ i := hbi
        _ = b ^ i * 1 := (mul_one _).symm
        _ ≤ b ^ i * _ := Nat.mul_le_mul_left _ hPpos
    have hbd := block_ridout_bound hb hε hQ₀ ht1 c1 hvan1 hP1 hq1
    have hS1 : (∑ v : Fin 2, |(c1 v : ℝ)|) = 2 := by
      rw [Fin.sum_univ_two]; norm_num [c1]
    rw [hS1] at hbd
    have hlog2_le : Real.log (2 : ℝ) / Real.log b ≤ 1 := by
      rw [div_le_one hlogb]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    have hiR : (i : ℝ) ≤ (C_i : ℝ) * (t : ℝ) := by exact_mod_cast hi_hi
    have hε_le : ε * ((i + 1 * t : ℕ) : ℝ) ≤ (t : ℝ) := by
      have h1 : ((i + 1 * t : ℕ) : ℝ) ≤ ((C_i + 24 : ℕ) : ℝ) * (t : ℝ) := by
        push_cast; nlinarith
      have hden : (0 : ℝ) < (C_i + 24 : ℕ) := by positivity
      dsimp [ε]
      calc (1 / (2 * ((C_i + 24 : ℕ) : ℝ))) * ((i + 1 * t : ℕ) : ℝ)
          ≤ (1 / (2 * ((C_i + 24 : ℕ) : ℝ))) * (((C_i + 24 : ℕ) : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (t : ℝ) / 2 := by field_simp
        _ ≤ (t : ℝ) := by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
    have hε1 : ε ≤ 1 := by
      dsimp [ε]
      have : (1 : ℝ) ≤ 2 * ((C_i + 24 : ℕ) : ℝ) := by push_cast; linarith
      exact div_le_one_of_le₀ this (by positivity)
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    push_cast at hbd hε_le
    nlinarith
  · -- Nondegenerate case: (X, Y) ≠ (0, 0), apply block_ridout_bound to certFCoeff with R = 25, g = 21!
    have hne : A1 - A0 ≠ 0 ∨ A2 - A0 ≠ 0 := by tauto
    have hB : 2 ≤ b ^ t := by
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ t := Nat.pow_le_pow_right (by omega) ht1
    have h0r : 0 ≤ A0 ∧ A0 < (b ^ t : ℕ) := by
      dsimp [A0]; simpa [Nat.cast_pow] using blockVal_range x hb (i + 1 * t) t
    have h1r : 0 ≤ A1 ∧ A1 < (b ^ t : ℕ) := by
      dsimp [A1]; simpa [Nat.cast_pow] using blockVal_range x hb (i + 2 * t) t
    have h2r : 0 ≤ A2 ∧ A2 < (b ^ t : ℕ) := by
      dsimp [A2]; simpa [Nat.cast_pow] using blockVal_range x hb (i + 0 * t) t
    let cF := certFCoeff (A1 - A0) (A2 - A0)
    have hvanF : ∀ j < 25, ∑ v : Fin 22, cF v * blockVal x b (i + (j + v.val) * t) t = 0 := by
      intro j hj
      have hrew : ∀ v : Fin 22,
          cF v * blockVal x b (i + (j + v.val) * t) t =
          cF v * (match (certF ⟨j + v.val, by omega⟩).val with | 0 => A0 | 1 => A1 | _ => A2) := by
        intro v
        rw [hblk_val ⟨j + v.val, by omega⟩]
      simp_rw [hrew]
      exact certF_vanish A0 A1 A2 ⟨j, hj⟩
    have hPF : ∑ v : Fin 22, cF v * ((b : ℤ) ^ t) ^ v.val ≠ 0 := by
      simpa [cF, Nat.cast_pow] using certF_poly_ne_zero hB h0r h1r h2r hne
    have hqF : Q₀ ≤ b ^ i * (∑ v : Fin 22, cF v * ((b : ℤ) ^ t) ^ v.val).natAbs := by
      have hPpos : 1 ≤ (∑ v : Fin 22, cF v * ((b : ℤ) ^ t) ^ v.val).natAbs := Int.natAbs_pos.mpr hPF
      have hbi : Q₀ ≤ b ^ i := by
        have h1 : Q₀ ≤ i := by omega
        have h2 : i ≤ 2 ^ i := (Nat.lt_pow_self (by decide : 1 < 2)).le
        have h3 : 2 ^ i ≤ b ^ i := Nat.pow_le_pow_left hb i
        omega
      calc Q₀ ≤ b ^ i := hbi
        _ = b ^ i * 1 := (mul_one _).symm
        _ ≤ b ^ i * _ := Nat.mul_le_mul_left _ hPpos
    have hbd := block_ridout_bound hb hε hQ₀ ht1 cF hvanF hPF hqF
    set S : ℝ := ∑ v : Fin 22, |(cF v : ℝ)|
    have hS_le : S ≤ 12 * ((b ^ t : ℕ) : ℝ) := certF_coeff_l1_le hB h0r h1r h2r
    have hS_pos : 0 < S := by
      have hPabs : (0 : ℝ) < |(∑ v : Fin 22, (cF v : ℝ) * ((b : ℝ) ^ t) ^ v.val)| := by
        have : (∑ v : Fin 22, (cF v : ℝ) * ((b : ℝ) ^ t) ^ v.val) ≠ 0 := by exact_mod_cast hPF
        exact abs_pos.mpr this
      by_contra h0
      push Not at h0
      have hSz : S = 0 := le_antisymm h0 (Finset.sum_nonneg fun v _ => abs_nonneg _)
      have hall : ∀ v : Fin 22, |(cF v : ℝ)| = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => abs_nonneg _)).mp hSz v (Finset.mem_univ v)
      have hz : ∑ v : Fin 22, (cF v : ℝ) * ((b : ℝ) ^ t) ^ v.val = 0 := by
        apply Finset.sum_eq_zero; intro v _; rw [abs_eq_zero.mp (hall v), zero_mul]
      rw [hz, abs_zero] at hPabs
      exact lt_irrefl 0 hPabs
    have hlogS : Real.log S / Real.log b ≤ Real.log 12 / Real.log b + (t : ℝ) := by
      have h1 : Real.log S ≤ Real.log (12 * (b : ℝ) ^ t) := by
        apply Real.log_le_log hS_pos
        simpa [Nat.cast_pow] using hS_le
      have h2 : Real.log (12 * (b : ℝ) ^ t) = Real.log 12 + (t : ℝ) * Real.log b := by
        rw [Real.log_mul (by norm_num) (pow_pos (by positivity) t).ne', Real.log_pow]
      rw [div_le_iff₀ hlogb]
      have hrew : (Real.log 12 / Real.log b + (t : ℝ)) * Real.log b =
          Real.log 12 + (t : ℝ) * Real.log b := by field_simp
      linarith
    have hiR : (i : ℝ) ≤ (C_i : ℝ) * (t : ℝ) := by exact_mod_cast hi_hi
    have hε_le : ε * ((i + 21 * t : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
      have h1 : ((i + 21 * t : ℕ) : ℝ) ≤ ((C_i + 24 : ℕ) : ℝ) * (t : ℝ) := by
        push_cast; nlinarith
      dsimp [ε]
      calc (1 / (2 * ((C_i + 24 : ℕ) : ℝ))) * ((i + 21 * t : ℕ) : ℝ)
          ≤ (1 / (2 * ((C_i + 24 : ℕ) : ℝ))) * (((C_i + 24 : ℕ) : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (t : ℝ) / 2 := by field_simp
    have hε_t : ε * (t : ℝ) ≤ (t : ℝ) / 2 := by
      dsimp [ε]
      have h1 : (1 : ℝ) ≤ ((C_i + 24 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 1 / (2 * ((C_i + 24 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hε_le1 : ε ≤ 1 := by
      dsimp [ε]
      have : (1 : ℝ) ≤ 2 * ((C_i + 24 : ℕ) : ℝ) := by push_cast; linarith
      exact div_le_one_of_le₀ this (by positivity)
    have hlog12_pos : 0 ≤ Real.log 12 / Real.log b :=
      div_nonneg (Real.log_nonneg (by norm_num)) hlogb.le
    have ht_gt : 3 * (Real.log 12 / Real.log b) + 4 < (t : ℝ) := by
      have : (T_log : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show T_log ≤ t by omega)
      linarith
    -- Now 25 * t < 21 * t + (t/2) + (2 + ε) * (log 12 / log b + t) ≤ 23.5 * t + 3 * log_b 12 < 24.5 * t!
    push_cast at hbd hε_le
    nlinarith


/-! ## Section 3: Universal Overlap / Monic-Filter Exclusions and Complete 243/243 2-Uniform Theorem -/

/-- Universal overlap exclusion from `Separated`: for fixed `C_i, s_max, M_drop`, no equal-factor
match of length `(s + 1) * t - M_drop` at shift `s * t` (`1 ≤ s ≤ s_max`) can start at `i ≤ C_i * t`
once `t` is sufficiently large. -/
theorem overlap_no_match {α : Type*} {w : ℕ → α} (hsep : Separated w)
    (C_i s_max M_drop : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ s : ℕ, 1 ≤ s → s ≤ s_max → ∀ i : ℕ, i ≤ C_i * t →
      ¬ Match w i (i + s * t) ((s + 1) * t - M_drop) := by
  let ε : ℝ := 1 / (4 * ((C_i + s_max + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := hsep ε hε
  refine ⟨max N₀ (4 * M_drop + 4), fun t ht s hs1 hsmax i hi hm => ?_⟩
  have hN₀_le : N₀ ≤ t := le_trans (le_max_left _ _) ht
  have hM_le : 4 * M_drop + 4 ≤ t := le_trans (le_max_right _ _) ht
  have ht1 : 1 ≤ t := by omega
  have hij : i < i + s * t := by nlinarith
  have hjN : N₀ ≤ i + s * t := by nlinarith
  have hbd := hN₀ i (i + s * t) ((s + 1) * t - M_drop) hij hjN hm
  have hsub : i + s * t - i = s * t := Nat.add_sub_cancel_left i (s * t)
  rw [hsub] at hbd
  have hMle : M_drop ≤ (s + 1) * t := by nlinarith
  have hcastL : (((s + 1) * t - M_drop : ℕ) : ℝ) = ((s * t : ℕ) : ℝ) + (t : ℝ) - (M_drop : ℝ) := by
    rw [Nat.cast_sub hMle]; push_cast; ring
  rw [hcastL] at hbd
  have hjle : ((i + s * t : ℕ) : ℝ) ≤ ((C_i + s_max + 1 : ℕ) : ℝ) * (t : ℝ) := by
    have : i + s * t ≤ (C_i + s_max + 1) * t := by nlinarith
    exact_mod_cast this
  have hεj : ε * ((i + s * t : ℕ) : ℝ) ≤ (t : ℝ) / 4 := by
    dsimp [ε]
    calc (1 / (4 * ((C_i + s_max + 1 : ℕ) : ℝ))) * ((i + s * t : ℕ) : ℝ)
        ≤ (1 / (4 * ((C_i + s_max + 1 : ℕ) : ℝ))) * (((C_i + s_max + 1 : ℕ) : ℝ) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hjle (by positivity)
      _ = (t : ℝ) / 4 := by field_simp
  have hMt : (M_drop : ℝ) ≤ (t : ℝ) / 4 := by
    have : 4 * M_drop ≤ t := by omega
    have hR : (4 * M_drop : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
    linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  linarith

/-- Any monic integer polynomial `c : Fin (g + 1) → ℤ` (`g ≥ 1`, `c g = 1`) satisfies
`2 * P(B) ≥ B^g` whenever `B ≥ 2 * ∑ |c v|`. -/
theorem monic_poly_lower {g : ℕ} (hg : 1 ≤ g) (c : Fin (g + 1) → ℤ)
    (hmonic : c ⟨g, Nat.lt_succ_self g⟩ = 1) {B : ℕ}
    (hB : 2 * (∑ v : Fin (g + 1), (c v).natAbs) ≤ B) :
    (B : ℤ) ^ g ≤ 2 * ∑ v : Fin (g + 1), c v * (B : ℤ) ^ v.val := by
  have hsplit : ∑ v : Fin (g + 1), c v * (B : ℤ) ^ v.val =
      (B : ℤ) ^ g + ∑ v : Fin g, c v.castSucc * (B : ℤ) ^ v.val := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hlast : c (Fin.last g) = 1 := hmonic
    rw [hlast, one_mul, add_comm]
  rw [hsplit]
  set S : ℕ := ∑ v : Fin (g + 1), (c v).natAbs
  have hBpos : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have htail : |∑ v : Fin g, c v.castSucc * (B : ℤ) ^ v.val| ≤ (S : ℤ) * (B : ℤ) ^ (g - 1) := by
    have h1 : |∑ v : Fin g, c v.castSucc * (B : ℤ) ^ v.val| ≤
        ∑ v : Fin g, |c v.castSucc * (B : ℤ) ^ v.val| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ v : Fin g, |c v.castSucc * (B : ℤ) ^ v.val| ≤
        ∑ v : Fin g, ((c v.castSucc).natAbs : ℤ) * (B : ℤ) ^ (g - 1) := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hBpos _), ← Int.natCast_natAbs]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hB1 : (1 : ℤ) ≤ B := by
        have hS1 : 1 ≤ S := by
          have : (c ⟨g, Nat.lt_succ_self g⟩).natAbs ≤ S :=
            Finset.single_le_sum (f := fun v : Fin (g + 1) => (c v).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          rw [hmonic] at this
          exact this
        omega
      exact pow_le_pow_right₀ hB1 (by omega : v.val ≤ g - 1)
    have h3 : ∑ v : Fin g, ((c v.castSucc).natAbs : ℤ) ≤ (S : ℤ) := by
      dsimp [S]
      rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
      linarith [Nat.cast_nonneg (α := ℤ) (c (Fin.last g)).natAbs]
    rw [← Finset.sum_mul] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hBpos _)))
  have h2S : 2 * (S : ℤ) * (B : ℤ) ^ (g - 1) ≤ (B : ℤ) ^ g := by
    have hBge : 2 * (S : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    calc 2 * (S : ℤ) * (B : ℤ) ^ (g - 1) ≤ (B : ℤ) * (B : ℤ) ^ (g - 1) :=
          mul_le_mul_of_nonneg_right hBge (pow_nonneg hBpos _)
      _ = (B : ℤ) ^ g := by rw [← pow_succ', show g - 1 + 1 = g by omega]
  have hlow := (abs_le.mp htail).1
  linarith

/-- Universal constant-digit-sum exclusion for any monic filter `c : Fin (g + 1) → ℤ` (`g ≥ 1`). -/
theorem monic_poly_no_const_sum {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) {g : ℕ} (hg : 1 ≤ g)
    (c : Fin (g + 1) → ℤ) (hmonic : c ⟨g, Nat.lt_succ_self g⟩ = 1)
    (C_i M_drop : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i : ℕ, i ≤ C_i * t → ∀ K : ℤ,
      |(K : ℝ)| ≤ ((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), |(c v : ℝ)|) →
      ¬ (∀ r < (g + 1) * t - M_drop,
          ∑ v : Fin (g + 1), c v * ((digit x hb (i + v.val * t + r)).val : ℤ) = K) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  set S_nat : ℕ := ∑ v : Fin (g + 1), (c v).natAbs
  set S : ℝ := ∑ v : Fin (g + 1), |(c v : ℝ)|
  have hS_eq : (S_nat : ℝ) = S := by
    dsimp [S_nat, S]; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro v _; exact natAbs_cast_real (c v)
  have hS_ge1 : 1 ≤ S_nat := by
    have : (c ⟨g, Nat.lt_succ_self g⟩).natAbs ≤ S_nat :=
      Finset.single_le_sum (f := fun v : Fin (g + 1) => (c v).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [hmonic] at this; exact this
  have hS_pos : 0 < S := by rw [← hS_eq]; exact_mod_cast (show 0 < S_nat by omega)
  let ε : ℝ := 1 / (4 * ((C_i + g + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hbound ε hε)
  set Clog : ℝ := 2 * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) +
      Real.log (2 * ((b - 1 : ℕ) : ℝ) * S) / Real.log b
  obtain ⟨T_log, hT_log⟩ := exists_nat_gt (4 * max Clog 0 + 4 * M_drop + 4)
  refine ⟨max (max (2 * Q₀ + 2) (2 * S_nat + 2)) (max T_log (M_drop + 2)), fun t ht i hi K hK hconst => ?_⟩
  have hB_ge : 2 * S_nat ≤ b ^ t := by
    have h1 : 2 * S_nat ≤ t := by omega
    have h2 : t ≤ 2 ^ t := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have h3 : 2 ^ t ≤ b ^ t := Nat.pow_le_pow_left hb t
    omega
  have hP_low : ((b : ℤ) ^ t) ^ g ≤ 2 * ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val := by
    simpa [Nat.cast_pow] using monic_poly_lower hg c hmonic hB_ge
  set P : ℤ := ∑ v : Fin (g + 1), c v * ((b : ℤ) ^ t) ^ v.val
  have hbt_pos : (0 : ℤ) < (b : ℤ) ^ t := pow_pos (by omega) t
  have hP_pos : 0 < P := by
    have : (0 : ℤ) < ((b : ℤ) ^ t) ^ g := pow_pos hbt_pos g
    dsimp only [P] at *; linarith
  have hP_ne : P ≠ 0 := hP_pos.ne'
  have hq_ge : Q₀ ≤ (b - 1) * b ^ i * P.natAbs := by
    have hbt_ge : 2 * Q₀ ≤ b ^ t := by
      have h1 : 2 * Q₀ ≤ t := by omega
      have h2 : t ≤ 2 ^ t := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have h3 : 2 ^ t ≤ b ^ t := Nat.pow_le_pow_left hb t
      omega
    have hPnat : Q₀ ≤ P.natAbs := by
      have h1 : (b ^ t : ℤ) ≤ ((b : ℤ) ^ t) ^ g := by
        calc (b ^ t : ℤ) = ((b : ℤ) ^ t) ^ 1 := (pow_one _).symm
          _ ≤ ((b : ℤ) ^ t) ^ g := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b ^ t by omega)) hg
      have h2 : 2 * (Q₀ : ℤ) ≤ 2 * P := by
        have : (2 * Q₀ : ℤ) ≤ (b : ℤ) ^ t := by exact_mod_cast hbt_ge
        dsimp only [P] at *; linarith
      have h3 : (Q₀ : ℤ) ≤ P := by omega
      have h4 : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg hP_pos.le
      omega
    have hbm1 : 1 ≤ (b - 1) * b ^ i := Nat.mul_pos (by omega) (pow_pos (by omega) i)
    calc Q₀ ≤ P.natAbs := hPnat
      _ = 1 * P.natAbs := (one_mul _).symm
      _ ≤ ((b - 1) * b ^ i) * P.natAbs := Nat.mul_le_mul_right _ hbm1
  have hbd := constant_digit_sum_bound hb hε hQ₀ c K hconst hP_ne hq_ge
  have hMle : M_drop ≤ (g + 1) * t := by
    have hMt : M_drop ≤ t := by omega
    calc M_drop ≤ t := hMt
      _ = 1 * t := (one_mul t).symm
      _ ≤ (g + 1) * t := Nat.mul_le_mul_right t (by omega)
  have hcastL : (((g + 1) * t - M_drop : ℕ) : ℝ) = ((g * t : ℕ) : ℝ) + (t : ℝ) - (M_drop : ℝ) := by
    rw [Nat.cast_sub hMle]; push_cast; ring
  rw [hcastL] at hbd
  have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
  have hbm1S_ge1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) * S := by
    have h1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - 1 by omega)
    have h2 : (1 : ℝ) ≤ S := by rw [← hS_eq]; exact_mod_cast hS_ge1
    nlinarith
  have hlog1_nn : 0 ≤ Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b :=
    div_nonneg (Real.log_nonneg hbm1S_ge1) hlogb.le
  have hlogM_le : Real.log (((b - 1 : ℕ) : ℝ) * S + |(K : ℝ)|) / Real.log b ≤
      Real.log (2 * ((b - 1 : ℕ) : ℝ) * S) / Real.log b := by
    apply div_le_div_of_nonneg_right _ hlogb.le
    apply Real.log_le_log (by linarith [abs_nonneg (K : ℝ)]) (by linarith)
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    have : (1 : ℝ) ≤ 4 * ((C_i + g + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact div_le_one_of_le₀ this (by positivity)
  have hε_term : ε * ((i + g * t : ℕ) : ℝ) ≤ (t : ℝ) / 4 := by
    have h1 : ((i + g * t : ℕ) : ℝ) ≤ ((C_i + g + 1 : ℕ) : ℝ) * (t : ℝ) := by
      have : i + g * t ≤ (C_i + g + 1) * t := by nlinarith
      exact_mod_cast this
    dsimp [ε]
    calc (1 / (4 * ((C_i + g + 1 : ℕ) : ℝ))) * ((i + g * t : ℕ) : ℝ)
        ≤ (1 / (4 * ((C_i + g + 1 : ℕ) : ℝ))) * (((C_i + g + 1 : ℕ) : ℝ) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (t : ℝ) / 4 := by field_simp
  have ht_gt : 4 * max Clog 0 + 4 * (M_drop : ℝ) + 4 < (t : ℝ) := by
    have : (T_log : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show T_log ≤ t by omega)
    linarith
  have h1e_log : (1 + ε) * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) ≤
      2 * (Real.log (((b - 1 : ℕ) : ℝ) * S) / Real.log b) := by nlinarith
  have hClog_le : Clog ≤ max Clog 0 := le_max_left _ _
  linarith

/-! ### Generic `k`-Uniform Substitutions, Inflation, Bijectivity, and Orbit Closure -/

/-- Character at index `idx` of `σ^d(seed)` for a `k`-uniform substitution `table : Fin D → Fin k → Fin D`. -/
def iterChar {D k : ℕ} (hk : 0 < k) (table : Fin D → Fin k → Fin D) (seed : Fin D) :
    ℕ → ℕ → Fin D
  | 0, _ => seed
  | d + 1, idx => table (iterChar hk table seed d (idx / k)) ⟨idx % k, Nat.mod_lt idx hk⟩

/-- Inflation lemma for `iterChar`: applying `m` further substitution steps replaces each letter
at index `idx` of `σ^d(seed)` by its `k^m`-block `σ^m(letter)`. -/
theorem iterChar_inflate {D k : ℕ} (hk : 0 < k) (table : Fin D → Fin k → Fin D)
    (seed : Fin D) (d m idx r : ℕ) (hr : r < k ^ m) :
    iterChar hk table seed (d + m) (idx * k ^ m + r) =
      iterChar hk table (iterChar hk table seed d idx) m r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [iterChar]
  | succ m ih =>
    rw [show d + (m + 1) = (d + m) + 1 by omega]
    dsimp [iterChar]
    have hdiv : (idx * k ^ (m + 1) + r) / k = idx * k ^ m + r / k := by
      rw [show idx * k ^ (m + 1) + r = k * (idx * k ^ m) + r by rw [pow_succ]; ring,
          Nat.mul_add_div hk]
    have hmod : (idx * k ^ (m + 1) + r) % k = r % k := by
      rw [show idx * k ^ (m + 1) + r = k * (idx * k ^ m) + r by rw [pow_succ]; ring,
          Nat.mul_add_mod]
    have hr' : r / k < k ^ m := by
      rw [Nat.div_lt_iff_lt_mul hk]
      simpa [pow_succ] using hr
    rw [hdiv, ih (r / k) hr']
    congr 1
    exact Fin.ext hmod

/-- Column bijectivity propagates to every coordinate `r < k^m` of the `m`-fold iterate. -/
theorem iterChar_bijective {D k : ℕ} (hk : 0 < k) (table : Fin D → Fin k → Fin D)
    (hbij : ∀ col : Fin k, Function.Bijective (fun a : Fin D => table a col)) :
    ∀ m r : ℕ, Function.Bijective (fun a : Fin D => iterChar hk table a m r) := by
  intro m
  induction m with
  | zero =>
    intro r
    simp [iterChar]
  | succ m ih =>
    intro r
    exact (hbij ⟨r % k, Nat.mod_lt r hk⟩).comp (ih (r / k))

theorem iterChar_fixed_step {D k : ℕ} (hD : 0 < D) (hk : 0 < k)
    (table : Fin D → Fin k → Fin D)
    (h0 : table ⟨0, hD⟩ ⟨0, hk⟩ = ⟨0, hD⟩) (d n : ℕ) (hn : n < k ^ d) :
    iterChar hk table ⟨0, hD⟩ (d + 1) n = iterChar hk table ⟨0, hD⟩ d n := by
  induction d generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simpa [iterChar] using h0
  | succ d ih =>
    change table (iterChar hk table ⟨0, hD⟩ (d + 1) (n / k)) ⟨n % k, Nat.mod_lt n hk⟩ =
      table (iterChar hk table ⟨0, hD⟩ d (n / k)) ⟨n % k, Nat.mod_lt n hk⟩
    have hdiv : n / k < k ^ d := by
      rw [Nat.div_lt_iff_lt_mul hk]
      simpa [pow_succ] using hn
    rw [ih (n / k) hdiv]

theorem iterChar_fixed_ge {D k : ℕ} (hD : 0 < D) (hk : 0 < k)
    (table : Fin D → Fin k → Fin D)
    (h0 : table ⟨0, hD⟩ ⟨0, hk⟩ = ⟨0, hD⟩) {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) (hn : n < k ^ d₁) :
    iterChar hk table ⟨0, hD⟩ d₂ n = iterChar hk table ⟨0, hD⟩ d₁ n := by
  induction hd with
  | refl => rfl
  | step hle ih =>
    rename_i m
    have hnm : n < k ^ m := lt_of_lt_of_le hn (Nat.pow_le_pow_right hk hle)
    rw [iterChar_fixed_step hD hk table h0 m n hnm, ih]

/-- The one-sided fixed point starting at `0` of a normalized `k`-uniform substitution (`k ≥ 2`). -/
def fixedWord {D k : ℕ} (hD : 0 < D) (hk : 2 ≤ k) (table : Fin D → Fin k → Fin D) (n : ℕ) : Fin D :=
  iterChar (by omega) table ⟨0, hD⟩ (n + 1) n

theorem fixedWord_eq_iterChar {D k : ℕ} (hD : 0 < D) (hk : 2 ≤ k)
    (table : Fin D → Fin k → Fin D)
    (h0 : table ⟨0, hD⟩ ⟨0, by omega⟩ = ⟨0, hD⟩) {d n : ℕ} (hn : n < k ^ d) :
    fixedWord hD hk table n = iterChar (by omega) table ⟨0, hD⟩ d n := by
  dsimp [fixedWord]
  have hn1 : n < k ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_pow_self (by decide : 1 < 2)
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      _ ≤ k ^ (n + 1) := Nat.pow_le_pow_left hk (n + 1)
  rcases le_total d (n + 1) with hle | hle
  · exact iterChar_fixed_ge hD (by omega) table h0 hle hn
  · exact (iterChar_fixed_ge hD (by omega) table h0 hle hn1).symm

/-- Shift orbit closure of a one-sided infinite word `w`: every finite factor of `v` occurs in `w`. -/
def InOrbitClosure {α : Type*} (w v : ℕ → α) : Prop :=
  ∀ s L : ℕ, ∃ p : ℕ, ∀ r < L, v (s + r) = w (p + r)

theorem self_inOrbitClosure {α : Type*} (w : ℕ → α) : InOrbitClosure w w :=
  fun s _ => ⟨s, fun _ _ => rfl⟩

/-- Every interval `[start, start + 2 * k^(d + m))` in any orbit-closure point of `fixedWord`
contains a complete aligned tile `σ^(d + m)(seed)` for some `seed : Fin D`. -/
theorem orbitClosure_contains_tile {D k : ℕ} (hD : 0 < D) (hk : 2 ≤ k)
    (table : Fin D → Fin k → Fin D)
    (h0 : table ⟨0, hD⟩ ⟨0, by omega⟩ = ⟨0, hD⟩)
    {v : ℕ → Fin D} (hv : InOrbitClosure (fixedWord hD hk table) v)
    (d m start : ℕ) :
    ∃ (i : ℕ) (seed : Fin D),
      start ≤ i ∧ i ≤ start + k ^ (d + m) ∧
      ∀ u < k ^ (d + m), v (i + u) = iterChar (by omega) table seed (d + m) u := by
  set L : ℕ := k ^ (d + m)
  have hLpos : 0 < L := pow_pos (by omega) _
  obtain ⟨p, hp⟩ := hv start (2 * L)
  let q : ℕ := (p + L - 1) / L
  have hqL_ge : p ≤ q * L := by
    have hdiv : q * L + (p + L - 1) % L = p + L - 1 := by
      dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (p + L - 1) L
    have hmod : (p + L - 1) % L < L := Nat.mod_lt _ hLpos
    omega
  have hqL_lt : q * L < p + L := by
    dsimp [q]
    have := Nat.mul_div_le (p + L - 1) L
    rw [mul_comm] at this
    omega
  refine ⟨start + (q * L - p), iterChar (by omega) table ⟨0, hD⟩ (q + 1) q, by omega, by omega, ?_⟩
  intro u hu
  have hidx_v : start + (q * L - p) + u = start + ((q * L - p) + u) := by omega
  have hlt : (q * L - p) + u < 2 * L := by omega
  rw [hidx_v, hp ((q * L - p) + u) hlt]
  have hidx_w : p + ((q * L - p) + u) = q * L + u := by omega
  rw [hidx_w]
  have hq_lt : q < k ^ (q + 1) := by
    calc q < 2 ^ q := Nat.lt_pow_self (by decide : 1 < 2)
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ q)
      _ ≤ k ^ (q + 1) := Nat.pow_le_pow_left hk (q + 1)
  have hql_lt : q * L + u < k ^ ((q + 1) + (d + m)) := by
    rw [pow_add]
    have h1 : q + 1 ≤ k ^ (q + 1) := hq_lt
    have h2 : q * L + u < (q + 1) * L := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right L h1)
  rw [fixedWord_eq_iterChar hD hk table h0 hql_lt]
  exact iterChar_inflate (by omega) table ⟨0, hD⟩ (q + 1) (d + m) q u hu

/-! ### Complete 243/243 Three-Letter 2-Uniform Verification & Exclusion -/

/-- Decode table ID `tid : Fin 243` into normalized 3-letter 2-uniform table
`0 ↦ (0, a₁), 1 ↦ (a₂, a₃), 2 ↦ (a₄, a₅)`. -/
def table2Nat (tid a c : ℕ) : ℕ :=
  if a == 0 then (if c == 0 then 0 else tid % 3)
  else if a == 1 then (if c == 0 then (tid / 3) % 3 else (tid / 9) % 3)
  else (if c == 0 then (tid / 27) % 3 else (tid / 81) % 3)

private theorem table2Nat_lt3 (tid a c : ℕ) : table2Nat tid a c < 3 := by
  dsimp [table2Nat]
  split_ifs <;> omega

def decodeTable2 (tid : Fin 243) (a : Fin 3) (c : Fin 2) : Fin 3 :=
  ⟨table2Nat tid.val a.val c.val, table2Nat_lt3 tid.val a.val c.val⟩

theorem decodeTable2_zero (tid : Fin 243) : decodeTable2 tid 0 0 = 0 := by
  ext; rfl

def fixedWord2 (tid : Fin 243) (n : ℕ) : Fin 3 :=
  fixedWord (by decide : 0 < 3) (by decide : 2 ≤ 2) (decodeTable2 tid) n

def iter2Nat (tid seed : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => seed
  | d + 1, idx => table2Nat tid (iter2Nat tid seed d (idx / 2)) (idx % 2)

private theorem iterChar_eq_iter2Nat (tid : Fin 243) (seed : Fin 3) (d idx : ℕ) :
    (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed d idx).val =
      iter2Nat tid.val seed.val d idx := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    dsimp [iterChar, iter2Nat, decodeTable2]
    rw [ih (idx / 2)]

def isBij2Bool (tid : ℕ) : Bool :=
  let c0 := table2Nat tid 0 0 != table2Nat tid 1 0 && table2Nat tid 0 0 != table2Nat tid 2 0 &&
            table2Nat tid 1 0 != table2Nat tid 2 0
  let c1 := table2Nat tid 0 1 != table2Nat tid 1 1 && table2Nat tid 0 1 != table2Nat tid 2 1 &&
            table2Nat tid 1 1 != table2Nat tid 2 1
  c0 && c1

private theorem isBij2Bool_sound (tid : Fin 243) (h : isBij2Bool tid.val = true) :
    ∀ col : Fin 2, Function.Bijective (fun a : Fin 3 => decodeTable2 tid a col) := by
  intro col
  refine (Finite.injective_iff_bijective).mp ?_
  intro a₁ a₂ heq
  have hv : table2Nat tid.val a₁.val col.val = table2Nat tid.val a₂.val col.val :=
    congrArg Fin.val heq
  dsimp [isBij2Bool] at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  fin_cases col <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all

def perm3Nat (pid a : ℕ) : ℕ :=
  match pid with
  | 0 => a
  | 1 => if a == 0 then 0 else if a == 1 then 2 else 1
  | 2 => if a == 0 then 1 else if a == 1 then 0 else 2
  | 3 => if a == 0 then 1 else if a == 1 then 2 else 0
  | 4 => if a == 0 then 2 else if a == 1 then 0 else 1
  | _ => if a == 0 then 2 else if a == 1 then 1 else 0

private theorem perm3Nat_lt3 (pid : ℕ) (a : Fin 3) : perm3Nat pid a.val < 3 := by
  have ha := a.isLt
  dsimp [perm3Nat]
  split
  · exact ha
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

def perm3Fin (pid : ℕ) (a : Fin 3) : Fin 3 := ⟨perm3Nat pid a.val, perm3Nat_lt3 pid a⟩

def certFNat (i : ℕ) : ℕ := (certFVal i).val

def checkPolyAux (f : ℕ → ℕ) (P : List ℤ) (pos : ℕ) (bij : Bool) : Bool :=
  let L := P.length
  (List.range L).all fun j =>
    let cnts := (List.range L).foldl (fun (c0, c1, c2) v =>
      let ch := f (pos + j + v)
      let pv := P.getD v 0
      if ch == 0 then (c0 + pv, c1, c2)
      else if ch == 1 then (c0, c1 + pv, c2)
      else (c0, c1, c2 + pv)) ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    cnts.1 == cnts.2.1 && cnts.2.1 == cnts.2.2 && (bij || cnts.1 == 0)

def checkOne2 (idx code : ℕ) : Bool :=
  let tid := idx / 3
  let seed := idx % 3
  let kind := code % 8
  let r1 := code / 8
  let d := r1 % 16
  let r2 := r1 / 16
  let param := r2 % 16
  let pos := r2 / 16
  let n := 2 ^ d
  if kind == 0 then
    d <= 8 && param >= 1 && param <= 4 && pos + 2 * param < n &&
      (List.range (param + 1)).all (fun h => iter2Nat tid seed d (pos + h) == iter2Nat tid seed d (pos + param + h))
  else if kind == 1 then
    d <= 8 && pos + 7 <= n && checkPolyAux (iter2Nat tid seed d) [-1, 1, -1, 1] pos (isBij2Bool tid)
  else if kind == 2 then
    d <= 8 && pos + 13 <= n && checkPolyAux (iter2Nat tid seed d) [-1, 0, 1, 0, -1, 0, 1] pos (isBij2Bool tid)
  else if kind == 3 then
    d <= 8 && pos + 13 <= n && checkPolyAux (iter2Nat tid seed d) [1, 1, 0, -1, 0, 1, 1] pos (isBij2Bool tid)
  else if kind == 4 then
    d <= 8 && param < 6 && pos + 46 <= n &&
      (List.range 46).all (fun h => iter2Nat tid seed d (pos + h) == perm3Nat param (certFNat h))
  else false

def checkChunk (checkOne : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c :: cs => checkOne idx c && checkChunk checkOne (idx + 1) cs

def checkChunks (checkOne : ℕ → ℕ → Bool) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | base, ch :: chs => ch.length == 81 && checkChunk checkOne base ch && checkChunks checkOne (base + 81) chs

private theorem checkChunk_sound {checkOne : ℕ → ℕ → Bool} {base : ℕ} {cs : List ℕ}
    (h : checkChunk checkOne base cs = true) :
    ∀ k < cs.length, ∃ code, checkOne (base + k) code = true := by
  induction cs generalizing base with
  | nil => intro k hk; simp at hk
  | cons c cs ih =>
    dsimp [checkChunk] at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => exact ⟨c, by simpa using h.1⟩
    | succ k =>
      have hk' : k < cs.length := by simpa using hk
      obtain ⟨code, hcode⟩ := ih h.2 k hk'
      exact ⟨code, by rwa [show base + (k + 1) = base + 1 + k by omega]⟩

private theorem checkChunks_sound {checkOne : ℕ → ℕ → Bool} {base : ℕ} {chs : List (List ℕ)}
    (h : checkChunks checkOne base chs = true) :
    ∀ k < 81 * chs.length, ∃ code, checkOne (base + k) code = true := by
  induction chs generalizing base with
  | nil => intro k hk; simp at hk
  | cons ch chs ih =>
    dsimp [checkChunks] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    by_cases hk81 : k < 81
    · exact checkChunk_sound h.1.2 k (by omega)
    · have hk' : k - 81 < 81 * chs.length := by simp at hk; omega
      obtain ⟨code, hcode⟩ := ih h.2 (k - 81) hk'
      exact ⟨code, by rwa [show base + k = base + 81 + (k - 81) by omega]⟩

private theorem foldl_poly_counts (f : ℕ → ℕ) (P : List ℤ) (pos j : ℕ) (hf : ∀ u, f u < 3) :
    ∀ n : ℕ,
      (List.range n).foldl (fun (c0, c1, c2) v =>
        let ch := f (pos + j + v)
        let pv := P.getD v 0
        if ch == 0 then (c0 + pv, c1, c2)
        else if ch == 1 then (c0, c1 + pv, c2)
        else (c0, c1, c2 + pv)) ((0 : ℤ), (0 : ℤ), (0 : ℤ)) =
      (∑ v ∈ Finset.range n, if f (pos + j + v) = 0 then P.getD v 0 else 0,
       ∑ v ∈ Finset.range n, if f (pos + j + v) = 1 then P.getD v 0 else 0,
       ∑ v ∈ Finset.range n, if f (pos + j + v) = 2 then P.getD v 0 else 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    have hlt := hf (pos + j + n)
    have hcases : f (pos + j + n) = 0 ∨ f (pos + j + n) = 1 ∨ f (pos + j + n) = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]

private theorem checkPolyAux_inflated_const_sum {k b : ℕ} (hk : 0 < k)
    (table : Fin 3 → Fin k → Fin 3) (seed : Fin 3) (d m pos : ℕ)
    (P : List ℤ) (bij : Bool)
    (hbij : bij = true → ∀ col : Fin k, Function.Bijective (fun a : Fin 3 => table a col))
    (hchk : checkPolyAux (fun u => (iterChar hk table seed d u).val) P pos bij = true)
    (τ : Fin 3 → Fin b) :
    let g := P.length - 1
    let c : Fin (g + 1) → ℤ := fun v => P.getD v.val 0
    ∀ (_hPne : 1 ≤ P.length),
      ∃ K : ℤ,
        |(K : ℝ)| ≤ ((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), |(c v : ℝ)|) ∧
        ∀ r < P.length * k ^ m,
          ∑ v : Fin (g + 1), c v *
            ((τ (iterChar hk table seed (d + m) (pos * k ^ m + v.val * k ^ m + r))).val : ℤ) = K := by
  intro g c hPne
  have hg1 : g + 1 = P.length := Nat.sub_add_cancel hPne
  dsimp [checkPolyAux] at hchk
  rw [List.all_eq_true] at hchk
  have hf3 : ∀ u, (iterChar hk table seed d u).val < 3 := fun u => (iterChar hk table seed d u).isLt
  have hcnt : ∀ j < P.length,
      let s0 : ℤ := ∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 0 then P.getD v 0 else 0
      let s1 : ℤ := ∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 1 then P.getD v 0 else 0
      let s2 : ℤ := ∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 2 then P.getD v 0 else 0
      s0 = s1 ∧ s1 = s2 ∧ (bij = true ∨ s0 = 0) := by
    intro j hj
    have hmem : j ∈ List.range P.length := List.mem_range.mpr hj
    have h1 := hchk j hmem
    rw [foldl_poly_counts (fun u => (iterChar hk table seed d u).val) P pos j hf3 P.length] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  set s0_0 : ℤ := ∑ v ∈ Finset.range P.length,
    if (iterChar hk table seed d (pos + 0 + v)).val = 0 then P.getD v 0 else 0
  have hsum3 : ∀ j < P.length,
      (∑ v ∈ Finset.range P.length,
        if (iterChar hk table seed d (pos + j + v)).val = 0 then P.getD v 0 else 0) = s0_0 := by
    intro j hj
    have htot : ∀ j' < P.length,
        3 * (∑ v ∈ Finset.range P.length,
          if (iterChar hk table seed d (pos + j' + v)).val = 0 then P.getD v 0 else 0) =
        ∑ v ∈ Finset.range P.length, P.getD v 0 := by
      intro j' hj'
      obtain ⟨h01, h12, _⟩ := hcnt j' hj'
      have hpart : ∀ v ∈ Finset.range P.length,
          P.getD v 0 =
            (if (iterChar hk table seed d (pos + j' + v)).val = 0 then P.getD v 0 else 0) +
            (if (iterChar hk table seed d (pos + j' + v)).val = 1 then P.getD v 0 else 0) +
            (if (iterChar hk table seed d (pos + j' + v)).val = 2 then P.getD v 0 else 0) := by
        intro v _
        have hlt := hf3 (pos + j' + v)
        have : (iterChar hk table seed d (pos + j' + v)).val = 0 ∨
               (iterChar hk table seed d (pos + j' + v)).val = 1 ∨
               (iterChar hk table seed d (pos + j' + v)).val = 2 := by omega
        rcases this with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
      calc 3 * (∑ v ∈ Finset.range P.length,
              if (iterChar hk table seed d (pos + j' + v)).val = 0 then P.getD v 0 else 0)
          = (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j' + v)).val = 0 then P.getD v 0 else 0) +
            (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j' + v)).val = 1 then P.getD v 0 else 0) +
            (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j' + v)).val = 2 then P.getD v 0 else 0) := by
              linarith
        _ = ∑ v ∈ Finset.range P.length, P.getD v 0 := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v hv => (hpart v hv).symm
    have h1 := htot j hj
    have h2 := htot 0 (by omega)
    omega
  refine ⟨if bij = true then s0_0 * (∑ a : Fin 3, ((τ a).val : ℤ)) else 0, ?_, ?_⟩
  · split_ifs with hbt
    · have h3s0 : 3 * s0_0 = ∑ v ∈ Finset.range P.length, P.getD v 0 := by
        obtain ⟨h01, h12, _⟩ := hcnt 0 (by omega)
        have hpart : ∀ v ∈ Finset.range P.length,
            P.getD v 0 =
              (if (iterChar hk table seed d (pos + 0 + v)).val = 0 then P.getD v 0 else 0) +
              (if (iterChar hk table seed d (pos + 0 + v)).val = 1 then P.getD v 0 else 0) +
              (if (iterChar hk table seed d (pos + 0 + v)).val = 2 then P.getD v 0 else 0) := by
          intro v _
          have hlt := hf3 (pos + 0 + v)
          have : (iterChar hk table seed d (pos + 0 + v)).val = 0 ∨
                 (iterChar hk table seed d (pos + 0 + v)).val = 1 ∨
                 (iterChar hk table seed d (pos + 0 + v)).val = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0]; simp
          · rw [h1]; simp
          · rw [h2]; simp
        have h01' : s0_0 = ∑ v ∈ Finset.range P.length,
            if (iterChar hk table seed d (pos + 0 + v)).val = 1 then P.getD v 0 else 0 := h01
        have h12' : (∑ v ∈ Finset.range P.length,
              if (iterChar hk table seed d (pos + 0 + v)).val = 1 then P.getD v 0 else 0) =
            ∑ v ∈ Finset.range P.length,
              if (iterChar hk table seed d (pos + 0 + v)).val = 2 then P.getD v 0 else 0 := h12
        calc 3 * s0_0 = s0_0 +
              (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + 0 + v)).val = 1 then P.getD v 0 else 0) +
              (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + 0 + v)).val = 2 then P.getD v 0 else 0) := by
                linarith [h01', h12']
          _ = ∑ v ∈ Finset.range P.length, P.getD v 0 := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun v hv => (hpart v hv).symm
      have h3abs : 3 * |(s0_0 : ℝ)| ≤ ∑ v : Fin (g + 1), |(c v : ℝ)| := by
        have h3R : 3 * (s0_0 : ℝ) = ∑ v ∈ Finset.range P.length, (P.getD v 0 : ℝ) := by exact_mod_cast h3s0
        have hsum_eq : (∑ v ∈ Finset.range P.length, |(P.getD v 0 : ℝ)|) =
            ∑ v : Fin (g + 1), |(c v : ℝ)| := by
          rw [← hg1, ← Fin.sum_univ_eq_sum_range]
        rw [← hsum_eq]
        calc 3 * |(s0_0 : ℝ)| = |3 * (s0_0 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ = |∑ v ∈ Finset.range P.length, (P.getD v 0 : ℝ)| := by rw [h3R]
          _ ≤ ∑ v ∈ Finset.range P.length, |(P.getD v 0 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      have hτ_le : |(∑ a : Fin 3, ((τ a).val : ℝ))| ≤ 3 * ((b - 1 : ℕ) : ℝ) := by
        have hnn : 0 ≤ ∑ a : Fin 3, ((τ a).val : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        rw [abs_of_nonneg hnn]
        have h1 : ∑ a : Fin 3, (τ a).val ≤ 3 * (b - 1) := by
          calc ∑ a : Fin 3, (τ a).val ≤ ∑ _a : Fin 3, (b - 1) :=
                Finset.sum_le_sum fun a _ => Nat.le_sub_one_of_lt (τ a).isLt
            _ = 3 * (b - 1) := by simp
        exact_mod_cast h1
      push_cast
      rw [abs_mul]
      calc |(s0_0 : ℝ)| * |∑ a : Fin 3, ((τ a).val : ℝ)|
          ≤ |(s0_0 : ℝ)| * (3 * ((b - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hτ_le (abs_nonneg _)
        _ = ((b - 1 : ℕ) : ℝ) * (3 * |(s0_0 : ℝ)|) := by ring
        _ ≤ ((b - 1 : ℕ) : ℝ) * (∑ v : Fin (g + 1), |(c v : ℝ)|) :=
            mul_le_mul_of_nonneg_left h3abs (Nat.cast_nonneg _)
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · intro r hr
    set t := k ^ m
    have htpos : 0 < t := pow_pos hk m
    set j := r / t
    set u := r % t
    have hj : j < P.length := (Nat.div_lt_iff_lt_mul htpos).mpr hr
    have hu : u < t := Nat.mod_lt r htpos
    have hru : r = j * t + u := by
      have := Nat.div_add_mod r t; rw [mul_comm] at this; exact this.symm
    have hdigit : ∀ v : Fin (g + 1),
        iterChar hk table seed (d + m) (pos * t + v.val * t + r) =
          iterChar hk table (iterChar hk table seed d (pos + j + v.val)) m u := by
      intro v
      have hidx : pos * t + v.val * t + r = (pos + j + v.val) * t + u := by rw [hru]; ring
      rw [hidx]
      exact iterChar_inflate hk table seed d m (pos + j + v.val) u hu
    simp_rw [hdigit]
    let valA : Fin 3 → ℤ := fun a => ((τ (iterChar hk table a m u)).val : ℤ)
    have hgroup : ∑ v : Fin (g + 1), c v * valA (iterChar hk table seed d (pos + j + v.val)) =
        (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 0 then P.getD v 0 else 0) * valA 0 +
        (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 1 then P.getD v 0 else 0) * valA 1 +
        (∑ v ∈ Finset.range P.length, if (iterChar hk table seed d (pos + j + v)).val = 2 then P.getD v 0 else 0) * valA 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [← hg1, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro v _
      generalize iterChar hk table seed d (pos + j + v.val) = a
      fin_cases a <;> simp [c]
    change ∑ v : Fin (g + 1), c v * valA (iterChar hk table seed d (pos + j + v.val)) = _
    rw [hgroup]
    obtain ⟨h01, h12, hbij_or⟩ := hcnt j hj
    have hs0_eq := hsum3 j hj
    rw [← h12, ← h01, hs0_eq]
    split_ifs with hbt
    · have hbij_u : Function.Bijective (fun a : Fin 3 => iterChar hk table a m u) :=
        iterChar_bijective hk table (hbij hbt) m u
      have hsum_valA : valA 0 + valA 1 + valA 2 = ∑ a : Fin 3, ((τ a).val : ℤ) := by
        have h1 : valA 0 + valA 1 + valA 2 = ∑ a : Fin 3, valA a := by
          simp [Fin.sum_univ_three]
        rw [h1]
        exact Fintype.sum_bijective (fun a : Fin 3 => iterChar hk table a m u) hbij_u
          valA (fun a => ((τ a).val : ℤ)) (fun _ => rfl)
      linear_combination s0_0 * hsum_valA
    · have hs0_zero : s0_0 = 0 := by
        rcases hbij_or with hb_true | hz
        · exact absurd hb_true hbt
        · rwa [hs0_eq] at hz
      rw [hs0_zero]; ring

private def w2Chunks : List (List ℕ) := [
  [144,144,144,4248,4248,4248,4248,4248,4248,144,2192,144,8225,8225,25,4248,4376,4248,144,144,144,6296,144,6304,4248,144,4248,144,144,144,280,280,280,4248,4248,4248,144,144,144,2192,144,2200,4248,144,4248,144,152,144,14624,280,14632,4248,280,4248,144,144,144,12448,12448,12448,4248,4248,4248,144,4248,144,20640,4248,12448,4248,4248,4248,144,144,144,8344,144,8352,4248,144,4248],
  [144,144,144,4248,4248,144,6296,6304,144,144,2192,2192,8225,8225,8225,16426,16426,16426,144,2192,2192,86076,348228,348228,86204,348356,348356,144,144,152,280,280,280,12576,12584,45352,144,144,152,2192,144,152,16544,144,152,144,8352,8344,43304,10528,10536,408,408,408,144,152,6296,20768,4376,4384,8480,8480,8480,144,22688,6296,4376,28968,20768,43304,43304,10528,144,25,6296,61616,127160,192696,39080,6296,6304],
  [144,144,2192,4248,4248,4376,8225,25,8225,144,2192,2192,8225,8225,8225,8225,8225,8225,144,2192,2192,16426,16426,16426,8225,8225,8225,144,144,2192,280,280,4376,8225,8233,8225,144,144,2192,2192,144,10392,8225,144,8225,144,2200,2192,72240,6696,6688,8225,8233,8225,144,152,2192,28968,20768,4376,8225,8225,8225,144,10392,2192,49203,49203,49203,8225,8225,8225,144,2200,2192,4248,12448,20640,8225,25,8225],
  [144,144,144,4248,4248,4248,12448,12448,12448,144,2192,152,8225,8225,8225,28968,4376,20768,144,6296,152,8480,8480,8480,20768,4384,4376,144,144,144,280,280,280,544,544,544,144,144,152,2192,144,2192,22688,144,6296,144,160,152,544,544,544,39464,6696,6688,144,144,144,8480,8480,8480,8480,8480,8480,144,16544,152,16426,16426,16426,43304,43304,10528,144,25,152,8480,8480,8480,10392,2200,2192],
  [144,144,144,4248,4248,144,8344,8352,144,144,2192,2200,8225,8225,25,4248,20640,12448,144,6296,25,39080,6304,6296,61616,192696,127160,144,144,152,280,280,280,6424,6432,6440,144,144,144,2192,144,144,4248,144,144,144,6296,6296,6296,6296,6296,6424,6296,6296,144,152,25,10392,2192,2200,8480,8480,8480,144,4248,4248,4376,4248,4248,4248,4248,4248,144,144,144,8344,144,144,8344,144,144],
  [144,144,4248,4248,4248,4248,20640,12448,4248,144,2192,10392,8225,8225,8225,49203,49203,49203,144,6296,22688,43304,10528,43304,4376,20768,28968,144,144,8344,280,280,2328,6688,6696,72240,144,144,2192,2192,144,2192,10392,144,2192,144,280,280,2328,280,280,4376,280,280,144,152,16544,43304,10528,43304,16426,16426,16426,144,8225,8225,8225,8225,8225,8225,8225,8225,144,4248,4248,4248,4248,4248,4376,4248,4248],
  [144,144,144,4248,4248,4248,280,280,280,144,2192,144,8225,8225,8233,280,4376,280,144,152,144,12576,45352,12584,280,280,280,144,144,144,280,280,280,280,280,280,144,144,144,2192,144,2200,280,144,280,144,152,144,41512,8736,41520,280,280,280,144,144,144,544,544,544,280,280,280,144,8344,144,6688,72240,6696,280,2328,280,144,152,144,6424,6440,6432,280,280,280],
  [144,144,152,4248,4248,280,14624,14632,280,144,2192,2200,8225,8225,8233,72240,6688,6696,144,8344,8352,408,408,408,43304,10536,10528,144,144,152,280,280,280,41512,41520,8736,144,144,144,2192,144,144,8344,144,144,144,8225,8225,24617,8225,8225,24617,8225,8225,144,152,160,39464,6688,6696,544,544,544,144,280,280,4376,280,280,2328,280,280,144,6296,6296,6424,6296,6296,6296,6296,6296],
  [144,144,144,4248,4248,144,2192,2200,144,144,2192,144,8225,8225,144,2192,10392,144,144,152,144,16544,152,144,2192,152,144,144,144,144,280,280,144,2192,2200,144,144,144,144,2192,144,144,2192,144,144,144,144,144,8344,144,144,2192,144,144,144,152,144,22688,6296,144,2192,2192,144,144,2192,144,10392,2192,144,2192,2192,144,144,144,144,4248,144,144,2192,144,144]
]

private def w3Block0 : List (List ℕ) := [
  [137,4241,4241,12433,6289,6289,12433,6289,6289,137,8337,4241,14489,2193,6289,12433,8337,6289,137,8337,4241,14489,14489,6289,12433,8337,6289,137,401,4241,8465,6553,6289,12433,10385,6289,137,14745,4241,10385,2193,6289,12433,10385,6289,137,16537,4241,16537,16537,6289,12433,10385,6289,137,22681,4241,401,24729,6289,12433,10385,6289,137,22681,4241,16537,2193,6289,12433,10385,6289,137,16537,4241,16537,16537,6289,12433,4241,6289],
  [137,4241,4241,401,4497,6289,12433,12433,6289,137,273,4241,14745,2193,6289,12433,12433,6289,137,8465,4241,37017,4497,6289,12433,12433,6289,137,12697,4241,401,401,6289,12433,12433,6289,137,6289,4241,10385,2193,6289,12433,6289,6289,137,16537,4241,37017,2449,6289,12433,12433,6289,137,22681,4241,401,4497,6289,12433,12433,6289,137,24729,4241,43161,2193,6289,12433,12433,6289,137,16537,4241,37017,4497,6289,12433,4241,6289],
  [137,4241,4241,401,30873,6289,12433,12433,6289,137,273,4241,49305,2193,6289,12433,12433,6289,137,4369,4241,37017,18585,6289,12433,12433,6289,137,30873,4241,401,30873,6289,12433,12433,6289,137,30873,4241,10385,2193,6289,12433,12433,6289,137,16537,4241,37017,18585,6289,12433,12433,6289,137,22681,4241,401,24729,6289,12433,12433,6289,137,24729,4241,43161,2193,6289,12433,12433,6289,137,6289,4241,12433,6289,6289,12433,4241,6289],
  [137,4241,8337,12433,6289,8337,14489,6289,14489,137,8337,8337,14489,2193,20633,14489,20633,20633,137,8337,8337,14489,20633,20633,14489,20633,20633,137,401,8337,8465,6553,8337,14489,6417,14489,137,14745,8337,10385,2193,34969,14489,16793,6553,137,12569,8337,16537,32921,10649,14489,10649,32921,137,26777,8337,401,20633,8337,14489,14489,14489,137,26777,8337,16537,2193,45209,14489,26777,6553,137,26777,8337,16537,26777,45209,14489,4241,32921],
  [137,4241,8337,401,4497,8337,14489,14489,14489,137,273,8337,14745,2193,22937,14489,16665,16665,137,8465,8337,39065,4497,39065,14489,20633,32921,137,12697,8337,401,401,8337,14489,8337,14489,137,6289,8337,10385,2193,12433,14489,6289,18585,137,10521,8337,32921,2449,22937,14489,8337,32921,137,26777,8337,401,4497,8337,14489,14489,14489,137,10521,8337,16793,2193,20889,14489,2321,6553,137,10521,8337,16793,4497,20889,14489,4241,32921],
  [137,4241,8337,401,26777,8337,14489,14489,14489,137,273,8337,51361,2193,69793,14489,41369,6553,137,4369,8337,39065,20633,39065,14489,20633,32921,137,32921,8337,401,32921,8337,14489,14489,14489,137,32921,8337,10385,2193,34969,14489,18841,6553,137,32921,8337,28953,69793,24602,14489,39321,32921,137,32921,8337,401,20633,8337,14489,14489,14489,137,32921,8337,31129,2193,69793,14489,24985,6553,137,6289,8337,12433,6289,12433,14489,4241,18585],
  [137,4241,8337,12433,6289,8337,14489,6289,2193,137,8337,8337,14489,2193,20633,14489,20633,2193,137,8337,8337,14489,20633,20633,14489,20633,2193,137,401,8337,8465,6553,8337,14489,14489,2193,137,14745,8337,10385,2193,20633,14489,39065,2193,137,27033,8337,16537,6553,20633,14489,39065,2193,137,26777,8337,401,26777,8337,14489,4369,2193,137,26777,8337,16537,2193,20633,14489,26777,2193,137,26777,8337,16537,26777,20633,14489,4241,2193],
  [137,4241,8337,401,4497,8337,14489,529,2193,137,273,8337,14745,2193,20633,14489,39065,2193,137,8465,8337,39065,4497,20633,14489,20633,2193,137,12697,8337,401,401,8337,14489,14489,2193,137,6289,8337,10385,2193,12433,14489,6289,2193,137,57505,8337,16793,2449,20633,14489,39065,2193,137,26777,8337,401,4497,8337,14489,14489,2193,137,10521,8337,16793,2193,20633,14489,2321,2193,137,16793,8337,16793,4497,20633,14489,4241,2193],
  [137,4241,8337,401,32921,8337,14489,14489,2193,137,273,8337,51361,2193,20633,14489,39065,2193,137,4369,8337,39065,20633,20633,14489,20633,2193,137,32921,8337,401,32921,8337,14489,14489,2193,137,32921,8337,10385,2193,20633,14489,39065,2193,137,32921,8337,51361,6553,20633,14489,39065,2193,137,32921,8337,401,32921,8337,14489,8337,2193,137,20633,8337,39065,2193,14489,14489,8337,2193,137,6289,8337,12433,6289,12433,14489,4241,2193]
]

private def w3Block1 : List (List ℕ) := [
  [137,4241,22681,12433,6289,10385,401,6289,24729,137,8337,26777,14489,2193,4369,401,8337,26777,137,8337,26777,14489,14489,14489,401,8337,20633,137,401,10649,8465,6553,6553,401,6553,6553,137,14745,10649,10385,2193,4369,401,14745,6553,137,8601,10649,16537,8985,49569,401,8601,20633,137,10649,10649,401,6553,31129,401,31129,6553,137,22937,10649,16537,2193,4369,401,37665,6553,137,10649,10649,16537,16793,37273,401,4241,20633],
  [137,4241,22681,401,4497,10385,401,8465,6553,137,273,22809,14745,2193,4369,401,6417,6553,137,8465,18713,41113,4497,69921,401,8465,20633,137,12697,10649,401,401,29081,401,24985,6553,137,6289,24729,10385,2193,12433,401,6289,24729,137,38049,10649,16793,2449,60193,401,38049,20633,137,12697,10649,401,4497,12697,401,49569,6553,137,10521,10649,41241,2193,4369,401,2321,6553,137,12697,10649,16793,4497,119201,401,4241,20633],
  [137,4241,22681,401,6553,10385,401,18841,6553,137,273,26905,45337,2193,4369,401,12569,6553,137,4369,18713,41113,31129,10521,401,12697,20633,137,12697,10649,401,6553,31129,401,401,6553,137,44193,10649,10385,2193,4369,401,51617,6553,137,1177,10649,1177,19617,20761,401,45473,20633,137,12697,10649,401,6553,31129,401,24985,6553,137,24985,10649,53409,2193,4369,401,24985,6553,137,6289,24729,12433,6289,12433,401,4241,20633],
  [137,4241,16537,12433,6289,4241,16537,6289,16537,137,8337,26777,14489,2193,4241,16537,20633,26777,137,8337,26777,14489,32921,4241,16537,45209,26777,137,401,16793,8465,6553,4241,16537,37273,14745,137,14745,16793,10385,2193,4241,16537,6553,6553,137,27033,16793,16537,32921,4241,16537,8601,32921,137,10649,10649,401,20633,4241,16537,37273,16793,137,27033,14745,16537,2193,4241,16537,67619,6553,137,14745,14745,16537,32921,4241,16537,4241,32921],
  [137,4241,16537,401,4497,4241,16537,10385,16537,137,273,53537,14745,2193,4241,16537,10385,14617,137,8465,12569,34969,4497,4241,16537,10385,32921,137,12697,18841,401,401,4241,16537,8337,18841,137,6289,18585,10385,2193,4241,16537,6289,18585,137,10521,69793,32921,2449,4241,16537,8337,32921,137,27417,18841,401,4497,4241,16537,10385,18841,137,22681,59553,41113,2193,4241,16537,10385,6553,137,10521,71841,34969,4497,4241,16537,4241,32921],
  [137,4241,16537,401,26777,4241,16537,34969,16537,137,273,26905,47257,2193,4241,16537,41761,6553,137,4369,12569,41113,26777,4241,16537,53665,32921,137,12697,18841,401,6553,4241,16537,37273,18841,137,18841,55713,10385,2193,4241,16537,2449,6553,137,162985,102817,28953,69793,4241,16537,51617,32921,137,20889,18841,401,20633,4241,16537,37273,18841,137,61857,61857,31129,2193,4241,16537,24985,6553,137,6289,18585,12433,6289,4241,16537,4241,18585],
  [137,4241,22681,12433,6289,10385,16537,6289,2193,137,8337,26777,14489,2193,26777,16537,20633,2193,137,8337,26777,14489,6553,26777,16537,45209,2193,137,401,29081,8465,6553,31129,16537,39321,2193,137,14745,29081,10385,2193,34969,16537,14745,2193,137,14745,16793,16537,6553,6553,16537,6553,2193,137,10649,22937,401,6553,37665,16537,4369,2193,137,27033,27033,16537,2193,102817,16537,102817,2193,137,14745,27033,16537,6553,67619,16537,4241,2193],
  [137,4241,22681,401,4497,10385,16537,41113,2193,137,273,20761,14745,2193,8465,16537,529,2193,137,8465,80161,41113,4497,4889,16537,160169,2193,137,12697,793,401,401,29081,16537,49569,2193,137,6289,24729,10385,2193,12433,16537,6289,2193,137,14745,102817,16793,2449,4889,16537,12697,2193,137,27417,793,401,4497,24985,16537,49569,2193,137,10521,74017,37145,2193,12569,16537,2321,2193,137,14745,72097,16793,4497,37273,16537,4241,2193],
  [137,4241,22681,401,6553,10385,16537,41113,2193,137,273,26905,53409,2193,49186,16537,213417,2193,137,4369,22809,41113,6553,22809,16537,41241,2193,137,12697,793,401,6553,31129,16537,12315,2193,137,52385,102817,10385,2193,34969,16537,51617,2193,137,14745,65825,53409,6553,49569,16537,2449,2193,137,20889,793,401,6553,14489,16537,8337,2193,137,20633,75937,39065,2193,14489,16537,8337,2193,137,6289,24729,12433,6289,12433,16537,4241,2193]
]

private def w3Block2 : List (List ℕ) := [
  [137,4241,401,12433,6289,10385,8465,6289,6553,137,8337,401,14489,2193,14489,8465,8337,6553,137,8337,401,14489,14489,6417,8465,8337,6553,137,401,401,8465,6553,31129,8465,31129,6553,137,14745,401,10385,2193,34969,8465,16793,6553,137,27033,401,16537,49569,17177,8465,10649,6553,137,10649,401,401,6553,6553,8465,6553,6553,137,29081,401,16537,2193,39321,8465,31129,6553,137,16793,401,16537,14745,37273,8465,4241,6553],
  [137,4241,401,401,4497,10385,8465,18841,6553,137,273,401,14745,2193,10521,8465,16665,6553,137,8465,401,41113,4497,6417,8465,12697,6553,137,12697,401,401,401,31129,8465,24985,6553,137,6289,401,10385,2193,12433,8465,6289,6553,137,49569,401,16793,2449,86433,8465,71969,6553,137,12697,401,401,4497,12697,8465,49569,6553,137,10521,401,16793,2193,14745,8465,2321,6553,137,16793,401,16793,4497,14745,8465,4241,6553],
  [137,4241,401,401,6553,10385,8465,8465,6553,137,273,401,12315,2193,86433,8465,8465,6553,137,4369,401,41113,12569,6417,8465,6417,6553,137,12697,401,401,6553,31129,8465,401,6553,137,102817,401,10385,2193,34969,8465,27417,6553,137,49569,401,35097,16665,86433,8465,27417,6553,137,12697,401,401,6553,31129,8465,24985,6553,137,24985,401,53409,2193,43425,8465,24985,6553,137,6289,401,12433,6289,12433,8465,4241,6553],
  [137,4241,16537,12433,6289,10385,16537,6289,16537,137,8337,27033,14489,2193,39065,16537,20633,6553,137,8337,12569,14489,32921,10649,16537,10649,32921,137,401,27033,8465,6553,10649,16537,17177,49569,137,14745,27033,10385,2193,34969,16537,16793,6553,137,27033,27033,16537,32921,10649,16537,10649,32921,137,10649,8601,401,20633,8601,16537,49569,8985,137,16793,14745,16537,2193,6553,16537,6553,6553,137,16793,27033,16537,32921,8601,16537,4241,32921],
  [137,4241,16537,401,4497,10385,16537,18841,16537,137,273,27033,14745,2193,12697,16537,16665,6553,137,8465,12569,41113,4497,23321,16537,12314,32921,137,12697,20633,401,401,20633,16537,8337,20633,137,6289,18585,10385,2193,12433,16537,6289,18585,137,10521,20633,32921,2449,20633,16537,8337,20633,137,29465,8601,401,4497,1177,16537,49569,19617,137,10521,27033,16793,2193,12697,16537,2321,6553,137,10521,27033,16793,4497,33953,16537,4241,32921],
  [137,4241,16537,401,26777,10385,16537,34969,16537,137,273,27033,53409,2193,12697,16537,0,6553,137,4369,12569,41113,26777,8465,16537,33049,32921,137,12697,27033,401,6553,31129,16537,25369,49569,137,18841,27033,10385,2193,34969,16537,18841,6553,137,24857,18713,28953,12569,18713,16537,6417,32921,137,22937,8601,401,20633,38049,16537,49569,19617,137,61857,27033,31129,2193,12697,16537,24985,6553,137,6289,18585,12433,6289,12433,16537,4241,18585],
  [137,4241,14745,12433,6289,10385,10385,6289,2193,137,8337,14745,14489,2193,39065,10385,20633,2193,137,8337,14745,14489,6553,16793,10385,34969,2193,137,401,14745,8465,6553,16793,10385,34969,2193,137,14745,14745,10385,2193,34969,10385,34969,2193,137,27033,14745,16537,6553,16793,10385,34969,2193,137,10649,14745,401,6553,14745,10385,4369,2193,137,29081,14745,16537,2193,14745,10385,34969,2193,137,16793,14745,16537,6553,6553,10385,4241,2193],
  [137,4241,14745,401,4497,10385,10385,18841,2193,137,273,14745,14745,2193,109345,10385,16665,2193,137,8465,14745,41113,4497,25369,10385,529,2193,137,12697,14745,401,401,31129,10385,127137,2193,137,6289,14745,10385,2193,12433,10385,6289,2193,137,53665,14745,16793,2449,43425,10385,12697,2193,137,29465,14745,401,4497,44193,10385,22681,2193,137,10521,14745,16793,2193,52385,10385,2321,2193,137,16793,14745,16793,4497,37273,10385,4241,2193],
  [137,4241,14745,401,6553,10385,10385,10385,2193,137,273,14745,53409,2193,16537,10385,10385,2193,137,4369,14745,34969,16537,8465,10385,10385,2193,137,28825,14745,401,28825,16537,10385,10385,2193,137,28825,14745,10385,2193,16537,10385,10385,2193,137,28825,14745,34969,16537,16537,10385,10385,2193,137,22937,14745,401,6553,14489,10385,8337,2193,137,20633,14745,39065,2193,14489,10385,8337,2193,137,6289,14745,12433,6289,12433,10385,4241,2193]
]

private def w3Block3 : List (List ℕ) := [
  [137,4241,4241,12433,6289,12433,401,6289,30873,137,8337,4241,14489,2193,14489,401,8337,32921,137,8337,4241,14489,14489,14489,401,8337,26777,137,401,4241,8465,6553,8465,401,10385,6553,137,14745,4241,10385,2193,10385,401,10385,6553,137,16537,4241,16537,16537,34969,401,10385,26777,137,22681,4241,401,6553,18841,401,10385,6553,137,22681,4241,16537,2193,41113,401,10385,6553,137,16537,4241,16537,16537,34969,401,4241,26777],
  [137,4241,4241,401,4497,4497,401,6553,6553,137,273,4241,14745,2193,16793,401,18713,6553,137,8465,4241,14745,4497,16793,401,8601,26777,137,12697,4241,401,401,16793,401,24985,6553,137,6289,4241,10385,2193,10385,401,6289,30873,137,16537,4241,16793,2449,16793,401,10649,26777,137,22681,4241,401,4497,10649,401,37273,6553,137,10521,4241,16793,2193,14745,401,2321,6553,137,16537,4241,16793,4497,14745,401,4241,26777],
  [137,4241,4241,401,6553,18841,401,18841,6553,137,273,4241,12315,2193,12315,401,47521,6553,137,4369,4241,37273,29081,12569,401,12697,26777,137,33049,4241,401,6553,18841,401,401,6553,137,33049,4241,10385,2193,10385,401,16537,6553,137,16537,4241,25369,53665,26905,401,51617,26777,137,22681,4241,401,6553,18841,401,24985,6553,137,33049,4241,12315,2193,43425,401,24985,6553,137,6289,4241,12433,6289,12433,401,4241,26777],
  [137,4241,4369,12433,6289,12433,37017,6289,18585,137,8337,4369,14489,2193,20633,39065,20633,20633,137,8337,4369,14489,32921,20633,39065,39065,20633,137,401,4369,8465,6553,6417,41113,6417,12569,137,14745,4369,10385,2193,10385,34969,8465,16537,137,12569,4369,16537,32921,33049,41113,8465,26777,137,18713,4369,401,20633,12697,41113,10521,31129,137,22809,4369,16537,2193,41241,41113,22809,6553,137,12569,4369,16537,32921,53665,41113,4241,26777],
  [137,4241,4369,401,4497,8601,33177,12569,31129,137,273,4369,14745,2193,4497,44193,18713,6553,137,8465,4369,14745,4497,8601,52385,18713,26777,137,12697,4369,401,401,6417,31001,8337,12569,137,6289,4369,10385,2193,10385,34969,6289,16537,137,10521,4369,32921,2449,32921,106657,8337,26777,137,18713,4369,401,4497,10649,1177,12569,31129,137,10521,4369,16793,2193,10649,104865,2321,6553,137,10521,4369,16793,4497,10649,47257,4241,26777],
  [137,4241,4369,401,26777,12697,37273,12569,29081,137,273,4369,51617,2193,11417,51617,11417,6553,137,4369,4369,51617,26777,18713,51617,18713,26777,137,31001,4369,401,31001,6417,31001,12569,12569,137,31001,4369,10385,2193,10385,34969,16537,16537,137,12569,4369,28953,22809,26905,114977,22809,26777,137,18713,4369,401,20633,12697,1177,12569,18841,137,31001,4369,31129,2193,31129,53665,24985,6553,137,6289,4369,12433,6289,12433,37017,4241,18585],
  [137,4241,273,12433,6289,12433,49305,6289,2193,137,8337,273,14489,2193,39065,51361,20633,2193,137,8337,273,14489,6553,41369,51361,69793,2193,137,401,273,8465,6553,8465,12315,86433,2193,137,14745,273,10385,2193,10385,53409,16537,2193,137,27033,273,16537,6553,0,53409,12697,2193,137,26905,273,401,6553,12569,45337,4369,2193,137,26905,273,16537,2193,213417,53409,49186,2193,137,26905,273,16537,6553,41761,47257,4241,2193],
  [137,4241,273,401,4497,35225,12315,18841,2193,137,273,273,14745,2193,29081,52385,18713,2193,137,8465,273,14745,4497,4497,44193,6553,2193,137,12697,273,401,401,41369,12315,80289,2193,137,6289,273,10385,2193,10385,49305,6289,2193,137,22937,273,16793,2449,41369,141729,10649,2193,137,76065,273,401,4497,22937,12315,65953,2193,137,10521,273,16793,2193,27033,102689,2321,2193,137,18841,273,16793,4497,35225,47257,4241,2193],
  [137,4241,273,401,6553,47521,12315,12315,2193,137,273,273,51617,2193,47521,51617,47521,2193,137,4369,273,51617,6553,11417,51617,11417,2193,137,33049,273,401,6553,0,12315,12315,2193,137,33049,273,10385,2193,10385,145569,16537,2193,137,33049,273,27417,6553,26905,53665,12697,2193,137,33049,273,401,6553,14489,12315,8337,2193,137,20633,273,39065,2193,14489,106657,8337,2193,137,6289,273,12433,6289,12433,47257,4241,2193]
]

private def w3Block4 : List (List ℕ) := [
  [137,4241,22681,12433,6289,12433,401,6289,24729,137,8337,32921,14489,2193,8337,401,8337,32921,137,8337,32921,14489,14489,14489,401,8337,20633,137,401,12697,8465,6553,24985,401,31129,6553,137,14745,22937,10385,2193,8337,401,14489,6553,137,8601,22937,16537,19617,49569,401,38049,20633,137,10649,12697,401,6553,24985,401,31129,6553,137,793,20889,16537,2193,8337,401,14489,6553,137,18841,20889,16537,18841,37273,401,4241,20633],
  [137,4241,22681,401,4497,22937,401,18841,6553,137,273,71969,14745,2193,8337,401,6417,6553,137,8465,18713,14745,4497,22937,401,10649,20633,137,12697,12697,401,401,4497,401,6553,6553,137,6289,24729,10385,2193,8337,401,6289,24729,137,20889,49569,16793,2449,22937,401,8601,20633,137,12697,12697,401,4497,10649,401,43425,6553,137,26777,82081,45209,2193,8337,401,2321,6553,137,90529,49569,16793,4497,20889,401,4241,20633],
  [137,4241,22681,401,6553,24985,401,18841,6553,137,273,33049,12315,2193,8337,401,14489,6553,137,4369,18713,1177,18841,12569,401,12697,20633,137,12697,12697,401,6553,24985,401,401,6553,137,35097,88225,10385,2193,8337,401,14489,6553,137,148649,49569,29465,19617,20761,401,39321,20633,137,12697,12697,401,6553,24985,401,24985,6553,137,35097,88225,106657,2193,8337,401,14489,6553,137,6289,24729,12433,6289,12433,401,4241,20633],
  [137,4241,6289,12433,6289,4241,12433,6289,6289,137,8337,6289,14489,2193,4241,12433,12433,6289,137,8337,6289,14489,18585,4241,12433,12433,6289,137,401,6289,8465,6553,4241,12433,12433,6289,137,14745,6289,10385,2193,4241,12433,12433,6289,137,18585,6289,16537,18585,4241,12433,12433,6289,137,24729,6289,401,20633,4241,12433,12433,6289,137,24729,6289,16537,2193,4241,12433,12433,6289,137,18585,6289,16537,18585,4241,12433,4241,6289],
  [137,4241,6289,401,4497,4241,12433,10385,6289,137,273,6289,14745,2193,4241,12433,10385,6289,137,8465,6289,34969,4497,4241,12433,10385,6289,137,12697,6289,401,401,4241,12433,8337,6289,137,6289,6289,10385,2193,4241,12433,6289,6289,137,18585,6289,32921,2449,4241,12433,8337,6289,137,24729,6289,401,4497,4241,12433,10385,6289,137,22681,6289,41113,2193,4241,12433,10385,6289,137,18585,6289,34969,4497,4241,12433,4241,6289],
  [137,4241,6289,401,26777,4241,12433,12433,6289,137,273,6289,47257,2193,4241,12433,12433,6289,137,4369,6289,37017,18585,4241,12433,12433,6289,137,30873,6289,401,30873,4241,12433,12433,6289,137,30873,6289,10385,2193,4241,12433,12433,6289,137,18585,6289,37017,18585,4241,12433,12433,6289,137,24729,6289,401,20633,4241,12433,12433,6289,137,24729,6289,43161,2193,4241,12433,12433,6289,137,6289,6289,12433,6289,4241,12433,4241,6289],
  [137,4241,24729,12433,6289,12433,43161,6289,2193,137,8337,20633,14489,2193,8337,39065,14489,2193,137,8337,32921,14489,6553,24985,31129,69793,2193,137,401,24985,8465,6553,24985,53409,43425,2193,137,14745,20633,10385,2193,8337,39065,14489,2193,137,27033,61857,16537,6553,24985,31129,12697,2193,137,10649,24985,401,6553,24985,53409,4369,2193,137,75937,20633,16537,2193,8337,39065,14489,2193,137,61857,61857,16537,6553,24985,31129,4241,2193],
  [137,4241,22937,401,4497,22937,41369,18841,2193,137,273,20633,14745,2193,8337,39065,14489,2193,137,8465,22937,14745,4497,22937,31129,10649,2193,137,12697,20889,401,401,20889,39321,39321,2193,137,6289,20633,10385,2193,8337,39065,6289,2193,137,18841,18841,16793,2449,4497,31129,6553,2193,137,49569,22937,401,4497,22937,41369,41369,2193,137,26777,20633,45209,2193,8337,39065,2321,2193,137,18841,22937,16793,4497,22937,31129,4241,2193],
  [137,4241,33049,401,6553,24985,12315,43425,2193,137,273,20633,106657,2193,8337,39065,14489,2193,137,4369,31001,53665,6553,24985,31129,31129,2193,137,12697,35097,401,6553,24985,43425,12315,2193,137,35097,20633,10385,2193,8337,39065,14489,2193,137,61857,35097,29465,6553,24985,31129,2449,2193,137,88225,35097,401,6553,14489,106657,8337,2193,137,20633,20633,39065,2193,8337,39065,8337,2193,137,6289,24729,12433,6289,12433,43161,4241,2193]
]

private def w3Block5 : List (List ℕ) := [
  [137,4241,30873,12433,6289,12433,401,6289,30873,137,8337,32921,14489,2193,14489,401,8337,32921,137,8337,32921,14489,14489,14489,401,8337,32921,137,401,12697,8465,6553,401,401,31129,6553,137,14745,28825,10385,2193,10385,401,16537,28825,137,27033,12697,16537,49569,25369,401,31129,6553,137,10649,12697,401,6553,401,401,31129,6553,137,793,12697,16537,2193,12315,401,31129,6553,137,18841,12697,16537,18841,37273,401,4241,6553],
  [137,4241,12697,401,4497,401,401,18841,6553,137,273,12697,14745,2193,16793,401,18713,6553,137,8465,12697,14745,4497,16793,401,10649,6553,137,12697,12697,401,401,401,401,24985,6553,137,6289,28825,10385,2193,10385,401,6289,28825,137,22937,12697,16793,2449,16793,401,10649,6553,137,12697,12697,401,4497,401,401,6553,6553,137,10521,12697,16793,2193,14745,401,2321,6553,137,49569,12697,16793,4497,14745,401,4241,6553],
  [137,4241,33049,401,6553,401,401,18841,6553,137,273,33049,12315,2193,12315,401,0,6553,137,4369,31001,31001,12569,12569,401,6417,31001,137,12697,12697,401,6553,401,401,401,6553,137,35097,28825,10385,2193,10385,401,16537,28825,137,20761,26905,39193,20761,8465,401,20761,26905,137,12697,12697,401,6553,401,401,24985,6553,137,35097,12697,43425,2193,12315,401,24985,6553,137,6289,30873,12433,6289,12433,401,4241,30873],
  [137,4241,16537,12433,6289,12433,37017,6289,18585,137,8337,32921,14489,2193,39065,51361,20633,6553,137,8337,32921,14489,32921,39321,28953,24602,69793,137,401,49569,8465,6553,27417,35097,86433,16665,137,14745,28825,10385,2193,10385,34969,16537,16537,137,18713,24857,16537,32921,6417,28953,18713,12569,137,10649,1177,401,20633,45473,1177,20761,19617,137,65825,14745,16537,2193,2449,53409,49569,6553,137,102817,162985,16537,32921,51617,28953,4241,69793],
  [137,4241,16537,401,4497,10649,1177,18841,29081,137,273,53537,14745,2193,10649,102817,18713,6553,137,8465,12569,14745,4497,10649,28953,10649,29081,137,12697,20633,401,401,20633,39065,8337,20633,137,6289,18585,10385,2193,10385,34969,6289,16537,137,10521,20633,32921,2449,6417,39065,8337,20633,137,90401,27033,401,4497,8601,1177,20761,27033,137,10521,18841,16793,2193,2449,31129,2321,6553,137,10521,63905,16793,4497,8601,28953,4241,27033],
  [137,4241,16537,401,26777,51617,25369,26905,53665,137,273,33049,53665,2193,12697,27417,26905,6553,137,4369,12569,114977,26777,22809,28953,26905,22809,137,26905,20761,401,26905,20761,39193,8465,20761,137,26905,28825,10385,2193,10385,34969,8465,16537,137,18713,18713,28953,12569,6417,28953,6417,12569,137,49569,148649,401,20633,39321,29465,20761,19617,137,35097,61857,31129,2193,2449,29465,24985,6553,137,6289,18585,12433,6289,12433,37017,4241,18585],
  [137,4241,30873,12433,6289,12433,10385,6289,2193,137,8337,32921,14489,2193,39065,10385,20633,2193,137,8337,32921,14489,6553,18841,10385,34969,2193,137,401,102817,8465,6553,27417,10385,34969,2193,137,14745,28825,10385,2193,10385,10385,16537,2193,137,27033,18841,16537,6553,18841,10385,34969,2193,137,10649,44193,401,6553,51617,10385,4369,2193,137,102817,52385,16537,2193,51617,10385,34969,2193,137,55713,18841,16537,6553,2449,10385,4241,2193],
  [137,4241,102561,401,4497,16793,10385,18841,2193,137,273,102689,14745,2193,16793,10385,18713,2193,137,8465,18841,14745,4497,16793,10385,10649,2193,137,12697,72097,401,401,16793,10385,35225,2193,137,6289,28825,10385,2193,10385,10385,6289,2193,137,22937,18841,16793,2449,16793,10385,10649,2193,137,49569,27033,401,4497,14745,10385,22681,2193,137,10521,70049,16793,2193,14745,10385,2321,2193,137,18841,18841,16793,4497,2449,10385,4241,2193],
  [137,4241,33049,401,6553,16537,10385,10385,2193,137,273,33049,145569,2193,16537,10385,10385,2193,137,4369,31001,34969,16537,16537,10385,10385,2193,137,28825,35097,401,28825,16537,10385,10385,2193,137,28825,28825,10385,2193,10385,10385,10385,2193,137,28825,26905,34969,16537,8465,10385,10385,2193,137,88225,35097,401,6553,14489,10385,8337,2193,137,20633,35097,39065,2193,14489,10385,8337,2193,137,6289,30873,12433,6289,12433,10385,4241,2193]
]

private def w3Block6 : List (List ℕ) := [
  [137,4241,4241,12433,6289,12433,401,6289,4497,137,8337,4241,14489,2193,529,401,8337,4497,137,8337,4241,14489,14489,14489,401,8337,4497,137,401,4241,8465,6553,18841,401,10385,4497,137,14745,4241,10385,2193,18841,401,10385,4497,137,16537,4241,16537,16537,18841,401,10385,4497,137,22681,4241,401,6553,8465,401,10385,4497,137,22681,4241,16537,2193,41113,401,10385,4497,137,16537,4241,16537,16537,10385,401,4241,4497],
  [137,4241,4241,401,4497,16793,401,16793,4497,137,273,4241,14745,2193,16793,401,18713,4497,137,8465,4241,14745,4497,16793,401,12697,4497,137,12697,4241,401,401,16793,401,24985,4497,137,6289,4241,10385,2193,12433,401,6289,4497,137,16537,4241,16793,2449,16793,401,37273,4497,137,22681,4241,401,4497,12697,401,37273,4497,137,10521,4241,16793,2193,14745,401,2321,4497,137,16537,4241,47257,4497,10385,401,4241,4497],
  [137,4241,4241,401,6553,6553,401,4497,4497,137,273,4241,12315,2193,18841,401,35225,4497,137,4369,4241,33177,31129,12569,401,8601,4497,137,12697,4241,401,6553,18841,401,401,4497,137,102561,4241,10385,2193,18841,401,16793,4497,137,16537,4241,1177,29081,18841,401,10649,4497,137,22681,4241,401,6553,18841,401,22937,4497,137,22937,4241,41369,2193,18841,401,22937,4497,137,6289,4241,12433,6289,10385,401,4241,4497],
  [137,4241,8465,12433,6289,12433,37017,6289,4497,137,8337,8465,14489,2193,20633,39065,20633,4497,137,8337,8465,14489,32921,20633,39065,39065,4497,137,401,8465,8465,6553,12697,41113,6417,4497,137,14745,8465,10385,2193,529,41113,25369,4497,137,12569,8465,16537,32921,12314,41113,23321,4497,137,18713,8465,401,20633,8465,41113,69921,4497,137,80161,8465,16537,2193,160169,41113,4889,4497,137,12569,8465,16537,32921,10385,34969,4241,4497],
  [137,4241,8465,401,4497,12697,14745,16793,4497,137,273,8465,14745,2193,47521,14745,18713,4497,137,8465,8465,14745,4497,67105,14745,67105,4497,137,12697,8465,401,401,12697,14745,8337,4497,137,6289,8465,10385,2193,12433,37017,6289,4497,137,10521,8465,32921,2449,18969,14745,8337,4497,137,18713,8465,401,4497,12697,14745,31129,4497,137,10521,8465,16793,2193,27417,14745,2321,4497,137,28825,8465,47257,4497,10385,34969,4241,4497],
  [137,4241,8465,401,26777,8601,14745,16793,4497,137,273,8465,44193,2193,6553,14745,4497,4497,137,4369,8465,52385,26777,18713,14745,8601,4497,137,12697,8465,401,6553,10649,14745,16793,4497,137,18841,8465,10385,2193,10649,14745,16793,4497,137,12569,8465,28953,29081,10649,14745,10649,4497,137,18713,8465,401,20633,10649,14745,22937,4497,137,22937,8465,31129,2193,10649,14745,22937,4497,137,6289,8465,12433,6289,10385,34969,4241,4497],
  [137,4241,273,12433,6289,12433,14745,6289,2193,137,8337,273,14489,2193,39065,14745,20633,2193,137,8337,273,14489,16665,16665,14745,22937,2193,137,401,273,8465,6553,16665,14745,10521,2193,137,14745,273,10385,2193,16665,14745,109345,2193,137,27033,273,16537,6553,16665,14745,12697,2193,137,22809,273,401,6553,6417,14745,4369,2193,137,20761,273,16537,2193,529,14745,8465,2193,137,53537,273,16537,14617,10385,14745,4241,2193],
  [137,4241,273,401,4497,18713,14745,16793,2193,137,273,273,14745,2193,18713,14745,18713,2193,137,8465,273,14745,4497,18713,14745,47521,2193,137,12697,273,401,401,18713,14745,80289,2193,137,6289,273,10385,2193,12433,14745,6289,2193,137,53537,273,16793,2449,18713,14745,12697,2193,137,22809,273,401,4497,6417,14745,24857,2193,137,10521,273,16793,2193,10521,14745,2321,2193,137,28825,273,47257,4497,10385,14745,4241,2193],
  [137,4241,273,401,6553,18713,14745,16793,2193,137,273,273,52385,2193,18713,14745,29081,2193,137,4369,273,44193,6553,18713,14745,4497,2193,137,12697,273,401,6553,18713,14745,16793,2193,137,102689,273,10385,2193,18713,14745,16793,2193,137,53537,273,102817,6553,18713,14745,10649,2193,137,71969,273,401,6553,6417,14745,8337,2193,137,20633,273,39065,2193,14489,14745,8337,2193,137,6289,273,12433,6289,10385,14745,4241,2193]
]

private def w3Block7 : List (List ℕ) := [
  [137,4241,22681,12433,6289,12433,401,6289,4497,137,8337,26777,14489,2193,14489,401,8337,4497,137,8337,26777,14489,14489,14489,401,8337,4497,137,401,12697,8465,6553,49569,401,12697,4497,137,14745,29465,10385,2193,22681,401,44193,4497,137,8601,29465,16537,19617,49569,401,1177,4497,137,10649,12697,401,6553,49569,401,12697,4497,137,793,27417,16537,2193,49569,401,24985,4497,137,18841,27417,16537,18841,10385,401,4241,4497],
  [137,4241,22681,401,4497,37273,401,12697,4497,137,273,22809,14745,2193,24857,401,6417,4497,137,8465,18713,14745,4497,31129,401,12697,4497,137,12697,12697,401,401,41369,401,12697,4497,137,6289,24729,10385,2193,12433,401,6289,4497,137,74913,49569,16793,2449,60193,401,38049,4497,137,12697,12697,401,4497,12697,401,12697,4497,137,10521,82209,45337,2193,8465,401,2321,4497,137,28825,84129,47257,4497,10385,401,4241,4497],
  [137,4241,22681,401,6553,37273,401,10649,4497,137,273,76065,12315,2193,65953,401,22937,4497,137,4369,18713,1177,31129,12569,401,10649,4497,137,12697,12697,401,6553,6553,401,401,4497,137,27033,49569,10385,2193,22681,401,14745,4497,137,27033,90401,1177,27033,20761,401,8601,4497,137,12697,12697,401,6553,43425,401,10649,4497,137,22937,49569,41369,2193,41369,401,22937,4497,137,6289,24729,12433,6289,10385,401,4241,4497],
  [137,4241,16537,12433,6289,4241,37017,6289,4497,137,8337,16793,14489,2193,4241,16793,20633,4497,137,8337,10521,14489,32921,4241,16793,20889,4497,137,401,16793,8465,6553,4241,16793,14745,4497,137,14745,16793,10385,2193,4241,16793,37273,4497,137,27033,10521,16537,32921,4241,16793,33953,4497,137,10649,12697,401,20633,4241,16793,119201,4497,137,72097,14745,16537,2193,4241,16793,37273,4497,137,71841,10521,16537,32921,4241,34969,4241,4497],
  [137,4241,16537,401,4497,4241,47257,10385,4497,137,273,28825,14745,2193,4241,47257,10385,4497,137,8465,28825,34969,4497,4241,47257,10385,4497,137,12697,26777,401,401,4241,45209,8337,4497,137,6289,18585,10385,2193,4241,37017,6289,4497,137,10521,26777,32921,2449,4241,45209,8337,4497,137,84129,28825,401,4497,4241,47257,10385,4497,137,22681,28825,41113,2193,4241,47257,10385,4497,137,28825,28825,34969,4497,4241,34969,4241,4497],
  [137,4241,16537,401,26777,4241,16793,14745,4497,137,273,18841,47257,2193,4241,16793,35225,4497,137,4369,10521,47257,26777,4241,16793,10649,4497,137,12697,49569,401,6553,4241,16793,14745,4497,137,18841,18841,10385,2193,4241,16793,2449,4497,137,63905,10521,28953,27033,4241,16793,8601,4497,137,49569,90529,401,20633,4241,16793,20889,4497,137,22937,18841,31129,2193,4241,16793,22937,4497,137,6289,18585,12433,6289,4241,34969,4241,4497],
  [137,4241,24729,12433,6289,12433,43161,6289,2193,137,8337,10521,14489,2193,2321,16793,20633,2193,137,8337,10521,14489,6553,2321,16793,20889,2193,137,401,10521,8465,6553,2321,16793,14745,2193,137,14745,10521,10385,2193,2321,16793,52385,2193,137,27033,10521,16537,6553,2321,16793,12697,2193,137,10649,10521,401,6553,2321,41241,4369,2193,137,74017,10521,16537,2193,2321,37145,12569,2193,137,59553,22681,16537,6553,10385,41113,4241,2193],
  [137,4241,10521,401,4497,2321,16793,14745,2193,137,273,10521,14745,2193,2321,16793,10521,2193,137,8465,10521,14745,4497,2321,16793,27417,2193,137,12697,10521,401,401,2321,16793,14745,2193,137,6289,24729,10385,2193,12433,43161,6289,2193,137,68001,10521,16793,2449,2321,16793,12697,2193,137,82209,10521,401,4497,2321,45337,8465,2193,137,10521,10521,37145,2193,2321,37145,2321,2193,137,28825,22681,47257,4497,10385,41113,4241,2193],
  [137,4241,10521,401,6553,2321,16793,14745,2193,137,273,10521,102689,2193,2321,16793,27033,2193,137,4369,10521,104865,6553,2321,16793,10649,2193,137,12697,10521,401,6553,2321,16793,14745,2193,137,70049,10521,10385,2193,2321,16793,14745,2193,137,18841,10521,31129,6553,2321,16793,2449,2193,137,82081,26777,401,6553,2321,45209,8337,2193,137,20633,26777,39065,2193,2321,45209,8337,2193,137,6289,22681,12433,6289,10385,41113,4241,2193]
]

private def w3Block8 : List (List ℕ) := [
  [137,4241,12697,12433,6289,12433,401,6289,401,137,8337,12697,14489,2193,14489,401,8337,401,137,8337,12697,14489,14489,8337,401,8337,401,137,401,12697,8465,6553,24985,401,31129,401,137,14745,12697,10385,2193,127137,401,31129,401,137,20633,12697,16537,20633,8337,401,20633,401,137,10649,12697,401,6553,24985,401,29081,401,137,793,12697,16537,2193,49569,401,29081,401,137,18841,12697,16537,18841,8337,401,4241,401],
  [137,4241,12697,401,4497,24985,401,16793,401,137,273,12697,14745,2193,80289,401,18713,401,137,8465,12697,14745,4497,8337,401,12697,401,137,12697,12697,401,401,24985,401,24985,401,137,6289,12697,10385,2193,12433,401,6289,401,137,20633,12697,39065,2449,8337,401,20633,401,137,12697,12697,401,4497,12697,401,41369,401,137,10521,12697,16793,2193,14745,401,2321,401,137,26777,12697,45209,4497,8337,401,4241,401],
  [137,4241,12697,401,6553,24985,401,16793,401,137,273,12697,12315,2193,80289,401,41369,401,137,4369,12697,31001,12569,8337,401,6417,401,137,12697,12697,401,6553,24985,401,401,401,137,72097,12697,10385,2193,35225,401,16793,401,137,20633,12697,39065,20633,8337,401,20633,401,137,12697,12697,401,6553,6553,401,4497,401,137,20889,12697,39321,2193,39321,401,20889,401,137,6289,12697,12433,6289,8337,401,4241,401],
  [137,4241,16537,12433,6289,12433,37017,6289,2449,137,8337,57505,14489,2193,39065,16793,20633,2449,137,8337,10521,14489,32921,8337,32921,22937,2449,137,401,49569,8465,6553,71969,16793,86433,2449,137,14745,53665,10385,2193,12697,16793,43425,2449,137,20633,10521,16537,20633,8337,32921,20633,2449,137,10649,38049,401,20633,38049,16793,60193,2449,137,102817,14745,16537,2193,12697,16793,4889,2449,137,69793,10521,16537,32921,8337,32921,4241,2449],
  [137,4241,16537,401,4497,37273,16793,16793,2449,137,273,53537,14745,2193,12697,16793,18713,2449,137,8465,10521,14745,4497,8337,32921,18969,2449,137,12697,20633,401,401,20633,39065,8337,2449,137,6289,18585,10385,2193,12433,37017,6289,2449,137,20633,20633,32921,2449,8337,32921,8337,2449,137,49569,74913,401,4497,38049,16793,60193,2449,137,10521,68001,16793,2193,12697,16793,2321,2449,137,26777,10521,45209,4497,8337,32921,4241,2449],
  [137,4241,16537,401,26777,10649,16793,16793,2449,137,273,22937,141729,2193,10649,16793,41369,2449,137,4369,10521,106657,26777,8337,32921,32921,2449,137,12697,22937,401,6553,10649,16793,16793,2449,137,18841,22937,10385,2193,10649,16793,16793,2449,137,20633,10521,39065,20633,8337,32921,6417,2449,137,49569,20889,401,20633,8601,16793,22937,2449,137,18841,18841,31129,2193,6553,16793,4497,2449,137,6289,18585,12433,6289,8337,32921,4241,2449],
  [137,4241,6289,12433,6289,6289,10385,6289,2193,137,8337,6289,14489,2193,6289,10385,12433,2193,137,8337,6289,14489,18585,6289,10385,12433,2193,137,401,6289,8465,6553,6289,10385,12433,2193,137,14745,6289,10385,2193,6289,10385,12433,2193,137,18585,6289,16537,18585,6289,10385,12433,2193,137,24729,6289,401,24729,6289,10385,12433,2193,137,24729,6289,16537,2193,6289,10385,12433,2193,137,18585,6289,16537,18585,6289,10385,4241,2193],
  [137,4241,6289,401,4497,6289,10385,12433,2193,137,273,6289,14745,2193,6289,10385,12433,2193,137,8465,6289,37017,4497,6289,10385,12433,2193,137,12697,6289,401,401,6289,10385,12433,2193,137,6289,6289,10385,2193,6289,10385,6289,2193,137,18585,6289,37017,2449,6289,10385,12433,2193,137,24729,6289,401,4497,6289,10385,12433,2193,137,24729,6289,43161,2193,6289,10385,12433,2193,137,18585,6289,37017,4497,6289,10385,4241,2193],
  [137,4241,6289,401,30873,6289,10385,10385,2193,137,273,6289,49305,2193,6289,10385,10385,2193,137,4369,6289,34969,16537,6289,10385,10385,2193,137,28825,6289,401,28825,6289,10385,10385,2193,137,28825,6289,10385,2193,6289,10385,10385,2193,137,18585,6289,34969,16537,6289,10385,10385,2193,137,24729,6289,401,24729,6289,10385,8337,2193,137,20633,6289,39065,2193,6289,10385,8337,2193,137,6289,6289,12433,6289,6289,10385,4241,2193]
]



private theorem verify_all_729 :
    w2Chunks.length = 9 ∧ checkChunks checkOne2 0 w2Chunks = true := by
  decide

private theorem all_729_witnesses (tid : Fin 243) (seed : Fin 3) :
    ∃ code, checkOne2 (tid.val * 3 + seed.val) code = true := by
  have hlen : tid.val * 3 + seed.val < 81 * w2Chunks.length := by
    rw [verify_all_729.1]; have := tid.isLt; have := seed.isLt; omega
  obtain ⟨code, hcode⟩ := checkChunks_sound verify_all_729.2 (tid.val * 3 + seed.val) hlen
  exact ⟨code, by simpa using hcode⟩

/-- Every single `(tid, seed)` tile `σ^(8 + m)(seed)` of any of the 243 normalized 3-letter
2-uniform substitutions must mismatch `digit x hb` once `m` is sufficiently large (uniformly
over all 243 tables, all 3 seeds, all codings `τ : Fin 3 → Fin b`, and all `i ∈ [2^(8+m), C_i * 2^m]`). -/
theorem tile_243_mismatch {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (C_i : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ i : ℕ, 2 ^ (8 + m) ≤ i → i ≤ C_i * 2 ^ m →
      ∀ (tid : Fin 243) (seed : Fin 3) (τ : Fin 3 → Fin b),
        ∃ u < 2 ^ (8 + m),
          digit x hb (i + u) ≠ τ (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed (8 + m) u) := by
  have hsep := separated_of_smoothPartBound hb hbound
  obtain ⟨t_ov, ht_ov⟩ := overlap_no_match hsep (C_i + 256) 4 0
  let c1 : Fin 4 → ℤ := fun v => ([-1, 1, -1, 1] : List ℤ).getD v.val 0
  let c2 : Fin 7 → ℤ := fun v => ([-1, 0, 1, 0, -1, 0, 1] : List ℤ).getD v.val 0
  let c3 : Fin 7 → ℤ := fun v => ([1, 1, 0, -1, 0, 1, 1] : List ℤ).getD v.val 0
  obtain ⟨t_p1, ht_p1⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 3) c1 (by decide) (C_i + 256) 0
  obtain ⟨t_p2, ht_p2⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 6) c2 (by decide) (C_i + 256) 0
  obtain ⟨t_p3, ht_p3⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 6) c3 (by decide) (C_i + 256) 0
  obtain ⟨t_F, ht_F⟩ := certF_no_block_match hb hbound (C_i + 256)
  set Tmax := max (max t_ov t_F) (max t_p1 (max t_p2 t_p3))
  refine ⟨Tmax + 8, fun m hm i hi_lo hi_hi tid seed τ => ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨code, hcode⟩ := all_729_witnesses tid seed
  dsimp [checkOne2] at hcode
  have htid_div : (tid.val * 3 + seed.val) / 3 = tid.val := by have := seed.isLt; omega
  have hseed_mod : (tid.val * 3 + seed.val) % 3 = seed.val := by have := seed.isLt; omega
  rw [htid_div, hseed_mod] at hcode
  set d := (code / 8) % 16
  set param := (code / 8 / 16) % 16
  set pos := code / 8 / 16 / 16
  have h2m_ge : Tmax ≤ 2 ^ m := by
    have h1 : Tmax ≤ m := by omega
    have h2 : m ≤ 2 ^ m := (Nat.lt_pow_self (by decide : 1 < 2)).le
    omega
  split_ifs at hcode with hk0 hk1 hk2 hk3 hk4
  · -- kind = 0: overlap at shift param ∈ [1, 4]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hcode
    obtain ⟨⟨⟨⟨hd8, hp1⟩, hp4⟩, hpos_lt⟩, hov⟩ := hcode
    set m' := (8 - d) + m
    set t' := 2 ^ m'
    have hdm' : d + m' = 8 + m := by omega
    have ht'_ge : Tmax ≤ t' := h2m_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos_le : pos ≤ 256 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd8; omega
    have hi'_le : i + pos * t' ≤ (C_i + 256) * t' := by
      have hle1 : i ≤ C_i * t' := hi_hi.trans (Nat.mul_le_mul_left C_i (Nat.pow_le_pow_right (by decide) (by omega)))
      nlinarith
    apply ht_ov t' ((le_max_left t_ov t_F).trans ((le_max_left _ _).trans ht'_ge))
      param hp1 hp4 (i + pos * t') hi'_le
    intro r hr
    simp only [Nat.sub_zero] at hr
    set h := r / t'
    set u := r % t'
    have ht'_pos : 0 < t' := pow_pos (by decide) m'
    have hh : h < param + 1 := (Nat.div_lt_iff_lt_mul ht'_pos).mpr hr
    have hu : u < t' := Nat.mod_lt r ht'_pos
    have hru : r = h * t' + u := by
      have := Nat.div_add_mod r t'; rw [mul_comm] at this; exact this.symm
    have hu1 : pos * t' + r < 2 ^ (8 + m) := by
      rw [← hdm', pow_add]
      have h1 : pos + (param + 1) ≤ 2 ^ d := by omega
      have h2 : pos * t' + r < (pos + (param + 1)) * t' := by
        rw [add_mul]; omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
    have hu2 : pos * t' + param * t' + r < 2 ^ (8 + m) := by
      rw [← hdm', pow_add]
      have h1 : pos + param + (param + 1) ≤ 2 ^ d := by omega
      have h2 : pos * t' + param * t' + r < (pos + param + (param + 1)) * t' := by
        rw [add_mul, add_mul]; omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
    have h1 := hall (pos * t' + r) hu1
    have h2 := hall (pos * t' + param * t' + r) hu2
    rw [show i + pos * t' + r = i + (pos * t' + r) by omega, h1,
        show i + pos * t' + param * t' + r = i + (pos * t' + param * t' + r) by omega, h2]
    congr 1
    rw [← hdm']
    have ha1 : pos * t' + r = (pos + h) * t' + u := by rw [hru]; ring
    have ha2 : pos * t' + param * t' + r = (pos + param + h) * t' + u := by rw [hru]; ring
    rw [ha1, ha2, iterChar_inflate _ _ _ d m' (pos + h) u hu,
        iterChar_inflate _ _ _ d m' (pos + param + h) u hu]
    congr 1; ext; rw [iterChar_eq_iter2Nat, iterChar_eq_iter2Nat]; exact hov h hh
  · -- kind = 1: filter P₁ = [-1, 1, -1, 1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hd8, hpos_le_n⟩, hchk⟩ := hcode
    set m' := (8 - d) + m
    set t' := 2 ^ m'
    have hdm' : d + m' = 8 + m := by omega
    have ht'_ge : Tmax ≤ t' := h2m_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hchk' : checkPolyAux (fun u => (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed d u).val)
        [-1, 1, -1, 1] pos (isBij2Bool tid.val) = true := by
      simpa [iterChar_eq_iter2Nat] using hchk
    obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 2)
      (decodeTable2 tid) seed d m' pos [-1, 1, -1, 1] (isBij2Bool tid.val)
      (isBij2Bool_sound tid) hchk' τ (by decide)
    have hpos_le : pos ≤ 256 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd8; omega
    have hi'_le : i + pos * t' ≤ (C_i + 256) * t' := by
      have hle1 : i ≤ C_i * t' := hi_hi.trans (Nat.mul_le_mul_left C_i (Nat.pow_le_pow_right (by decide) (by omega)))
      nlinarith
    apply ht_p1 t' ((le_max_left t_p1 _).trans ((le_max_right _ _).trans ht'_ge))
      (i + pos * t') hi'_le K hKbd
    intro r hr
    simp only [Nat.sub_zero] at hr
    have hmatch_v : ∀ v : Fin 4,
        digit x hb (i + pos * t' + v.val * t' + r) =
          τ (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed (d + m') (pos * t' + v.val * t' + r)) := by
      intro v
      have hu : pos * t' + v.val * t' + r < 2 ^ (8 + m) := by
        rw [← hdm', pow_add]
        have hv3 : v.val ≤ 3 := Nat.le_of_lt_succ v.isLt
        have h1 : pos + v.val + 4 ≤ 2 ^ d := by omega
        have h2 : pos * t' + v.val * t' + r < (pos + v.val + 4) * t' := by
          rw [add_mul, add_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
      rw [show i + pos * t' + v.val * t' + r = i + (pos * t' + v.val * t' + r) by omega,
          hall _ hu, hdm']
    simp_rw [hmatch_v]
    exact hKsum r (by simpa [t'] using hr)
  · -- kind = 2: filter P₂ = [-1, 0, 1, 0, -1, 0, 1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hd8, hpos_le_n⟩, hchk⟩ := hcode
    set m' := (8 - d) + m
    set t' := 2 ^ m'
    have hdm' : d + m' = 8 + m := by omega
    have ht'_ge : Tmax ≤ t' := h2m_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hchk' : checkPolyAux (fun u => (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed d u).val)
        [-1, 0, 1, 0, -1, 0, 1] pos (isBij2Bool tid.val) = true := by
      simpa [iterChar_eq_iter2Nat] using hchk
    obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 2)
      (decodeTable2 tid) seed d m' pos [-1, 0, 1, 0, -1, 0, 1] (isBij2Bool tid.val)
      (isBij2Bool_sound tid) hchk' τ (by decide)
    have hpos_le : pos ≤ 256 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd8; omega
    have hi'_le : i + pos * t' ≤ (C_i + 256) * t' := by
      have hle1 : i ≤ C_i * t' := hi_hi.trans (Nat.mul_le_mul_left C_i (Nat.pow_le_pow_right (by decide) (by omega)))
      nlinarith
    apply ht_p2 t' ((le_max_left t_p2 t_p3).trans ((le_max_right t_p1 _).trans ((le_max_right _ _).trans ht'_ge)))
      (i + pos * t') hi'_le K hKbd
    intro r hr
    simp only [Nat.sub_zero] at hr
    have hmatch_v : ∀ v : Fin 7,
        digit x hb (i + pos * t' + v.val * t' + r) =
          τ (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed (d + m') (pos * t' + v.val * t' + r)) := by
      intro v
      have hu : pos * t' + v.val * t' + r < 2 ^ (8 + m) := by
        rw [← hdm', pow_add]
        have hv6 : v.val ≤ 6 := Nat.le_of_lt_succ v.isLt
        have h1 : pos + v.val + 7 ≤ 2 ^ d := by omega
        have h2 : pos * t' + v.val * t' + r < (pos + v.val + 7) * t' := by
          rw [add_mul, add_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
      rw [show i + pos * t' + v.val * t' + r = i + (pos * t' + v.val * t' + r) by omega,
          hall _ hu, hdm']
    simp_rw [hmatch_v]
    exact hKsum r (by simpa [t'] using hr)
  · -- kind = 3: filter P₃ = [1, 1, 0, -1, 0, 1, 1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hd8, hpos_le_n⟩, hchk⟩ := hcode
    set m' := (8 - d) + m
    set t' := 2 ^ m'
    have hdm' : d + m' = 8 + m := by omega
    have ht'_ge : Tmax ≤ t' := h2m_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hchk' : checkPolyAux (fun u => (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed d u).val)
        [1, 1, 0, -1, 0, 1, 1] pos (isBij2Bool tid.val) = true := by
      simpa [iterChar_eq_iter2Nat] using hchk
    obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 2)
      (decodeTable2 tid) seed d m' pos [1, 1, 0, -1, 0, 1, 1] (isBij2Bool tid.val)
      (isBij2Bool_sound tid) hchk' τ (by decide)
    have hpos_le : pos ≤ 256 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd8; omega
    have hi'_le : i + pos * t' ≤ (C_i + 256) * t' := by
      have hle1 : i ≤ C_i * t' := hi_hi.trans (Nat.mul_le_mul_left C_i (Nat.pow_le_pow_right (by decide) (by omega)))
      nlinarith
    apply ht_p3 t' ((le_max_right t_p2 t_p3).trans ((le_max_right t_p1 _).trans ((le_max_right _ _).trans ht'_ge)))
      (i + pos * t') hi'_le K hKbd
    intro r hr
    simp only [Nat.sub_zero] at hr
    have hmatch_v : ∀ v : Fin 7,
        digit x hb (i + pos * t' + v.val * t' + r) =
          τ (iterChar (by decide : 0 < 2) (decodeTable2 tid) seed (d + m') (pos * t' + v.val * t' + r)) := by
      intro v
      have hu : pos * t' + v.val * t' + r < 2 ^ (8 + m) := by
        rw [← hdm', pow_add]
        have hv6 : v.val ≤ 6 := Nat.le_of_lt_succ v.isLt
        have h1 : pos + v.val + 7 ≤ 2 ^ d := by omega
        have h2 : pos * t' + v.val * t' + r < (pos + v.val + 7) * t' := by
          rw [add_mul, add_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
      rw [show i + pos * t' + v.val * t' + r = i + (pos * t' + v.val * t' + r) by omega,
          hall _ hu, hdm']
    simp_rw [hmatch_v]
    exact hKsum r (by simpa [t'] using hr)
  · -- kind = 4: 46-letter quadratic certificate F up to perm3Fin param
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hcode
    obtain ⟨⟨⟨hd8, _hpar⟩, hpos_le_n⟩, hFmatch⟩ := hcode
    set m' := (8 - d) + m
    set t' := 2 ^ m'
    have hdm' : d + m' = 8 + m := by omega
    have ht'_ge : Tmax ≤ t' := h2m_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos_le : pos ≤ 256 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hd8; omega
    have hi'_lo : t' ≤ i + pos * t' := by
      have ht'_le : t' ≤ 2 ^ (8 + m) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hi'_le : i + pos * t' ≤ (C_i + 256) * t' := by
      have hle1 : i ≤ C_i * t' := hi_hi.trans (Nat.mul_le_mul_left C_i (Nat.pow_le_pow_right (by decide) (by omega)))
      nlinarith
    let blk : Fin 3 → Fin t' → Fin b := fun a r =>
      τ (iterChar (by decide : 0 < 2) (decodeTable2 tid) (perm3Fin param a) m' r.val)
    apply ht_F t' ((le_max_right t_ov t_F).trans ((le_max_left _ _).trans ht'_ge))
      (i + pos * t') hi'_lo hi'_le blk
    intro k r
    have hu : pos * t' + k.val * t' + r.val < 2 ^ (8 + m) := by
      rw [← hdm', pow_add]
      have h1 : pos + k.val + 1 ≤ 2 ^ d := by have := k.isLt; omega
      have h2 : pos * t' + k.val * t' + r.val < (pos + k.val + 1) * t' := by
        rw [add_mul, add_mul, one_mul]; have := r.isLt; omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t' h1)
    rw [show i + pos * t' + k.val * t' + r.val = i + (pos * t' + k.val * t' + r.val) by omega,
        hall _ hu, ← hdm',
        show pos * t' + k.val * t' + r.val = (pos + k.val) * t' + r.val by ring,
        iterChar_inflate _ _ _ d m' (pos + k.val) r.val r.isLt]
    dsimp [blk]
    congr 2; ext
    rw [iterChar_eq_iter2Nat]
    exact hFmatch k.val k.isLt

/-- **Complete 243/243 Three-Letter 2-Uniform Orbit-Closure Exclusion (`complete_243_uniform_hamming`,
Paper 1 Theorem 1.4).** For any real `x` obeying `SmoothPartBound x b` (`b ≥ 2`), the Hamming
distance from `digit x hb` grows superlogarithmically, uniformly over ALL 243 normalized
three-letter 2-uniform substitutions, ALL points `v` in their shift orbit closures, and ALL
letter-to-digit codings `τ : Fin 3 → Fin b`. -/
theorem complete_243_uniform_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (tid : Fin 243) (v : ℕ → Fin 3), InOrbitClosure (fixedWord2 tid) v →
        ∀ (τ : Fin 3 → Fin b),
          C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  let S_fam : Set (ℕ → Fin b) :=
    {u | ∃ (tid : Fin 243) (v : ℕ → Fin 3) (τ : Fin 3 → Fin b),
      InOrbitClosure (fixedWord2 tid) v ∧ u = fun n => τ (v n)}
  have hdyad : ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ S_fam,
      M ≤ hammingInterval (digit x hb) u N (2 * N) := by
    intro M hM
    -- Each window has length 512 * t (t = 2^m); pack M disjoint windows in [N, 2N)
    -- with 512 * M * t ≤ N < 1024 * M * t, so i < 2N < 2048 * M * t!
    obtain ⟨m₀, hm₀⟩ := tile_243_mismatch hb hbound (2048 * M)
    refine ⟨512 * M * 2 ^ m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨tid, v, τ, hv_oc, rfl⟩
    let Q := N / (512 * M)
    have hQ_ge : 2 ^ m₀ ≤ Q :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 512 * M)).mpr (by simpa [mul_comm] using hN)
    have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos (by decide) m₀) hQ_ge
    let m := Nat.log 2 Q
    have hm_ge : m₀ ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hQ_pos.ne').mpr hQ_ge
    have h2m_le : 2 ^ m ≤ Q := Nat.pow_log_le_self 2 hQ_pos.ne'
    have hQ_lt : Q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q
    set t := 2 ^ m
    have hwin_le : 512 * M * t ≤ N := by
      have h1 : 512 * M * t ≤ 512 * M * Q := Nat.mul_le_mul_left _ h2m_le
      have h2 : 512 * M * Q ≤ N := Nat.mul_div_le N (512 * M)
      exact h1.trans h2
    have hN_lt : N < 1024 * M * t := by
      have hdiv : N < (Q + 1) * (512 * M) := by
        dsimp [Q]; have := Nat.lt_div_mul_add (a := N) (b := 512 * M) (by omega); linarith
      have hQ1 : Q + 1 ≤ 2 * t := by rw [pow_succ] at hQ_lt; omega
      nlinarith
    -- M disjoint subwindows W_j = [N + j * (512 * t), N + (j + 1) * (512 * t)) inside [N, 2N)
    let A : Fin M → ℕ := fun j => N + j.val * (512 * t)
    let B : Fin M → ℕ := fun j => N + (j.val + 1) * (512 * t)
    have hhit : ∀ j : Fin M, 1 ≤ hammingInterval (digit x hb) (fun n => τ (v n)) (A j) (B j) := by
      intro j
      obtain ⟨i, seed, hi_ge, hi_le, htile⟩ :=
        orbitClosure_contains_tile (by decide : 0 < 3) (by decide : 2 ≤ 2)
          (decodeTable2 tid) (decodeTable2_zero tid) hv_oc 8 m (A j)
      have h256 : 2 ^ (8 + m) = 256 * t := by dsimp [t]; rw [pow_add]; norm_num
      have hi_lo : 2 ^ (8 + m) ≤ i := by
        have : 256 * t ≤ N := by nlinarith
        dsimp [A] at hi_ge; omega
      have hi_hi : i ≤ (2048 * M) * t := by
        have hjlt : j.val + 1 ≤ M := j.isLt
        dsimp [A] at hi_le
        rw [h256] at hi_le
        nlinarith
      obtain ⟨u, hu_lt, hne⟩ := hm₀ m hm_ge i hi_lo hi_hi tid seed τ
      rw [← htile u hu_lt] at hne
      apply hammingInterval_pos_of_ne _ _ (n := i + u)
      · omega
      · dsimp [A, B] at hi_le ⊢
        rw [h256] at hi_le hu_lt
        nlinarith
      · exact hne
    -- Sum hits across the M disjoint subwindows of [N, 2N)
    have hdisjF : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M))
        (fun j => (Finset.Ico (A j) (B j)).filter (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_Ico, A, B] at hy₁ hy₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;> nlinarith
    have hcard_le : ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n)) (A j) (B j) ≤
        hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := by
      dsimp only [hammingInterval]
      rw [← Finset.card_biUnion hdisjF]
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico, A, B] at hyj ⊢
      have hjlt : j.val + 1 ≤ M := j.isLt
      exact ⟨⟨by omega, by nlinarith⟩, hyj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n)) (A j) (B j) :=
          Finset.sum_le_sum fun j _ => hhit j
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := hcard_le
  intro C
  obtain ⟨N₁, hN₁⟩ := superlog_hamming_of_dyadic_hits (digit x hb) S_fam hdyad C
  exact ⟨N₁, fun N hN tid v hv τ => hN₁ N hN (fun n => τ (v n)) ⟨tid, v, τ, hv, rfl⟩⟩

/-! ## Section 4: 6,557/6,561 Three-Letter 3-Uniform (Including 72/72 Column-Bijective) Exclusion -/

def table3Nat (tid a c : ℕ) : ℕ :=
  if a == 0 then (if c == 0 then 0 else if c == 1 then tid % 3 else (tid / 3) % 3)
  else if a == 1 then (if c == 0 then (tid / 9) % 3 else if c == 1 then (tid / 27) % 3 else (tid / 81) % 3)
  else (if c == 0 then (tid / 243) % 3 else if c == 1 then (tid / 729) % 3 else (tid / 2187) % 3)

private theorem table3Nat_lt3 (tid a c : ℕ) : table3Nat tid a c < 3 := by
  dsimp [table3Nat]; split_ifs <;> omega

def decodeTable3 (tid : Fin 6561) (a : Fin 3) (c : Fin 3) : Fin 3 :=
  ⟨table3Nat tid.val a.val c.val, table3Nat_lt3 tid.val a.val c.val⟩

theorem decodeTable3_zero (tid : Fin 6561) : decodeTable3 tid 0 0 = 0 := by
  ext; rfl

def fixedWord3 (tid : Fin 6561) (n : ℕ) : Fin 3 :=
  fixedWord (by decide : 0 < 3) (by decide : 2 ≤ 3) (decodeTable3 tid) n

def iter3Nat (tid seed : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => seed
  | d + 1, idx => table3Nat tid (iter3Nat tid seed d (idx / 3)) (idx % 3)

private theorem iterChar_eq_iter3Nat (tid : Fin 6561) (seed : Fin 3) (d idx : ℕ) :
    (iterChar (by decide : 0 < 3) (decodeTable3 tid) seed d idx).val =
      iter3Nat tid.val seed.val d idx := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    dsimp [iterChar, iter3Nat, decodeTable3]
    rw [ih (idx / 3)]

def isBij3Bool (tid : ℕ) : Bool :=
  (List.range 3).all fun c =>
    table3Nat tid 0 c != table3Nat tid 1 c && table3Nat tid 0 c != table3Nat tid 2 c &&
    table3Nat tid 1 c != table3Nat tid 2 c

private theorem isBij3Bool_sound (tid : Fin 6561) (h : isBij3Bool tid.val = true) :
    ∀ col : Fin 3, Function.Bijective (fun a : Fin 3 => decodeTable3 tid a col) := by
  intro col
  refine (Finite.injective_iff_bijective).mp ?_
  intro a₁ a₂ heq
  have hv : table3Nat tid.val a₁.val col.val = table3Nat tid.val a₂.val col.val :=
    congrArg Fin.val heq
  dsimp [isBij3Bool] at h
  rw [List.all_eq_true] at h
  have hc := h col.val (List.mem_range.mpr col.isLt)
  simp only [Bool.and_eq_true, bne_iff_ne] at hc
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all

/-- The exact 4 open normalized 3-letter 3-uniform tables:
`(012,102,021)`, `(012,102,120)`, `(021,012,201)`, `(021,210,201)`. -/
def isOpen3Uniform (tid : ℕ) : Bool :=
  let t0 := (table3Nat tid 0 0, table3Nat tid 0 1, table3Nat tid 0 2)
  let t1 := (table3Nat tid 1 0, table3Nat tid 1 1, table3Nat tid 1 2)
  let t2 := (table3Nat tid 2 0, table3Nat tid 2 1, table3Nat tid 2 2)
  (t0 == (0, 1, 2) && t1 == (1, 0, 2) && (t2 == (0, 2, 1) || t2 == (1, 2, 0))) ||
  (t0 == (0, 2, 1) && (t1 == (0, 1, 2) || t1 == (2, 1, 0)) && t2 == (2, 0, 1))

def checkOne3 (tid code : ℕ) : Bool :=
  let kind := code % 8
  let r1 := code / 8
  let d := r1 % 16
  let r2 := r1 / 16
  let param := r2 % 16
  let pos := r2 / 16
  let n := 3 ^ d
  if kind == 0 then
    isOpen3Uniform tid && !isBij3Bool tid
  else if kind == 1 then
    d <= 5 && param >= 1 && param <= 12 && pos + 2 * param < n &&
      (List.range (param + 1)).all (fun h => iter3Nat tid 0 d (pos + h) == iter3Nat tid 0 d (pos + param + h))
  else if kind == 2 then
    d <= 5 && pos + 5 <= n && checkPolyAux (iter3Nat tid 0 d) [1, 1, 1] pos (isBij3Bool tid)
  else if kind == 3 then
    d <= 5 && pos + 19 <= n && checkPolyAux (iter3Nat tid 0 d) [-1, 0, 0, 1, 0, 0, -1, 0, 0, 1] pos (isBij3Bool tid)
  else false

private theorem verify_3_blk0 : w3Block0.length = 9 ∧ checkChunks checkOne3 0 w3Block0 = true := by decide
private theorem verify_3_blk1 : w3Block1.length = 9 ∧ checkChunks checkOne3 729 w3Block1 = true := by decide
private theorem verify_3_blk2 : w3Block2.length = 9 ∧ checkChunks checkOne3 1458 w3Block2 = true := by decide
private theorem verify_3_blk3 : w3Block3.length = 9 ∧ checkChunks checkOne3 2187 w3Block3 = true := by decide
private theorem verify_3_blk4 : w3Block4.length = 9 ∧ checkChunks checkOne3 2916 w3Block4 = true := by decide
private theorem verify_3_blk5 : w3Block5.length = 9 ∧ checkChunks checkOne3 3645 w3Block5 = true := by decide
private theorem verify_3_blk6 : w3Block6.length = 9 ∧ checkChunks checkOne3 4374 w3Block6 = true := by decide
private theorem verify_3_blk7 : w3Block7.length = 9 ∧ checkChunks checkOne3 5103 w3Block7 = true := by decide
private theorem verify_3_blk8 : w3Block8.length = 9 ∧ checkChunks checkOne3 5832 w3Block8 = true := by decide

private theorem all_6561_checked (tid : Fin 6561) :
    ∃ code, checkOne3 tid.val code = true := by
  have hlt := tid.isLt
  by_cases h0 : tid.val < 729
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk0.2 tid.val (by rw [verify_3_blk0.1]; omega)
    exact ⟨c, by simpa using hc⟩
  by_cases h1 : tid.val < 1458
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk1.2 (tid.val - 729) (by rw [verify_3_blk1.1]; omega)
    exact ⟨c, by rwa [show 729 + (tid.val - 729) = tid.val by omega] at hc⟩
  by_cases h2 : tid.val < 2187
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk2.2 (tid.val - 1458) (by rw [verify_3_blk2.1]; omega)
    exact ⟨c, by rwa [show 1458 + (tid.val - 1458) = tid.val by omega] at hc⟩
  by_cases h3 : tid.val < 2916
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk3.2 (tid.val - 2187) (by rw [verify_3_blk3.1]; omega)
    exact ⟨c, by rwa [show 2187 + (tid.val - 2187) = tid.val by omega] at hc⟩
  by_cases h4 : tid.val < 3645
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk4.2 (tid.val - 2916) (by rw [verify_3_blk4.1]; omega)
    exact ⟨c, by rwa [show 2916 + (tid.val - 2916) = tid.val by omega] at hc⟩
  by_cases h5 : tid.val < 4374
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk5.2 (tid.val - 3645) (by rw [verify_3_blk5.1]; omega)
    exact ⟨c, by rwa [show 3645 + (tid.val - 3645) = tid.val by omega] at hc⟩
  by_cases h6 : tid.val < 5103
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk6.2 (tid.val - 4374) (by rw [verify_3_blk6.1]; omega)
    exact ⟨c, by rwa [show 4374 + (tid.val - 4374) = tid.val by omega] at hc⟩
  by_cases h7 : tid.val < 5832
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk7.2 (tid.val - 5103) (by rw [verify_3_blk7.1]; omega)
    exact ⟨c, by rwa [show 5103 + (tid.val - 5103) = tid.val by omega] at hc⟩
  · obtain ⟨c, hc⟩ := checkChunks_sound verify_3_blk8.2 (tid.val - 5832) (by rw [verify_3_blk8.1]; omega)
    exact ⟨c, by rwa [show 5832 + (tid.val - 5832) = tid.val by omega] at hc⟩

private def checkOpenChunk (base : ℕ) : Bool :=
  (List.range 9).all fun i =>
    (List.range 81).all fun k =>
      let tid := base + 81 * i + k
      isOpen3Uniform tid == (tid == 1879 || tid == 2723 || tid == 2867 || tid == 3823)

private theorem isOpen3Uniform_iff (tid : Fin 6561) :
    isOpen3Uniform tid.val = true ↔
      tid.val = 1879 ∨ tid.val = 2723 ∨ tid.val = 2867 ∨ tid.val = 3823 := by
  have hc0 : checkOpenChunk 0 = true := by decide
  have hc1 : checkOpenChunk 729 = true := by decide
  have hc2 : checkOpenChunk 1458 = true := by decide
  have hc3 : checkOpenChunk 2187 = true := by decide
  have hc4 : checkOpenChunk 2916 = true := by decide
  have hc5 : checkOpenChunk 3645 = true := by decide
  have hc6 : checkOpenChunk 4374 = true := by decide
  have hc7 : checkOpenChunk 5103 = true := by decide
  have hc8 : checkOpenChunk 5832 = true := by decide
  have huse : ∀ base : ℕ, checkOpenChunk base = true → base ≤ tid.val → tid.val < base + 729 →
      isOpen3Uniform tid.val =
        (tid.val == 1879 || tid.val == 2723 || tid.val == 2867 || tid.val == 3823) := by
    intro base hc hlo hhi
    dsimp [checkOpenChunk] at hc
    rw [List.all_eq_true] at hc
    set q := (tid.val - base) / 81
    set r := (tid.val - base) % 81
    have hq : q < 9 := by omega
    have hr : r < 81 := by omega
    have h1 := hc q (List.mem_range.mpr hq)
    rw [List.all_eq_true] at h1
    have h2 := h1 r (List.mem_range.mpr hr)
    simp only [beq_iff_eq] at h2
    have hqr : base + 81 * q + r = tid.val := by
      have := Nat.div_add_mod (tid.val - base) 81; omega
    rwa [hqr] at h2
  have hbeq : isOpen3Uniform tid.val =
      (tid.val == 1879 || tid.val == 2723 || tid.val == 2867 || tid.val == 3823) := by
    have hlt := tid.isLt
    by_cases h0 : tid.val < 729
    · exact huse 0 hc0 (by omega) (by omega)
    by_cases h1 : tid.val < 1458
    · exact huse 729 hc1 (by omega) (by omega)
    by_cases h2 : tid.val < 2187
    · exact huse 1458 hc2 (by omega) (by omega)
    by_cases h3 : tid.val < 2916
    · exact huse 2187 hc3 (by omega) (by omega)
    by_cases h4 : tid.val < 3645
    · exact huse 2916 hc4 (by omega) (by omega)
    by_cases h5 : tid.val < 4374
    · exact huse 3645 hc5 (by omega) (by omega)
    by_cases h6 : tid.val < 5103
    · exact huse 4374 hc6 (by omega) (by omega)
    by_cases h7 : tid.val < 5832
    · exact huse 5103 hc7 (by omega) (by omega)
    · exact huse 5832 hc8 (by omega) (by omega)
  rw [hbeq]
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

private theorem countP_range_mul (p : ℕ → Bool) (step : ℕ) :
    ∀ m base : ℕ, ((List.range (m * step)).map (base + ·)).countP p =
      ((List.range m).map (fun i => ((List.range step).map (base + i * step + ·)).countP p)).sum := by
  intro m
  induction m with
  | zero => intro base; simp
  | succ m ih =>
    intro base
    rw [Nat.succ_mul, List.range_add, List.map_append, List.countP_append, ih base,
        List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, List.map_map]
    congr 2
    ext x
    simp [Function.comp_def, Nat.add_assoc]

/-- Exact count of open 3-uniform tables is 4 (so 6,557/6,561 are certified), and **all 72/72**
column-bijective 3-uniform tables are non-open (certified). -/
theorem threeUniform_counts_and_bijective :
    ((Finset.univ : Finset (Fin 6561)).filter (fun tid => isOpen3Uniform tid.val = true)).card = 4 ∧
    ((Finset.univ : Finset (Fin 6561)).filter (fun tid => isBij3Bool tid.val = true)).card = 72 ∧
    (∀ tid : Fin 6561, isBij3Bool tid.val = true → isOpen3Uniform tid.val = false) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Check exact 4 open IDs: 1879, 2723, 2867, 3823
    have hset : (Finset.univ : Finset (Fin 6561)).filter (fun tid => isOpen3Uniform tid.val = true) =
        {⟨1879, by decide⟩, ⟨2723, by decide⟩, ⟨2867, by decide⟩, ⟨3823, by decide⟩} := by
      ext tid
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      exact isOpen3Uniform_iff tid
    rw [hset]; decide
  · -- Bijective 3-uniform tables: 9 blocks of 729 = 9 × (9 × 81), each block has count 8 ⇒ 72
    have hbij_count : (List.range 6561).countP isBij3Bool = 72 := by
      have hsplit : ∀ a b : ℕ, (List.range (a + b)).countP isBij3Bool =
          (List.range a).countP isBij3Bool + ((List.range b).map (a + ·)).countP isBij3Bool := by
        intro a b; rw [List.range_add, List.countP_append]
      have h729 : ∀ base : ℕ, ((List.range 729).map (base + ·)).countP isBij3Bool =
          ((List.range 9).map fun i => ((List.range 81).map (base + i * 81 + ·)).countP isBij3Bool).sum :=
        fun base => countP_range_mul isBij3Bool 81 9 base
      have hb0 : ((List.range 729).map (0 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb1 : ((List.range 729).map (729 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb2 : ((List.range 729).map (1458 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb3 : ((List.range 729).map (2187 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb4 : ((List.range 729).map (2916 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb5 : ((List.range 729).map (3645 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb6 : ((List.range 729).map (4374 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb7 : ((List.range 729).map (5103 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have hb8 : ((List.range 729).map (5832 + ·)).countP isBij3Bool = 8 := by rw [h729]; decide
      have h0' : (List.range 729).countP isBij3Bool = 8 := by simpa using hb0
      have h1' : (List.range 1458).countP isBij3Bool = 16 := by
        rw [show (1458 : ℕ) = 729 + 729 by rfl, hsplit, h0', hb1]
      have h2' : (List.range 2187).countP isBij3Bool = 24 := by
        rw [show (2187 : ℕ) = 1458 + 729 by rfl, hsplit, h1', hb2]
      have h3' : (List.range 2916).countP isBij3Bool = 32 := by
        rw [show (2916 : ℕ) = 2187 + 729 by rfl, hsplit, h2', hb3]
      have h4' : (List.range 3645).countP isBij3Bool = 40 := by
        rw [show (3645 : ℕ) = 2916 + 729 by rfl, hsplit, h3', hb4]
      have h5' : (List.range 4374).countP isBij3Bool = 48 := by
        rw [show (4374 : ℕ) = 3645 + 729 by rfl, hsplit, h4', hb5]
      have h6' : (List.range 5103).countP isBij3Bool = 56 := by
        rw [show (5103 : ℕ) = 4374 + 729 by rfl, hsplit, h5', hb6]
      have h7' : (List.range 5832).countP isBij3Bool = 64 := by
        rw [show (5832 : ℕ) = 5103 + 729 by rfl, hsplit, h6', hb7]
      rw [show (6561 : ℕ) = 5832 + 729 by rfl, hsplit, h7', hb8]
    rw [← hbij_count]
    rw [List.countP_eq_length_filter]
    have hcard_eq : ((Finset.univ : Finset (Fin 6561)).filter (fun tid => isBij3Bool tid.val = true)).card =
        ((Finset.range 6561).filter (fun n => isBij3Bool n = true)).card := by
      refine Finset.card_bij (fun tid _ => tid.val) ?_ ?_ ?_
      · intro tid htid; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at htid ⊢
        exact ⟨tid.isLt, htid⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hn ⊢
        exact ⟨⟨n, hn.1⟩, hn.2, rfl⟩
    rw [hcard_eq]
    have hnd : ((List.range 6561).filter isBij3Bool).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    apply congrArg Finset.card
    ext n
    simp [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_range]
  · intro tid hbij
    by_contra hopen
    have hop : isOpen3Uniform tid.val = true := by cases h : isOpen3Uniform tid.val <;> simp_all
    have hv := (isOpen3Uniform_iff tid).mp hop
    rcases hv with h' | h' | h' | h'
    · rw [h'] at hbij; exact absurd hbij (by decide)
    · rw [h'] at hbij; exact absurd hbij (by decide)
    · rw [h'] at hbij; exact absurd hbij (by decide)
    · rw [h'] at hbij; exact absurd hbij (by decide)

/-- **6,557/6,561 Three-Letter 3-Uniform Fixed-Point Eventual-Agreement Exclusion
(`threeUniform_6557_exclusion`, including all 72/72 column-bijective tables).**
For every non-open normalized 3-letter 3-uniform table `tid` and every coding `τ : Fin 3 → Fin b`,
`digit x hb` differs from `τ ∘ fixedWord3 tid` infinitely often. -/
theorem threeUniform_6557_exclusion {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b)
    (tid : Fin 6561) (hcert : isOpen3Uniform tid.val = false)
    (τ : Fin 3 → Fin b) (M₀ : ℕ) :
    ∃ n ≥ M₀, digit x hb n ≠ τ (fixedWord3 tid n) := by
  by_contra hall
  push Not at hall
  obtain ⟨code, hcode⟩ := all_6561_checked tid
  dsimp [checkOne3] at hcode
  set d := (code / 8) % 16
  set param := (code / 8 / 16) % 16
  set pos := code / 8 / 16 / 16
  have hsep := separated_of_smoothPartBound hb hbound
  split_ifs at hcode with hk0 hk1 hk2 hk3
  · simp only [hcert, Bool.false_and] at hcode
    exact Bool.false_ne_true hcode
  · -- Overlap at shift param ∈ [1, 12], depth d ≤ 5 (pos < 243)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hcode
    obtain ⟨⟨⟨⟨hd5, hp1⟩, hp12⟩, hpos_lt⟩, hov⟩ := hcode
    obtain ⟨t₀, ht₀⟩ := overlap_no_match hsep 245 12 M₀
    let m := max t₀ (M₀ + 2)
    set t := 3 ^ m
    have ht_ge : t₀ ≤ t := by
      have h1 : t₀ ≤ m := le_max_left _ _
      have h2 : m ≤ 3 ^ m := (Nat.lt_pow_self (by decide : 1 < 3)).le
      omega
    have ht_M₀ : M₀ ≤ t := by
      have h1 : M₀ ≤ m := by omega
      have h2 : m ≤ 3 ^ m := (Nat.lt_pow_self (by decide : 1 < 3)).le
      omega
    have hpos_le : pos ≤ 243 := by
      have : 3 ^ d ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hd5; omega
    have hi_le : pos * t + M₀ ≤ 245 * t := by nlinarith
    apply ht₀ t ht_ge param hp1 hp12 (pos * t + M₀) hi_le
    intro r hr
    set u := M₀ + r
    have hu_lt : u < (param + 1) * t := by omega
    have htpos : 0 < t := pow_pos (by decide) m
    set h := u / t
    set rem := u % t
    have hh : h < param + 1 := (Nat.div_lt_iff_lt_mul htpos).mpr hu_lt
    have hrem : rem < t := Nat.mod_lt u htpos
    have hureq : u = h * t + rem := by
      have := Nat.div_add_mod u t; rw [mul_comm] at this; exact this.symm
    have hge1 : M₀ ≤ pos * t + M₀ + r := by omega
    have hge2 : M₀ ≤ pos * t + M₀ + param * t + r := by omega
    rw [hall _ hge1, hall _ hge2]
    congr 1
    have hlt1 : pos * t + M₀ + r < 3 ^ (d + m) := by
      rw [pow_add]
      have h1 : pos + (param + 1) ≤ 3 ^ d := by omega
      have h2 : pos * t + M₀ + r < (pos + (param + 1)) * t := by
        rw [add_mul]; omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t h1)
    have hlt2 : pos * t + M₀ + param * t + r < 3 ^ (d + m) := by
      rw [pow_add]
      have h1 : pos + param + (param + 1) ≤ 3 ^ d := by omega
      have h2 : pos * t + M₀ + param * t + r < (pos + param + (param + 1)) * t := by
        rw [add_mul, add_mul]; omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t h1)
    dsimp [fixedWord3]
    rw [fixedWord_eq_iterChar (by decide : 0 < 3) (by decide : 2 ≤ 3) (decodeTable3 tid) (decodeTable3_zero tid) hlt1,
        fixedWord_eq_iterChar (by decide : 0 < 3) (by decide : 2 ≤ 3) (decodeTable3 tid) (decodeTable3_zero tid) hlt2]
    have ha1 : pos * t + M₀ + r = (pos + h) * t + rem := by
      have : M₀ + r = u := rfl; rw [add_assoc, this, hureq]; ring
    have ha2 : pos * t + M₀ + param * t + r = (pos + param + h) * t + rem := by
      have : M₀ + r = u := rfl; rw [show pos * t + M₀ + param * t + r = pos * t + param * t + (M₀ + r) by omega,
        this, hureq]; ring
    rw [ha1, ha2, iterChar_inflate _ _ _ d m (pos + h) rem hrem,
        iterChar_inflate _ _ _ d m (pos + param + h) rem hrem]
    congr 1; ext; rw [iterChar_eq_iter3Nat, iterChar_eq_iter3Nat]; exact hov h hh
  · -- Filter [1, 1, 1] (g = 2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hd5, hpos_le_n⟩, hchk⟩ := hcode
    let cP : Fin 3 → ℤ := fun v => ([1, 1, 1] : List ℤ).getD v.val 0
    obtain ⟨t₀, ht₀⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 2) cP (by decide) 245 M₀
    let m := max t₀ (M₀ + 2)
    set t := 3 ^ m
    have ht_ge : t₀ ≤ t := le_trans (le_max_left _ _) (Nat.lt_pow_self (by decide : 1 < 3)).le
    have ht_M₀ : M₀ ≤ t := le_trans (by omega : M₀ ≤ m) (Nat.lt_pow_self (by decide : 1 < 3)).le
    have hchk' : checkPolyAux (fun u => (iterChar (by decide : 0 < 3) (decodeTable3 tid) 0 d u).val)
        [1, 1, 1] pos (isBij3Bool tid.val) = true := by
      simpa [iterChar_eq_iter3Nat] using hchk
    obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 3)
      (decodeTable3 tid) 0 d m pos [1, 1, 1] (isBij3Bool tid.val)
      (isBij3Bool_sound tid) hchk' τ (by decide)
    have hpos_le : pos ≤ 243 := by have : 3 ^ d ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hd5; omega
    apply ht₀ t ht_ge (pos * t + M₀) (by nlinarith) K hKbd
    intro r hr
    have hMr : M₀ + r < 3 * t := by omega
    have hmatch_v : ∀ v : Fin 3,
        digit x hb (pos * t + M₀ + v.val * t + r) =
          τ (iterChar (by decide : 0 < 3) (decodeTable3 tid) 0 (d + m) (pos * t + v.val * t + (M₀ + r))) := by
      intro v
      have hge : M₀ ≤ pos * t + M₀ + v.val * t + r := by omega
      rw [hall _ hge]
      congr 1
      have hlt : pos * t + M₀ + v.val * t + r < 3 ^ (d + m) := by
        rw [pow_add]
        have hv2 : v.val ≤ 2 := Nat.le_of_lt_succ v.isLt
        have h1 : pos + v.val + 3 ≤ 3 ^ d := by omega
        have h2 : pos * t + M₀ + v.val * t + r < (pos + v.val + 3) * t := by
          rw [add_mul, add_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t h1)
      dsimp [fixedWord3]
      rw [fixedWord_eq_iterChar (by decide : 0 < 3) (by decide : 2 ≤ 3) (decodeTable3 tid) (decodeTable3_zero tid) hlt]
      congr 1; omega
    simp_rw [hmatch_v]
    exact hKsum (M₀ + r) (by simpa [t] using hMr)
  · -- Filter [-1, 0, 0, 1, 0, 0, -1, 0, 0, 1] (g = 9)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hd5, hpos_le_n⟩, hchk⟩ := hcode
    let cP : Fin 10 → ℤ := fun v => ([-1, 0, 0, 1, 0, 0, -1, 0, 0, 1] : List ℤ).getD v.val 0
    obtain ⟨t₀, ht₀⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 9) cP (by decide) 245 M₀
    let m := max t₀ (M₀ + 2)
    set t := 3 ^ m
    have ht_ge : t₀ ≤ t := le_trans (le_max_left _ _) (Nat.lt_pow_self (by decide : 1 < 3)).le
    have ht_M₀ : M₀ ≤ t := le_trans (by omega : M₀ ≤ m) (Nat.lt_pow_self (by decide : 1 < 3)).le
    have hchk' : checkPolyAux (fun u => (iterChar (by decide : 0 < 3) (decodeTable3 tid) 0 d u).val)
        [-1, 0, 0, 1, 0, 0, -1, 0, 0, 1] pos (isBij3Bool tid.val) = true := by
      simpa [iterChar_eq_iter3Nat] using hchk
    obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 3)
      (decodeTable3 tid) 0 d m pos [-1, 0, 0, 1, 0, 0, -1, 0, 0, 1] (isBij3Bool tid.val)
      (isBij3Bool_sound tid) hchk' τ (by decide)
    have hpos_le : pos ≤ 243 := by have : 3 ^ d ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hd5; omega
    apply ht₀ t ht_ge (pos * t + M₀) (by nlinarith) K hKbd
    intro r hr
    have hMr : M₀ + r < 10 * t := by omega
    have hmatch_v : ∀ v : Fin 10,
        digit x hb (pos * t + M₀ + v.val * t + r) =
          τ (iterChar (by decide : 0 < 3) (decodeTable3 tid) 0 (d + m) (pos * t + v.val * t + (M₀ + r))) := by
      intro v
      have hge : M₀ ≤ pos * t + M₀ + v.val * t + r := by omega
      rw [hall _ hge]
      congr 1
      have hlt : pos * t + M₀ + v.val * t + r < 3 ^ (d + m) := by
        rw [pow_add]
        have hv9 : v.val ≤ 9 := Nat.le_of_lt_succ v.isLt
        have h1 : pos + v.val + 10 ≤ 3 ^ d := by omega
        have h2 : pos * t + M₀ + v.val * t + r < (pos + v.val + 10) * t := by
          rw [add_mul, add_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right t h1)
      dsimp [fixedWord3]
      rw [fixedWord_eq_iterChar (by decide : 0 < 3) (by decide : 2 ≤ 3) (decodeTable3 tid) (decodeTable3_zero tid) hlt]
      congr 1; omega
    simp_rw [hmatch_v]
    exact hKsum (M₀ + r) (by simpa [t] using hMr)

/-- All 72/72 column-bijective three-letter 3-uniform substitutions are excluded. -/
theorem threeUniform_all_bijective_exclusion {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b)
    (tid : Fin 6561) (hbij : isBij3Bool tid.val = true)
    (τ : Fin 3 → Fin b) (M₀ : ℕ) :
    ∃ n ≥ M₀, digit x hb n ≠ τ (fixedWord3 tid n) :=
  threeUniform_6557_exclusion hb hbound tid (threeUniform_counts_and_bijective.2.2 tid hbij) τ M₀


/-! ## Section 5: Named Substitution Families (Leech, Generalized PTM, Periodic Sinks / Baum–Sweet, Binary Chacon, Tribonacci) -/

/-! ### 5.1 Leech 13-Uniform Square-Free Substitution -/

/-- The 13-letter shift profile `0121021201210` of Leech's square-free 13-uniform morphism. -/
def leechShifts : Fin 13 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 1 | ⟨12, _⟩ => 0

/-- Leech's 13-uniform substitution `σ(a)_c = (a + leechShifts c) mod 3`. -/
def leechTable (a : Fin 3) (c : Fin 13) : Fin 3 :=
  ⟨(a.val + (leechShifts c).val) % 3, Nat.mod_lt _ (by decide)⟩

theorem leechTable_zero : leechTable 0 0 = 0 := by decide

theorem leechTable_bijective :
    ∀ col : Fin 13, Function.Bijective (fun a : Fin 3 => leechTable a col) := by
  intro col
  refine ⟨fun a₁ a₂ h => ?_, fun b => ?_⟩
  · fin_cases col <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all [leechTable, leechShifts]
  · refine ⟨⟨(b.val + 3 - (leechShifts col).val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    fin_cases col <;> fin_cases b <;> decide

/-- The fixed point of Leech's 13-uniform morphism starting at `0`. -/
def leechWord (n : ℕ) : Fin 3 :=
  fixedWord (by decide : 0 < 3) (by decide : 2 ≤ 13) leechTable n

theorem leech_poly_witness :
    ∀ seed : Fin 3,
      checkPolyAux (fun u => (iterChar (by decide : 0 < 13) leechTable seed 1 u).val)
        [1, 1, 1] 2 true = true := by
  decide

/-- **Leech 13-uniform orbit-closure exclusion (`leech_uniform_hamming`).**
Uniformly over every orbit-closure point `v` of `leechWord` and every coding `τ : Fin 3 → Fin b`,
the Hamming distance between `digit x hb` and `τ ∘ v` grows superlogarithmically. -/
theorem leech_uniform_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (v : ℕ → Fin 3), InOrbitClosure leechWord v →
      ∀ (τ : Fin 3 → Fin b),
        C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  let S : Set (ℕ → Fin b) :=
    { u | ∃ (v : ℕ → Fin 3) (τ : Fin 3 → Fin b), InOrbitClosure leechWord v ∧ u = fun n => τ (v n) }
  have hmain := superlog_hamming_of_dyadic_hits (digit x hb) S (by
    intro M hM
    let cP : Fin 3 → ℤ := fun v => ([1, 1, 1] : List ℤ).getD v.val 0
    obtain ⟨t₀, ht₀⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 2) cP (by decide) (676 * M + 2) 0
    let m₀ := max t₀ 1
    refine ⟨26 * M * 13 ^ m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨v, τ, hv, rfl⟩
    let Q := N / (26 * M)
    have hQ_ge : 13 ^ m₀ ≤ Q := by
      dsimp [Q]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 26 * M)).mpr (by simpa [mul_comm] using hN)
    have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos (by decide) m₀) hQ_ge
    let m := Nat.log 13 Q
    have hm_ge : m₀ ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 13) hQ_pos.ne').mpr hQ_ge
    have h13m_le : 13 ^ m ≤ Q := Nat.pow_log_le_self 13 hQ_pos.ne'
    have hQ_lt : Q < 13 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 13) Q
    set t := 13 ^ m
    have ht_ge : t₀ ≤ t := by
      have h1 : t₀ ≤ m := le_trans (le_max_left _ _) hm_ge
      have h2 : m ≤ 13 ^ m := (Nat.lt_pow_self (by decide : 1 < 13)).le
      omega
    have hM26 : M * (26 * t) ≤ N := by
      have h1 : 26 * M * t ≤ 26 * M * Q := Nat.mul_le_mul_left _ h13m_le
      have h2 : 26 * M * Q ≤ N := Nat.mul_div_le N (26 * M)
      linarith
    have hN_lt : N < 338 * M * t := by
      have hdiv : N < (Q + 1) * (26 * M) := by
        dsimp [Q]
        have := Nat.lt_div_mul_add (a := N) (b := 26 * M) (by omega)
        linarith
      have h1 : Q + 1 ≤ 13 * t := by simpa [t, pow_succ, mul_comm] using hQ_lt
      have h2 : (Q + 1) * (26 * M) ≤ (13 * t) * (26 * M) := Nat.mul_le_mul_right _ h1
      linarith
    have hhit : ∀ j : Fin M,
        1 ≤ hammingInterval (digit x hb) (fun n => τ (v n))
              (N + j.val * (26 * t)) (N + (j.val + 1) * (26 * t)) := by
      intro j
      have htile := orbitClosure_contains_tile (by decide : 0 < 3) (by decide : 2 ≤ 13)
        leechTable leechTable_zero hv 1 m (N + j.val * (26 * t))
      have h13pow : 13 ^ (1 + m) = 13 * t := by dsimp [t]; rw [pow_add, pow_one]
      rw [h13pow] at htile
      rcases htile with ⟨pos, seed, hpos_lo, hpos_hi, hseg⟩
      by_contra hzero
      have heq_sub : ∀ n, N + j.val * (26 * t) ≤ n → n < N + (j.val + 1) * (26 * t) →
          digit x hb n = τ (v n) := by
        intro n hlo hhi
        by_contra hne
        exact hzero (hammingInterval_pos_of_ne (digit x hb) (fun k => τ (v k)) hlo hhi hne)
      obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 13)
        leechTable seed 1 m 2 [1, 1, 1] true (fun _ => leechTable_bijective)
        (leech_poly_witness seed) τ (by decide)
      have hj1 : (j.val + 1) * (26 * t) = j.val * (26 * t) + 26 * t := by ring
      have hi_le : pos + 2 * t ≤ (676 * M + 2) * t := by
        have hjlt : j.val + 1 ≤ M := j.isLt
        have hpos_le : pos + 13 * t ≤ 2 * N := by
          have : N + (j.val + 1) * (26 * t) ≤ 2 * N := by nlinarith
          omega
        nlinarith
      apply ht₀ t ht_ge (pos + 2 * t) hi_le K hKbd
      intro r hr
      have hr' : r < 3 * t := by simpa using hr
      have hmatch_v : ∀ idx : Fin 3,
          digit x hb (pos + 2 * t + idx.val * t + r) =
            τ (iterChar (by decide : 0 < 13) leechTable seed (1 + m) (2 * t + idx.val * t + r)) := by
        intro idx
        have hu_lt : 2 * t + idx.val * t + r < 13 * t := by
          have : idx.val ≤ 2 := Nat.le_of_lt_succ idx.isLt
          nlinarith
        have hlo : N + j.val * (26 * t) ≤ pos + 2 * t + idx.val * t + r := by omega
        have hhi : pos + 2 * t + idx.val * t + r < N + (j.val + 1) * (26 * t) := by omega
        rw [heq_sub _ hlo hhi, show pos + 2 * t + idx.val * t + r = pos + (2 * t + idx.val * t + r) by omega,
            hseg _ hu_lt]
      simp_rw [hmatch_v]
      exact hKsum r (by simpa [t] using hr')
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun j => (Finset.Ico (N + j.val * (26 * t)) (N + (j.val + 1) * (26 * t))).filter
          (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_Ico] at hz₁ hz₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * (26 * t) ≤ j₂.val * (26 * t) := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j₂.val + 1) * (26 * t) ≤ j₁.val * (26 * t) := Nat.mul_le_mul_right _ hlt
        omega
    have hsub : (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (N + j.val * (26 * t)) (N + (j.val + 1) * (26 * t))).filter
            (fun n => digit x hb n ≠ τ (v n))) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => digit x hb n ≠ τ (v n)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
      have hjle : (j.val + 1) * (26 * t) ≤ M * (26 * t) := Nat.mul_le_mul_right _ j.isLt
      exact ⟨⟨by omega, by omega⟩, hzj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n))
            (N + j.val * (26 * t)) (N + (j.val + 1) * (26 * t)) :=
            Finset.sum_le_sum fun j _ => hhit j
      _ = (Finset.univ.biUnion fun j : Fin M =>
            (Finset.Ico (N + j.val * (26 * t)) (N + (j.val + 1) * (26 * t))).filter
              (fun n => digit x hb n ≠ τ (v n))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := Finset.card_le_card hsub)
  intro C
  obtain ⟨N₁, hN₁⟩ := hmain C
  exact ⟨N₁, fun N hN v hv τ => hN₁ N hN _ ⟨v, τ, hv, rfl⟩⟩

/-! ### 5.2 Generalized Prouhet–Thue–Morse Substitutions (`k ≥ D ≥ 2` and `k = 2, D = 3`) -/

/-- The `k`-uniform modulo-`D` translation substitution `σ(a)_c = (a + c) mod D` whose fixed point
is the generalized Prouhet–Thue–Morse sequence `n ↦ s_k(n) mod D`. -/
def ptmTable (k D : ℕ) (hD : 0 < D) (a : Fin D) (c : Fin k) : Fin D :=
  ⟨(a.val + c.val) % D, Nat.mod_lt _ hD⟩

theorem ptmTable_zero (k D : ℕ) (hD : 0 < D) (hk : 0 < k) :
    ptmTable k D hD ⟨0, hD⟩ ⟨0, hk⟩ = ⟨0, hD⟩ := by
  ext; simp [ptmTable]

private theorem add_mod_cancel_left {D : ℕ} (hD : 0 < D) (c a₁ a₂ : ℕ)
    (ha₁ : a₁ < D) (ha₂ : a₂ < D) (hmod : (c + a₁) % D = (c + a₂) % D) : a₁ = a₂ := by
  have h1' : (c + a₁ + (D - c % D)) % D = (c + a₂ + (D - c % D)) % D := by
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  have hc : (c + (D - c % D)) % D = 0 := by
    have hlt : c % D < D := Nat.mod_lt _ hD
    have hdiv := Nat.div_add_mod c D
    have hmul : c + (D - c % D) = (c / D + 1) * D := by
      zify [hlt.le] at hdiv ⊢; linarith
    rw [hmul, Nat.mul_mod_left]
  have hl : (c + a₁ + (D - c % D)) % D = a₁ := by
    rw [show c + a₁ + (D - c % D) = a₁ + (c + (D - c % D)) by omega,
        Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha₁]
  have hr' : (c + a₂ + (D - c % D)) % D = a₂ := by
    rw [show c + a₂ + (D - c % D) = a₂ + (c + (D - c % D)) by omega,
        Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha₂]
  omega

theorem ptmTable_bijective (k D : ℕ) (hD : 0 < D) :
    ∀ col : Fin k, Function.Bijective (fun a : Fin D => ptmTable k D hD a col) := by
  intro col
  have hinj : Function.Injective (fun a : Fin D => ptmTable k D hD a col) := by
    intro a₁ a₂ h
    have hval : (col.val + a₁.val) % D = (col.val + a₂.val) % D := by
      have := congrArg Fin.val h
      simpa [ptmTable, Nat.add_comm] using this
    exact Fin.ext (add_mod_cancel_left hD col.val a₁.val a₂.val a₁.isLt a₂.isLt hval)
  exact Finite.injective_iff_bijective.mp hinj

/-- The generalized Prouhet–Thue–Morse word `n ↦ s_k(n) mod D` defined as the fixed point of `ptmTable`. -/
def ptmWord (k D : ℕ) (hD : 0 < D) (hk : 2 ≤ k) (n : ℕ) : Fin D :=
  fixedWord hD hk (ptmTable k D hD) n

theorem iterChar_ptm_digits_sum {k D : ℕ} (hD : 0 < D) (hk : 2 ≤ k) (seed : Fin D) :
    ∀ d n : ℕ, n < k ^ d →
      (iterChar (by omega) (ptmTable k D hD) seed d n).val =
        (seed.val + (Nat.digits k n).sum) % D := by
  intro d
  induction d with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [iterChar, Nat.mod_eq_of_lt seed.isLt]
  | succ d ih =>
    intro n hn
    dsimp [iterChar, ptmTable]
    have hdiv : n / k < k ^ d := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hn)
    rw [ih (n / k) hdiv]
    by_cases hn0 : n = 0
    · subst hn0; simp [Nat.mod_eq_of_lt seed.isLt]
    · rw [Nat.digits_def' (by omega : 1 < k) (Nat.pos_of_ne_zero hn0), List.sum_cons]
      rw [Nat.mod_add_mod]
      congr 1; ring

theorem ptmWord_eq_digits_sum {k D : ℕ} (hD : 0 < D) (hk : 2 ≤ k) (n : ℕ) :
    (ptmWord k D hD hk n).val = (Nat.digits k n).sum % D := by
  have hn : n < k ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_pow_self (by decide : 1 < 2)
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      _ ≤ k ^ (n + 1) := Nat.pow_le_pow_left hk (n + 1)
  have h := iterChar_ptm_digits_sum hD hk ⟨0, hD⟩ (n + 1) n hn
  simpa [ptmWord, fixedWord] using h

private theorem iterChar_ptm_shift {k D : ℕ} (hD : 0 < D) (hk : 0 < k) (seed : Fin D) :
    ∀ d n : ℕ,
      (iterChar hk (ptmTable k D hD) seed d n).val =
        (seed.val + (iterChar hk (ptmTable k D hD) ⟨0, hD⟩ d n).val) % D := by
  intro d
  induction d with
  | zero => intro n; simp [iterChar, Nat.mod_eq_of_lt seed.isLt]
  | succ d ih =>
    intro n
    dsimp [iterChar, ptmTable]
    rw [ih (n / k), Nat.mod_add_mod, Nat.add_mod (seed.val), Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring

private theorem iterChar_ptm_mul_add {k D : ℕ} (hD : 0 < D) (hk : 0 < k)
    (seed : Fin D) (d q r : ℕ) (hr : r < k) :
    (iterChar hk (ptmTable k D hD) seed (d + 1) (q * k + r)).val =
      ((iterChar hk (ptmTable k D hD) seed d q).val + r) % D := by
  dsimp [iterChar, ptmTable]
  have hdiv : (q * k + r) / k = q := by
    rw [mul_comm q k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (q * k + r) % k = r := by
    rw [mul_comm q k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]

private theorem iterChar_ptm_all_max {k D : ℕ} (hD : 0 < D) (hk : 2 ≤ k) :
    ∀ d : ℕ, (iterChar (by omega) (ptmTable k D hD) ⟨0, hD⟩ d (k ^ d - 1)).val =
      (d * (k - 1)) % D := by
  intro d
  induction d with
  | zero => simp [iterChar]
  | succ d ih =>
    have h1 : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
    have heq : k ^ (d + 1) - 1 = (k ^ d - 1) * k + (k - 1) := by
      rw [pow_succ]; zify [h1, show 1 ≤ k ^ d * k by nlinarith, show 1 ≤ k by omega]; ring
    rw [heq, iterChar_ptm_mul_add hD (by omega) ⟨0, hD⟩ d (k ^ d - 1) (k - 1) (by omega), ih,
        Nat.mod_add_mod]
    congr 1; ring

private theorem iterChar_ptm_pow {k D : ℕ} (hD : 0 < D) (hk : 2 ≤ k) :
    ∀ d : ℕ, (iterChar (by omega) (ptmTable k D hD) ⟨0, hD⟩ (d + 1) (k ^ d)).val = 1 % D := by
  intro d
  induction d with
  | zero =>
    simp only [pow_zero, iterChar, ptmTable,
      Nat.mod_eq_of_lt (show 1 < k by omega), Nat.zero_add]
  | succ d ih =>
    have heq : k ^ (d + 1) = k ^ d * k + 0 := by rw [pow_succ, Nat.add_zero]
    rw [heq, iterChar_ptm_mul_add hD (by omega) ⟨0, hD⟩ (d + 1) (k ^ d) 0 (by omega), ih,
        Nat.add_zero, Nat.mod_mod]

/-- **Carry lemma for generalized PTM (`2 ≤ D ≤ k`)**: across the carry `k^D - 1 → k^D`, the
`2D - 1` consecutive letters `[k^D - D, k^D + D - 1)` of `σ^(D+1)(seed)` cycle by `+1 mod D`. -/
theorem ptm_carry_cycle {k D : ℕ} (hD : 2 ≤ D) (hDk : D ≤ k) (seed : Fin D)
    {j : ℕ} (hj : j < 2 * D - 1) :
    (iterChar (by omega) (ptmTable k D (by omega)) seed (D + 1) (k ^ D - D + j)).val =
      (seed.val + 1 + j) % D := by
  have hk2 : 2 ≤ k := le_trans hD hDk
  have hDpos : 0 < D := by omega
  have hkd_ge : D ≤ k ^ D := le_of_lt (by
    calc D < 2 ^ D := Nat.lt_pow_self (by decide : 1 < 2)
      _ ≤ k ^ D := Nat.pow_le_pow_left hk2 D)
  rw [iterChar_ptm_shift hDpos (by omega) seed]
  suffices h0 : (iterChar (by omega) (ptmTable k D hDpos) ⟨0, hDpos⟩ (D + 1) (k ^ D - D + j)).val =
      (1 + j) % D by
    rw [h0, Nat.add_mod_mod]; congr 1; ring
  by_cases hjD : j < D
  · have h1 : 1 ≤ k ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : k ^ D = k ^ (D - 1) * k := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
    have hsplit : k ^ D - D + j = (k ^ (D - 1) - 1) * k + (k - D + j) := by
      have h1' : D ≤ k ^ (D - 1) * k := by rwa [← hpow]
      rw [hpow]
      zify [h1', h1, hDk]
      ring
    have hrlt : k - D + j < k := by omega
    rw [hsplit, iterChar_ptm_mul_add hDpos (by omega) ⟨0, hDpos⟩ D (k ^ (D - 1) - 1) (k - D + j) hrlt]
    have hstep : iterChar (by omega) (ptmTable k D hDpos) ⟨0, hDpos⟩ D (k ^ (D - 1) - 1) =
        iterChar (by omega) (ptmTable k D hDpos) ⟨0, hDpos⟩ (D - 1) (k ^ (D - 1) - 1) := by
      have hlt : k ^ (D - 1) - 1 < k ^ (D - 1) := by omega
      simpa [show (D - 1) + 1 = D by omega] using
        iterChar_fixed_step hDpos (by omega) (ptmTable k D hDpos)
          (ptmTable_zero k D hDpos (by omega)) (D - 1) (k ^ (D - 1) - 1) hlt
    rw [hstep, iterChar_ptm_all_max hDpos hk2 (D - 1), Nat.mod_add_mod]
    have halg : (D - 1) * (k - 1) + (k - D + j) = D * (k - 2) + (1 + j) := by
      zify [show 1 ≤ D by omega, show 1 ≤ k by omega, hDk, show 2 ≤ k by omega]; ring
    rw [halg, Nat.mul_add_mod]
  · set r := j - D
    have hrlt : r < k := by omega
    have hsplit : k ^ D - D + j = k ^ (D - 1) * k + r := by
      have hpow : k ^ D = k ^ (D - 1) * k := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
      rw [← hpow]; omega
    rw [hsplit, iterChar_ptm_mul_add hDpos (by omega) ⟨0, hDpos⟩ D (k ^ (D - 1)) r hrlt]
    have hpw : (iterChar (by omega) (ptmTable k D hDpos) ⟨0, hDpos⟩ D (k ^ (D - 1))).val = 1 % D := by
      simpa [show (D - 1) + 1 = D by omega] using iterChar_ptm_pow hDpos hk2 (D - 1)
    rw [hpw, Nat.mod_add_mod]
    have hj_eq : 1 + j = D + (1 + r) := by omega
    rw [hj_eq, Nat.add_mod_left]

/-- **Generalized PTM (`k ≥ D ≥ 2`, covering all `k ≥ D ≥ 3`) uniform orbit-closure exclusion
(`ptm_ge_uniform_hamming`).** -/
theorem ptm_ge_uniform_hamming {x : ℝ} {b k D : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (hD : 2 ≤ D) (hDk : D ≤ k) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (v : ℕ → Fin D), InOrbitClosure (ptmWord k D (by omega) (le_trans hD hDk)) v →
      ∀ (τ : Fin D → Fin b),
        C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  have hk2 : 2 ≤ k := le_trans hD hDk
  have hDpos : 0 < D := by omega
  let S : Set (ℕ → Fin b) :=
    { u | ∃ (v : ℕ → Fin D) (τ : Fin D → Fin b),
        InOrbitClosure (ptmWord k D hDpos hk2) v ∧ u = fun n => τ (v n) }
  have hmain := superlog_hamming_of_dyadic_hits (digit x hb) S (by
    intro M hM
    let cP : Fin D → ℤ := fun _ => 1
    have hmonic : cP ⟨D - 1, by omega⟩ = 1 := rfl
    have hg : 1 ≤ D - 1 := by omega
    -- Tile size k^(D+1) * t; window size 2 * k^(D+1) * t
    set W := 2 * k ^ (D + 1)
    obtain ⟨t₀, ht₀⟩ := monic_poly_no_const_sum hb hbound hg
      (fun v : Fin ((D - 1) + 1) => (1 : ℤ)) rfl (2 * W * k * M + k ^ D) 0
    let m₀ := max t₀ 1
    refine ⟨W * M * k ^ m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨v, τ, hv, rfl⟩
    have hWpos : 0 < W := mul_pos (by decide) (pow_pos (by omega) (D + 1))
    let Q := N / (W * M)
    have hQ_ge : k ^ m₀ ≤ Q := by
      dsimp [Q]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hWpos (by omega))).mpr (by simpa [mul_comm] using hN)
    have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos (by omega) m₀) hQ_ge
    let m := Nat.log k Q
    have hm_ge : m₀ ≤ m := (Nat.le_log_iff_pow_le (by omega : 1 < k) hQ_pos.ne').mpr hQ_ge
    have hkm_le : k ^ m ≤ Q := Nat.pow_log_le_self k hQ_pos.ne'
    have hQ_lt : Q < k ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < k) Q
    set t := k ^ m
    have ht_ge : t₀ ≤ t := by
      have h1 : t₀ ≤ m := le_trans (le_max_left _ _) hm_ge
      have h2 : m ≤ k ^ m := (Nat.lt_pow_self (by omega : 1 < k)).le
      omega
    have hMW : M * (W * t) ≤ N := by
      have h1 : W * M * t ≤ W * M * Q := Nat.mul_le_mul_left _ hkm_le
      have h2 : W * M * Q ≤ N := Nat.mul_div_le N (W * M)
      linarith
    have hN_lt : N < W * k * M * t := by
      have hdiv : N < (Q + 1) * (W * M) := by
        dsimp [Q]
        have := Nat.lt_div_mul_add (a := N) (b := W * M) (Nat.mul_pos hWpos (by omega))
        linarith
      have h1 : Q + 1 ≤ k * t := by simpa [t, pow_succ, mul_comm] using hQ_lt
      have h2 : (Q + 1) * (W * M) ≤ (k * t) * (W * M) := Nat.mul_le_mul_right _ h1
      linarith
    have hhit : ∀ j : Fin M,
        1 ≤ hammingInterval (digit x hb) (fun n => τ (v n))
              (N + j.val * (W * t)) (N + (j.val + 1) * (W * t)) := by
      intro j
      have htile := orbitClosure_contains_tile hDpos hk2 (ptmTable k D hDpos)
        (ptmTable_zero k D hDpos (by omega)) hv (D + 1) m (N + j.val * (W * t))
      have hkpow : k ^ (D + 1 + m) = k ^ (D + 1) * t := by dsimp [t]; rw [pow_add]
      rw [hkpow] at htile
      rcases htile with ⟨pos, seed, hpos_lo, hpos_hi, hseg⟩
      have hj1 : (j.val + 1) * (W * t) = j.val * (W * t) + 2 * (k ^ (D + 1) * t) := by
        dsimp [W]; ring
      by_contra hzero
      have heq_sub : ∀ n, N + j.val * (W * t) ≤ n → n < N + (j.val + 1) * (W * t) →
          digit x hb n = τ (v n) := by
        intro n hlo hhi
        by_contra hne
        exact hzero (hammingInterval_pos_of_ne (digit x hb) (fun l => τ (v l)) hlo hhi hne)
      set K : ℤ := ∑ a : Fin D, ((τ a).val : ℤ)
      have hKbd : |(K : ℝ)| ≤ ((b - 1 : ℕ) : ℝ) * ∑ _v : Fin ((D - 1) + 1), |((1 : ℤ) : ℝ)| := by
        have hK_nn : 0 ≤ K := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
        have hK_le : (K : ℝ) ≤ ((b - 1 : ℕ) : ℝ) * (D : ℝ) := by
          dsimp [K]
          push_cast
          calc ∑ a : Fin D, ((τ a).val : ℝ)
              ≤ ∑ _a : Fin D, ((b - 1 : ℕ) : ℝ) := by
                apply Finset.sum_le_sum; intro a _
                have : (τ a).val ≤ b - 1 := Nat.le_sub_one_of_lt (τ a).isLt
                exact_mod_cast this
            _ = (D : ℝ) * ((b - 1 : ℕ) : ℝ) := by simp
            _ = ((b - 1 : ℕ) : ℝ) * (D : ℝ) := mul_comm _ _
        rw [abs_of_nonneg (by exact_mod_cast hK_nn)]
        have hsum1 : ∑ _v : Fin ((D - 1) + 1), |((1 : ℤ) : ℝ)| = (D : ℝ) := by
          simp [show D - 1 + 1 = D by omega]
        rw [hsum1]; exact hK_le
      have hkd_ge : D ≤ k ^ D := le_of_lt (by
        calc D < 2 ^ D := Nat.lt_pow_self (by decide : 1 < 2)
          _ ≤ k ^ D := Nat.pow_le_pow_left hk2 D)
      have hi_le : pos + (k ^ D - D) * t ≤ (2 * W * k * M + k ^ D) * t := by
        have hpos_le : pos ≤ 2 * N := by
          have : N + (j.val + 1) * (W * t) ≤ 2 * N := by
            have : (j.val + 1) * (W * t) ≤ M * (W * t) := Nat.mul_le_mul_right _ j.isLt
            omega
          omega
        have hsub : k ^ D - D ≤ k ^ D := Nat.sub_le _ _
        have h1 : (k ^ D - D) * t ≤ k ^ D * t := Nat.mul_le_mul_right _ hsub
        nlinarith
      apply ht₀ t ht_ge (pos + (k ^ D - D) * t) hi_le K hKbd
      intro r hr
      have hr' : r < D * t := by
        have hD1 : (D - 1) + 1 = D := by omega
        simpa [hD1] using hr
      have htpos : 0 < t := pow_pos (by omega) m
      set q := r / t
      set rem := r % t
      have hq : q < D := (Nat.div_lt_iff_lt_mul htpos).mpr hr'
      have hrem : rem < t := Nat.mod_lt r htpos
      have hreq : r = q * t + rem := by
        have := Nat.div_add_mod r t; rw [mul_comm] at this; exact this.symm
      -- First match every summand to τ(iterChar ... (q + v) rem)
      have hterm : ∀ v : Fin ((D - 1) + 1),
          ((1 : ℤ) * ((digit x hb (pos + (k ^ D - D) * t + v.val * t + r)).val : ℤ)) =
            ((τ (iterChar (by omega) (ptmTable k D hDpos)
              (iterChar (by omega) (ptmTable k D hDpos) seed (D + 1) (k ^ D - D + (q + v.val))) m rem)).val : ℤ) := by
        intro v
        rw [one_mul]
        have hu_lt : (k ^ D - D) * t + v.val * t + r < k ^ (D + 1) * t := by
          have h1 : k ^ D - D + v.val + q + 1 ≤ k ^ (D + 1) := by
            have hvlt : v.val < D := by omega
            have hpow : k ^ (D + 1) = k * k ^ D := by rw [pow_succ, mul_comm]
            have h2k : 2 * k ^ D ≤ k * k ^ D := Nat.mul_le_mul_right _ hk2
            omega
          have h2 : (k ^ D - D) * t + v.val * t + r = (k ^ D - D + (q + v.val)) * t + rem := by
            rw [hreq]; ring
          rw [h2]
          nlinarith
        have hlo : N + j.val * (W * t) ≤ pos + (k ^ D - D) * t + v.val * t + r := by omega
        have hhi : pos + (k ^ D - D) * t + v.val * t + r < N + (j.val + 1) * (W * t) := by omega
        rw [heq_sub _ hlo hhi,
            show pos + (k ^ D - D) * t + v.val * t + r = pos + ((k ^ D - D) * t + v.val * t + r) by omega,
            hseg _ hu_lt]
        have ha : (k ^ D - D) * t + v.val * t + r = (k ^ D - D + (q + v.val)) * t + rem := by
          rw [hreq]; ring
        rw [ha, iterChar_inflate (by omega) (ptmTable k D hDpos) seed (D + 1) m
              (k ^ D - D + (q + v.val)) rem hrem]
      simp_rw [hterm]
      -- Now v ↦ iterChar ... (k^D - D + (q + v)) is a bijection Fin ((D-1)+1) → Fin D!
      let e1 : Fin ((D - 1) + 1) → Fin D :=
        fun v => iterChar (by omega) (ptmTable k D hDpos) seed (D + 1) (k ^ D - D + (q + v.val))
      let e2 : Fin D → Fin D :=
        fun a => iterChar (by omega) (ptmTable k D hDpos) a m rem
      have he1_bij : Function.Bijective e1 := by
        have hinj : Function.Injective e1 := by
          intro v₁ v₂ h
          have hv1 : q + v₁.val < 2 * D - 1 := by omega
          have hv2 : q + v₂.val < 2 * D - 1 := by omega
          have h1 := ptm_carry_cycle hD hDk seed hv1
          have h2 := ptm_carry_cycle hD hDk seed hv2
          have hval : (seed.val + 1 + (q + v₁.val)) % D = (seed.val + 1 + (q + v₂.val)) % D := by
            rw [← h1, ← h2]; exact congrArg Fin.val h
          have hv1_lt : v₁.val < D := by omega
          have hv2_lt : v₂.val < D := by omega
          exact Fin.ext (add_mod_cancel_left hDpos (seed.val + 1 + q) v₁.val v₂.val hv1_lt hv2_lt (by
            simpa [Nat.add_assoc] using hval))
        have hcard : Fintype.card (Fin ((D - 1) + 1)) = Fintype.card (Fin D) := by simp; omega
        exact (Fintype.bijective_iff_injective_and_card e1).mpr ⟨hinj, hcard⟩
      have he2_bij : Function.Bijective e2 :=
        iterChar_bijective (by omega) (ptmTable k D hDpos) (ptmTable_bijective k D hDpos) m rem
      exact Fintype.sum_bijective (e2 ∘ e1) (he2_bij.comp he1_bij) _ _ (fun _ => rfl)
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun j => (Finset.Ico (N + j.val * (W * t)) (N + (j.val + 1) * (W * t))).filter
          (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_Ico] at hz₁ hz₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * (W * t) ≤ j₂.val * (W * t) := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j₂.val + 1) * (W * t) ≤ j₁.val * (W * t) := Nat.mul_le_mul_right _ hlt
        omega
    have hsub : (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (N + j.val * (W * t)) (N + (j.val + 1) * (W * t))).filter
            (fun n => digit x hb n ≠ τ (v n))) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => digit x hb n ≠ τ (v n)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
      have hjle : (j.val + 1) * (W * t) ≤ M * (W * t) := Nat.mul_le_mul_right _ j.isLt
      exact ⟨⟨by omega, by omega⟩, hzj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n))
            (N + j.val * (W * t)) (N + (j.val + 1) * (W * t)) :=
            Finset.sum_le_sum fun j _ => hhit j
      _ = (Finset.univ.biUnion fun j : Fin M =>
            (Finset.Ico (N + j.val * (W * t)) (N + (j.val + 1) * (W * t))).filter
              (fun n => digit x hb n ≠ τ (v n))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := Finset.card_le_card hsub)
  intro C
  obtain ⟨N₁, hN₁⟩ := hmain C
  exact ⟨N₁, fun N hN v hv τ => hN₁ N hN _ ⟨v, τ, hv, rfl⟩⟩

theorem ptm_2_3_witness :
    ∀ seed : Fin 3,
      checkPolyAux (fun u => (iterChar (by decide : 0 < 2) (ptmTable 2 3 (by decide)) seed 6 u).val)
        [1, 1, 0, -1, 0, 1, 1] 24 true = true := by
  decide

/-- **Binary ternary PTM (`k = 2, D = 3`) uniform orbit-closure exclusion
(`ptm_2_3_uniform_hamming`)** via the 13-letter offset-24 witness `2001011212202` and
filter `P = (1, 1, 0, -1, 0, 1, 1)`. -/
theorem ptm_2_3_uniform_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (v : ℕ → Fin 3), InOrbitClosure (ptmWord 2 3 (by decide) (by decide)) v →
      ∀ (τ : Fin 3 → Fin b),
        C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  let S : Set (ℕ → Fin b) :=
    { u | ∃ (v : ℕ → Fin 3) (τ : Fin 3 → Fin b),
        InOrbitClosure (ptmWord 2 3 (by decide) (by decide)) v ∧ u = fun n => τ (v n) }
  have hmain := superlog_hamming_of_dyadic_hits (digit x hb) S (by
    intro M hM
    let cP : Fin 7 → ℤ := fun v => ([1, 1, 0, -1, 0, 1, 1] : List ℤ).getD v.val 0
    obtain ⟨t₀, ht₀⟩ := monic_poly_no_const_sum hb hbound (by decide : 1 ≤ 6) cP (by decide)
      (512 * M + 24) 0
    let m₀ := max t₀ 1
    refine ⟨128 * M * 2 ^ m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨v, τ, hv, rfl⟩
    let Q := N / (128 * M)
    have hQ_ge : 2 ^ m₀ ≤ Q := by
      dsimp [Q]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 128 * M)).mpr (by simpa [mul_comm] using hN)
    have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos (by decide) m₀) hQ_ge
    let m := Nat.log 2 Q
    have hm_ge : m₀ ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hQ_pos.ne').mpr hQ_ge
    have h2m_le : 2 ^ m ≤ Q := Nat.pow_log_le_self 2 hQ_pos.ne'
    have hQ_lt : Q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q
    set t := 2 ^ m
    have ht_ge : t₀ ≤ t := by
      have h1 : t₀ ≤ m := le_trans (le_max_left _ _) hm_ge
      have h2 : m ≤ 2 ^ m := (Nat.lt_pow_self (by decide : 1 < 2)).le
      omega
    have hM128 : M * (128 * t) ≤ N := by
      have h1 : 128 * M * t ≤ 128 * M * Q := Nat.mul_le_mul_left _ h2m_le
      have h2 : 128 * M * Q ≤ N := Nat.mul_div_le N (128 * M)
      linarith
    have hN_lt : N < 256 * M * t := by
      have hdiv : N < (Q + 1) * (128 * M) := by
        dsimp [Q]
        have := Nat.lt_div_mul_add (a := N) (b := 128 * M) (by omega)
        linarith
      have h1 : Q + 1 ≤ 2 * t := by simpa [t, pow_succ, mul_comm] using hQ_lt
      have h2 : (Q + 1) * (128 * M) ≤ (2 * t) * (128 * M) := Nat.mul_le_mul_right _ h1
      linarith
    have hhit : ∀ j : Fin M,
        1 ≤ hammingInterval (digit x hb) (fun n => τ (v n))
              (N + j.val * (128 * t)) (N + (j.val + 1) * (128 * t)) := by
      intro j
      have htile := orbitClosure_contains_tile (by decide : 0 < 3) (by decide : 2 ≤ 2)
        (ptmTable 2 3 (by decide)) (ptmTable_zero 2 3 (by decide) (by decide)) hv 6 m
        (N + j.val * (128 * t))
      have h64 : 2 ^ (6 + m) = 64 * t := by dsimp [t]; rw [pow_add]; norm_num
      rw [h64] at htile
      rcases htile with ⟨pos, seed, hpos_lo, hpos_hi, hseg⟩
      by_contra hzero
      have heq_sub : ∀ n, N + j.val * (128 * t) ≤ n → n < N + (j.val + 1) * (128 * t) →
          digit x hb n = τ (v n) := by
        intro n hlo hhi
        by_contra hne
        exact hzero (hammingInterval_pos_of_ne (digit x hb) (fun k => τ (v k)) hlo hhi hne)
      obtain ⟨K, hKbd, hKsum⟩ := checkPolyAux_inflated_const_sum (by decide : 0 < 2)
        (ptmTable 2 3 (by decide)) seed 6 m 24 [1, 1, 0, -1, 0, 1, 1] true
        (fun _ => ptmTable_bijective 2 3 (by decide)) (ptm_2_3_witness seed) τ (by decide)
      have hj1 : (j.val + 1) * (128 * t) = j.val * (128 * t) + 128 * t := by ring
      have hi_le : pos + 24 * t ≤ (512 * M + 24) * t := by
        have hpos_le : pos ≤ 2 * N := by
          have : (j.val + 1) * (128 * t) ≤ M * (128 * t) := Nat.mul_le_mul_right _ j.isLt
          omega
        nlinarith
      apply ht₀ t ht_ge (pos + 24 * t) hi_le K hKbd
      intro r hr
      have hr' : r < 7 * t := by simpa using hr
      have hmatch_v : ∀ idx : Fin 7,
          digit x hb (pos + 24 * t + idx.val * t + r) =
            τ (iterChar (by decide : 0 < 2) (ptmTable 2 3 (by decide)) seed (6 + m)
              (24 * t + idx.val * t + r)) := by
        intro idx
        have hu_lt : 24 * t + idx.val * t + r < 64 * t := by
          have : idx.val ≤ 6 := Nat.le_of_lt_succ idx.isLt
          nlinarith
        have hlo : N + j.val * (128 * t) ≤ pos + 24 * t + idx.val * t + r := by omega
        have hhi : pos + 24 * t + idx.val * t + r < N + (j.val + 1) * (128 * t) := by omega
        rw [heq_sub _ hlo hhi,
            show pos + 24 * t + idx.val * t + r = pos + (24 * t + idx.val * t + r) by omega,
            hseg _ hu_lt]
      simp_rw [hmatch_v]
      exact hKsum r (by simpa [t] using hr')
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun j => (Finset.Ico (N + j.val * (128 * t)) (N + (j.val + 1) * (128 * t))).filter
          (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_Ico] at hz₁ hz₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * (128 * t) ≤ j₂.val * (128 * t) := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j₂.val + 1) * (128 * t) ≤ j₁.val * (128 * t) := Nat.mul_le_mul_right _ hlt
        omega
    have hsub : (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (N + j.val * (128 * t)) (N + (j.val + 1) * (128 * t))).filter
            (fun n => digit x hb n ≠ τ (v n))) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => digit x hb n ≠ τ (v n)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
      have hjle : (j.val + 1) * (128 * t) ≤ M * (128 * t) := Nat.mul_le_mul_right _ j.isLt
      exact ⟨⟨by omega, by omega⟩, hzj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n))
            (N + j.val * (128 * t)) (N + (j.val + 1) * (128 * t)) :=
            Finset.sum_le_sum fun j _ => hhit j
      _ = (Finset.univ.biUnion fun j : Fin M =>
            (Finset.Ico (N + j.val * (128 * t)) (N + (j.val + 1) * (128 * t))).filter
              (fun n => digit x hb n ≠ τ (v n))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := Finset.card_le_card hsub)
  intro C
  obtain ⟨N₁, hN₁⟩ := hmain C
  exact ⟨N₁, fun N hN v hv τ => hN₁ N hN _ ⟨v, τ, hv, rfl⟩⟩

/-! ### 5.3 General `k`-Uniform Periodic Sinks and Baum–Sweet -/

/-- Any word `v` that is constant on pairwise-disjoint geometric blocks `[a * K^m, (a+1) * K^m)`
(`a ≥ 1`, `K ≥ 2`, `a + 1 ≤ a * K`) diverges superlogarithmically in Hamming distance from any
`Separated` word `w`. -/
theorem constant_geom_blocks_hamming {α : Type*} [DecidableEq α]
    {w v : ℕ → α} (hsep : Separated w) {a K : ℕ} (ha : 1 ≤ a) (hK : 2 ≤ K)
    (hdisj_cond : a + 1 ≤ a * K)
    (hconst : ∀ m : ℕ, ∃ c : α, ∀ n, a * K ^ m ≤ n → n < (a + 1) * K ^ m → v n = c) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, C * Real.log N ≤ (hammingCount w v N : ℝ) := by
  apply superlog_hamming_of_geom_blocks w v ha hK hdisj_cond
  intro M hM
  let ε : ℝ := 1 / (4 * ((a + 1) * M : ℕ))
  have hε : 0 < ε := by
    dsimp [ε]; positivity
  obtain ⟨N₀, hN₀⟩ := hsep ε hε
  refine ⟨max N₀ (8 * M + 8), fun m hm => ?_⟩
  obtain ⟨c, hc⟩ := hconst m
  set B := K ^ m
  have hKm_ge : 8 * M + 8 ≤ B := by
    have h1 : 8 * M + 8 ≤ m := le_trans (le_max_right _ _) hm
    have h2 : m ≤ K ^ m := (Nat.lt_pow_self (by omega : 1 < K)).le
    omega
  have hKm_N₀ : N₀ ≤ B := by
    have h1 : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have h2 : m ≤ K ^ m := (Nat.lt_pow_self (by omega : 1 < K)).le
    omega
  set L := B / M
  have hL_ge : 8 ≤ L := by
    dsimp [L]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by omega)
  have hML_le : M * L ≤ B := Nat.mul_div_le B M
  have hhit : ∀ j : Fin M,
      1 ≤ hammingInterval w v (a * B + j.val * L) (a * B + (j.val + 1) * L) := by
    intro j
    by_contra hzero
    have heq : ∀ n, a * B + j.val * L ≤ n → n < a * B + (j.val + 1) * L → w n = c := by
      intro n hlo hhi
      have hsub_hi : n < (a + 1) * B := by
        have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right _ j.isLt
        nlinarith
      have hvn : v n = c := hc n (by omega) hsub_hi
      by_contra hne
      exact hzero (hammingInterval_pos_of_ne w v hlo hhi (by rw [hvn]; exact hne))
    set s := a * B + j.val * L
    have hjL : (j.val + 1) * L = j.val * L + L := by ring
    have hmatch : Match w s (s + 1) (L - 1) := by
      intro r hr
      have h1 : w (s + r) = c := heq (s + r) (by omega) (by omega)
      have h2 : w (s + 1 + r) = c := heq (s + 1 + r) (by omega) (by omega)
      rw [h1, h2]
    have hsN₀ : N₀ ≤ s + 1 := by
      have : B ≤ a * B := Nat.le_mul_of_pos_left B (by omega)
      omega
    have hbd := hN₀ s (s + 1) (L - 1) (Nat.lt_succ_self s) hsN₀ hmatch
    have hsub1 : s + 1 - s = 1 := by omega
    rw [hsub1] at hbd
    have hs1_le : s + 1 ≤ (a + 1) * B := by
      have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right _ j.isLt
      have : (a + 1) * B = a * B + B := by ring
      omega
    have hεs : ε * ((s + 1 : ℕ) : ℝ) ≤ (B : ℝ) / (4 * (M : ℝ)) := by
      have h1 : ((s + 1 : ℕ) : ℝ) ≤ (((a + 1) * B : ℕ) : ℝ) := by exact_mod_cast hs1_le
      dsimp [ε]
      have ha1 : (0 : ℝ) < (a + 1 : ℕ) := by positivity
      have hMp : (0 : ℝ) < (M : ℝ) := by positivity
      calc (1 / (4 * (((a + 1) * M : ℕ) : ℝ))) * ((s + 1 : ℕ) : ℝ)
          ≤ (1 / (4 * (((a + 1) * M : ℕ) : ℝ))) * (((a + 1) * B : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (B : ℝ) / (4 * (M : ℝ)) := by push_cast; field_simp
    have hB_lt : (B : ℝ) < ((L + 1 : ℕ) : ℝ) * (M : ℝ) := by
      have h1 : B < (L + 1) * M := by
        dsimp [L]; have := Nat.lt_div_mul_add (a := B) (b := M) (by omega); linarith
      exact_mod_cast h1
    have hLcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
    rw [hLcast] at hbd
    have hL8 : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hBdiv : (B : ℝ) / (4 * (M : ℝ)) < ((L : ℝ) + 1) / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      push_cast at hB_lt; nlinarith
    push_cast at hbd hεs
    linarith
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
      (fun j => (Finset.Ico (a * B + j.val * L) (a * B + (j.val + 1) * L)).filter (fun n => w n ≠ v n)) := by
    intro j₁ _ j₂ _ hne
    apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_Ico] at hz₁ hz₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : (j₁.val + 1) * L ≤ j₂.val * L := Nat.mul_le_mul_right _ hlt
      omega
    · have : (j₂.val + 1) * L ≤ j₁.val * L := Nat.mul_le_mul_right _ hlt
      omega
  have hsub : (Finset.univ.biUnion fun j : Fin M =>
        (Finset.Ico (a * B + j.val * L) (a * B + (j.val + 1) * L)).filter (fun n => w n ≠ v n)) ⊆
      (Finset.Ico (a * B) ((a + 1) * B)).filter (fun n => w n ≠ v n) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
    simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
    have hjle : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right _ j.isLt
    exact ⟨⟨by omega, by nlinarith⟩, hzj.2⟩
  calc M = ∑ _j : Fin M, 1 := by simp
    _ ≤ ∑ j : Fin M, hammingInterval w v (a * B + j.val * L) (a * B + (j.val + 1) * L) :=
          Finset.sum_le_sum fun j _ => hhit j
    _ = (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (a * B + j.val * L) (a * B + (j.val + 1) * L)).filter (fun n => w n ≠ v n)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ hammingInterval w v (a * B) ((a + 1) * B) := Finset.card_le_card hsub

/-- **General `k`-uniform periodic sink exclusion (`periodic_sink_hamming`).**
If a `k`-uniform substitution (`k ≥ 2`) has a periodic sink `sink` of period `r ≥ 1`
(`φ^r(sink) = sink^{k^r}`) that appears at a nonzero position `a ≥ 1` of its fixed point,
then every coding of the fixed point has superlogarithmic Hamming distance from `digit x hb`. -/
theorem periodic_sink_hamming {x : ℝ} {b D k r a : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (hD : 0 < D) (hk : 2 ≤ k) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (table : Fin D → Fin k → Fin D) (h0 : table ⟨0, hD⟩ ⟨0, by omega⟩ = ⟨0, hD⟩)
    (sink : Fin D)
    (hsink_per : ∀ u < k ^ r, iterChar (by omega) table sink r u = sink)
    (hreach : fixedWord hD hk table a = sink)
    (τ : Fin D → Fin b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (fixedWord hD hk table n)) N : ℝ) := by
  have hsep := separated_of_smoothPartBound hb hbound
  have hK : 2 ≤ k ^ r := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ r := Nat.pow_le_pow_right (by omega) hr
  have hdisj : a + 1 ≤ a * (k ^ r) := by nlinarith
  have hsink_iter : ∀ m u, u < (k ^ r) ^ m → iterChar (by omega) table sink (r * m) u = sink := by
    intro m
    induction m with
    | zero => intro u _; simp [iterChar]
    | succ m ih =>
      intro u hu
      have hpow : (k ^ r) ^ (m + 1) = (k ^ r) ^ m * k ^ r := pow_succ _ _
      rw [hpow] at hu
      have hkr_pos : 0 < k ^ r := pow_pos (by omega) r
      set q := u / k ^ r
      set rem := u % k ^ r
      have hq : q < (k ^ r) ^ m := (Nat.div_lt_iff_lt_mul hkr_pos).mpr hu
      have hrem : rem < k ^ r := Nat.mod_lt u hkr_pos
      have hueq : u = q * k ^ r + rem := by
        have := Nat.div_add_mod u (k ^ r); rw [mul_comm] at this; exact this.symm
      rw [show r * (m + 1) = r * m + r by ring, hueq,
          iterChar_inflate (by omega) table sink (r * m) r q rem hrem,
          ih q hq, hsink_per rem hrem]
  apply constant_geom_blocks_hamming hsep ha hK hdisj
  intro m
  refine ⟨τ sink, fun n hlo hhi => ?_⟩
  congr 1
  set u := n - a * (k ^ r) ^ m
  have hblock : (a + 1) * (k ^ r) ^ m = a * (k ^ r) ^ m + (k ^ r) ^ m := by ring
  have hu_lt : u < (k ^ r) ^ m := by omega
  have hneq : n = a * k ^ (r * m) + u := by rw [pow_mul]; omega
  have ha_lt : a < k ^ (a + 1) := by
    calc a < 2 ^ a := Nat.lt_pow_self (by decide : 1 < 2)
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ a)
      _ ≤ k ^ (a + 1) := Nat.pow_le_pow_left hk (a + 1)
  have hiter_a : iterChar (by omega) table ⟨0, hD⟩ (a + 1) a = sink := by
    rwa [← fixedWord_eq_iterChar hD hk table h0 ha_lt]
  have hn_lt : n < k ^ ((a + 1) + r * m) := by
    rw [hneq, pow_add]
    have : u < k ^ (r * m) := by rwa [pow_mul]
    nlinarith
  rw [fixedWord_eq_iterChar hD hk table h0 hn_lt, hneq,
      iterChar_inflate (by omega) table ⟨0, hD⟩ (a + 1) (r * m) a u (by rwa [pow_mul]),
      hiter_a, hsink_iter m u hu_lt]

/-- The 4-state 2-uniform morphism generating the Baum–Sweet sequence:
`0 (A) ↦ AB`, `1 (B) ↦ CB`, `2 (C) ↦ BD`, `3 (D) ↦ DD`. -/
def baumSweetTable : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 3
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 3

/-- Standard Baum–Sweet output coding `A, B ↦ 1`, `C, D ↦ 0`. -/
def baumSweetCoding : Fin 4 → Fin 2
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0

/-- The Baum–Sweet sequence `n ↦ 1` iff the binary expansion of `n` has no odd run of `0`s. -/
def baumSweetWord (n : ℕ) : Fin 2 :=
  baumSweetCoding (fixedWord (by decide : 0 < 4) (by decide : 2 ≤ 2) baumSweetTable n)

/-- **Baum–Sweet exclusion (`baumSweet_hamming`)**: via the all-zero sink blocks `[5 * 2^m, 6 * 2^m)`,
every base-`b` coding of `baumSweetWord` has superlogarithmic Hamming distance from `digit x hb`. -/
theorem baumSweet_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (τ : Fin 2 → Fin b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (baumSweetWord n)) N : ℝ) := by
  have hzero0 : baumSweetTable 0 0 = 0 := rfl
  have hreach : fixedWord (by decide : 0 < 4) (by decide : 2 ≤ 2) baumSweetTable 5 = 3 := by
    rw [fixedWord_eq_iterChar (by decide : 0 < 4) (by decide : 2 ≤ 2) baumSweetTable hzero0
          (show 5 < 2 ^ 3 by decide)]
    decide
  have hper : ∀ u < 2 ^ 1, iterChar (by decide : 0 < 2) baumSweetTable 3 1 u = 3 := by
    intro u hu
    interval_cases u <;> decide
  exact periodic_sink_hamming hb hbound (by decide : 0 < 4) (by decide : 2 ≤ 2)
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 5) baumSweetTable hzero0 3 hper hreach
    (fun s => τ (baumSweetCoding s))

/-! ### 5.4 Generic Tiling Window Helper for Non-Uniform Substitutions (Chacon and Tribonacci) -/

/-- If a finite list `w` decomposes as `tiles.flatten` where every `tile ∈ tiles` starts with `B`
and has length at most `U`, then every window `[p, p + U + B.length)` inside `w` contains a
complete occurrence of `B`. -/
theorem tiled_window_contains {α : Type*} (d : α) (B : List α) (U : ℕ)
    (tiles : List (List α))
    (htiles : ∀ tile ∈ tiles, B <+: tile ∧ tile.length ≤ U) :
    ∀ p : ℕ, p + U + B.length ≤ tiles.flatten.length →
      ∃ q : ℕ, p ≤ q ∧ q + B.length ≤ p + U + B.length ∧
        ∀ r < B.length, tiles.flatten.getD (q + r) d = B.getD r d := by
  induction tiles with
  | nil =>
    intro p hp
    simp only [List.flatten_nil, List.length_nil] at hp
    have hB0 : B.length = 0 := by omega
    exact ⟨p, le_rfl, by omega, fun r hr => by omega⟩
  | cons hd tl ih =>
    intro p hp
    have hhd := htiles hd (List.mem_cons_self ..)
    have htl : ∀ tile ∈ tl, B <+: tile ∧ tile.length ≤ U :=
      fun tile ht => htiles tile (List.mem_cons_of_mem hd ht)
    simp only [List.flatten_cons, List.length_append] at hp ⊢
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, le_rfl, by omega, fun r hr => ?_⟩
      rcases hhd.1 with ⟨rest, hrest⟩
      rw [Nat.zero_add, ← hrest, List.append_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
    · by_cases hlt : p ≤ hd.length
      · -- The next tile starts at q = hd.length; wait: if tl is empty, p + U + B.length ≤ hd.length ≤ U is impossible!
        cases tl with
        | nil =>
          simp only [List.flatten_nil, List.length_nil, Nat.add_zero] at hp
          omega
        | cons hd2 tl2 =>
          have hhd2 := htl hd2 (List.mem_cons_self ..)
          refine ⟨hd.length, hlt, by omega, fun r hr => ?_⟩
          rcases hhd2.1 with ⟨rest2, hrest2⟩
          simp only [List.flatten_cons, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_add_right hd.length r), Nat.add_sub_cancel_left]
          rw [← hrest2, List.append_assoc, List.getElem?_append_left hr]
      · -- Recurse into tl with p' = p - hd.length
        have hgt : hd.length < p := Nat.lt_of_not_ge hlt
        obtain ⟨q', hq'lo, hq'hi, hq'eq⟩ := ih htl (p - hd.length) (by omega)
        refine ⟨hd.length + q', by omega, by omega, fun r hr => ?_⟩
        simp only [List.getD_eq_getElem?_getD] at hq'eq ⊢
        rw [show hd.length + q' + r = hd.length + (q' + r) by omega,
            List.getElem?_append_right (Nat.le_add_right hd.length (q' + r)),
            Nat.add_sub_cancel_left]
        exact hq'eq r hr

/-! ### 5.5 Binary Chacon Word -/

/-- Recursive Chacon blocks: `B_0 = [0]`, `B_{m+1} = B_m ++ B_m ++ [1] ++ B_m`. -/
def chaconBlock : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => chaconBlock m ++ chaconBlock m ++ [1] ++ chaconBlock m

theorem chaconBlock_length_succ (m : ℕ) :
    (chaconBlock (m + 1)).length = 3 * (chaconBlock m).length + 1 := by
  simp [chaconBlock]; ring

theorem chaconBlock_length_pos (m : ℕ) : 1 ≤ (chaconBlock m).length := by
  induction m with
  | zero => decide
  | succ m ih => rw [chaconBlock_length_succ]; omega

theorem chaconBlock_length_ge_pow (m : ℕ) : 3 ^ m ≤ (chaconBlock m).length := by
  induction m with
  | zero => decide
  | succ m ih => rw [chaconBlock_length_succ, pow_succ]; omega

theorem chaconBlock_prefix_succ (m : ℕ) : chaconBlock m <+: chaconBlock (m + 1) := by
  refine ⟨chaconBlock m ++ [1] ++ chaconBlock m, ?_⟩
  simp [chaconBlock, List.append_assoc]

theorem chaconBlock_prefix_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    chaconBlock m₁ <+: chaconBlock m₂ := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (chaconBlock_prefix_succ _)

/-- The binary Chacon infinite word `n ↦ (chaconBlock n)[n]`. -/
def chaconWord (n : ℕ) : Fin 2 :=
  (chaconBlock n).getD n 0

theorem chaconWord_eq_getD {m n : ℕ} (hn : n < (chaconBlock m).length) :
    chaconWord n = (chaconBlock m).getD n 0 := by
  have hn_lt_n : n < (chaconBlock n).length := by
    calc n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
      _ ≤ (chaconBlock n).length := chaconBlock_length_ge_pow n
  dsimp [chaconWord]
  rcases le_total n m with hle | hle
  · rcases chaconBlock_prefix_le hle with ⟨rest, hrest⟩
    rw [← hrest]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn_lt_n]
  · rcases chaconBlock_prefix_le hle with ⟨rest, hrest⟩
    rw [← hrest]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

/-- Every `chaconBlock (k + j)` decomposes into tiles from `{B_k, B_k ++ [1]}` ending with `B_k`. -/
theorem chaconBlock_tiled (k j : ℕ) :
    ∃ (init : List (List (Fin 2))),
      (init ++ [chaconBlock k]).flatten = chaconBlock (k + j) ∧
      ∀ tile ∈ init ++ [chaconBlock k],
        chaconBlock k <+: tile ∧ tile.length ≤ (chaconBlock k).length + 1 := by
  induction j with
  | zero =>
    refine ⟨[], by simp, fun tile ht => ?_⟩
    simp only [List.nil_append, List.mem_singleton] at ht
    subst ht
    exact ⟨List.prefix_rfl, Nat.le_succ _⟩
  | succ j ih =>
    rcases ih with ⟨init, hflat, hprops⟩
    refine ⟨init ++ [chaconBlock k] ++ init ++ [chaconBlock k ++ [1]] ++ init, ?_, ?_⟩
    · have h1 : (init ++ [chaconBlock k]).flatten = chaconBlock (k + j) := hflat
      have h2 : (init ++ [chaconBlock k ++ [1]]).flatten = chaconBlock (k + j) ++ [1] := by
        rw [← h1]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      simp only [chaconBlock]
      calc (init ++ [chaconBlock k] ++ init ++ [chaconBlock k ++ [1]] ++ init ++ [chaconBlock k]).flatten
          = (init ++ [chaconBlock k]).flatten ++
              (init ++ [chaconBlock k ++ [1]]).flatten ++
              (init ++ [chaconBlock k]).flatten := by
            simp only [List.flatten_append, List.append_assoc]
        _ = chaconBlock (k + j) ++ (chaconBlock (k + j) ++ [1]) ++ chaconBlock (k + j) := by
            rw [h1, h2]
        _ = chaconBlock (k + j) ++ chaconBlock (k + j) ++ [1] ++ chaconBlock (k + j) := by
            simp only [List.append_assoc]
    · intro tile ht
      simp only [List.mem_append, List.mem_singleton] at ht
      have hmem_old : ∀ t ∈ init, chaconBlock k <+: t ∧ t.length ≤ (chaconBlock k).length + 1 :=
        fun t hm => hprops t (List.mem_append_left _ hm)
      rcases ht with ((((hm | rfl) | hm) | rfl) | hm) | rfl
      · exact hmem_old tile hm
      · exact ⟨List.prefix_rfl, Nat.le_succ _⟩
      · exact hmem_old tile hm
      · exact ⟨⟨[1], rfl⟩, by simp⟩
      · exact hmem_old tile hm
      · exact ⟨List.prefix_rfl, Nat.le_succ _⟩

/-- Every `chaconBlock (m + 2)` contains the exact cube `B_m ++ B_m ++ B_m` at offset
`2 * (chaconBlock m).length + 1`. -/
theorem chaconBlock_cube (m : ℕ) :
    ∀ r < 2 * (chaconBlock m).length,
      (chaconBlock (m + 2)).getD (2 * (chaconBlock m).length + 1 + r) 0 =
        (chaconBlock (m + 2)).getD (2 * (chaconBlock m).length + 1 + (chaconBlock m).length + r) 0 := by
  set B := chaconBlock m
  have hB2 : chaconBlock (m + 2) =
      (B ++ B ++ [1]) ++ (B ++ B ++ B) ++ ([1] ++ B ++ [1] ++ chaconBlock (m + 1)) := by
    simp only [chaconBlock, B, List.append_assoc]
  have hpre_len : (B ++ B ++ [1]).length = 2 * B.length + 1 := by simp; ring
  have hget : ∀ u < 3 * B.length,
      (chaconBlock (m + 2)).getD (2 * B.length + 1 + u) 0 = (B ++ B ++ B).getD u 0 := by
    intro u hu
    rw [hB2]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega : (B ++ B ++ [1]).length ≤ 2 * B.length + 1 + u),
        hpre_len, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp; omega : u < (B ++ B ++ B).length)]
  intro r hr
  have h1 := hget r (by omega)
  have h2 := hget (B.length + r) (by omega)
  rw [show 2 * B.length + 1 + B.length + r = 2 * B.length + 1 + (B.length + r) by omega, h1, h2]
  simp only [List.getD_eq_getElem?_getD]
  by_cases hrB : r < B.length
  · rw [List.append_assoc, List.getElem?_append_left hrB]
    rw [List.getElem?_append_right (Nat.le_add_right B.length r), Nat.add_sub_cancel_left,
        List.getElem?_append_left hrB]
  · have hr2 : r - B.length < B.length := by omega
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hrB),
        List.getElem?_append_left hr2]
    rw [List.getElem?_append_right (by omega : B.length ≤ B.length + r),
        Nat.add_sub_cancel_left,
        List.getElem?_append_right (Nat.le_of_not_lt hrB)]

/-- **Binary Chacon orbit-closure exclusion (`chacon_hamming`).**
Uniformly over every orbit-closure point `v` of `chaconWord` and every coding `τ : Fin 2 → Fin b`,
the Hamming distance between `digit x hb` and `τ ∘ v` grows superlogarithmically. -/
theorem chacon_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (v : ℕ → Fin 2), InOrbitClosure chaconWord v →
      ∀ (τ : Fin 2 → Fin b),
        C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  have hsep := separated_of_smoothPartBound hb hbound
  let S : Set (ℕ → Fin b) :=
    { u | ∃ (v : ℕ → Fin 2) (τ : Fin 2 → Fin b), InOrbitClosure chaconWord v ∧ u = fun n => τ (v n) }
  have hmain := superlog_hamming_of_dyadic_hits (digit x hb) S (by
    intro M hM
    -- Window W_m = 2 * L_{m+2} + 2. For M * W_m ≤ N < M * W_{m+1}, L_m ≥ N / (256 * M).
    obtain ⟨t₀, ht₀⟩ := overlap_no_match hsep (300 * M + 4) 1 0
    let m₀ := max t₀ 1
    let W : ℕ → ℕ := fun m => 2 * (chaconBlock (m + 2)).length + 2
    have hW_mono : ∀ m, W m < W (m + 1) := by
      intro m; dsimp [W]; rw [chaconBlock_length_succ (m + 2)]
      have := chaconBlock_length_pos (m + 2); omega
    have hW_step : ∀ m, W (m + 1) ≤ 4 * W m := by
      intro m; dsimp [W]; rw [chaconBlock_length_succ (m + 2)]; omega
    have hW_le_Lm : ∀ m, W m ≤ 32 * (chaconBlock m).length := by
      intro m; dsimp [W]
      rw [chaconBlock_length_succ (m + 1), chaconBlock_length_succ m]
      have := chaconBlock_length_pos m; omega
    refine ⟨M * W m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨v, τ, hv, rfl⟩
    -- Pick the largest m ≥ m₀ with M * W m ≤ N
    have hex_gt : ∃ k, N < M * W k := by
      refine ⟨N, ?_⟩
      have h1 : N < 3 ^ N := Nat.lt_pow_self (by decide : 1 < 3)
      have h2 : 3 ^ N ≤ (chaconBlock (N + 2)).length :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (chaconBlock_length_ge_pow (N + 2))
      dsimp [W]; nlinarith
    set k := Nat.find hex_gt
    have hk_gt : N < M * W k := Nat.find_spec hex_gt
    have hW_le_mono : ∀ a b, a ≤ b → W a ≤ W b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact le_trans ih (hW_mono _).le
    have hk_pos : m₀ < k := by
      by_contra hle
      have h1 : k ≤ m₀ := Nat.le_of_not_lt hle
      have hWle : W k ≤ W m₀ := hW_le_mono k m₀ h1
      have : M * W k ≤ M * W m₀ := Nat.mul_le_mul_left M hWle
      omega
    set m := k - 1
    have hm_ge : m₀ ≤ m := by omega
    have hMW_le : M * W m ≤ N := by
      have hnot : ¬ (N < M * W m) := Nat.find_min hex_gt (by omega : m < k)
      omega
    have hN_lt : N < 4 * M * W m := by
      have h1 : W k = W (m + 1) := by congr 1; omega
      have h2 := hW_step m
      nlinarith
    set Lm := (chaconBlock m).length
    have hLm_ge : t₀ ≤ Lm := by
      have h1 : t₀ ≤ m := le_trans (le_max_left _ _) hm_ge
      have h2 : m ≤ 3 ^ m := (Nat.lt_pow_self (by decide : 1 < 3)).le
      have h3 : 3 ^ m ≤ Lm := chaconBlock_length_ge_pow m
      omega
    have hhit : ∀ j : Fin M,
        1 ≤ hammingInterval (digit x hb) (fun n => τ (v n))
              (N + j.val * W m) (N + (j.val + 1) * W m) := by
      intro j
      obtain ⟨p, hp⟩ := hv (N + j.val * W m) (W m)
      -- Embed [p, p + W m) inside chaconBlock ((m + 2) + (p + W m))
      set big := p + W m
      obtain ⟨init, hflat, hprops⟩ := chaconBlock_tiled (m + 2) big
      have hlen_big : p + ((chaconBlock (m + 2)).length + 1) + (chaconBlock (m + 2)).length ≤
          (init ++ [chaconBlock (m + 2)]).flatten.length := by
        rw [hflat]
        have h0 : p + ((chaconBlock (m + 2)).length + 1) + (chaconBlock (m + 2)).length ≤ p + W m := by
          dsimp [W]; omega
        have h1 : p + W m < 3 ^ (p + W m) := Nat.lt_pow_self (by decide : 1 < 3)
        have h2 : 3 ^ (p + W m) ≤ (chaconBlock (m + 2 + big)).length :=
          le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [big]; omega))
            (chaconBlock_length_ge_pow (m + 2 + big))
        omega
      obtain ⟨q, hq_lo, hq_hi, hq_eq⟩ := tiled_window_contains (0 : Fin 2) (chaconBlock (m + 2))
        ((chaconBlock (m + 2)).length + 1) (init ++ [chaconBlock (m + 2)]) hprops p hlen_big
      set off := q - p
      have hoff_hi : off + (chaconBlock (m + 2)).length ≤ W m := by dsimp [W, off]; omega
      -- So inside [N + j * W m, N + (j + 1) * W m), starting at base = N + j * W m + off,
      -- v agrees with chaconBlock (m + 2)!
      set base := N + j.val * W m + off
      have hv_block : ∀ u < (chaconBlock (m + 2)).length,
          v (base + u) = (chaconBlock (m + 2)).getD u 0 := by
        intro u hu
        have h1 : off + u < W m := by omega
        rw [show base + u = N + j.val * W m + (off + u) by omega, hp (off + u) h1,
            show p + (off + u) = q + u by omega]
        have hqu_lt : q + u < (chaconBlock (m + 2 + big)).length := by
          rw [← hflat] at *; omega
        rw [chaconWord_eq_getD hqu_lt, ← hflat]
        exact hq_eq u hu
      by_contra hzero
      have heq_sub : ∀ n, N + j.val * W m ≤ n → n < N + (j.val + 1) * W m →
          digit x hb n = τ (v n) := by
        intro n hlo hhi
        by_contra hne
        exact hzero (hammingInterval_pos_of_ne (digit x hb) (fun l => τ (v l)) hlo hhi hne)
      have hj1 : (j.val + 1) * W m = j.val * W m + W m := by ring
      set i := base + (2 * Lm + 1)
      have hi_le : i ≤ (300 * M + 4) * Lm := by
        have hjle : (j.val + 1) * W m ≤ M * W m := Nat.mul_le_mul_right _ j.isLt
        have hbase_le : base + (chaconBlock (m + 2)).length ≤ 2 * N := by omega
        have hcube_fit : 2 * Lm + 1 ≤ (chaconBlock (m + 2)).length := by
          rw [chaconBlock_length_succ (m + 1), chaconBlock_length_succ m]; omega
        have hW32 := hW_le_Lm m
        have hi2N : i ≤ 2 * N := by omega
        nlinarith
      apply ht₀ Lm hLm_ge 1 le_rfl le_rfl i hi_le
      intro r hr
      have hr' : r < 2 * Lm := by simpa using hr
      have hfit1 : 2 * Lm + 1 + r < (chaconBlock (m + 2)).length := by
        rw [chaconBlock_length_succ (m + 1), chaconBlock_length_succ m]; omega
      have hfit2 : 2 * Lm + 1 + Lm + r < (chaconBlock (m + 2)).length := by
        rw [chaconBlock_length_succ (m + 1), chaconBlock_length_succ m]; omega
      have hlo1 : N + j.val * W m ≤ i + r := by omega
      have hhi1 : i + r < N + (j.val + 1) * W m := by omega
      have hlo2 : N + j.val * W m ≤ i + 1 * Lm + r := by omega
      have hhi2 : i + 1 * Lm + r < N + (j.val + 1) * W m := by omega
      rw [heq_sub _ hlo1 hhi1, heq_sub _ hlo2 hhi2]
      congr 1
      rw [show i + r = base + (2 * Lm + 1 + r) by omega,
          show i + 1 * Lm + r = base + (2 * Lm + 1 + Lm + r) by omega,
          hv_block _ hfit1, hv_block _ hfit2]
      exact chaconBlock_cube m r hr'
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun j => (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
          (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_Ico] at hz₁ hz₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * W m ≤ j₂.val * W m := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j₂.val + 1) * W m ≤ j₁.val * W m := Nat.mul_le_mul_right _ hlt
        omega
    have hsub : (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
            (fun n => digit x hb n ≠ τ (v n))) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => digit x hb n ≠ τ (v n)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
      have hjle : (j.val + 1) * W m ≤ M * W m := Nat.mul_le_mul_right _ j.isLt
      exact ⟨⟨by omega, by omega⟩, hzj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n))
            (N + j.val * W m) (N + (j.val + 1) * W m) :=
            Finset.sum_le_sum fun j _ => hhit j
      _ = (Finset.univ.biUnion fun j : Fin M =>
            (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
              (fun n => digit x hb n ≠ τ (v n))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := Finset.card_le_card hsub)
  intro C
  obtain ⟨N₁, hN₁⟩ := hmain C
  exact ⟨N₁, fun N hN v hv τ => hN₁ N hN _ ⟨v, τ, hv, rfl⟩⟩

/-! ### 5.6 Tribonacci Substitution Word -/

/-- Tribonacci morphism `0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0`. -/
def tribStep : Fin 3 → List (Fin 3)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [0, 2]
  | ⟨2, _⟩ => [0]

def tribMorph (w : List (Fin 3)) : List (Fin 3) :=
  w.flatMap tribStep

def tribIter : ℕ → List (Fin 3) → List (Fin 3)
  | 0, w => w
  | k + 1, w => tribMorph (tribIter k w)

/-- The `m`-th Tribonacci word `T_m = σ^m(0)`. -/
def tribBlock (m : ℕ) : List (Fin 3) :=
  tribIter m [0]

theorem tribMorph_append (w₁ w₂ : List (Fin 3)) :
    tribMorph (w₁ ++ w₂) = tribMorph w₁ ++ tribMorph w₂ :=
  List.flatMap_append

theorem tribIter_append (k : ℕ) (w₁ w₂ : List (Fin 3)) :
    tribIter k (w₁ ++ w₂) = tribIter k w₁ ++ tribIter k w₂ := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp [tribIter]; rw [ih, tribMorph_append]

theorem tribIter_add (k j : ℕ) (w : List (Fin 3)) :
    tribIter (k + j) w = tribIter k (tribIter j w) := by
  induction k with
  | zero => simp [tribIter]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega]
    dsimp [tribIter]
    rw [ih]

theorem tribMorph_prefix {w₁ w₂ : List (Fin 3)} (h : w₁ <+: w₂) :
    tribMorph w₁ <+: tribMorph w₂ := by
  rcases h with ⟨rest, rfl⟩
  exact ⟨tribMorph rest, (tribMorph_append w₁ rest).symm⟩

theorem tribIter_prefix (k : ℕ) {w₁ w₂ : List (Fin 3)} (h : w₁ <+: w₂) :
    tribIter k w₁ <+: tribIter k w₂ := by
  induction k with
  | zero => exact h
  | succ k ih => exact tribMorph_prefix ih

theorem tribBlock_rec (m : ℕ) :
    tribBlock (m + 3) = tribBlock (m + 2) ++ tribBlock (m + 1) ++ tribBlock m := by
  induction m with
  | zero => decide
  | succ m ih =>
    change tribMorph (tribBlock (m + 3)) =
      tribMorph (tribBlock (m + 2)) ++ tribMorph (tribBlock (m + 1)) ++ tribMorph (tribBlock m)
    rw [ih, tribMorph_append, tribMorph_append]

theorem tribBlock_length_rec (m : ℕ) :
    (tribBlock (m + 3)).length =
      (tribBlock (m + 2)).length + (tribBlock (m + 1)).length + (tribBlock m).length := by
  rw [tribBlock_rec]; simp [Nat.add_assoc]

theorem tribBlock_prefix_succ (m : ℕ) : tribBlock m <+: tribBlock (m + 1) := by
  match m with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    refine ⟨tribBlock (m + 1) ++ tribBlock m, ?_⟩
    rw [tribBlock_rec m, List.append_assoc]

theorem tribBlock_prefix_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tribBlock m₁ <+: tribBlock m₂ := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (tribBlock_prefix_succ _)

theorem tribBlock_length_bounds (m : ℕ) :
    m + 1 ≤ (tribBlock m).length ∧ (tribBlock (m + 1)).length ≤ 2 * (tribBlock m).length := by
  suffices h : ∀ n,
      (n + 1 ≤ (tribBlock n).length ∧ (tribBlock (n + 1)).length ≤ 2 * (tribBlock n).length) ∧
      (n + 2 ≤ (tribBlock (n + 1)).length ∧ (tribBlock (n + 2)).length ≤ 2 * (tribBlock (n + 1)).length) ∧
      (n + 3 ≤ (tribBlock (n + 2)).length ∧ (tribBlock (n + 3)).length ≤ 2 * (tribBlock (n + 2)).length) by
    exact (h m).1
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    refine ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ?_, ?_⟩
    · rw [tribBlock_length_rec n]; omega
    · have hrec1 := tribBlock_length_rec (n + 1)
      have hrec0 := tribBlock_length_rec n
      have he4 : n + 1 + 3 = n + 4 := by omega
      have he3 : n + 1 + 2 = n + 3 := by omega
      have he2 : n + 1 + 1 = n + 2 := by omega
      rw [he4, he3, he2] at hrec1
      rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega]
      omega

/-- The Tribonacci infinite word `n ↦ (tribBlock n)[n]`. -/
def tribonacciWord (n : ℕ) : Fin 3 :=
  (tribBlock n).getD n 0

theorem tribonacciWord_eq_getD {m n : ℕ} (hn : n < (tribBlock m).length) :
    tribonacciWord n = (tribBlock m).getD n 0 := by
  have hn_lt : n < (tribBlock n).length := (tribBlock_length_bounds n).1
  dsimp [tribonacciWord]
  rcases le_total n m with hle | hle
  · rcases tribBlock_prefix_le hle with ⟨rest, hrest⟩
    rw [← hrest]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn_lt]
  · rcases tribBlock_prefix_le hle with ⟨rest, hrest⟩
    rw [← hrest]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

/-- Exact base witness `T_8[0..51) = T_6 ++ T_3 = T_8[44..95)`, proved via `T_3 ++ T_3 <+: T_5`
and lifted by `tribMorph`-inflation to all `m ≥ 6`. -/
theorem trib_square_prefix_base : tribBlock 3 ++ tribBlock 3 <+: tribBlock 5 := by
  decide

theorem trib_square_prefix (m : ℕ) (hm : 6 ≤ m) :
    tribBlock (m - 3) ++ tribBlock (m - 3) <+: tribBlock (m - 1) := by
  have h1 := tribIter_prefix (m - 6) trib_square_prefix_base
  rw [tribIter_append] at h1
  have ha : tribIter (m - 6) (tribBlock 3) = tribBlock (m - 3) := by
    dsimp [tribBlock]; rw [← tribIter_add]; congr 1; omega
  have hb : tribIter (m - 6) (tribBlock 5) = tribBlock (m - 1) := by
    dsimp [tribBlock]; rw [← tribIter_add]; congr 1; omega
  rwa [ha, hb] at h1

/-- Inductive Tribonacci overlap: for all `m ≥ 6`, `T_{m+2}` matches at offset `0` and offset `|T_m|`
across length `|T_m| + |T_{m-3}|`. -/
theorem tribBlock_overlap (m : ℕ) (hm : 6 ≤ m) :
    ∀ r < (tribBlock m).length + (tribBlock (m - 3)).length,
      (tribBlock (m + 2)).getD r 0 =
        (tribBlock (m + 2)).getD ((tribBlock m).length + r) 0 := by
  have hm_eq : m = (m - 3) + 3 := by omega
  have hTm : tribBlock m = tribBlock (m - 1) ++ tribBlock (m - 2) ++ tribBlock (m - 3) := by
    simpa [show (m - 3) + 3 = m by omega, show (m - 3) + 2 = m - 1 by omega,
           show (m - 3) + 1 = m - 2 by omega] using tribBlock_rec (m - 3)
  have hTm1 : tribBlock (m + 1) = tribBlock m ++ tribBlock (m - 1) ++ tribBlock (m - 2) := by
    simpa [show (m - 2) + 3 = m + 1 by omega, show (m - 2) + 2 = m by omega,
           show (m - 2) + 1 = m - 1 by omega] using tribBlock_rec (m - 2)
  have hTm2 : tribBlock (m + 2) = tribBlock (m + 1) ++ tribBlock m ++ tribBlock (m - 1) := by
    simpa [show (m - 1) + 3 = m + 2 by omega, show (m - 1) + 2 = m + 1 by omega,
           show (m - 1) + 1 = m by omega] using tribBlock_rec (m - 1)
  -- Prefix 1: T_m ++ T_{m-3} <+: T_{m+2}
  have hpre1 : tribBlock m ++ tribBlock (m - 3) <+: tribBlock (m + 2) := by
    rcases tribBlock_prefix_le (show m - 3 ≤ m - 1 by omega) with ⟨r1, hr1⟩
    refine ⟨r1 ++ tribBlock (m - 2) ++ tribBlock m ++ tribBlock (m - 1), ?_⟩
    rw [hTm2, hTm1, ← hr1]
    simp only [List.append_assoc]
  -- Prefix 2: T_m ++ T_{m-3} <+: T_{m-1} ++ T_{m-2} ++ T_m ++ T_{m-1} (the tail of T_{m+2} after T_m)
  have hpre2 : tribBlock m ++ tribBlock (m - 3) <+:
      tribBlock (m - 1) ++ tribBlock (m - 2) ++ tribBlock m ++ tribBlock (m - 1) := by
    rcases trib_square_prefix m hm with ⟨r2, hr2⟩
    rcases tribBlock_prefix_le (show m - 1 ≤ m by omega) with ⟨r3, hr3⟩
    refine ⟨r2 ++ r3 ++ tribBlock (m - 1), ?_⟩
    have hlhs : tribBlock m ++ tribBlock (m - 3) =
        tribBlock (m - 1) ++ tribBlock (m - 2) ++ (tribBlock (m - 3) ++ tribBlock (m - 3)) := by
      rw [hTm]; simp only [List.append_assoc]
    rw [hlhs, ← hr3, ← hr2]
    simp only [List.append_assoc]
  have htail : tribBlock (m + 2) =
      tribBlock m ++ (tribBlock (m - 1) ++ tribBlock (m - 2) ++ tribBlock m ++ tribBlock (m - 1)) := by
    rw [hTm2, hTm1]; simp only [List.append_assoc]
  intro r hr
  have hr_len : r < (tribBlock m ++ tribBlock (m - 3)).length := by simpa using hr
  rcases hpre1 with ⟨u1, hu1⟩
  rcases hpre2 with ⟨u2, hu2⟩
  simp only [List.getD_eq_getElem?_getD]
  have hl : (tribBlock (m + 2))[r]? = (tribBlock m ++ tribBlock (m - 3))[r]? := by
    rw [← hu1, List.getElem?_append_left hr_len]
  have hr_eq : (tribBlock (m + 2))[(tribBlock m).length + r]? =
      (tribBlock m ++ tribBlock (m - 3))[r]? := by
    rw [htail, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        ← hu2, List.getElem?_append_left hr_len]
  rw [hl, hr_eq]

/-- Every `tribBlock j` decomposes into pieces from `{[0], [0, 1], [0, 2]}`. -/
private theorem tribBlock_pieces (j : ℕ) :
    ∃ pieces : List (List (Fin 3)),
      pieces.flatten = tribBlock j ∧
      ∀ p ∈ pieces, p = [0] ∨ p = [0, 1] ∨ p = [0, 2] := by
  induction j with
  | zero => exact ⟨[[0]], by decide, fun p hp => by simp at hp; exact Or.inl hp⟩
  | succ j ih =>
    rcases ih with ⟨pieces, hflat, hprops⟩
    let stepPiece : List (Fin 3) → List (List (Fin 3))
      | [0] => [[0, 1]]
      | [0, 1] => [[0, 1], [0, 2]]
      | _ => [[0, 1], [0]]
    refine ⟨pieces.flatMap stepPiece, ?_, ?_⟩
    · change (pieces.flatMap stepPiece).flatten = tribMorph (tribBlock j)
      rw [← hflat]
      clear hflat
      induction pieces with
      | nil => rfl
      | cons hd tl iht =>
        have hhd := hprops hd (List.mem_cons_self ..)
        have htl := iht (fun p hp => hprops p (List.mem_cons_of_mem hd hp))
        simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, tribMorph_append, htl]
        congr 1
        rcases hhd with rfl | rfl | rfl <;> decide
    · intro q hq
      rcases List.mem_flatMap.mp hq with ⟨p, hp, hqp⟩
      rcases hprops p hp with rfl | rfl | rfl <;> simp [stepPiece] at hqp <;> tauto

/-- Every `tribBlock (k + j)` decomposes into tiles starting with `tribBlock k` of length
at most `2 * (tribBlock k).length`. -/
theorem tribBlock_tiled (k j : ℕ) :
    ∃ tiles : List (List (Fin 3)),
      tiles.flatten = tribBlock (k + j) ∧
      ∀ tile ∈ tiles, tribBlock k <+: tile ∧ tile.length ≤ 2 * (tribBlock k).length := by
  obtain ⟨pieces, hflat, hprops⟩ := tribBlock_pieces j
  refine ⟨pieces.map (tribIter k), ?_, ?_⟩
  · have hiter_flat : ∀ ps : List (List (Fin 3)),
        (ps.map (tribIter k)).flatten = tribIter k ps.flatten := by
      intro ps
      induction ps with
      | nil => simp; clear hflat hprops; induction k with
        | zero => rfl
        | succ k ih => dsimp [tribIter]; rw [ih]; rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.flatten_cons, tribIter_append, ih]
    rw [hiter_flat, hflat]
    dsimp [tribBlock]; rw [← tribIter_add]
  · intro tile htile
    rcases List.mem_map.mp htile with ⟨p, hp, rfl⟩
    have hpre0 : [0] <+: p := by
      rcases hprops p hp with rfl | rfl | rfl
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[2], rfl⟩
    refine ⟨tribIter_prefix k hpre0, ?_⟩
    rcases hprops p hp with rfl | rfl | rfl
    · change (tribBlock k).length ≤ 2 * (tribBlock k).length; omega
    · have heq : tribIter k [0, 1] = tribBlock (k + 1) := by
        change tribIter k (tribIter 1 [0]) = tribIter (k + 1) [0]
        rw [← tribIter_add]
      rw [heq]; exact (tribBlock_length_bounds k).2
    · have hlen_le : (tribIter k [0, 2]).length ≤ (tribIter k [0, 1]).length := by
        cases k with
        | zero => decide
        | succ k =>
          have h1 : tribIter (k + 1) [0, 2] = tribBlock (k + 1) ++ tribBlock k := by
            rw [show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl, tribIter_append]
            have h2 : tribIter (k + 1) [2] = tribBlock k := by
              change tribIter (k + 1) [2] = tribIter k [0]
              rw [tribIter_add k 1 [2]]
              rfl
            rw [h2]; rfl
          have h2 : tribIter (k + 1) [0, 1] = tribBlock (k + 2) := by
            change tribIter (k + 1) (tribIter 1 [0]) = tribIter (k + 2) [0]
            rw [← tribIter_add]
          rw [h1, h2]
          cases k with
          | zero => decide
          | succ k => rw [tribBlock_length_rec k]; simp
      have h01 : tribIter k [0, 1] = tribBlock (k + 1) := by
        change tribIter k (tribIter 1 [0]) = tribIter (k + 1) [0]
        rw [← tribIter_add]
      rw [h01] at hlen_le
      exact hlen_le.trans (tribBlock_length_bounds k).2

/-- **Tribonacci orbit-closure exclusion (`tribonacci_hamming`).**
Uniformly over every orbit-closure point `v` of `tribonacciWord` and every coding `τ : Fin 3 → Fin b`,
the Hamming distance between `digit x hb` and `τ ∘ v` grows superlogarithmically. -/
theorem tribonacci_hamming {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ C : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (v : ℕ → Fin 3), InOrbitClosure tribonacciWord v →
      ∀ (τ : Fin 3 → Fin b),
        C * Real.log N ≤ (hammingCount (digit x hb) (fun n => τ (v n)) N : ℝ) := by
  have hsep := separated_of_smoothPartBound hb hbound
  let S : Set (ℕ → Fin b) :=
    { u | ∃ (v : ℕ → Fin 3) (τ : Fin 3 → Fin b), InOrbitClosure tribonacciWord v ∧ u = fun n => τ (v n) }
  have hmain := superlog_hamming_of_dyadic_hits (digit x hb) S (by
    intro M hM
    -- Window W m = 3 * |T_{m+2}|. Notice |T_{m+2}| ≤ 4 * |T_m|, |T_m| ≤ 8 * |T_{m-3}|!
    let W : ℕ → ℕ := fun m => 3 * (tribBlock (m + 2)).length
    let ε : ℝ := 1 / (64 * (48 * M + 4 : ℕ))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N₀, hN₀⟩ := hsep ε hε
    let m₀ := max N₀ 6
    have hW_mono : ∀ m, W m < W (m + 1) := by
      intro m; dsimp [W]
      rw [show m + 1 + 2 = m + 3 by omega]
      have hlt : (tribBlock (m + 2)).length < (tribBlock (m + 3)).length := by
        rw [tribBlock_length_rec m]
        have h1 := (tribBlock_length_bounds (m + 1)).1
        have h2 := (tribBlock_length_bounds m).1
        omega
      omega
    have hW_step : ∀ m, W (m + 1) ≤ 2 * W m := by
      intro m; dsimp [W]
      rw [show m + 1 + 2 = (m + 2) + 1 by omega]
      have := (tribBlock_length_bounds (m + 2)).2; omega
    have hW_le_Lm : ∀ m, W m ≤ 12 * (tribBlock m).length := by
      intro m; dsimp [W]
      have h1 := (tribBlock_length_bounds m).2
      have h2 := (tribBlock_length_bounds (m + 1)).2
      rw [show m + 1 + 1 = m + 2 by omega] at h2
      omega
    have hW_le_mono : ∀ a b, a ≤ b → W a ≤ W b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact le_trans ih (hW_mono _).le
    refine ⟨M * W m₀, fun N hN u hu => ?_⟩
    rcases hu with ⟨v, τ, hv, rfl⟩
    have hex_gt : ∃ k, N < M * W k := by
      refine ⟨N, ?_⟩
      have h1 := (tribBlock_length_bounds (N + 2)).1
      dsimp [W]; nlinarith
    set k := Nat.find hex_gt
    have hk_gt : N < M * W k := Nat.find_spec hex_gt
    have hk_pos : m₀ < k := by
      by_contra hle
      have h1 : k ≤ m₀ := Nat.le_of_not_lt hle
      have hWle : W k ≤ W m₀ := hW_le_mono k m₀ h1
      have : M * W k ≤ M * W m₀ := Nat.mul_le_mul_left M hWle
      omega
    set m := k - 1
    have hm_ge : m₀ ≤ m := by omega
    have hm6 : 6 ≤ m := le_trans (le_max_right _ _) hm_ge
    have hMW_le : M * W m ≤ N := by
      have hnot : ¬ (N < M * W m) := Nat.find_min hex_gt (by omega : m < k)
      omega
    have hN_lt : N < 2 * M * W m := by
      have h1 : W k = W (m + 1) := by congr 1; omega
      have h2 := hW_step m
      nlinarith
    set Lm := (tribBlock m).length
    set Lm3 := (tribBlock (m - 3)).length
    have hLm_le_8 : Lm ≤ 8 * Lm3 := by
      have h1 := (tribBlock_length_bounds (m - 3)).2
      have h2 := (tribBlock_length_bounds (m - 2)).2
      have h3 := (tribBlock_length_bounds (m - 1)).2
      have he1 : m - 3 + 1 = m - 2 := by omega
      have he2 : m - 2 + 1 = m - 1 := by omega
      have he3 : m - 1 + 1 = m := by omega
      rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
      dsimp [Lm, Lm3]; omega
    have hLm_ge_N₀ : N₀ ≤ Lm := by
      have h1 : N₀ ≤ m := le_trans (le_max_left _ _) hm_ge
      have h2 := (tribBlock_length_bounds m).1
      omega
    have hhit : ∀ j : Fin M,
        1 ≤ hammingInterval (digit x hb) (fun n => τ (v n))
              (N + j.val * W m) (N + (j.val + 1) * W m) := by
      intro j
      obtain ⟨p, hp⟩ := hv (N + j.val * W m) (W m)
      set big := p + W m
      obtain ⟨tiles, hflat, hprops⟩ := tribBlock_tiled (m + 2) big
      have hlen_big : p + 2 * (tribBlock (m + 2)).length + (tribBlock (m + 2)).length ≤
          tiles.flatten.length := by
        rw [hflat]
        have h0 : p + 2 * (tribBlock (m + 2)).length + (tribBlock (m + 2)).length ≤ m + 2 + big + 1 := by
          dsimp [big, W]; omega
        have h1 := (tribBlock_length_bounds (m + 2 + big)).1
        omega
      obtain ⟨q, hq_lo, hq_hi, hq_eq⟩ := tiled_window_contains (0 : Fin 3) (tribBlock (m + 2))
        (2 * (tribBlock (m + 2)).length) tiles hprops p hlen_big
      set off := q - p
      have hoff_hi : off + (tribBlock (m + 2)).length ≤ W m := by dsimp [W, off]; omega
      set base := N + j.val * W m + off
      have hv_block : ∀ u < (tribBlock (m + 2)).length,
          v (base + u) = (tribBlock (m + 2)).getD u 0 := by
        intro u hu
        have h1 : off + u < W m := by omega
        rw [show base + u = N + j.val * W m + (off + u) by omega, hp (off + u) h1,
            show p + (off + u) = q + u by omega]
        have hqu_lt : q + u < (tribBlock (m + 2 + big)).length := by
          rw [← hflat] at *; omega
        rw [tribonacciWord_eq_getD hqu_lt, ← hflat]
        exact hq_eq u hu
      by_contra hzero
      have heq_sub : ∀ n, N + j.val * W m ≤ n → n < N + (j.val + 1) * W m →
          digit x hb n = τ (v n) := by
        intro n hlo hhi
        by_contra hne
        exact hzero (hammingInterval_pos_of_ne (digit x hb) (fun l => τ (v l)) hlo hhi hne)
      have hfit : 2 * Lm + Lm3 ≤ (tribBlock (m + 2)).length := by
        have h1 := tribBlock_length_rec (m - 1)
        have h2 := tribBlock_length_rec (m - 2)
        have he1 : m - 1 + 3 = m + 2 := by omega
        have he2 : m - 1 + 2 = m + 1 := by omega
        have he3 : m - 1 + 1 = m := by omega
        have he4 : m - 2 + 3 = m + 1 := by omega
        have he5 : m - 2 + 2 = m := by omega
        have he6 : m - 2 + 1 = m - 1 := by omega
        rw [he1, he2, he3] at h1; rw [he4, he5, he6] at h2
        have h3 : Lm3 ≤ (tribBlock (m - 1)).length := by
          have := (tribBlock_prefix_le (show m - 3 ≤ m - 1 by omega)).length_le
          exact this
        dsimp [Lm, Lm3] at *; omega
      have hj1 : (j.val + 1) * W m = j.val * W m + W m := by ring
      have hmatch : Match (digit x hb) base (base + Lm) (Lm + Lm3) := by
        intro r hr
        have hlo1 : N + j.val * W m ≤ base + r := by omega
        have hhi1 : base + r < N + (j.val + 1) * W m := by omega
        have hlo2 : N + j.val * W m ≤ base + Lm + r := by omega
        have hhi2 : base + Lm + r < N + (j.val + 1) * W m := by omega
        rw [heq_sub _ hlo1 hhi1, heq_sub _ hlo2 hhi2]
        congr 1
        rw [hv_block r (by omega), show base + Lm + r = base + (Lm + r) by omega,
            hv_block (Lm + r) (by omega)]
        exact tribBlock_overlap m hm6 r hr
      have hLm_pos : 0 < Lm := by
        have := (tribBlock_length_bounds m).1; omega
      have hbd := hN₀ base (base + Lm) (Lm + Lm3) (by omega) (by omega) hmatch
      have hsub : base + Lm - base = Lm := Nat.add_sub_cancel_left base Lm
      rw [hsub] at hbd
      have hbase_le : base + Lm ≤ (48 * M + 4) * Lm := by
        have hjle : (j.val + 1) * W m ≤ M * W m := Nat.mul_le_mul_right _ j.isLt
        have hb2N : base + (tribBlock (m + 2)).length ≤ 2 * N := by omega
        have hW12 := hW_le_Lm m
        have hblm : base + Lm ≤ 2 * N := by omega
        nlinarith
      have hεj : ε * ((base + Lm : ℕ) : ℝ) ≤ (Lm : ℝ) / 64 := by
        have h1 : ((base + Lm : ℕ) : ℝ) ≤ ((48 * M + 4 : ℕ) : ℝ) * (Lm : ℝ) := by
          exact_mod_cast hbase_le
        dsimp [ε]
        calc (1 / (64 * ((48 * M + 4 : ℕ) : ℝ))) * ((base + Lm : ℕ) : ℝ)
            ≤ (1 / (64 * ((48 * M + 4 : ℕ) : ℝ))) * (((48 * M + 4 : ℕ) : ℝ) * (Lm : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (Lm : ℝ) / 64 := by field_simp
      have hLm_le8R : (Lm : ℝ) ≤ 8 * (Lm3 : ℝ) := by exact_mod_cast hLm_le_8
      have hLm3_pos : (0 : ℝ) < Lm3 := by
        have := (tribBlock_length_bounds (m - 3)).1; exact_mod_cast (show 0 < Lm3 by omega)
      push_cast at hbd hεj
      linarith
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun j => (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
          (fun n => digit x hb n ≠ τ (v n))) := by
      intro j₁ _ j₂ _ hne
      apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_Ico] at hz₁ hz₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * W m ≤ j₂.val * W m := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j₂.val + 1) * W m ≤ j₁.val * W m := Nat.mul_le_mul_right _ hlt
        omega
    have hsub : (Finset.univ.biUnion fun j : Fin M =>
          (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
            (fun n => digit x hb n ≠ τ (v n))) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => digit x hb n ≠ τ (v n)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hzj ⊢
      have hjle : (j.val + 1) * W m ≤ M * W m := Nat.mul_le_mul_right _ j.isLt
      exact ⟨⟨by omega, by omega⟩, hzj.2⟩
    calc M = ∑ _j : Fin M, 1 := by simp
      _ ≤ ∑ j : Fin M, hammingInterval (digit x hb) (fun n => τ (v n))
            (N + j.val * W m) (N + (j.val + 1) * W m) :=
            Finset.sum_le_sum fun j _ => hhit j
      _ = (Finset.univ.biUnion fun j : Fin M =>
            (Finset.Ico (N + j.val * W m) (N + (j.val + 1) * W m)).filter
              (fun n => digit x hb n ≠ τ (v n))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ hammingInterval (digit x hb) (fun n => τ (v n)) N (2 * N) := Finset.card_le_card hsub)
  intro C
  obtain ⟨N₁, hN₁⟩ := hmain C
  exact ⟨N₁, fun N hN v hv τ => hN₁ N hN _ ⟨v, τ, hv, rfl⟩⟩

end ComplexityThreshold
