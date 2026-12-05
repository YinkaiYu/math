import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace ComplexityThreshold

/-!
# Full Column Rank of Rudin–Shapiro Block Matrices

This module formalizes the signed Rudin–Shapiro sequence `rs : ℕ → ℤ`, its equivalence
with the binary `11`-occurrence parity characterization `count11`, the scale-`2^m`
half-block product identity, and the all-degree full column rank theorem
`rs_matrix_injective` (together with its arbitrary-scale half-block shift corollary
`rs_block_matrix_injective`).
-/

/-- Signed Rudin–Shapiro sequence defined by `rs 0 = 1`, `rs (2n) = rs n`, and
`rs (2n + 1) = (-1)^n * rs n`. -/
def rs : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        rs ((n + 1) / 2)
      else
        ((-1 : ℤ) ^ ((n + 1) / 2)) * rs ((n + 1) / 2)

/-- Number of (possibly overlapping) occurrences of the pattern `11` in the binary
expansion of `n`. -/
def count11 : ℕ → ℕ
  | 0 => 0
  | n + 1 => count11 ((n + 1) / 2) + if (n + 1) % 4 = 3 then 1 else 0

@[simp]
theorem rs_zero : rs 0 = 1 := by
  rw [rs]

@[simp]
theorem rs_two_mul (n : ℕ) : rs (2 * n) = rs n := by
  cases n with
  | zero => rfl
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, rs]
      have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
      have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
      simp [hmod, hdiv]

@[simp]
theorem rs_two_mul_add_one (n : ℕ) : rs (2 * n + 1) = (-1 : ℤ) ^ n * rs n := by
  rw [rs]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

@[simp]
theorem rs_one : rs 1 = 1 := by
  simpa using rs_two_mul_add_one 0

@[simp]
theorem count11_zero : count11 0 = 0 := by
  rw [count11]

@[simp]
theorem count11_two_mul (n : ℕ) : count11 (2 * n) = count11 n := by
  cases n with
  | zero => rfl
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, count11]
      have hmod : ((2 * k + 1) + 1) % 4 ≠ 3 := by omega
      have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
      simp [hmod, hdiv]

@[simp]
theorem count11_two_mul_add_one (n : ℕ) :
    count11 (2 * n + 1) = count11 n + if n % 2 = 1 then 1 else 0 := by
  rw [count11]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hiff : ((2 * n + 1) % 4 = 3) ↔ (n % 2 = 1) := by omega
  simp [hdiv, hiff]

private theorem neg_one_pow_mod_two (n : ℕ) :
    (-1 : ℤ) ^ (if n % 2 = 1 then 1 else 0) = (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte, pow_zero]
    rw [← two_mul, pow_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [hmod, ↓reduceIte, pow_one]
    rw [pow_add, pow_mul]
    norm_num

/-- Equivalence between the recursive definition `rs` and `(-1) ^ count11 n`. -/
theorem rs_eq_neg_one_pow_count11 : ∀ n : ℕ, rs n = (-1 : ℤ) ^ count11 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk : k < k + k := by omega
          rw [← two_mul, rs_two_mul, count11_two_mul]
          exact ih k hk
        · have hk : k < 2 * k + 1 := by omega
          rw [rs_two_mul_add_one, count11_two_mul_add_one, pow_add, ih k hk,
            neg_one_pow_mod_two, mul_comm]

theorem rs_eq_one_or_neg_one (n : ℕ) : rs n = 1 ∨ rs n = -1 := by
  rw [rs_eq_neg_one_pow_count11]
  exact neg_one_pow_eq_or ℤ (count11 n)

@[simp]
theorem rs_sq (n : ℕ) : rs n * rs n = 1 := by
  rcases rs_eq_one_or_neg_one n with h | h <;> simp [h]

theorem rs_ne_zero (n : ℕ) : rs n ≠ 0 := by
  rcases rs_eq_one_or_neg_one n with h | h <;> simp [h]

theorem rs_cast_ne_zero (n : ℕ) : (rs n : ℚ) ≠ 0 := by
  exact_mod_cast rs_ne_zero n

/-- Core scale-`2^m` half-block factorization: stripping the low `m` bits splits off `rs r`,
leaving the single carry-interaction bit `(2 * r) / 2 ^ m` attached to `2 * N`. -/
theorem rs_half_block_mul :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {r : ℕ}, r < 2 ^ m → ∀ N : ℕ,
      rs (N * 2 ^ m + r) = rs r * rs (2 * N + (2 * r) / 2 ^ m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · intro r hr N
        have hr' : r = 0 ∨ r = 1 := by omega
        rcases hr' with rfl | rfl
        · simp [mul_comm]
        · simp [mul_comm]
      · intro r hr N
        have hm1 : 1 ≤ m := hmpos
        have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
        have h2m_even : 2 ∣ 2 ^ m := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
          refine ⟨2 ^ k, ?_⟩
          ring
        obtain ⟨u, hu⟩ := h2m_even
        set q := r / 2 with hq_def
        have hq : q < 2 ^ m := by
          have : r < 2 * 2 ^ m := by simpa [pow_succ, mul_comm] using hr
          omega
        have htop_even : (2 * (2 * q)) / 2 ^ (m + 1) = (2 * q) / 2 ^ m := by
          rw [pow_succ, mul_comm (2 ^ m) 2]
          exact Nat.mul_div_mul_left (2 * q) (2 ^ m) (by norm_num)
        have htop_odd : (2 * (2 * q + 1)) / 2 ^ (m + 1) = (2 * q) / 2 ^ m := by
          rw [pow_succ, mul_comm (2 ^ m) 2]
          have h1 : (2 * (2 * q + 1)) / (2 * 2 ^ m) = (2 * q + 1) / 2 ^ m :=
            Nat.mul_div_mul_left (2 * q + 1) (2 ^ m) (by norm_num)
          rw [h1, hu, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          omega
        rcases Nat.even_or_odd r with ⟨q', hq'⟩ | ⟨q', hq'⟩
        · have hr_eq : r = 2 * q := by omega
          rw [hr_eq, htop_even]
          have hlhs : N * 2 ^ (m + 1) + 2 * q = 2 * (N * 2 ^ m + q) := by
            rw [pow_succ]; ring
          rw [hlhs, rs_two_mul, rs_two_mul]
          exact ih hm1 hq N
        · have hr_eq : r = 2 * q + 1 := by omega
          rw [hr_eq, htop_odd]
          have hlhs : N * 2 ^ (m + 1) + (2 * q + 1) = 2 * (N * 2 ^ m + q) + 1 := by
            rw [pow_succ]; ring
          rw [hlhs, rs_two_mul_add_one, rs_two_mul_add_one]
          have hsign : (-1 : ℤ) ^ (N * 2 ^ m + q) = (-1 : ℤ) ^ q := by
            rw [pow_add, hu]
            have : (-1 : ℤ) ^ (N * (2 * u)) = 1 := by
              rw [show N * (2 * u) = 2 * (N * u) by ring, pow_mul]
              norm_num
            rw [this, one_mul]
          rw [hsign, ih hm1 hq N, mul_assoc]

/-- **Half-Block Product Identity:** for `m ≥ 1`, `t = 2 ^ m`, `r < t`, and `h = (2 * r) / t`,
we have `rs ((M + v) * t + r) = rs r * rs (2 * M + h + 2 * v)`. -/
theorem rs_half_block_product {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : r < 2 ^ m) (M v : ℕ) :
    rs ((M + v) * 2 ^ m + r) = rs r * rs (2 * M + (2 * r) / 2 ^ m + 2 * v) := by
  have h := rs_half_block_mul hm hr (M + v)
  have hidx : 2 * (M + v) + (2 * r) / 2 ^ m = 2 * M + (2 * r) / 2 ^ m + 2 * v := by omega
  simpa [hidx] using h

private theorem sum_range_two_mul_add_one (f : ℕ → ℚ) :
    ∀ d : ℕ, ∑ v ∈ Finset.range (2 * d + 1), f v =
      ∑ r ∈ Finset.range (d + 1), f (2 * r) + ∑ r ∈ Finset.range d, f (2 * r + 1)
  | 0 => by simp
  | d + 1 => by
      have h1 : 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul_add_one f d, Finset.sum_range_succ (fun r => f (2 * r)) (d + 1),
        Finset.sum_range_succ (fun r => f (2 * r + 1)) d]
      have h2 : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
      rw [h2]
      ring

private theorem sum_range_two_mul_add_two (f : ℕ → ℚ) (d : ℕ) :
    ∑ v ∈ Finset.range (2 * d + 2), f v =
      ∑ r ∈ Finset.range (d + 1), f (2 * r) + ∑ r ∈ Finset.range (d + 1), f (2 * r + 1) := by
  have h1 : 2 * d + 2 = (2 * d + 1) + 1 := by omega
  rw [h1, Finset.sum_range_succ, sum_range_two_mul_add_one f d,
    Finset.sum_range_succ (fun r => f (2 * r + 1)) d]
  ring

private theorem rs_even_pair_decouple_even_g {d k : ℕ} {c : ℕ → ℚ}
    (heven : ∑ v ∈ Finset.range (2 * d + 1), c v * (rs (2 * k + 2 * v) : ℚ) = 0)
    (hodd : ∑ v ∈ Finset.range (2 * d + 1), c v * (rs (2 * k + 1 + 2 * v) : ℚ) = 0) :
    ∑ r ∈ Finset.range d, c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0 := by
  have heven' :
      ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) +
      ∑ r ∈ Finset.range d, c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0 := by
    rw [sum_range_two_mul_add_one] at heven
    convert heven using 2
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 2 * (2 * r) = 2 * (k + 2 * r) := by omega
      rw [hidx, rs_two_mul]
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 2 * (2 * r + 1) = 2 * (k + 1 + 2 * r) := by omega
      rw [hidx, rs_two_mul]
  have hodd' :
      ((-1 : ℚ) ^ k) * (
        ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) -
        ∑ r ∈ Finset.range d, c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ)) = 0 := by
    rw [← hodd, sum_range_two_mul_add_one, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 1 + 2 * (2 * r) = 2 * (k + 2 * r) + 1 := by omega
      rw [hidx, rs_two_mul_add_one]
      push_cast
      rw [pow_add, pow_mul]
      norm_num
      ring
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 1 + 2 * (2 * r + 1) = 2 * (k + 1 + 2 * r) + 1 := by omega
      rw [hidx, rs_two_mul_add_one]
      push_cast
      rw [show k + 1 + 2 * r = k + (2 * r + 1) by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
  have hsign : ((-1 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hdiff :
      ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) -
      ∑ r ∈ Finset.range d, c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0 :=
    (mul_eq_zero.mp hodd').resolve_left hsign
  linarith

private theorem rs_even_pair_decouple_odd_g {d k : ℕ} {c : ℕ → ℚ}
    (heven : ∑ v ∈ Finset.range (2 * d + 2), c v * (rs (2 * k + 2 * v) : ℚ) = 0)
    (hodd : ∑ v ∈ Finset.range (2 * d + 2), c v * (rs (2 * k + 1 + 2 * v) : ℚ) = 0) :
    (∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) = 0) ∧
    (∑ r ∈ Finset.range (d + 1), c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0) := by
  have heven' :
      ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) +
      ∑ r ∈ Finset.range (d + 1), c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0 := by
    rw [sum_range_two_mul_add_two] at heven
    convert heven using 2
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 2 * (2 * r) = 2 * (k + 2 * r) := by omega
      rw [hidx, rs_two_mul]
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 2 * (2 * r + 1) = 2 * (k + 1 + 2 * r) := by omega
      rw [hidx, rs_two_mul]
  have hodd' :
      ((-1 : ℚ) ^ k) * (
        ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) -
        ∑ r ∈ Finset.range (d + 1), c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ)) = 0 := by
    rw [← hodd, sum_range_two_mul_add_two, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 1 + 2 * (2 * r) = 2 * (k + 2 * r) + 1 := by omega
      rw [hidx, rs_two_mul_add_one]
      push_cast
      rw [pow_add, pow_mul]
      norm_num
      ring
    · apply Finset.sum_congr rfl
      intro r _
      have hidx : 2 * k + 1 + 2 * (2 * r + 1) = 2 * (k + 1 + 2 * r) + 1 := by omega
      rw [hidx, rs_two_mul_add_one]
      push_cast
      rw [show k + 1 + 2 * r = k + (2 * r + 1) by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
  have hsign : ((-1 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hdiff :
      ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (k + 2 * r) : ℚ) -
      ∑ r ∈ Finset.range (d + 1), c (2 * r + 1) * (rs (k + 1 + 2 * r) : ℚ) = 0 :=
    (mul_eq_zero.mp hodd').resolve_left hsign
  constructor <;> linarith

/-- **All-Degree Full Column Rank Theorem:** For every degree `g : ℕ`, every starting index
`a : ℕ`, and every coefficient sequence `c : ℕ → ℚ`, the `(2g + 1) × (g + 1)` stride-`2`
Rudin–Shapiro matrix `M_{j, v} = rs (a + j + 2 * v)` (`0 ≤ j ≤ 2g`, `0 ≤ v ≤ g`) has trivial
right kernel over `ℚ`. -/
theorem rs_matrix_injective :
    ∀ (g a : ℕ) (c : ℕ → ℚ),
      (∀ j ≤ 2 * g, ∑ v ∈ Finset.range (g + 1), c v * (rs (a + j + 2 * v) : ℚ) = 0) →
      ∀ v ≤ g, c v = 0 := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
      intro a c hc
      rcases Nat.eq_zero_or_pos g with rfl | hgpos
      · intro v hv
        have hv0 : v = 0 := by omega
        subst hv0
        have h0 := hc 0 (le_refl 0)
        simp at h0
        exact h0.resolve_right (rs_ne_zero a)
      · set m := (a + 1) / 2 with hm_def
        have hpair : ∀ p < g,
            (∑ v ∈ Finset.range (g + 1), c v * (rs (2 * (m + p) + 2 * v) : ℚ) = 0) ∧
            (∑ v ∈ Finset.range (g + 1), c v * (rs (2 * (m + p) + 1 + 2 * v) : ℚ) = 0) := by
          intro p hp
          rcases Nat.even_or_odd a with ⟨a₀, ha⟩ | ⟨a₀, ha⟩
          · have hm_eq : m = a₀ := by omega
            have he : 2 * (m + p) = a + 2 * p := by omega
            have ho : 2 * (m + p) + 1 = a + (2 * p + 1) := by omega
            exact ⟨by simpa [he] using hc (2 * p) (by omega),
                   by simpa [ho] using hc (2 * p + 1) (by omega)⟩
          · have hm_eq : m = a₀ + 1 := by omega
            have he : 2 * (m + p) = a + (2 * p + 1) := by omega
            have ho : 2 * (m + p) + 1 = a + (2 * p + 2) := by omega
            exact ⟨by simpa [he] using hc (2 * p + 1) (by omega),
                   by simpa [ho] using hc (2 * p + 2) (by omega)⟩
        rcases Nat.even_or_odd g with ⟨d, hd⟩ | ⟨d, hd⟩
        · -- Case `g = 2 * d` with `d ≥ 1`.
          have hg_eq : g = 2 * d := by omega
          have hd_pos : 1 ≤ d := by omega
          have hodd_zero : ∀ r ≤ d - 1, c (2 * r + 1) = 0 := by
            apply ih (d - 1) (by omega) (m + 1) (fun r => c (2 * r + 1))
            intro p hp
            have ⟨he, ho⟩ := hpair p (by omega)
            rw [hg_eq] at he ho
            have hdec := rs_even_pair_decouple_even_g he ho
            have hrng : d = (d - 1) + 1 := by omega
            rw [hrng] at hdec
            rw [← hdec]
            apply Finset.sum_congr rfl
            intro r _
            have hidx : m + 1 + p + 2 * r = m + p + 1 + 2 * r := by omega
            rw [hidx]
          have heven_zero : ∀ r ≤ d, c (2 * r) = 0 := by
            apply ih d (by omega) (a / 2) (fun r => c (2 * r))
            intro q hq
            have hrow := hc (2 * q) (by omega)
            rw [hg_eq, sum_range_two_mul_add_one] at hrow
            have hodd_sum :
                ∑ r ∈ Finset.range d, c (2 * r + 1) * (rs (a + 2 * q + 2 * (2 * r + 1)) : ℚ) = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              rw [Finset.mem_range] at hr
              rw [hodd_zero r (by omega), zero_mul]
            rw [hodd_sum, add_zero] at hrow
            rcases Nat.even_or_odd (a + 2 * q) with ⟨k, hk⟩ | ⟨k, hk⟩
            · rw [← hrow]
              apply Finset.sum_congr rfl
              intro r _
              have hidx : a + 2 * q + 2 * (2 * r) = 2 * (a / 2 + q + 2 * r) := by omega
              rw [hidx, rs_two_mul]
            · have hk_eq : k = a / 2 + q := by omega
              have hfact :
                  ((-1 : ℚ) ^ k) *
                    ∑ r ∈ Finset.range (d + 1), c (2 * r) * (rs (a / 2 + q + 2 * r) : ℚ) = 0 := by
                rw [← hrow, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r _
                have hidx : a + 2 * q + 2 * (2 * r) = 2 * (k + 2 * r) + 1 := by omega
                rw [hidx, rs_two_mul_add_one]
                push_cast
                rw [pow_add (-1 : ℚ) k (2 * r), pow_mul, hk_eq]
                norm_num
                ring
              exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero k (by norm_num))
          intro v hv
          rcases Nat.even_or_odd v with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [show v = 2 * r by omega]
            exact heven_zero r (by omega)
          · rw [hr]
            exact hodd_zero r (by omega)
        · -- Case `g = 2 * d + 1`.
          have hg1 : g + 1 = 2 * d + 2 := by omega
          have heven_zero : ∀ r ≤ d, c (2 * r) = 0 := by
            apply ih d (by omega) m (fun r => c (2 * r))
            intro p hp
            have ⟨he, ho⟩ := hpair p (by omega)
            rw [hg1] at he ho
            exact (rs_even_pair_decouple_odd_g he ho).1
          have hodd_zero : ∀ r ≤ d, c (2 * r + 1) = 0 := by
            apply ih d (by omega) (m + 1) (fun r => c (2 * r + 1))
            intro p hp
            have ⟨he, ho⟩ := hpair p (by omega)
            rw [hg1] at he ho
            have hres := (rs_even_pair_decouple_odd_g he ho).2
            rw [← hres]
            apply Finset.sum_congr rfl
            intro r _
            have hidx : m + 1 + p + 2 * r = m + p + 1 + 2 * r := by omega
            rw [hidx]
          intro v hv
          rcases Nat.even_or_odd v with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [show v = 2 * r by omega]
            exact heven_zero r (by omega)
          · rw [hr]
            exact hodd_zero r (by omega)

/-- **Arbitrary-Scale Half-Block Matrix Injectivity:** Combining the Half-Block Product Identity
with `rs_matrix_injective`, for every scale `m ≥ 1`, starting index `s : ℕ`, degree `g : ℕ`,
and coefficients `c : ℕ → ℚ`, the `(2g + 1) × (g + 1)` matrix with step `2^(m-1)` across rows
and step `2^m` across columns has trivial right kernel over `ℚ`. -/
theorem rs_block_matrix_injective {m : ℕ} (hm : 1 ≤ m) (s g : ℕ) (c : ℕ → ℚ)
    (hc : ∀ j ≤ 2 * g,
      ∑ v ∈ Finset.range (g + 1), c v * (rs (s + j * 2 ^ (m - 1) + v * 2 ^ m) : ℚ) = 0) :
    ∀ v ≤ g, c v = 0 := by
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  set q₀ := s / 2 ^ (m - 1)
  set r₀ := s % 2 ^ (m - 1)
  have hs : s = q₀ * 2 ^ (m - 1) + r₀ := by
    simpa [q₀, r₀, mul_comm] using (Nat.div_add_mod s (2 ^ (m - 1))).symm
  have hr₀ : r₀ < 2 ^ (m - 1) := Nat.mod_lt s (Nat.two_pow_pos (m - 1))
  apply rs_matrix_injective g q₀ c
  intro j hj
  set M := (q₀ + j) / 2
  set h := (q₀ + j) % 2
  have hqj : q₀ + j = 2 * M + h := by
    simpa [M, h] using (Nat.div_add_mod (q₀ + j) 2).symm
  set r := h * 2 ^ (m - 1) + r₀
  have hr : r < 2 ^ m := by
    have hh : h = 0 ∨ h = 1 := by omega
    rw [h2m]
    rcases hh with hh | hh <;> simp only [r, hh] <;> omega
  have htop : (2 * r) / 2 ^ m = h := by
    have hh : h = 0 ∨ h = 1 := by omega
    rw [h2m]
    have hdiv : (2 * r) / (2 * 2 ^ (m - 1)) = r / 2 ^ (m - 1) :=
      Nat.mul_div_mul_left r (2 ^ (m - 1)) (by norm_num)
    rw [hdiv]
    rcases hh with hh | hh
    · simp only [r, hh, zero_mul, zero_add]
      exact Nat.div_eq_of_lt hr₀
    · simp only [r, hh, one_mul]
      have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
      have := Nat.add_div_left r₀ hpos
      rw [Nat.div_eq_of_lt hr₀] at this
      omega
  have hrow := hc j hj
  have hfact :
      (rs r : ℚ) * ∑ v ∈ Finset.range (g + 1), c v * (rs (q₀ + j + 2 * v) : ℚ) = 0 := by
    rw [← hrow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hidx : s + j * 2 ^ (m - 1) + v * 2 ^ m = (M + v) * 2 ^ m + r := by
      dsimp only [r]
      rw [hs, h2m]
      nlinarith [hqj]
    rw [hidx, rs_half_block_product hm hr M v, htop, ← hqj]
    push_cast
    ring
  exact (mul_eq_zero.mp hfact).resolve_left (rs_cast_ne_zero r)

end ComplexityThreshold
