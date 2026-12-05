/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Module: `AllBandAndDisk.lean`

Formalizes:
1. Moving-cutoff `R`-band Euler--Beta zero-sequence `D_n^{(R)} = b^n (S_{(2R+1)K} - S_K)`:
   archimedean decay `0 < D_n^{(R)} < 2 b^n / 2^K`, identical `p`-primary coordinates for
   every `p > 2K + 1`, and identical flat-plateau residue (`neon_r2` Thm 1.2).
2. All-Band Euler--Beta Zero-Head `Z = b^n S_{3K} - ⌊r^2 U⌋ / r^2` matching **every**
   prime `p ≤ 6K + 1` (including `p = 2`) with at most one new prime `r` (`R2` Thm 2).
3. Exact impossibility limit: no zero-head `Z_n → 0` can match `B_n ≈ b^n x` at every
   prime simultaneously when `x` is irrational (`R2` Thm 2 closing remark).
4. Exact `D_4` disk-lattice modulo-8 congruence `C(q) ≡ 1 + 4q + 4 ⌊q / √2⌋ (mod 8)`
   (`neon_r2` Thm 2.1(1)).
-/
import BBPFormula

open scoped BigOperators
open Filter Topology

namespace BBPBarriers

/-! ### Section 1: Moving-Cutoff `R`-Band Euler--Beta Zero-Sequence (`neon_r2` Thm 1.2) -/

/-- Moving-cutoff `R`-band Euler--Beta zero-sequence `D_n^{(R)} = b^n (S_{(2R+1)K} - S_K)`. -/
def eulerBetaZeroDiff (b R K n : ℕ) : ℚ :=
  (b : ℚ) ^ n * (eulerBetaSum ((2 * R + 1) * K) - eulerBetaSum K)

/-- `0 < D_n^{(R)} < 2 b^n / 2^K` for every `b ≥ 1`, `R ≥ 1`, `K ≥ 1` (`neon_r2` Thm 1.2(1)). -/
theorem eulerBetaZeroDiff_bounds {b R K n : ℕ} (hb : 1 ≤ b) (hR : 1 ≤ R) (hK : 1 ≤ K) :
    0 < (eulerBetaZeroDiff b R K n : ℝ) ∧
    (eulerBetaZeroDiff b R K n : ℝ) < 2 * (b : ℝ) ^ n / (2 : ℝ) ^ K := by
  have hlt : K < (2 * R + 1) * K := by nlinarith
  have ⟨h1_pos, h1_le⟩ := eulerBeta_tail_bounds K
  have ⟨h2_pos, _⟩ := eulerBeta_tail_bounds ((2 * R + 1) * K)
  have hdiff_pos : 0 < (eulerBetaSum ((2 * R + 1) * K) : ℝ) - (eulerBetaSum K : ℝ) := by
    unfold eulerBetaSum eulerBetaPrefix
    rw [Rat.cast_sum, Rat.cast_sum]
    have hsplit : (2 * R + 1) * K + 1 = (K + 1) + ((2 * R + 1) * K - K) := by omega
    rw [hsplit, Finset.sum_range_add, add_sub_cancel_left]
    have hterm_pos : ∀ k : ℕ, 0 < (eulerBetaTerm k : ℝ) := fun k => by
      rw [eulerBetaTerm_eq_doubleFact]; push_cast
      exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
        (Nat.cast_pos.mpr (oddDoubleFact_pos (k + 1)))
    have h0mem : 0 ∈ Finset.range ((2 * R + 1) * K - K) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (hterm_pos (K + 1 + 0))
      (Finset.single_le_sum (fun j _ => (hterm_pos _).le) h0mem)
  have hdiff_lt : (eulerBetaSum ((2 * R + 1) * K) : ℝ) - (eulerBetaSum K : ℝ) < 2 / (2 : ℝ) ^ K := by
    linarith
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < b)) n
  unfold eulerBetaZeroDiff
  push_cast
  refine ⟨mul_pos hbn hdiff_pos, ?_⟩
  calc (b : ℝ) ^ n * ((eulerBetaSum ((2 * R + 1) * K) : ℝ) - (eulerBetaSum K : ℝ))
      < (b : ℝ) ^ n * (2 / (2 : ℝ) ^ K) := mul_lt_mul_of_pos_left hdiff_lt hbn
    _ = 2 * (b : ℝ) ^ n / (2 : ℝ) ^ K := by ring

/-- `D_n^{(R)}` has identical `p`-primary coordinates to `B_n^{(R)} = b^n S_{(2R+1)K}` for every
prime `p > 2K + 1` (`neon_r2` Thm 1.2(2)). -/
theorem eulerBetaZeroDiff_same_pPrimary {b R K n p : ℕ} (hp : p.Prime) (hpK : 2 * K + 1 < p) :
    pInt p ((b : ℚ) ^ n * eulerBetaSum ((2 * R + 1) * K) - eulerBetaZeroDiff b R K n) := by
  have hdiff : (b : ℚ) ^ n * eulerBetaSum ((2 * R + 1) * K) - eulerBetaZeroDiff b R K n =
      (b : ℚ) ^ n * eulerBetaSum K := by unfold eulerBetaZeroDiff; ring
  rw [hdiff]
  have hbn : pInt p ((b : ℚ) ^ n) := by
    have : ((b : ℚ) ^ n) = ((b ^ n : ℕ) : ℚ) := by push_cast; rfl
    rw [this]; unfold pInt; simp [hp.not_dvd_one]
  apply pInt_mul hp hbn
  unfold eulerBetaSum eulerBetaPrefix
  apply pInt_sum hp
  intro k hk
  have hklt := Finset.mem_range.mp hk
  exact eulerBetaTerm_pInt_of_two_mul_lt hp (by omega)

/-- On every flat plateau prime `p > 2K + 1` with `2(2R+1)K + 1 < p^2` and `((2R+1)K) % p < (p-1)/2`,
`p D_n^{(R)} ≡ (-1/p) S_{ℓ - 1} b^n (mod p)` identically to `p B_n^{(R)}` (`neon_r2` Thm 1.2(3)). -/
theorem eulerBetaZeroDiff_plateau_residue {b R K n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hpK : 2 * K + 1 < p)
    (hKsq : 2 * ((2 * R + 1) * K) + 1 < p ^ 2)
    (hflat : ((2 * R + 1) * K) % p < (p - 1) / 2) :
    pInt p ((p : ℚ) * eulerBetaZeroDiff b R K n) ∧
    (((p : ℚ) * eulerBetaZeroDiff b R K n : ℚ) : ZMod p) =
      (legendreSym p (-1) : ZMod p) *
        (eulerBetaPrefix (((2 * R + 1) * K) / p) : ZMod p) * (b : ZMod p) ^ n := by
  have hp : p.Prime := Fact.out
  have ⟨_, hB_pI, hB_mod⟩ := eulerBeta_crt_reciprocity_flat hp2 hKsq hflat
  have hbn_pI : pInt p ((b : ℚ) ^ n) := by
    have : ((b : ℚ) ^ n) = ((b ^ n : ℕ) : ℚ) := by push_cast; rfl
    rw [this]; unfold pInt; simp [hp.not_dvd_one]
  have hSK_pI : pInt p (eulerBetaSum K) := by
    unfold eulerBetaSum eulerBetaPrefix
    apply pInt_sum hp
    intro k hk
    exact eulerBetaTerm_pInt_of_two_mul_lt hp (by have := Finset.mem_range.mp hk; omega)
  have hzero := pInt_nat_mul_zero hSK_pI
  have hneg : pInt p (-((p : ℚ) * eulerBetaSum K)) := by
    unfold pInt; rw [Rat.den_neg_eq_den]; exact hzero.1
  have hdiff_eq : (p : ℚ) * eulerBetaZeroDiff b R K n =
      (b : ℚ) ^ n * ((p : ℚ) * eulerBetaSum ((2 * R + 1) * K) + -((p : ℚ) * eulerBetaSum K)) := by
    unfold eulerBetaZeroDiff; ring
  have hinner_pI : pInt p ((p : ℚ) * eulerBetaSum ((2 * R + 1) * K) + -((p : ℚ) * eulerBetaSum K)) :=
    pInt_add hp hB_pI hneg
  rw [hdiff_eq]
  refine ⟨pInt_mul hp hbn_pI hinner_pI, ?_⟩
  rw [ratCast_zmod_mul hbn_pI hinner_pI, ratCast_zmod_add hB_pI hneg, Rat.cast_neg, hzero.2,
    neg_zero, add_zero, hB_mod]
  push_cast
  ring

/-! ### Section 2: All-Band Euler--Beta Zero-Head and Impossibility Limit (`R2` Thm 2) -/

/-- **All-Band Euler--Beta Zero-Head (`R2` Thm 2):**
`Z = b^n S_{3K} - ⌊r^2 U⌋ / r^2`. -/
def allBandZeroHead (b K n r : ℕ) (U : ℚ) : ℚ :=
  (b : ℚ) ^ n * eulerBetaSum (3 * K) - (⌊(r : ℚ) ^ 2 * U⌋ : ℚ) / (r : ℚ) ^ 2

/-- For every prime `r > 6K + 1` and rational `U` with `|U - b^n π| ≤ δ`, `allBandZeroHead`
1. has archimedean norm at most `2 b^n / 2^{3K} + δ + 1 / r^2`,
2. matches `B_n = b^n S_{3K}` at **every** prime `p ≤ 6K + 1` (including `p = 2`), and
3. has every denominator prime either `≤ 6K + 1` or equal to `r`. -/
theorem allBandZeroHead_spec {b K n r : ℕ} (hr : r.Prime) (hrK : 6 * K + 1 < r)
    (U : ℚ) {δ : ℝ} (hU : |(U : ℝ) - (b : ℝ) ^ n * Real.pi| ≤ δ) :
    |(allBandZeroHead b K n r U : ℝ)| ≤ 2 * (b : ℝ) ^ n / (2 : ℝ) ^ (3 * K) + δ + 1 / (r : ℝ) ^ 2 ∧
    (∀ p : ℕ, p.Prime → p ≤ 6 * K + 1 →
      pInt p (allBandZeroHead b K n r U - (b : ℚ) ^ n * eulerBetaSum (3 * K))) ∧
    (∀ p : ℕ, p.Prime → p ∣ (allBandZeroHead b K n r U).den → p ≤ 6 * K + 1 ∨ p = r) := by
  have hrpos : 0 < r := hr.pos
  have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hpart1 : |(allBandZeroHead b K n r U : ℝ)| ≤
      2 * (b : ℝ) ^ n / (2 : ℝ) ^ (3 * K) + δ + 1 / (r : ℝ) ^ 2 := by
    have ⟨hpos, hle⟩ := eulerBeta_tail_bounds (3 * K)
    have hfloor : |(U : ℝ) - ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) / (r : ℝ) ^ 2| ≤ 1 / (r : ℝ) ^ 2 := by
      have h1 : (⌊(r : ℚ) ^ 2 * U⌋ : ℚ) ≤ (r : ℚ) ^ 2 * U := Int.floor_le _
      have h2 : (r : ℚ) ^ 2 * U < (⌊(r : ℚ) ^ 2 * U⌋ : ℚ) + 1 := Int.lt_floor_add_one _
      have h1R : ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) ≤ (r : ℝ) ^ 2 * (U : ℝ) := by exact_mod_cast h1
      have h2R : (r : ℝ) ^ 2 * (U : ℝ) < ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) + 1 := by exact_mod_cast h2
      have hsub_nn : 0 ≤ (U : ℝ) - ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) / (r : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_iff₀ hr2pos]; linarith
      rw [abs_of_nonneg hsub_nn, sub_le_iff_le_add, ← add_div, le_div_iff₀ hr2pos]
      linarith
    have hsplit : (allBandZeroHead b K n r U : ℝ) =
        ((b : ℝ) ^ n * ((eulerBetaSum (3 * K) : ℝ) - Real.pi)) +
        ((b : ℝ) ^ n * Real.pi - (U : ℝ)) +
        ((U : ℝ) - ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) / (r : ℝ) ^ 2) := by
      unfold allBandZeroHead; push_cast; ring
    rw [hsplit]
    have h1 : |(b : ℝ) ^ n * ((eulerBetaSum (3 * K) : ℝ) - Real.pi)| ≤
        2 * (b : ℝ) ^ n / (2 : ℝ) ^ (3 * K) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm, abs_of_pos hpos]
      calc (b : ℝ) ^ n * (Real.pi - (eulerBetaSum (3 * K) : ℝ))
          ≤ (b : ℝ) ^ n * (2 / (2 : ℝ) ^ (3 * K)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * (b : ℝ) ^ n / (2 : ℝ) ^ (3 * K) := by ring
    have h2 : |(b : ℝ) ^ n * Real.pi - (U : ℝ)| ≤ δ := by rw [abs_sub_comm]; exact hU
    have htri1 := abs_add_le
      ((b : ℝ) ^ n * ((eulerBetaSum (3 * K) : ℝ) - Real.pi) + ((b : ℝ) ^ n * Real.pi - (U : ℝ)))
      ((U : ℝ) - ((⌊(r : ℚ) ^ 2 * U⌋ : ℚ) : ℝ) / (r : ℝ) ^ 2)
    have htri2 := abs_add_le
      ((b : ℝ) ^ n * ((eulerBetaSum (3 * K) : ℝ) - Real.pi))
      ((b : ℝ) ^ n * Real.pi - (U : ℝ))
    linarith
  have hpart2 : ∀ p : ℕ, p.Prime → p ≤ 6 * K + 1 →
      pInt p (allBandZeroHead b K n r U - (b : ℚ) ^ n * eulerBetaSum (3 * K)) := by
    intro p hp hpK
    have hdiff : allBandZeroHead b K n r U - (b : ℚ) ^ n * eulerBetaSum (3 * K) =
        ((-(⌊(r : ℚ) ^ 2 * U⌋) : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ) := by
      unfold allBandZeroHead; push_cast; ring
    rw [hdiff]
    apply pInt_div_nat (by positivity)
    intro hd
    have hpr : p ∣ r := hp.dvd_of_dvd_pow hd
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    omega
  have hpart3 : ∀ p : ℕ, p.Prime → p ∣ (allBandZeroHead b K n r U).den → p ≤ 6 * K + 1 ∨ p = r := by
    intro p hp hd
    by_contra hcon
    push Not at hcon
    obtain ⟨hpgt, hpne⟩ := hcon
    have hB : pInt p ((b : ℚ) ^ n * eulerBetaSum (3 * K)) := by
      have hbn : pInt p ((b : ℚ) ^ n) := by
        have : ((b : ℚ) ^ n) = ((b ^ n : ℕ) : ℚ) := by push_cast; rfl
        rw [this]; unfold pInt; simp [hp.not_dvd_one]
      apply pInt_mul hp hbn
      unfold eulerBetaSum eulerBetaPrefix
      apply pInt_sum hp
      intro k hk
      exact eulerBetaTerm_pInt_of_two_mul_lt hp (by have := Finset.mem_range.mp hk; omega)
    have hC : pInt p ((-(⌊(r : ℚ) ^ 2 * U⌋ : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ)) := by
      apply pInt_div_nat (by positivity)
      intro hpr2
      exact hpne ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr2))
    have hZ : pInt p (allBandZeroHead b K n r U) := by
      have heq : allBandZeroHead b K n r U =
          (b : ℚ) ^ n * eulerBetaSum (3 * K) +
          ((-(⌊(r : ℚ) ^ 2 * U⌋ : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ)) := by
        unfold allBandZeroHead; push_cast; ring
      rw [heq]; exact pInt_add hp hB hC
    exact hZ hd
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Exact Impossibility Limit for All-Prime Matching (`R2` Thm 2):**
No zero-head `Z_n → 0` can match `B_n ≈ b^n x` at **every** prime simultaneously when `x` is
irrational. -/
theorem allPrime_zeroHead_contradicts_irrational {x : ℝ} (hx : Irrational x) {b : ℕ} (hb : 2 ≤ b)
    (B Z : ℕ → ℚ)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ) - (b : ℝ) ^ n * x) atTop (𝓝 0))
    (hZ : Tendsto (fun n : ℕ => (Z n : ℝ)) atTop (𝓝 0))
    (hall : ∀ n : ℕ, ∀ p : ℕ, p.Prime → pInt p (B n - Z n)) : False := by
  have hint : ∀ n : ℕ, ∃ k : ℤ, (B n - Z n : ℚ) = (k : ℚ) := by
    intro n
    have hden1 : (B n - Z n).den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact hall n p hp hpd
    exact ⟨(B n - Z n).num, (Rat.intCast_num_of_den_eq_one hden1).symm⟩
  choose k hk using hint
  let u : ℕ → ℝ := fun n => (b : ℝ) ^ n * x - (k n : ℝ)
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hdiff := hZ.sub hB
    rw [sub_zero] at hdiff
    refine hdiff.congr (fun n => ?_)
    dsimp only [u]
    have hkR : (B n : ℝ) - (Z n : ℝ) = (k n : ℝ) := by exact_mod_cast hk n
    linarith
  have hε : (0 : ℝ) < 1 / (2 * ((b : ℝ) + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_zero) _ hε
  have hstep : ∀ n ≥ N, u (n + 1) = (b : ℝ) * u n := by
    intro n hn
    have h1 : |u n| < 1 / (2 * ((b : ℝ) + 1)) := by simpa [Real.dist_eq] using hN n hn
    have h2 : |u (n + 1)| < 1 / (2 * ((b : ℝ) + 1)) := by
      simpa [Real.dist_eq] using hN (n + 1) (by omega)
    have hint_diff : (b : ℝ) * u n - u (n + 1) = ((k (n + 1) - (b : ℤ) * k n : ℤ) : ℝ) := by
      dsimp only [u]; rw [pow_succ']; push_cast; ring
    have hlt1 : |(b : ℝ) * u n - u (n + 1)| < 1 := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      calc |(b : ℝ) * u n - u (n + 1)| ≤ |(b : ℝ) * u n| + |u (n + 1)| := abs_sub _ _
        _ = (b : ℝ) * |u n| + |u (n + 1)| := by rw [abs_mul, abs_of_pos hb_pos]
        _ < (b : ℝ) * (1 / (2 * ((b : ℝ) + 1))) + 1 / (2 * ((b : ℝ) + 1)) :=
            add_lt_add (mul_lt_mul_of_pos_left h1 hb_pos) h2
        _ = 1 / 2 := by
            have : (2 * ((b : ℝ) + 1)) ≠ 0 := by positivity
            field_simp
        _ < 1 := by norm_num
    rw [hint_diff, abs_lt] at hlt1
    have hloZ : (-1 : ℤ) < k (n + 1) - (b : ℤ) * k n := by exact_mod_cast hlt1.1
    have hhiZ : k (n + 1) - (b : ℤ) * k n < 1 := by exact_mod_cast hlt1.2
    have hzeroZ : k (n + 1) - (b : ℤ) * k n = 0 := by omega
    have : (b : ℝ) * u n - u (n + 1) = 0 := by rw [hint_diff, hzeroZ]; simp
    linarith
  have hpow : ∀ m : ℕ, u (N + m) = (b : ℝ) ^ m * u N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show N + (m + 1) = (N + m) + 1 by omega, hstep (N + m) (by omega), ih, pow_succ']; ring
  have huN_zero : u N = 0 := by
    by_contra hne
    have hpos : 0 < |u N| := abs_pos.mpr hne
    have hge : ∀ m : ℕ, |u N| ≤ |u (N + m)| := fun m => by
      rw [hpow m, abs_mul, abs_of_nonneg (a := (b : ℝ) ^ m) (pow_nonneg (Nat.cast_nonneg b) m)]
      have h1 : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      nlinarith
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hu_zero) |u N| hpos
    have hlt := hM (N + M) (by omega)
    rw [Real.dist_eq, sub_zero] at hlt
    linarith [hge M]
  have hxrat : x = (((k N : ℚ) / (b : ℚ) ^ N : ℚ) : ℝ) := by
    dsimp only [u] at huN_zero
    push_cast
    have hbN : (b : ℝ) ^ N ≠ 0 := by positivity
    field_simp
    linarith
  exact hx ⟨(k N : ℚ) / (b : ℚ) ^ N, hxrat.symm⟩

/-! ### Section 3: Exact `D_4` Disk-Lattice Modulo-8 Congruence (`neon_r2` Thm 2.1(1)) -/

/-- Closed-disk lattice point count `C(q) = #{(u, v) ∈ ℤ^2 : u^2 + v^2 ≤ q^2}`. -/
def diskCount (q : ℕ) : ℕ :=
  ((Finset.Icc (-(q : ℤ)) q ×ˢ Finset.Icc (-(q : ℤ)) q).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (q : ℤ) ^ 2)).card

private def axisMap : Fin 4 × ℕ → ℤ × ℤ
  | (⟨0, _⟩, k) => (0, (k : ℤ))
  | (⟨1, _⟩, k) => (0, -(k : ℤ))
  | (⟨2, _⟩, k) => ((k : ℤ), 0)
  | (⟨3, _⟩, k) => (-(k : ℤ), 0)

private def diagMap : Fin 4 × ℕ → ℤ × ℤ
  | (⟨0, _⟩, k) => ((k : ℤ), (k : ℤ))
  | (⟨1, _⟩, k) => ((k : ℤ), -(k : ℤ))
  | (⟨2, _⟩, k) => (-(k : ℤ), (k : ℤ))
  | (⟨3, _⟩, k) => (-(k : ℤ), -(k : ℤ))

private def octMap : Fin 8 × (ℕ × ℕ) → ℤ × ℤ
  | (⟨0, _⟩, (a, b)) => ((a : ℤ), (b : ℤ))
  | (⟨1, _⟩, (a, b)) => (-(a : ℤ), (b : ℤ))
  | (⟨2, _⟩, (a, b)) => ((a : ℤ), -(b : ℤ))
  | (⟨3, _⟩, (a, b)) => (-(a : ℤ), -(b : ℤ))
  | (⟨4, _⟩, (a, b)) => ((b : ℤ), (a : ℤ))
  | (⟨5, _⟩, (a, b)) => (-(b : ℤ), (a : ℤ))
  | (⟨6, _⟩, (a, b)) => ((b : ℤ), -(a : ℤ))
  | (⟨7, _⟩, (a, b)) => (-(b : ℤ), -(a : ℤ))

/-- **Exact `D_4` Disk-Lattice Modulo-8 Congruence (`neon_r2` Thm 2.1(1)):**
`C(q) ≡ 1 + 4q + 4 ⌊q / √2⌋ (mod 8)` for every `q : ℕ`. -/
theorem diskCount_mod_eight (q : ℕ) :
    diskCount q ≡ 1 + 4 * q + 4 * Nat.sqrt (q ^ 2 / 2) [MOD 8] := by
  set S := (Finset.Icc (-(q : ℤ)) q ×ˢ Finset.Icc (-(q : ℤ)) q).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (q : ℤ) ^ 2)
  set S₀ := S.filter (fun p => p.1 = 0 ∧ p.2 = 0)
  set S_ax := S.filter (fun p => (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2 = 0))
  set S_diag := S.filter (fun p => p.1 ≠ 0 ∧ p.1.natAbs = p.2.natAbs)
  set S_gen := S.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1.natAbs ≠ p.2.natAbs)
  have hpart : S.card = S₀.card + S_ax.card + S_diag.card + S_gen.card := by
    have hunion : S = S₀ ∪ S_ax ∪ S_diag ∪ S_gen := by
      ext ⟨u, v⟩
      simp only [S₀, S_ax, S_diag, S_gen, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hu : u = 0
        · by_cases hv : v = 0
          · exact Or.inl (Or.inl (Or.inl ⟨h, hu, hv⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨h, Or.inl ⟨hu, hv⟩⟩))
        · by_cases hv : v = 0
          · exact Or.inl (Or.inl (Or.inr ⟨h, Or.inr ⟨hu, hv⟩⟩))
          · by_cases heq : u.natAbs = v.natAbs
            · exact Or.inl (Or.inr ⟨h, hu, heq⟩)
            · exact Or.inr ⟨h, hu, hv, heq⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint S₀ S_ax := Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => by
      rcases h2 with ⟨_, hv⟩ | ⟨hu, _⟩ <;> [exact hv h1.2; exact hu h1.1])
    have hd2 : Disjoint (S₀ ∪ S_ax) S_diag := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => h2.1 h1.1),
        Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => by
          rcases h1 with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact h2.1 hu
          · exact h2.1 (Int.natAbs_eq_zero.mp (by rw [h2.2, hv]; rfl)))⟩
    have hd3 : Disjoint (S₀ ∪ S_ax ∪ S_diag) S_gen := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => h2.1 h1.1),
          Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => by
            rcases h1 with ⟨hu, _⟩ | ⟨_, hv⟩ <;> [exact h2.1 hu; exact h2.2.1 hv])⟩,
        Finset.disjoint_filter.mpr (fun ⟨u, v⟩ _ h1 h2 => h2.2.2 h1.2)⟩
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have hS₀ : S₀.card = 1 := by
    have : S₀ = {(0, 0)} := by
      ext ⟨u, v⟩
      simp only [S₀, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by positivity⟩, rfl, rfl⟩
    rw [this]; simp
  -- (2) Axes: forward bijection `(Fin 4 × Icc 1 q) → S_ax`:
  have hS_ax : S_ax.card = 4 * q := by
    have hbij : (Finset.univ ×ˢ Finset.Icc 1 q : Finset (Fin 4 × ℕ)).card = S_ax.card := by
      refine Finset.card_bij (fun x _ => axisMap x) ?_ ?_ ?_
      · rintro ⟨t, k⟩ htk
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at htk
        simp only [S_ax, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        fin_cases t <;> simp only [axisMap]
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩, Or.inl ⟨trivial, by omega⟩⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩, Or.inl ⟨trivial, by omega⟩⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩, Or.inr ⟨by omega, trivial⟩⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩, Or.inr ⟨by omega, trivial⟩⟩
      · rintro ⟨t₁, k₁⟩ h₁ ⟨t₂, k₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at h₁ h₂
        rcases eq_or_ne t₁ t₂ with rfl | hne
        · fin_cases t₁ <;> simp only [axisMap, Prod.mk.injEq] at heq <;>
            simp only [Prod.mk.injEq, true_and] <;> omega
        · fin_cases t₁ <;> fin_cases t₂ <;> simp only [axisMap, Prod.mk.injEq] at heq <;>
            first | exact absurd rfl hne | omega
      · rintro ⟨u, v⟩ hp
        simp only [S_ax, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rcases hp.2 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
        · rcases lt_or_gt_of_ne hv with hlt | hgt
          · refine ⟨(1, v.natAbs), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
            · simp only [axisMap]; ext <;> [rfl; omega]
          · refine ⟨(0, v.natAbs), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
            · simp only [axisMap]; ext <;> [rfl; omega]
        · rcases lt_or_gt_of_ne hu with hlt | hgt
          · refine ⟨(3, u.natAbs), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
            · simp only [axisMap]; ext <;> [omega; rfl]
          · refine ⟨(2, u.natAbs), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
            · simp only [axisMap]; ext <;> [omega; rfl]
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    omega
  -- (3) Diagonals: forward bijection `(Fin 4 × Icc 1 d) → S_diag`:
  set d := Nat.sqrt (q ^ 2 / 2)
  have hd_iff : ∀ k : ℕ, 2 * k ^ 2 ≤ q ^ 2 ↔ k ≤ d := fun k => by
    dsimp only [d]; rw [Nat.le_sqrt, ← sq]; omega
  have hS_diag : S_diag.card = 4 * d := by
    have hbij : (Finset.univ ×ˢ Finset.Icc 1 d : Finset (Fin 4 × ℕ)).card = S_diag.card := by
      refine Finset.card_bij (fun x _ => diagMap x) ?_ ?_ ?_
      · rintro ⟨t, k⟩ htk
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at htk
        have hk2 : 2 * k ^ 2 ≤ q ^ 2 := (hd_iff k).mpr htk.2
        have hkq : k ≤ q := by nlinarith
        have hsqZ : (k : ℤ) ^ 2 + (k : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by exact_mod_cast (by linarith : k ^ 2 + k ^ 2 ≤ q ^ 2)
        simp only [S_diag, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        fin_cases t <;> simp only [diagMap]
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsqZ⟩, by omega, trivial⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by simp⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by simp⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by simp⟩
      · rintro ⟨t₁, k₁⟩ h₁ ⟨t₂, k₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at h₁ h₂
        rcases eq_or_ne t₁ t₂ with rfl | hne
        · fin_cases t₁ <;> simp only [diagMap, Prod.mk.injEq] at heq <;>
            simp only [Prod.mk.injEq, true_and] <;> omega
        · fin_cases t₁ <;> fin_cases t₂ <;> simp only [diagMap, Prod.mk.injEq] at heq <;>
            first | exact absurd rfl hne | omega
      · rintro ⟨u, v⟩ hp
        simp only [S_diag, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hv : v ≠ 0 := fun h0 => hp.2.1 (Int.natAbs_eq_zero.mp (by rw [hp.2.2, h0]; rfl))
        have hle_d : u.natAbs ≤ d := (hd_iff u.natAbs).mp (by
          have hsq : (u.natAbs : ℤ) ^ 2 + (u.natAbs : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
            have hv2 : v ^ 2 = (u.natAbs : ℤ) ^ 2 := by rw [← Int.natAbs_sq v, hp.2.2]
            have hu2 : u ^ 2 = (u.natAbs : ℤ) ^ 2 := (Int.natAbs_sq u).symm
            linarith [hp.1.2]
          exact_mod_cast (by linarith : 2 * (u.natAbs : ℤ) ^ 2 ≤ (q : ℤ) ^ 2))
        rcases lt_or_gt_of_ne hp.2.1 with hu_lt | hu_gt <;> rcases lt_or_gt_of_ne hv with hv_lt | hv_gt
        · refine ⟨(3, u.natAbs), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
          · simp only [diagMap]; ext <;> omega
        · refine ⟨(2, u.natAbs), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
          · simp only [diagMap]; ext <;> omega
        · refine ⟨(1, u.natAbs), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
          · simp only [diagMap]; ext <;> omega
        · refine ⟨(0, u.natAbs), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]; omega
          · simp only [diagMap]; ext <;> omega
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    omega
  -- (4) Generic points: forward bijection `(Fin 8 × Oct) → S_gen`:
  set Oct := (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter
    (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ q ^ 2)
  have hS_gen : S_gen.card = 8 * Oct.card := by
    have hbij : (Finset.univ ×ˢ Oct : Finset (Fin 8 × (ℕ × ℕ))).card = S_gen.card := by
      refine Finset.card_bij (fun x _ => octMap x) ?_ ?_ ?_
      · rintro ⟨t, ⟨a, b⟩⟩ htab
        simp only [Oct, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_Icc,
          true_and] at htab
        obtain ⟨⟨⟨ha1, haq⟩, ⟨hb1, hbq⟩⟩, hba, hsq⟩ := htab
        have hsqZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by exact_mod_cast hsq
        simp only [S_gen, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        fin_cases t <;> simp only [octMap]
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsqZ⟩, by omega, by omega, by omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
        · exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, by omega, by omega, by simp; omega⟩
      · rintro ⟨t₁, ⟨a₁, b₁⟩⟩ h₁ ⟨t₂, ⟨a₂, b₂⟩⟩ h₂ heq
        simp only [Oct, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_Icc,
          true_and] at h₁ h₂
        obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hba1, _⟩ := h₁
        obtain ⟨⟨⟨ha2, _⟩, ⟨hb2, _⟩⟩, hba2, _⟩ := h₂
        rcases eq_or_ne t₁ t₂ with rfl | hne
        · fin_cases t₁ <;> simp only [octMap, Prod.mk.injEq] at heq <;>
            simp only [Prod.mk.injEq, true_and] <;> exact ⟨by omega, by omega⟩
        · fin_cases t₁ <;> fin_cases t₂ <;> simp only [octMap, Prod.mk.injEq] at heq <;>
            first | exact absurd rfl hne | omega
      · rintro ⟨u, v⟩ hp
        simp only [S_gen, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hsq : u.natAbs ^ 2 + v.natAbs ^ 2 ≤ q ^ 2 := by
          have : (u.natAbs : ℤ) ^ 2 + (v.natAbs : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
            rw [Int.natAbs_sq, Int.natAbs_sq]; exact hp.1.2
          exact_mod_cast this
        rcases lt_or_gt_of_ne hp.2.2.2 with hlt_abs | hgt_abs
        · have hmem : (v.natAbs, u.natAbs) ∈ Oct := by
            simp only [Oct, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hlt_abs, by linarith⟩
          rcases lt_or_gt_of_ne hp.2.1 with hu_lt | hu_gt <;> rcases lt_or_gt_of_ne hp.2.2.1 with hv_lt | hv_gt
          · exact ⟨(7, (v.natAbs, u.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(5, (v.natAbs, u.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(6, (v.natAbs, u.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(4, (v.natAbs, u.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
        · have hmem : (u.natAbs, v.natAbs) ∈ Oct := by
            simp only [Oct, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hgt_abs, hsq⟩
          rcases lt_or_gt_of_ne hp.2.1 with hu_lt | hu_gt <;> rcases lt_or_gt_of_ne hp.2.2.1 with hv_lt | hv_gt
          · exact ⟨(3, (u.natAbs, v.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(1, (u.natAbs, v.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(2, (u.natAbs, v.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
          · exact ⟨(0, (u.natAbs, v.natAbs)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
              by simp only [octMap]; ext <;> omega⟩
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  change S.card ≡ 1 + 4 * q + 4 * d [MOD 8]
  rw [hpart, hS₀, hS_ax, hS_diag, hS_gen, Nat.ModEq]
  omega

end BBPBarriers
