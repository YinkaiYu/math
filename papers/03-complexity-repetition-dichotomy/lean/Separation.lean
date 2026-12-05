import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter
namespace ComplexityThreshold

/-- Equal length-`L` factors starting at indices `i` and `j` of a word `w`. -/
def Match {α : Type*} (w : ℕ → α) (i j L : ℕ) : Prop :=
  ∀ h < L, w (i + h) = w (j + h)

/-- Two distinct occurrences have `L ≤ (j - i) + ε * j` asymptotically (ordinary separation).
Notice this covers both the Diophantine bound `L ≤ (j - i) + ε * j` and every word with
critical exponent `≤ 2` (which even satisfies `L ≤ j - i` everywhere). -/
def Separated {α : Type*} (w : ℕ → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j L : ℕ, i < j → N ≤ j →
    Match w i j L → (L : ℝ) ≤ ((j - i : ℕ) : ℝ) + ε * j

/-- Aperiodic infinite word: no eventual period `s ≥ 1`. -/
def Aperiodic {α : Type*} (w : ℕ → α) : Prop :=
  ∀ M s : ℕ, 0 < s → ∃ n ≥ M, w n ≠ w (n + s)

/-- Subword complexity `p_w(k)`: cardinality of distinct length-`k` factors in `w`. -/
noncomputable def complexity {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : ℕ :=
  Nat.card (Set.range (fun i : ℕ => fun t : Fin k => w (i + t)))

/-- First repeat index `r_w(k)`: least positive `j` such that the factor of length `k` at `j`
already occurs at some earlier start `i < j`. -/
private theorem hasRepeat {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    ∃ j, ∃ i < j, Match w i j k := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => fun f : Fin k => w (n + f))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j, i, h, fun t ht => congrFun hij ⟨t, ht⟩⟩
  · exact ⟨i, j, h, fun t ht => (congrFun hij ⟨t, ht⟩).symm⟩

noncomputable def firstRepeat {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : ℕ := by
  classical exact Nat.find (hasRepeat w k)

theorem firstRepeat_le_complexity {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    firstRepeat w k ≤ complexity w k := by
  classical
  let f : Fin (firstRepeat w k) → Set.range (fun i : ℕ => fun t : Fin k => w (i + t)) :=
    fun i => ⟨fun t => w (i.val + t), i.val, rfl⟩
  have inj : Function.Injective f := by
    intro i j eq
    have he := congrArg Subtype.val eq
    have hm (t : ℕ) (ht : t < k) : w (i.val + t) = w (j.val + t) := congrFun he ⟨t, ht⟩
    by_contra ne
    have hn : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h
    · exact (Nat.not_le_of_lt j.isLt) (Nat.find_min' (hasRepeat w k) ⟨i.val, h, hm⟩)
    · exact (Nat.not_le_of_lt i.isLt) (Nat.find_min' (hasRepeat w k) ⟨j.val, h, fun t ht => (hm t ht).symm⟩)
  simpa [complexity] using Nat.card_le_card_of_injective f inj

/-- Any letter-to-letter coding preserves `Match`, `Separated`, and upper-bounds `complexity`. -/
theorem match_map {α β : Type*} (τ : α → β) {w : ℕ → α} {i j L : ℕ}
    (h : Match w i j L) : Match (fun n => τ (w n)) i j L :=
  fun t ht => congrArg τ (h t ht)

/-- Critical exponent at most `2`: every repeated factor `i < j` of length `L` satisfies `L ≤ j - i`. -/
def CriticalExponentLeTwo {α : Type*} (w : ℕ → α) : Prop :=
  ∀ i j L : ℕ, i < j → Match w i j L → L ≤ j - i

theorem separated_of_criticalExponentLeTwo {α : Type*} {w : ℕ → α}
    (h : CriticalExponentLeTwo w) : Separated w := by
  intro ε hε
  refine ⟨0, fun i j L hij _ hm => ?_⟩
  have hle : (L : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast h i j L hij hm
  have hnonneg : 0 ≤ ε * (j : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg j)
  linarith

/-- Denominator-only Ridout approximation condition for a real number `x` in base `b ≥ 2`. -/
def SmoothPartBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, b ^ k ∣ q → ∀ p : ℤ,
    (b : ℝ) ^ k * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|

private noncomputable def pref (x : ℝ) (b n : ℕ) : ℤ := ⌊x * (b : ℝ) ^ n⌋

private theorem digit_range (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    let d := pref x b (n + 1) - (b : ℤ) * pref x b n
    0 ≤ d ∧ d < b := by
  intro d
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (x * (b : ℝ) ^ n)) hbR.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x * (b : ℝ) ^ n)) hbR
  have h0 : (b : ℤ) * pref x b n ≤ pref x b (n + 1) := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [pref]
    rw [pow_succ]
    linarith only [hlo]
  have h1 : pref x b (n + 1) < (b : ℤ) * pref x b n + b := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [pref]
    rw [pow_succ]
    linarith only [hhi]
  dsimp [d]
  omega

/-- The `n`-th zero-indexed base-`b` fractional digit of `x`. -/
noncomputable def digit (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : Fin b :=
  ⟨(pref x b (n + 1) - (b : ℤ) * pref x b n).toNat, by
    obtain ⟨h0, h1⟩ := digit_range x hb n
    omega⟩

private theorem digit_cast (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ((digit x hb n).val : ℤ) = pref x b (n + 1) - (b : ℤ) * pref x b n :=
  Int.toNat_of_nonneg (digit_range x hb n).1

private theorem pref_diff (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n m k : ℕ)
    (hm : Match (digit x hb) n m k) :
    pref x b (n + k) - pref x b (m + k) = (pref x b n - pref x b m) * (b : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (fun z : Fin b => (z.val : ℤ)) (hm k (by omega))
    simp only [digit_cast] at h
    have h' := ih fun t ht => hm t (by omega)
    rw [show n + (k + 1) = n + k + 1 by omega, show m + (k + 1) = m + k + 1 by omega, pow_succ]
    linear_combination h + (b : ℤ) * h'

private theorem pref_sum_diff (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n m k : ℕ)
    (hc : ∀ t < k, ((digit x hb (n + t)).val : ℤ) + ((digit x hb (m + t)).val : ℤ) = b - 1) :
    pref x b (n + k) + pref x b (m + k) + 1 =
      (pref x b n + pref x b m + 1) * (b : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hc k (by omega)
    simp only [digit_cast] at h
    have h' := ih fun t ht => hc t (by omega)
    rw [show n + (k + 1) = n + k + 1 by omega, show m + (k + 1) = m + k + 1 by omega, pow_succ]
    linear_combination h + (b : ℤ) * h'

/-- Denominator-only Ridout approximation implies ordinary separation of `digit x hb`. -/
theorem separated_of_smoothPartBound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) : Separated (digit x hb) := by
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := by positivity
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hbound ε hε)
  refine ⟨Q + 3, fun i j L hij hj hm => ?_⟩
  let s := j - i
  have hs : 0 < s := by omega
  have hjs : i + s = j := by dsimp [s]; omega
  rw [← hjs] at hm
  let C := b ^ s - 1
  have hb1 : 1 < b := by omega
  have hbt : 2 ≤ b ^ s := by
    have hp := Nat.pow_le_pow_right (by omega : 0 < b) hs
    rw [pow_one] at hp
    exact hb.trans hp
  have hC : 1 ≤ C := by dsimp [C]; omega
  let q := C * b ^ i
  have hq_ge_b : b ^ j ≤ 2 * q := by
    have h2C : b ^ s ≤ 2 * C := by dsimp [C]; omega
    have hbj : b ^ j = b ^ s * b ^ i := by rw [← hjs, Nat.add_comm, pow_add]
    calc b ^ j = b ^ s * b ^ i := hbj
      _ ≤ (2 * C) * b ^ i := Nat.mul_le_mul_right _ h2C
      _ = 2 * q := by ring
  have hqQ : Q ≤ q := by
    have hpow2 : Q + 2 < 2 ^ (Q + 2) := Nat.lt_pow_self (n := Q + 2) (by decide : 1 < 2)
    have hpow_step : 2 * 2 ^ (Q + 2) = 2 ^ (Q + 3) := by rw [pow_succ]; ring
    have h2_le : 2 ^ (Q + 3) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hbj : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb j
    omega
  -- Rational approximation from equal factor match
  let p : ℤ := pref x b (i + s) - pref x b i
  have happrox : |x - (p : ℝ) / q| ≤ 1 / ((C : ℝ) * (b : ℝ) ^ (i + L)) := by
    have hinc : (C : ℝ) = (b : ℝ) ^ s - 1 := by
      dsimp [C]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hpf := pref_diff x hb (i + s) i L (fun t ht => (hm t ht).symm)
    have hreal : (pref x b (i + s + L) : ℝ) - pref x b (i + L) = (p : ℝ) * (b : ℝ) ^ L := by
      exact_mod_cast hpf
    have hf1 := Int.floor_le (x * (b : ℝ) ^ (i + s + L))
    have hf2 := Int.floor_le (x * (b : ℝ) ^ (i + L))
    have hf3 := Int.lt_floor_add_one (x * (b : ℝ) ^ (i + s + L))
    have hf4 := Int.lt_floor_add_one (x * (b : ℝ) ^ (i + L))
    have hqR : (q : ℝ) = (C : ℝ) * (b : ℝ) ^ i := by simp [q]
    have hCR : 0 < (C : ℝ) := by exact_mod_cast hC
    have hbR : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbiL : 0 < (b : ℝ) ^ (i + L) := pow_pos hbR _
    have hraw : |(x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (i + L))| ≤ 1 := by
      have hid : (x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (i + L)) =
          x * (b : ℝ) ^ (i + s + L) - x * (b : ℝ) ^ (i + L) - (p : ℝ) * (b : ℝ) ^ L := by
        rw [hqR, show i + s + L = i + L + s by omega, pow_add (b : ℝ) (i + L) s,
            pow_add (b : ℝ) i L]
        field_simp
        rw [hinc]
        ring
      rw [hid, ← hreal, abs_le]
      change -(1 : ℝ) ≤ _ ∧ _ ≤ 1
      constructor <;> linarith [show (pref x b (i + s + L) : ℝ) ≤ x * (b : ℝ) ^ (i + s + L) from hf1,
        show (pref x b (i + L) : ℝ) ≤ x * (b : ℝ) ^ (i + L) from hf2,
        show x * (b : ℝ) ^ (i + s + L) < (pref x b (i + s + L) : ℝ) + 1 from hf3,
        show x * (b : ℝ) ^ (i + L) < (pref x b (i + L) : ℝ) + 1 from hf4]
    exact (le_div_iff₀ (mul_pos hCR hbiL)).mpr
      (by simpa only [abs_mul, abs_of_pos (mul_pos hCR hbiL)] using hraw)
  have hlow := hQ q hqQ i (dvd_mul_left _ _) p
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb1
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  have hCR : 0 < (C : ℝ) := by exact_mod_cast hC
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from Nat.mul_pos hC (pow_pos (by omega) _))
  have hcomb : (b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε)) < 1 / ((C : ℝ) * (b : ℝ) ^ (i + L)) :=
    hlow.trans_le happrox
  have hlog : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) <
      Real.log (1 / ((C : ℝ) * (b : ℝ) ^ (i + L))) :=
    Real.log_lt_log (by positivity) hcomb
  have hq_le_bj : (q : ℝ) ≤ (b : ℝ) ^ j := by
    have : q ≤ b ^ j := by
      dsimp [q, C]
      calc (b ^ s - 1) * b ^ i ≤ b ^ s * b ^ i := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = b ^ j := by rw [← pow_add, Nat.add_comm, hjs]
    exact_mod_cast this
  have hC_le_bs : (C : ℝ) ≤ (b : ℝ) ^ s := by exact_mod_cast (Nat.sub_le (b ^ s) 1)
  have hlC : Real.log (C : ℝ) ≤ s * Real.log b := by
    calc Real.log (C : ℝ) ≤ Real.log ((b : ℝ) ^ s) := Real.log_le_log hCR hC_le_bs
      _ = s * Real.log b := Real.log_pow _ _
  have hlq : Real.log (q : ℝ) ≤ j * Real.log b := by
    calc Real.log (q : ℝ) ≤ Real.log ((b : ℝ) ^ j) := Real.log_le_log hqR hq_le_bj
      _ = j * Real.log b := Real.log_pow _ _
  have hl_lhs : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + ε))) =
      i * Real.log b - (2 + ε) * Real.log q := by
    rw [Real.log_mul (pow_pos hb0 _).ne' (Real.rpow_pos_of_pos hqR _).ne',
      Real.log_pow, Real.log_rpow hqR]
    ring
  have hl_rhs : Real.log (1 / ((C : ℝ) * (b : ℝ) ^ (i + L))) =
      -Real.log C - (i + L : ℕ) * Real.log b := by
    rw [one_div, Real.log_inv, Real.log_mul hCR.ne' (pow_pos hb0 _).ne', Real.log_pow]
    push_cast
    ring
  rw [hl_lhs, hl_rhs] at hlog
  push_cast at hlog
  have hqs : Real.log (q : ℝ) = Real.log (C : ℝ) + i * Real.log b := by
    have : (q : ℝ) = (C : ℝ) * (b : ℝ) ^ i := by simp [q]
    rw [this, Real.log_mul hCR.ne' (pow_pos hb0 _).ne', Real.log_pow]
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hηq : ε * Real.log (q : ℝ) ≤ ε * (j * Real.log b) :=
    mul_le_mul_of_nonneg_left hlq hε.le
  have hL_mul : (L : ℝ) * Real.log b < ((s : ℝ) + ε * j) * Real.log b := by
    linarith [hlC, hqs, hηq, hlog]
  have hlt : (L : ℝ) < (s : ℝ) + ε * j := lt_of_mul_lt_mul_right hL_mul hlogb.le
  exact hlt.le

/-- Signed separation: equal OR digitwise `(b - 1)`-complemented factors of length `L`
at starts `i < j` also obey `L ≤ (j - i) + ε * j` asymptotically. -/
def SignedSeparated {b : ℕ} (w : ℕ → Fin b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j L : ℕ, i < j → N ≤ j →
    (Match w i j L ∨ ∀ t < L, (w (i + t)).val + (w (j + t)).val = b - 1) →
    (L : ℝ) ≤ ((j - i : ℕ) : ℝ) + ε * j

/-- First difference modulo `2` of a binary sequence. -/
def binDiff (w : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  ⟨((w n).val + (w (n + 1)).val) % 2, Nat.mod_lt _ (by omega)⟩

theorem match_binDiff_iff {w : ℕ → Fin 2} {i j L : ℕ} :
    Match (binDiff w) i j L ↔
      (Match w i j (L + 1) ∨ ∀ t < L + 1, (w (i + t)).val + (w (j + t)).val = 1) := by
  constructor
  · intro hm
    by_cases h0 : w i = w j
    · left
      intro t ht
      induction t with
      | zero => exact h0
      | succ t ih =>
        have hprev := ih (by omega)
        have hd := hm t (by omega)
        have hdc := congrArg Fin.val hd
        dsimp [binDiff] at hdc
        have hpc := congrArg Fin.val hprev
        have hri : i + (t + 1) = i + t + 1 := by omega
        have hrj : j + (t + 1) = j + t + 1 := by omega
        have hi0 := (w (i + t)).isLt
        have hi1 := (w (i + t + 1)).isLt
        have hj0 := (w (j + t)).isLt
        have hj1 := (w (j + t + 1)).isLt
        ext
        rw [hri, hrj]
        omega
    · right
      intro t ht
      induction t with
      | zero =>
        have hi := (w i).isLt
        have hj := (w j).isLt
        have hne : (w i).val ≠ (w j).val := fun hv => h0 (Fin.ext hv)
        simp only [Nat.add_zero]
        omega
      | succ t ih =>
        have hprev := ih (by omega)
        have hd := hm t (by omega)
        have hdc := congrArg Fin.val hd
        dsimp [binDiff] at hdc
        have hri : i + (t + 1) = i + t + 1 := by omega
        have hrj : j + (t + 1) = j + t + 1 := by omega
        have hi0 := (w (i + t)).isLt
        have hi1 := (w (i + t + 1)).isLt
        have hj0 := (w (j + t)).isLt
        have hj1 := (w (j + t + 1)).isLt
        rw [hri, hrj]
        omega
  · intro h t ht
    ext
    dsimp [binDiff]
    have hri : i + (t + 1) = i + t + 1 := by omega
    have hrj : j + (t + 1) = j + t + 1 := by omega
    rcases h with heq | hcomp
    · have ht0 := congrArg Fin.val (heq t (by omega))
      have ht1 := congrArg Fin.val (heq (t + 1) (by omega))
      rw [hri] at ht1; rw [hrj] at ht1
      omega
    · have h1 := hcomp t (by omega)
      have h2 := hcomp (t + 1) (by omega)
      rw [hri] at h2; rw [hrj] at h2
      omega

/-- Denominator-only Ridout approximation implies `SignedSeparated (digit x hb)`. -/
theorem signedSeparated_of_smoothPartBound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) : SignedSeparated (digit x hb) := by
  intro ε hε
  obtain ⟨N0, hord⟩ := separated_of_smoothPartBound hb hbound ε hε
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := by positivity
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hbound (δ / 2) (by linarith))
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * Real.log 2 + 2) / ((δ / 2) * Real.log b) + 3)
  refine ⟨max N0 (max (Q + 3) M), fun i j L hij hj hcond => ?_⟩
  rcases hcond with hm | hcomp
  · exact hord i j L hij ((le_max_left _ _).trans hj) hm
  · let s := j - i
    have hs : 0 < s := by omega
    have hjs : i + s = j := by dsimp [s]; omega
    let C := b ^ s + 1
    have hb1 : 1 < b := by omega
    have hC : 3 ≤ C := by
      have hp := Nat.pow_le_pow_right (by omega : 0 < b) hs
      rw [pow_one] at hp
      dsimp [C]; omega
    let q := C * b ^ i
    have hqQ : Q ≤ q := by
      have hpow : Q + 2 < b ^ j := by
        have h2 : Q + 2 < 2 ^ (Q + 2) := Nat.lt_pow_self (n := Q + 2) (by decide : 1 < 2)
        have h3 : 2 ^ (Q + 2) ≤ 2 ^ j :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Q + 2 ≤ j)
        have h4 : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb j
        omega
      have hbj : b ^ j = b ^ s * b ^ i := by rw [← hjs, Nat.add_comm, pow_add]
      have hbj_le : b ^ j ≤ q := by
        calc b ^ j = b ^ s * b ^ i := hbj
          _ ≤ C * b ^ i := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      omega
    let p : ℤ := pref x b (i + s) + pref x b i + 1
    have happrox : |x - (p : ℝ) / q| ≤ 1 / ((C : ℝ) * (b : ℝ) ^ (i + L)) := by
      have hinc : (C : ℝ) = (b : ℝ) ^ s + 1 := by simp [C]
      have hpf := pref_sum_diff x hb (i + s) i L (fun t ht => by
        have hct := hcomp t ht
        rw [Nat.add_comm i s, hjs] at *
        have := hcomp t ht
        omega)
      have hreal : (pref x b (i + s + L) : ℝ) + pref x b (i + L) + 1 = (p : ℝ) * (b : ℝ) ^ L := by
        exact_mod_cast hpf
      have hf1 := Int.floor_le (x * (b : ℝ) ^ (i + s + L))
      have hf2 := Int.floor_le (x * (b : ℝ) ^ (i + L))
      have hf3 := Int.lt_floor_add_one (x * (b : ℝ) ^ (i + s + L))
      have hf4 := Int.lt_floor_add_one (x * (b : ℝ) ^ (i + L))
      have hqR : (q : ℝ) = (C : ℝ) * (b : ℝ) ^ i := by simp [q]
      have hCR : 0 < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
      have hbR : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hbiL : 0 < (b : ℝ) ^ (i + L) := pow_pos hbR _
      have hraw : |(x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (i + L))| ≤ 1 := by
        have hid : (x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (i + L)) =
            x * (b : ℝ) ^ (i + s + L) + x * (b : ℝ) ^ (i + L) - (p : ℝ) * (b : ℝ) ^ L := by
          rw [hqR, show i + s + L = i + L + s by omega, pow_add (b : ℝ) (i + L) s,
              pow_add (b : ℝ) i L]
          field_simp
          rw [hinc]
          ring
        rw [hid, ← hreal, abs_le]
        constructor <;> linarith [show (pref x b (i + s + L) : ℝ) ≤ x * (b : ℝ) ^ (i + s + L) from hf1,
          show (pref x b (i + L) : ℝ) ≤ x * (b : ℝ) ^ (i + L) from hf2,
          show x * (b : ℝ) ^ (i + s + L) < (pref x b (i + s + L) : ℝ) + 1 from hf3,
          show x * (b : ℝ) ^ (i + L) < (pref x b (i + L) : ℝ) + 1 from hf4]
      exact (le_div_iff₀ (mul_pos hCR hbiL)).mpr
        (by simpa only [abs_mul, abs_of_pos (mul_pos hCR hbiL)] using hraw)
    have hlow := hQ q hqQ i (dvd_mul_left _ _) p
    have hbR : 1 < (b : ℝ) := by exact_mod_cast hb1
    have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
    have hCR : 0 < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from Nat.mul_pos (by omega) (pow_pos (by omega) _))
    have hcomb : (b : ℝ) ^ i * (q : ℝ) ^ (-(2 + δ / 2)) < 1 / ((C : ℝ) * (b : ℝ) ^ (i + L)) :=
      hlow.trans_le happrox
    have hlog : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + δ / 2))) <
        Real.log (1 / ((C : ℝ) * (b : ℝ) ^ (i + L))) :=
      Real.log_lt_log (by positivity) hcomb
    have hC_le : (C : ℝ) ≤ 2 * (b : ℝ) ^ s := by
      have : C ≤ 2 * b ^ s := by
        dsimp [C]
        have hp : 1 ≤ b ^ s := Nat.one_le_pow _ _ (by omega)
        omega
      exact_mod_cast this
    have hq_le : (q : ℝ) ≤ 2 * (b : ℝ) ^ j := by
      have : q ≤ 2 * b ^ j := by
        dsimp [q]
        calc C * b ^ i ≤ (2 * b ^ s) * b ^ i := by
              apply Nat.mul_le_mul_right
              have hp : 1 ≤ b ^ s := Nat.one_le_pow _ _ (by omega)
              dsimp [C]; omega
          _ = 2 * b ^ j := by rw [← hjs, Nat.add_comm i s, pow_add]; ring
      exact_mod_cast this
    have hlC : Real.log (C : ℝ) ≤ Real.log 2 + s * Real.log b := by
      calc Real.log (C : ℝ) ≤ Real.log (2 * (b : ℝ) ^ s) := Real.log_le_log hCR hC_le
        _ = Real.log 2 + s * Real.log b := by rw [Real.log_mul (by norm_num) (pow_pos hb0 _).ne', Real.log_pow]
    have hlq : Real.log (q : ℝ) ≤ Real.log 2 + j * Real.log b := by
      calc Real.log (q : ℝ) ≤ Real.log (2 * (b : ℝ) ^ j) := Real.log_le_log hqR hq_le
        _ = Real.log 2 + j * Real.log b := by rw [Real.log_mul (by norm_num) (pow_pos hb0 _).ne', Real.log_pow]
    have hl_lhs : Real.log ((b : ℝ) ^ i * (q : ℝ) ^ (-(2 + δ / 2))) =
        i * Real.log b - (2 + δ / 2) * Real.log q := by
      rw [Real.log_mul (pow_pos hb0 _).ne' (Real.rpow_pos_of_pos hqR _).ne',
        Real.log_pow, Real.log_rpow hqR]
      ring
    have hl_rhs : Real.log (1 / ((C : ℝ) * (b : ℝ) ^ (i + L))) =
        -Real.log C - (i + L : ℕ) * Real.log b := by
      rw [one_div, Real.log_inv, Real.log_mul hCR.ne' (pow_pos hb0 _).ne', Real.log_pow]
      push_cast
      ring
    rw [hl_lhs, hl_rhs] at hlog
    push_cast at hlog
    have hqs : Real.log (q : ℝ) = Real.log (C : ℝ) + i * Real.log b := by
      have : (q : ℝ) = (C : ℝ) * (b : ℝ) ^ i := by simp [q]
      rw [this, Real.log_mul hCR.ne' (pow_pos hb0 _).ne', Real.log_pow]
    have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
    have hjM : (M : ℝ) ≤ j := by
      exact_mod_cast ((le_max_right (Q + 3) M).trans ((le_max_right N0 _).trans hj))
    have h2log : (1 + δ / 2) * Real.log 2 ≤ (δ / 2) * j * Real.log b := by
      have hpos_den : 0 < (δ / 2) * Real.log b := mul_pos (by linarith) hlogb
      have hltM := (div_lt_iff₀ hpos_den).mp (by linarith [hM] : (2 * Real.log 2 + 2) / ((δ / 2) * Real.log b) < (M : ℝ))
      have hlog2_pos : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hjl : (2 * Real.log 2 + 2 : ℝ) < (δ / 2) * Real.log b * j :=
        hltM.trans_le (by
          calc (M : ℝ) * ((δ / 2) * Real.log b) ≤ (j : ℝ) * ((δ / 2) * Real.log b) :=
                mul_le_mul_of_nonneg_right hjM hpos_den.le
            _ = (δ / 2) * Real.log b * j := by ring)
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hδq : (δ / 2) * Real.log q ≤ (δ / 2) * Real.log 2 + (δ / 2) * j * Real.log b := by
      have := mul_le_mul_of_nonneg_left hlq (by linarith : 0 ≤ δ / 2)
      linarith
    have hL_mul_δ : (L : ℝ) * Real.log b < ((s : ℝ) + δ * j) * Real.log b := by
      linarith [hlC, hqs, hδq, hlog, h2log]
    have hL_lt : (L : ℝ) < (s : ℝ) + δ * j := lt_of_mul_lt_mul_right hL_mul_δ hlogb.le
    have hδj : δ * (j : ℝ) ≤ ε * (j : ℝ) := mul_le_mul_of_nonneg_right hδ_le_ε (Nat.cast_nonneg j)
    linarith

theorem separated_binDiff_of_signedSeparated {w : ℕ → Fin 2}
    (h : SignedSeparated w) : Separated (binDiff w) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun i j L hij hj hm => ?_⟩
  have h1 := hN i j (L + 1) hij hj (match_binDiff_iff.mp hm)
  push_cast at h1
  linarith

theorem aperiodic_binDiff {w : ℕ → Fin 2} (ha : Aperiodic w) : Aperiodic (binDiff w) := by
  intro M s hs
  by_contra! hper
  have hw_per : ∀ n ≥ M, w n = w (n + 2 * s) := by
    intro n hn
    have hd : ∀ t, binDiff w (n + t) = binDiff w (n + s + t) := by
      intro t
      have := hper (n + t) (by omega)
      rwa [show n + t + s = n + s + t by omega] at this
    -- Sum of two shifted intervals of length s in F_2 vanishes, wait: sum over 2*s differences mod 2 is 0!
    -- Even simpler: by induction, w (n + 2*s) - w n ≡ sum_{t=0}^{2*s-1} binDiff w (n + t) = 2 * sum_{t=0}^{s-1} binDiff w (n + t) ≡ 0 (mod 2)!
    have hsum : ∀ k, (∑ t ∈ Finset.range k, ((binDiff w (n + t)).val : ℤ)) ≡
        ((w (n + k)).val : ℤ) - (w n).val [ZMOD 2] := by
      intro k
      induction k with
      | zero => simp [Int.ModEq]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : ((binDiff w (n + k)).val : ℤ) ≡
            ((w (n + (k + 1))).val : ℤ) - ((w (n + k)).val : ℤ) [ZMOD 2] := by
          dsimp [binDiff]
          rw [Int.ModEq, show n + (k + 1) = n + k + 1 by omega]
          have : (((w (n + k)).val + (w (n + k + 1)).val) % 2 : ℤ) =
              ((w (n + k)).val + (w (n + k + 1)).val : ℤ) % 2 := by
            rfl
          change _ % 2 = _ % 2
          omega
        exact (ih.add hstep).trans (by
          rw [Int.ModEq, show ((w (n + k)).val : ℤ) - (w n).val + (((w (n + (k + 1))).val : ℤ) - (w (n + k)).val) =
            ((w (n + (k + 1))).val : ℤ) - (w n).val by ring])
    have h2s := hsum (2 * s)
    have hsplit : ∑ t ∈ Finset.range (2 * s), ((binDiff w (n + t)).val : ℤ) =
        2 * ∑ t ∈ Finset.range s, ((binDiff w (n + t)).val : ℤ) := by
      rw [two_mul, Finset.sum_range_add]
      have hcongr : ∑ t ∈ Finset.range s, ((binDiff w (n + s + t)).val : ℤ) =
          ∑ t ∈ Finset.range s, ((binDiff w (n + t)).val : ℤ) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hd t]
      rw [← hcongr]
      have heq : ∑ t ∈ Finset.range s, ((binDiff w (n + (s + t))).val : ℤ) =
          ∑ t ∈ Finset.range s, ((binDiff w (n + s + t)).val : ℤ) := by
        apply Finset.sum_congr rfl
        intro t _; rw [Nat.add_assoc]
      rw [heq]; ring
    rw [hsplit] at h2s
    have hmod : ((w (n + 2 * s)).val : ℤ) ≡ (w n).val [ZMOD 2] := by
      have h0 : (2 * ∑ t ∈ Finset.range s, ((binDiff w (n + t)).val : ℤ)) % 2 = 0 := by omega
      change _ % 2 = _ % 2 at h2s
      have hs1 : (((w (n + 2 * s)).val : ℤ) - (w n).val) % 2 = 0 := by omega
      exact Int.ModEq.symm (by change ((w n).val : ℤ) % 2 = ((w (n + 2 * s)).val : ℤ) % 2; omega)
    have hlt1 : ((w n).val : ℤ) < 2 := by exact_mod_cast (w n).isLt
    have hlt2 : ((w (n + 2 * s)).val : ℤ) < 2 := by exact_mod_cast (w (n + 2 * s)).isLt
    have hnn1 : 0 ≤ ((w n).val : ℤ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ((w (n + 2 * s)).val : ℤ) := Nat.cast_nonneg _
    ext
    have heq : ((w (n + 2 * s)).val : ℤ) = (w n).val := by
      change ((w (n + 2 * s)).val : ℤ) % 2 = ((w n).val : ℤ) % 2 at hmod
      omega
    exact (Int.ofNat.inj heq).symm
  obtain ⟨n, hn, hne⟩ := ha M (2 * s) (by omega)
  exact hne (hw_per n hn)

end ComplexityThreshold

