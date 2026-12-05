import Separation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace ComplexityThreshold

/-!
# Binary Sharpness of the Complexity Threshold Three

This module constructs the binary word `sharpWord` obtained by applying the uniform
morphism `0 ↦ 0001`, `1 ↦ 0011` to the Thue–Morse word `tm`, and proves completely
from scratch:

1. `tm_criticalExponentLeTwo` (overlap-freeness of Thue–Morse);
2. `sharpWord_aperiodic : Aperiodic sharpWord`;
3. `sharpWord_separated : Separated sharpWord` (with explicit additive constant `≤ 7`);
4. `sharpWord_signedSeparated : SignedSeparated sharpWord`;
5. `sharpWord_complexity_upper : ∀ m ≥ 1, complexity sharpWord (4 * 2 ^ m) ≤ 12 * 2 ^ m`,
   showing `liminf_{k → ∞} p_{sharpWord}(k) / k ≤ 3`.
-/

/-- The Thue–Morse binary word `tm : ℕ → Fin 2`, defined by `tm 0 = 0`, `tm (2n) = tm n`,
and `tm (2n + 1) = 1 - tm n`. -/
def tm : ℕ → Fin 2
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then tm ((n + 1) / 2)
      else 1 - tm ((n + 1) / 2)

@[simp]
theorem tm_zero : tm 0 = 0 := by
  rw [tm]

@[simp]
theorem tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  cases n with
  | zero => simp
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, tm]
      have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
      have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
      simp [hmod, hdiv]

@[simp]
theorem tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = 1 - tm n := by
  rw [tm]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

private theorem fin2_ne_one_sub (x : Fin 2) : x ≠ 1 - x := by
  fin_cases x <;> decide

private theorem fin2_eq_of_one_sub_eq {x y : Fin 2} (h : 1 - x = 1 - y) : x = y := by
  fin_cases x <;> fin_cases y <;> simp_all

private theorem fin2_eq_one_sub_of_ne {x y : Fin 2} (h : x ≠ y) : x = 1 - y := by
  fin_cases x <;> fin_cases y <;> simp_all

private theorem tm_two_mul_ne (k : ℕ) : tm (2 * k) ≠ tm (2 * k + 1) := by
  rw [tm_two_mul, tm_two_mul_add_one]
  exact fin2_ne_one_sub (tm k)

private theorem tm_odd_of_adj_eq {n : ℕ} (h : tm n = tm (n + 1)) : n % 2 = 1 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    have hn : n = 2 * k := by omega
    rw [hn] at h
    exact tm_two_mul_ne k h
  · omega

/-- Thue–Morse contains neither `000` nor `111`. -/
theorem tm_no_cube (n : ℕ) : ¬(tm n = tm (n + 1) ∧ tm (n + 1) = tm (n + 2)) := by
  rintro ⟨h1, h2⟩
  have ho1 := tm_odd_of_adj_eq h1
  have ho2 := tm_odd_of_adj_eq h2
  omega

/-- Every five consecutive letters of Thue–Morse contain two equal adjacent letters. -/
private theorem tm_adj_eq_in_five (n : ℕ) :
    ∃ r ≤ 3, tm (n + r) = tm (n + r + 1) := by
  by_contra h
  push Not at h
  have h0 := fin2_eq_one_sub_of_ne (h 0 (by omega))
  have h1 := fin2_eq_one_sub_of_ne (h 1 (by omega))
  have h2 := fin2_eq_one_sub_of_ne (h 2 (by omega))
  have h3 := fin2_eq_one_sub_of_ne (h 3 (by omega))
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn2 : n + 1 + 1 = 2 * (k + 1) := by omega
    have hn1' : n + 1 = 2 * k + 1 := by omega
    have hn4 : n + 3 + 1 = 2 * (k + 2) := by omega
    have hn3 : n + 3 = 2 * (k + 1) + 1 := by omega
    rw [hn2, hn1', tm_two_mul_add_one, tm_two_mul] at h1
    rw [hn4, hn3, tm_two_mul_add_one, tm_two_mul] at h3
    have ek1 : tm k = tm (k + 1) := fin2_eq_of_one_sub_eq h1
    have ek2 : tm (k + 1) = tm (k + 2) := fin2_eq_of_one_sub_eq h3
    exact tm_no_cube k ⟨ek1, ek2⟩
  · have hn1 : n + 0 + 1 = 2 * (k + 1) := by omega
    have hn0 : n + 0 = 2 * k + 1 := by omega
    have hn3 : n + 2 + 1 = 2 * (k + 2) := by omega
    have hn2 : n + 2 = 2 * (k + 1) + 1 := by omega
    rw [hn1, hn0, tm_two_mul_add_one, tm_two_mul] at h0
    rw [hn3, hn2, tm_two_mul_add_one, tm_two_mul] at h2
    have ek1 : tm k = tm (k + 1) := fin2_eq_of_one_sub_eq h0
    have ek2 : tm (k + 1) = tm (k + 2) := fin2_eq_of_one_sub_eq h2
    exact tm_no_cube k ⟨ek1, ek2⟩

/-- Thue–Morse is overlap-free: no positive shift `s` satisfies `tm (i + t) = tm (i + s + t)`
for all `0 ≤ t ≤ s`. -/
theorem tm_no_overlap :
    ∀ s : ℕ, 0 < s → ∀ i : ℕ, ¬(∀ t ≤ s, tm (i + t) = tm (i + s + t)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro hs i h
      rcases Nat.even_or_odd s with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · -- Even shift `s = 2 * s'` with `0 < s' < s`.
        have hs_eq : s = 2 * s' := by omega
        have hs'_pos : 0 < s' := by omega
        have hs'_lt : s' < s := by omega
        rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
        · apply ih s' hs'_lt hs'_pos k
          intro u hu
          have ht := h (2 * u) (by omega)
          have h1 : i + 2 * u = 2 * (k + u) := by omega
          have h2 : i + s + 2 * u = 2 * (k + s' + u) := by omega
          rw [h1, h2, tm_two_mul, tm_two_mul] at ht
          exact ht
        · apply ih s' hs'_lt hs'_pos k
          intro u hu
          have ht := h (2 * u) (by omega)
          have h1 : i + 2 * u = 2 * (k + u) + 1 := by omega
          have h2 : i + s + 2 * u = 2 * (k + s' + u) + 1 := by omega
          rw [h1, h2, tm_two_mul_add_one, tm_two_mul_add_one] at ht
          exact fin2_eq_of_one_sub_eq ht
      · -- Odd shift `s = 2 * s' + 1`.
        rcases s' with _ | _ | s''
        · -- `s = 1`
          have h0 := h 0 (by omega)
          have h1 := h 1 (by omega)
          have e1 : tm i = tm (i + 1) := by simpa [hs'] using h0
          have e2 : tm (i + 1) = tm (i + 2) := by
            have ha : i + (2 * 0 + 1) + 1 = i + 2 := by omega
            simpa [hs', ha] using h1
          exact tm_no_cube i ⟨e1, e2⟩
        · -- `s = 3`
          have hs3 : s = 3 := by omega
          have h0 := h 0 (by omega)
          have h1 := h 1 (by omega)
          have h2 := h 2 (by omega)
          have h3 := h 3 (by omega)
          rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
          · have a0 : tm k = 1 - tm (k + 1) := by
              have e1 : i + 0 = 2 * k := by omega
              have e2 : i + s + 0 = 2 * (k + 1) + 1 := by omega
              simpa [e1, e2] using h0
            have a1 : 1 - tm k = tm (k + 2) := by
              have e1 : i + 1 = 2 * k + 1 := by omega
              have e2 : i + s + 1 = 2 * (k + 2) := by omega
              simpa [e1, e2] using h1
            have a2 : tm (k + 1) = 1 - tm (k + 2) := by
              have e1 : i + 2 = 2 * (k + 1) := by omega
              have e2 : i + s + 2 = 2 * (k + 2) + 1 := by omega
              simpa [e1, e2] using h2
            have x1 : tm (k + 1) = tm (k + 2) := by
              rw [a0] at a1
              have : 1 - (1 - tm (k + 1)) = tm (k + 1) := by
                generalize tm (k + 1) = x; fin_cases x <;> decide
              rw [← this, a1]
            exact fin2_ne_one_sub (tm (k + 2)) (x1.symm.trans a2)
          · have a2 : tm (k + 1) = 1 - tm (k + 2) := by
              have e1 : i + 1 = 2 * (k + 1) := by omega
              have e2 : i + s + 1 = 2 * (k + 2) + 1 := by omega
              simpa [e1, e2] using h1
            have a3 : 1 - tm (k + 1) = tm (k + 3) := by
              have e1 : i + 2 = 2 * (k + 1) + 1 := by omega
              have e2 : i + s + 2 = 2 * (k + 3) := by omega
              simpa [e1, e2] using h2
            have a4 : tm (k + 2) = 1 - tm (k + 3) := by
              have e1 : i + 3 = 2 * (k + 2) := by omega
              have e2 : i + s + 3 = 2 * (k + 3) + 1 := by omega
              simpa [e1, e2] using h3
            have x1 : tm (k + 2) = tm (k + 3) := by
              rw [a2] at a3
              have : 1 - (1 - tm (k + 2)) = tm (k + 2) := by
                generalize tm (k + 2) = x; fin_cases x <;> decide
              rw [← this, a3]
            exact fin2_ne_one_sub (tm (k + 3)) (x1.symm.trans a4)
        · -- `s ≥ 5` odd: adjacent equal pair inside `[i, i + 4]` forces `s` even.
          obtain ⟨r, hr, heq⟩ := tm_adj_eq_in_five i
          have h1 := h r (by omega)
          have h2 := h (r + 1) (by omega)
          have heq' : tm (i + s + r) = tm (i + s + r + 1) := by
            have ha : i + (r + 1) = i + r + 1 := by omega
            have hb : i + s + (r + 1) = i + s + r + 1 := by omega
            rw [ha, hb] at h2
            exact h1.symm.trans (heq.trans h2)
          have ho1 := tm_odd_of_adj_eq heq
          have ho2 := tm_odd_of_adj_eq heq'
          omega

/-- Thue–Morse has critical exponent at most `2`: every repeated factor `i < j` of length `L`
obeys `L ≤ j - i`. -/
theorem tm_criticalExponentLeTwo : CriticalExponentLeTwo tm := by
  intro i j L hij hm
  by_contra hlt
  have hge : j - i + 1 ≤ L := by omega
  apply tm_no_overlap (j - i) (by omega) i
  intro t ht
  have hj : i + (j - i) + t = j + t := by omega
  rw [hj]
  exact hm t (by omega)

theorem tm_aperiodic : Aperiodic tm := by
  intro M s hs
  by_contra h
  push Not at h
  have hm : Match tm M (M + s) (s + 1) := by
    intro t _
    have hmt := h (M + t) (by omega)
    have : M + t + s = M + s + t := by omega
    simpa [this] using hmt
  have hle := tm_criticalExponentLeTwo M (M + s) (s + 1) (by omega) hm
  omega

/-- The uniform length-`4` binary morphism `0 ↦ 0001`, `1 ↦ 0011`. -/
def sharpMorph : Fin 2 → Fin 4 → Fin 2
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 1
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 1

/-- The binary sharpness word `x = h(TM)` with `h(0) = 0001`, `h(1) = 0011`. -/
def sharpWord (n : ℕ) : Fin 2 :=
  sharpMorph (tm (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private theorem sharpMorph_val (b : Fin 2) :
    sharpMorph b 0 = 0 ∧ sharpMorph b 1 = 0 ∧ sharpMorph b 2 = b ∧ sharpMorph b 3 = 1 := by
  fin_cases b <;> decide

@[simp]
private theorem sharpWord_four_mul (k : ℕ) : sharpWord (4 * k) = 0 := by
  unfold sharpWord
  have hdiv : (4 * k) / 4 = k := by omega
  have hmod : (4 * k) % 4 = 0 := by omega
  simpa [hdiv, hmod] using (sharpMorph_val (tm k)).1

@[simp]
private theorem sharpWord_four_mul_add_one (k : ℕ) : sharpWord (4 * k + 1) = 0 := by
  unfold sharpWord
  have hdiv : (4 * k + 1) / 4 = k := by omega
  have hmod : (4 * k + 1) % 4 = 1 := by omega
  simpa [hdiv, hmod] using (sharpMorph_val (tm k)).2.1

@[simp]
private theorem sharpWord_four_mul_add_two (k : ℕ) : sharpWord (4 * k + 2) = tm k := by
  unfold sharpWord
  have hdiv : (4 * k + 2) / 4 = k := by omega
  have hmod : (4 * k + 2) % 4 = 2 := by omega
  simpa [hdiv, hmod] using (sharpMorph_val (tm k)).2.2.1

@[simp]
private theorem sharpWord_four_mul_add_three (k : ℕ) : sharpWord (4 * k + 3) = 1 := by
  unfold sharpWord
  have hdiv : (4 * k + 3) / 4 = k := by omega
  have hmod : (4 * k + 3) % 4 = 3 := by omega
  simpa [hdiv, hmod] using (sharpMorph_val (tm k)).2.2.2

/-- Synchronization lemma: the factor `10` occurs at index `n` of `sharpWord` if and only if
`n % 4 = 3`. -/
theorem sharpWord_one_zero_iff (n : ℕ) :
    (sharpWord n = 1 ∧ sharpWord (n + 1) = 0) ↔ n % 4 = 3 := by
  set k := n / 4
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · have hn : n = 4 * k := by omega
    constructor
    · rintro ⟨hl, _⟩
      rw [hn, sharpWord_four_mul] at hl
      exact absurd hl (by decide)
    · intro hr; omega
  · have hn : n = 4 * k + 1 := by omega
    constructor
    · rintro ⟨hl, _⟩
      rw [hn, sharpWord_four_mul_add_one] at hl
      exact absurd hl (by decide)
    · intro hr; omega
  · have hn1 : n + 1 = 4 * k + 3 := by omega
    constructor
    · rintro ⟨_, hr⟩
      rw [hn1, sharpWord_four_mul_add_three] at hr
      exact absurd hr (by decide)
    · intro hr; omega
  · have hn1 : n + 1 = 4 * (k + 1) := by omega
    have hn : n = 4 * k + 3 := by omega
    rw [hn1, hn, sharpWord_four_mul_add_three, sharpWord_four_mul]
    simp

/-- `sharpWord` is aperiodic. -/
theorem sharpWord_aperiodic : Aperiodic sharpWord := by
  intro M s hs
  by_contra h
  push Not at h
  have hsync : (4 * M + 3 + s) % 4 = 3 := by
    rw [← sharpWord_one_zero_iff]
    have h1 := h (4 * M + 3) (by omega)
    have h2 := h (4 * M + 4) (by omega)
    have ha : 4 * M + 4 = 4 * (M + 1) := by omega
    have hb : 4 * (M + 1) + s = 4 * M + 3 + s + 1 := by omega
    rw [sharpWord_four_mul_add_three] at h1
    rw [ha, sharpWord_four_mul, hb] at h2
    exact ⟨h1.symm, h2.symm⟩
  have h4 : s % 4 = 0 := by omega
  set s' := s / 4
  have hs' : 0 < s' := by omega
  have hss' : s = 4 * s' := by omega
  obtain ⟨k, hk, hne⟩ := tm_aperiodic M s' hs'
  have heq := h (4 * k + 2) (by omega)
  have hr : 4 * k + 2 + s = 4 * (k + s') + 2 := by omega
  rw [hr, sharpWord_four_mul_add_two, sharpWord_four_mul_add_two] at heq
  exact hne heq

/-- Uniform match bound for `sharpWord`: every repeated factor `i < j` of length `L` obeys
`L ≤ (j - i) + 7`. -/
theorem sharpWord_match_bound {i j L : ℕ} (hij : i < j) (hm : Match sharpWord i j L) :
    L ≤ (j - i) + 7 := by
  by_cases hL : L < 8
  · omega
  · have hL8 : 8 ≤ L := by omega
    set r := (3 + 4 - i % 4) % 4
    have hr : r < 4 := by omega
    have hir : (i + r) % 4 = 3 := by omega
    have h10_i := (sharpWord_one_zero_iff (i + r)).mpr hir
    have h10_j : sharpWord (j + r) = 1 ∧ sharpWord (j + r + 1) = 0 := by
      have hm1 := hm r (by omega)
      have hm2 := hm (r + 1) (by omega)
      have ea : i + (r + 1) = i + r + 1 := by omega
      have eb : j + (r + 1) = j + r + 1 := by omega
      rw [ea, eb] at hm2
      exact ⟨hm1.symm.trans h10_i.1, hm2.symm.trans h10_i.2⟩
    have hjr : (j + r) % 4 = 3 := (sharpWord_one_zero_iff (j + r)).mp h10_j
    have hmod_eq : i % 4 = j % 4 := by omega
    set rem := i % 4
    set q₁ := if rem ≤ 2 then i / 4 else i / 4 + 1
    set q₂ := if rem ≤ 2 then j / 4 else j / 4 + 1
    have hq_lt : q₁ < q₂ := by
      dsimp only [q₁, q₂, rem]
      split_ifs <;> omega
    have hq_diff : 4 * (q₂ - q₁) = j - i := by
      dsimp only [q₁, q₂, rem]
      split_ifs <;> omega
    have hbase_i : i ≤ 4 * q₁ + 2 ∧ 4 * q₁ + 2 ≤ i + 3 := by
      dsimp only [q₁, rem]
      split_ifs <;> omega
    have hbase_j : 4 * q₂ + 2 - j = 4 * q₁ + 2 - i := by
      dsimp only [q₁, q₂, rem]
      split_ifs <;> omega
    have htm_match : Match tm q₁ q₂ (L / 4) := by
      intro u hu
      set t := 4 * q₁ + 2 - i + 4 * u
      have ht : t < L := by omega
      have heq := hm t ht
      have hti : i + t = 4 * (q₁ + u) + 2 := by omega
      have htj : j + t = 4 * (q₂ + u) + 2 := by omega
      rw [hti, htj, sharpWord_four_mul_add_two, sharpWord_four_mul_add_two] at heq
      exact heq
    have hle := tm_criticalExponentLeTwo q₁ q₂ (L / 4) hq_lt htm_match
    omega

/-- `sharpWord` is separated (with an explicit uniform additive constant `7`). -/
theorem sharpWord_separated : Separated sharpWord := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (7 / ε)
  refine ⟨N, fun i j L hij hj hm => ?_⟩
  have hle : (L : ℝ) ≤ ((j - i : ℕ) : ℝ) + 7 := by
    exact_mod_cast sharpWord_match_bound hij hm
  have h7 : (7 : ℝ) ≤ ε * (j : ℝ) := by
    have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h1 : 7 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |> fun h => by linarith
    nlinarith
  linarith

private theorem sharpWord_no_111 (n : ℕ) :
    ¬(sharpWord n = 1 ∧ sharpWord (n + 1) = 1 ∧ sharpWord (n + 2) = 1) := by
  rintro ⟨h0, h1, h2⟩
  set k := n / 4
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with r0 | r1 | r2 | r3
  · have hn : n = 4 * k := by omega
    rw [hn, sharpWord_four_mul] at h0; exact absurd h0 (by decide)
  · have hn : n = 4 * k + 1 := by omega
    rw [hn, sharpWord_four_mul_add_one] at h0; exact absurd h0 (by decide)
  · have hn2 : n + 2 = 4 * (k + 1) := by omega
    rw [hn2, sharpWord_four_mul] at h2; exact absurd h2 (by decide)
  · have hn1 : n + 1 = 4 * (k + 1) := by omega
    rw [hn1, sharpWord_four_mul] at h1; exact absurd h1 (by decide)

private theorem sharpWord_has_000_in_14 (i : ℕ) :
    ∃ t ≤ 11, sharpWord (i + t) = 0 ∧ sharpWord (i + t + 1) = 0 ∧ sharpWord (i + t + 2) = 0 := by
  set k := (i + 3) / 4
  have htm0 : tm k = 0 ∨ tm (k + 1) = 0 ∨ tm (k + 2) = 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2⟩
    have e0 : tm k = 1 := by generalize tm k = x at h0 ⊢; fin_cases x <;> simp_all
    have e1 : tm (k + 1) = 1 := by generalize tm (k + 1) = x at h1 ⊢; fin_cases x <;> simp_all
    have e2 : tm (k + 2) = 1 := by generalize tm (k + 2) = x at h2 ⊢; fin_cases x <;> simp_all
    exact tm_no_cube k ⟨e0.trans e1.symm, e1.trans e2.symm⟩
  rcases htm0 with h0 | h1 | h2
  · refine ⟨4 * k - i, by omega, ?_, ?_, ?_⟩
    · rw [show i + (4 * k - i) = 4 * k by omega, sharpWord_four_mul]
    · rw [show i + (4 * k - i) + 1 = 4 * k + 1 by omega, sharpWord_four_mul_add_one]
    · rw [show i + (4 * k - i) + 2 = 4 * k + 2 by omega, sharpWord_four_mul_add_two, h0]
  · refine ⟨4 * (k + 1) - i, by omega, ?_, ?_, ?_⟩
    · rw [show i + (4 * (k + 1) - i) = 4 * (k + 1) by omega, sharpWord_four_mul]
    · rw [show i + (4 * (k + 1) - i) + 1 = 4 * (k + 1) + 1 by omega, sharpWord_four_mul_add_one]
    · rw [show i + (4 * (k + 1) - i) + 2 = 4 * (k + 1) + 2 by omega, sharpWord_four_mul_add_two, h1]
  · refine ⟨4 * (k + 2) - i, by omega, ?_, ?_, ?_⟩
    · rw [show i + (4 * (k + 2) - i) = 4 * (k + 2) by omega, sharpWord_four_mul]
    · rw [show i + (4 * (k + 2) - i) + 1 = 4 * (k + 2) + 1 by omega, sharpWord_four_mul_add_one]
    · rw [show i + (4 * (k + 2) - i) + 2 = 4 * (k + 2) + 2 by omega, sharpWord_four_mul_add_two, h2]

/-- Any bitwise-complemented factor match in `sharpWord` has length strictly less than `14`. -/
theorem sharpWord_comp_match_lt {i j L : ℕ}
    (hc : ∀ t < L, (sharpWord (i + t)).val + (sharpWord (j + t)).val = 1) : L < 14 := by
  by_contra hge
  obtain ⟨t, ht, z0, z1, z2⟩ := sharpWord_has_000_in_14 i
  have c0 := hc t (by omega)
  have c1 := hc (t + 1) (by omega)
  have c2 := hc (t + 2) (by omega)
  have o0 : sharpWord (j + t) = 1 := by
    apply Fin.ext
    rw [z0] at c0; simpa using c0
  have o1 : sharpWord (j + t + 1) = 1 := by
    apply Fin.ext
    have ea : i + (t + 1) = i + t + 1 := by omega
    have eb : j + (t + 1) = j + t + 1 := by omega
    rw [ea, eb, z1] at c1; simpa using c1
  have o2 : sharpWord (j + t + 2) = 1 := by
    apply Fin.ext
    have ea : i + (t + 2) = i + t + 2 := by omega
    have eb : j + (t + 2) = j + t + 2 := by omega
    rw [ea, eb, z2] at c2; simpa using c2
  exact sharpWord_no_111 (j + t) ⟨o0, o1, o2⟩

/-- `sharpWord` satisfies signed separation (`SignedSeparated sharpWord`). -/
theorem sharpWord_signedSeparated : SignedSeparated sharpWord := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (14 / ε)
  refine ⟨N, fun i j L hij hj hor => ?_⟩
  have h14 : (14 : ℝ) ≤ ε * (j : ℝ) := by
    have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h1 : 14 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |> fun h => by linarith
    nlinarith
  rcases hor with hm | hc
  · have hle : (L : ℝ) ≤ ((j - i : ℕ) : ℝ) + 7 := by
      exact_mod_cast sharpWord_match_bound hij hm
    linarith
  · have hlt : (L : ℝ) ≤ 14 := by exact_mod_cast (sharpWord_comp_match_lt hc).le
    have hnonneg : (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

private theorem complexity_tm_three_le : complexity tm 3 ≤ 6 := by
  classical
  let S : Set (Fin 3 → Fin 2) := Set.range (fun i : ℕ => fun t : Fin 3 => tm (i + t))
  let T : Finset (Fin 3 → Fin 2) :=
    (Finset.univ : Finset (Fin 3 → Fin 2)).erase (fun _ => 0) |>.erase (fun _ => 1)
  have hsub : S ⊆ (T : Set (Fin 3 → Fin 2)) := by
    rintro f ⟨i, rfl⟩
    simp only [T, Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    refine ⟨?_, ?_⟩
    · intro h0
      have e0 : tm i = 0 := by simpa using congrFun h0 0
      have e1 : tm (i + 1) = 0 := by simpa using congrFun h0 1
      have e2 : tm (i + 2) = 0 := by simpa using congrFun h0 2
      exact tm_no_cube i ⟨e0.trans e1.symm, e1.trans e2.symm⟩
    · intro h1
      have e0 : tm i = 1 := by simpa using congrFun h1 0
      have e1 : tm (i + 1) = 1 := by simpa using congrFun h1 1
      have e2 : tm (i + 2) = 1 := by simpa using congrFun h1 2
      exact tm_no_cube i ⟨e0.trans e1.symm, e1.trans e2.symm⟩
  have hcard : T.card = 6 := by decide
  calc complexity tm 3 = Nat.card S := rfl
    _ ≤ Nat.card (T : Set (Fin 3 → Fin 2)) := Nat.card_mono (Set.toFinite _) hsub
    _ = T.card := by
        rw [Nat.card_coe_set_eq]
        simp [Set.ncard_coe_finset]
    _ = 6 := hcard

private theorem complexity_tm_double (n : ℕ) :
    complexity tm (2 * n + 1) ≤ 2 * complexity tm (n + 1) := by
  classical
  let A := Set.range (fun i : ℕ => fun t : Fin (2 * n + 1) => tm (i + t))
  let B := Set.range (fun k : ℕ => fun u : Fin (n + 1) => tm (k + u))
  let ψ : Fin 2 × B → (Fin (2 * n + 1) → Fin 2) := fun ⟨p, ⟨g, _⟩⟩ t =>
    if p.val = 0 then
      if t.val % 2 = 0 then g ⟨t.val / 2, by omega⟩
      else 1 - g ⟨t.val / 2, by omega⟩
    else
      if h : t.val % 2 = 0 then 1 - g ⟨t.val / 2, by omega⟩
      else g ⟨t.val / 2 + 1, by omega⟩
  have hsub : A ⊆ Set.range ψ := by
    rintro f ⟨i, rfl⟩
    refine ⟨(⟨i % 2, Nat.mod_lt i (by decide)⟩, ⟨fun u => tm (i / 2 + u), i / 2, rfl⟩), ?_⟩
    funext t
    dsimp only [ψ]
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have him : i % 2 = 0 := by omega
      have hid : i / 2 = k := by omega
      simp only [him, ↓reduceIte]
      rcases Nat.even_or_odd t.val with ⟨u, hu⟩ | ⟨u, hu⟩
      · have htm : t.val % 2 = 0 := by omega
        have htd : t.val / 2 = u := by omega
        simp only [htm, ↓reduceIte, htd, hid]
        rw [show i + t.val = 2 * (k + u) by omega, tm_two_mul]
      · have htm : t.val % 2 ≠ 0 := by omega
        have htd : t.val / 2 = u := by omega
        simp only [htm, ↓reduceIte, htd, hid]
        rw [show i + t.val = 2 * (k + u) + 1 by omega, tm_two_mul_add_one]
    · have him : i % 2 ≠ 0 := by omega
      have hid : i / 2 = k := by omega
      simp only [him, ↓reduceIte]
      rcases Nat.even_or_odd t.val with ⟨u, hu⟩ | ⟨u, hu⟩
      · have htm : t.val % 2 = 0 := by omega
        have htd : t.val / 2 = u := by omega
        simp only [htm, ↓reduceDIte, htd, hid]
        rw [show i + t.val = 2 * (k + u) + 1 by omega, tm_two_mul_add_one]
      · have htm : t.val % 2 ≠ 0 := by omega
        have htd : t.val / 2 = u := by omega
        simp only [htm, ↓reduceDIte, htd, hid]
        rw [show i + t.val = 2 * (k + (u + 1)) by omega, tm_two_mul]
  calc complexity tm (2 * n + 1) = Nat.card A := rfl
    _ ≤ Nat.card (Set.range ψ) := Nat.card_mono (Set.finite_range ψ) hsub
    _ ≤ Nat.card (Fin 2 × B) :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization ψ)
          (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    _ = Nat.card (Fin 2) * Nat.card B := Nat.card_prod (Fin 2) B
    _ = 2 * complexity tm (n + 1) := by simp [complexity, B]

theorem complexity_tm_two_pow_add_one : ∀ m : ℕ, 1 ≤ m → complexity tm (2 ^ m + 1) ≤ 3 * 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa using complexity_tm_three_le
      · have hstep := complexity_tm_double (2 ^ m)
        have hih := ih hmpos
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        rw [hpow]
        omega

/-- **Sharp Subword Complexity Upper Bound:** For every `m ≥ 1`, the binary word `sharpWord`
has at most `12 * 2 ^ m` factors of length `4 * 2 ^ m` (hence `liminf p(k)/k ≤ 3`). -/
theorem sharpWord_complexity_upper {m : ℕ} (hm : 1 ≤ m) :
    complexity sharpWord (4 * 2 ^ m) ≤ 12 * 2 ^ m := by
  classical
  let A := Set.range (fun i : ℕ => fun t : Fin (4 * 2 ^ m) => sharpWord (i + t))
  let B := Set.range (fun k : ℕ => fun u : Fin (2 ^ m + 1) => tm (k + u))
  let Φ : Fin 4 × B → (Fin (4 * 2 ^ m) → Fin 2) := fun ⟨r, ⟨g, _⟩⟩ t =>
    sharpMorph (g ⟨(r.val + t.val) / 4, by omega⟩) ⟨(r.val + t.val) % 4, Nat.mod_lt _ (by decide)⟩
  have hsub : A ⊆ Set.range Φ := by
    rintro f ⟨i, rfl⟩
    refine ⟨(⟨i % 4, Nat.mod_lt i (by decide)⟩, ⟨fun u => tm (i / 4 + u), i / 4, rfl⟩), ?_⟩
    funext t
    dsimp only [Φ, sharpWord]
    have hdiv : (i + t.val) / 4 = i / 4 + (i % 4 + t.val) / 4 := by omega
    have hmod : (i + t.val) % 4 = (i % 4 + t.val) % 4 := by omega
    simp only [hdiv, hmod]
  have htm := complexity_tm_two_pow_add_one m hm
  calc complexity sharpWord (4 * 2 ^ m) = Nat.card A := rfl
    _ ≤ Nat.card (Set.range Φ) := Nat.card_mono (Set.finite_range Φ) hsub
    _ ≤ Nat.card (Fin 4 × B) :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization Φ)
          (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    _ = Nat.card (Fin 4) * Nat.card B := Nat.card_prod (Fin 4) B
    _ = 4 * complexity tm (2 ^ m + 1) := by simp [complexity, B]
    _ ≤ 4 * (3 * 2 ^ m) := Nat.mul_le_mul_left 4 htm
    _ = 12 * 2 ^ m := by ring

end ComplexityThreshold
