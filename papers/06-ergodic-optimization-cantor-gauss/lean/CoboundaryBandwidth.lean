import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace CantorGauss

/-!
# Spectral and Coboundary Bandwidth Theory on Missing-Digit Cantor Sets

This module formalizes the exact coboundary bandwidth theory for single-digit omission in
every integer base `b ≥ 3`:

1. Coboundary telescoping (`coboundary_telescope`) and linear-drift dichotomy
   (`coboundary_digit_count_dichotomy`).
2. Exact spectral degree reduction (`degree_reduction_coboundary`): converting any
   degree-`b` trigonometric polynomial into a degree-`(b - 1)` trigonometric polynomial
   plus a degree-`1` `T_b`-coboundary.
3. Exact strict bandwidth lower bound `H ≥ b - 1` (`strict_bandwidth_lower_bound`) via the
   translated `T_b`-invariant `(b - 1)`-point grid `Γ_a = L + (1/(b-1))ℤ` bracketing `I_a`.
4. Exact strict bandwidth upper bound `H = b - 1` (`strict_bandwidth_upper_bound`) via the
   explicit degree-`b` Fejér–cosine minorant `A_b ≤ 1_{I_a}` and degree reduction.
5. Exact elementary spectral bounds: the universal `1/(b - 1)` single-digit Bernoulli Cantor
   Fourier ceiling (`bernoulli_cantor_fourier_bound`) and the degree-`(b - 2)` edge-digit
   weak polynomial (`edge_digit_weak_poly_nonneg`, `edge_digit_weak_poly_vanish_grid`).
-/

/-- Real mean-zero trigonometric polynomial of bandwidth at most `H`. -/
noncomputable def trigPoly (c s : ℕ → ℝ) (H : ℕ) (x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H,
    (c h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
     s h * Real.sin (2 * Real.pi * (h : ℝ) * x))

/-- `1`-periodicity on `ℝ`. -/
def IsPeriodicOne (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, g (x + 1) = g x

theorem isPeriodicOne_add_int {g : ℝ → ℝ} (hg : IsPeriodicOne g) (x : ℝ) (k : ℤ) :
    g (x + k) = g x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have h1 : x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hg, ih]
  | pred n ih =>
      have h1 : x + ((-↑n - 1 : ℤ) : ℝ) + 1 = x + ((-↑n : ℤ) : ℝ) := by push_cast; ring
      rw [← hg, h1, ih]

theorem cos_two_pi_mul_add_int (h : ℕ) (x : ℝ) (k : ℤ) :
    Real.cos (2 * Real.pi * (h : ℝ) * (x + k)) = Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  have heq : 2 * Real.pi * (h : ℝ) * (x + k) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [heq, Real.cos_add_int_mul_two_pi]

theorem sin_two_pi_mul_add_int (h : ℕ) (x : ℝ) (k : ℤ) :
    Real.sin (2 * Real.pi * (h : ℝ) * (x + k)) = Real.sin (2 * Real.pi * (h : ℝ) * x) := by
  have heq : 2 * Real.pi * (h : ℝ) * (x + k) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [heq, Real.sin_add_int_mul_two_pi]

theorem trigPoly_periodicOne (c s : ℕ → ℝ) (H : ℕ) : IsPeriodicOne (trigPoly c s H) := by
  intro x
  unfold trigPoly
  apply Finset.sum_congr rfl
  intro h _
  have hc := cos_two_pi_mul_add_int h x 1
  have hs := sin_two_pi_mul_add_int h x 1
  simp only [Int.cast_one] at hc hs
  rw [hc, hs]

/-- Exact telescoping identity for a `T_b`-coboundary along any orbit `b^n x`. -/
theorem coboundary_telescope (P g : ℝ → ℝ) (b : ℕ) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (P ((b : ℝ) ^ n * x) + g ((b : ℝ) ^ (n + 1) * x) - g ((b : ℝ) ^ n * x)) =
      (∑ n ∈ Finset.range N, P ((b : ℝ) ^ n * x)) + g ((b : ℝ) ^ N * x) - g x := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

/-- One-sided linear dichotomy from a coboundary minorant `P(y) + g(b y) - g(y) ≥ κ - C · 1_{bad}`. -/
theorem coboundary_digit_count_dichotomy (P g : ℝ → ℝ) (b : ℕ) (x : ℝ) (N : ℕ)
    (κ C M : ℝ) (bad : ℕ → Prop) [DecidablePred bad]
    (hstep : ∀ n < N,
      κ - C * (if bad n then (1 : ℝ) else 0) ≤
        P ((b : ℝ) ^ n * x) + g ((b : ℝ) ^ (n + 1) * x) - g ((b : ℝ) ^ n * x))
    (hbound : ∀ y : ℝ, |g y| ≤ M) :
    κ * (N : ℝ) - C * (((Finset.range N).filter bad).card : ℝ) - 2 * M ≤
      ∑ n ∈ Finset.range N, P ((b : ℝ) ^ n * x) := by
  have hsum :
      ∑ n ∈ Finset.range N, (κ - C * (if bad n then (1 : ℝ) else 0)) ≤
        ∑ n ∈ Finset.range N,
          (P ((b : ℝ) ^ n * x) + g ((b : ℝ) ^ (n + 1) * x) - g ((b : ℝ) ^ n * x)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact hstep n (Finset.mem_range.mp hn)
  rw [coboundary_telescope] at hsum
  have hlhs :
      ∑ n ∈ Finset.range N, (κ - C * (if bad n then (1 : ℝ) else 0)) =
        κ * (N : ℝ) - C * (((Finset.range N).filter bad).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (N : ℝ) κ,
      ← Finset.mul_sum, Finset.sum_boole]
  rw [hlhs] at hsum
  have hgN := (abs_le.mp (hbound ((b : ℝ) ^ N * x))).2
  have hg0 := (abs_le.mp (hbound x)).1
  linarith

/-- **Spectral Degree-Reduction Coboundary:** Removing the degree-`b` mode of any mean-zero
trigonometric polynomial of bandwidth `b ≥ 2` by folding it into mode `1` via a degree-`1`
`T_b`-coboundary `g(x) = c_b cos(2π x) + s_b sin(2π x)`. -/
theorem degree_reduction_coboundary {b : ℕ} (hb : 2 ≤ b) (c s : ℕ → ℝ) (x : ℝ) :
    let c' : ℕ → ℝ := fun h => if h = 1 then c 1 + c b else c h
    let s' : ℕ → ℝ := fun h => if h = 1 then s 1 + s b else s h
    let g : ℝ → ℝ := fun y => c b * Real.cos (2 * Real.pi * y) + s b * Real.sin (2 * Real.pi * y)
    trigPoly c' s' (b - 1) x + g ((b : ℝ) * x) - g x = trigPoly c s b x := by
  intro c' s' g
  have hsplit : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hb_not : b ∉ Finset.Icc 1 (b - 1) := by
    simp only [Finset.mem_Icc]; omega
  have h1_mem : 1 ∈ Finset.Icc 1 (b - 1) := by
    simp only [Finset.mem_Icc]; omega
  unfold trigPoly
  rw [hsplit, Finset.sum_insert hb_not]
  have hdiff :
      ∑ h ∈ Finset.Icc 1 (b - 1),
        (c' h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
         s' h * Real.sin (2 * Real.pi * (h : ℝ) * x)) =
      (∑ h ∈ Finset.Icc 1 (b - 1),
        (c h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
         s h * Real.sin (2 * Real.pi * (h : ℝ) * x))) +
      (c b * Real.cos (2 * Real.pi * x) + s b * Real.sin (2 * Real.pi * x)) := by
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
    have hrest :
        ∑ h ∈ (Finset.Icc 1 (b - 1)).erase 1,
          (c' h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
           s' h * Real.sin (2 * Real.pi * (h : ℝ) * x)) =
        ∑ h ∈ (Finset.Icc 1 (b - 1)).erase 1,
          (c h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
           s h * Real.sin (2 * Real.pi * (h : ℝ) * x)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hne : h ≠ 1 := (Finset.mem_erase.mp hh).1
      simp [c', s', hne]
    rw [hrest]
    simp only [c', s', ↓reduceIte, Nat.cast_one, mul_one]
    ring
  rw [hdiff]
  dsimp only [g]
  have hmul : 2 * Real.pi * ((b : ℝ) * x) = 2 * Real.pi * (b : ℝ) * x := by ring
  rw [hmul]
  ring

/-- Translated invariant grid shift `L = a(q - 1) / q^2` with `q = b - 1`. -/
noncomputable def gridShift (b a : ℕ) : ℝ :=
  ((a : ℝ) * ((b - 2 : ℕ) : ℝ)) / (((b - 1 : ℕ) : ℝ) ^ 2)

/-- The `j`-th point of the translated `(b - 1)`-point grid `Γ_a = L + (1/(b-1))ℤ`. -/
noncomputable def gridPt (b a j : ℕ) : ℝ :=
  gridShift b a + (j : ℝ) / ((b - 1 : ℕ) : ℝ)

/-- Every point of `Γ_a mod 1` avoids the open digit cylinder `I_a = (a/b, (a+1)/b)`. -/
theorem grid_avoids_digit_interval {b a : ℕ} (hb : 3 ≤ b) (ha : a < b) (j : ℕ) :
    Int.fract (gridPt b a j) ∉ Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b) := by
  set q : ℕ := b - 1
  have hq : 2 ≤ q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_eq : (b : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (by omega : b = q + 1)
  have hbm2 : ((b - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have : b - 2 + 1 = q := by omega
    have hR : ((b - 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
    linarith
  have hL_le : gridShift b a ≤ (a : ℝ) / b := by
    unfold gridShift
    have hqeq : ((b - 1 : ℕ) : ℝ) = (q : ℝ) := rfl
    rw [hqeq, hbm2]
    have hdiff : (a : ℝ) / b - (a : ℝ) * ((q : ℝ) - 1) / (q : ℝ) ^ 2 =
        (a : ℝ) / ((b : ℝ) * (q : ℝ) ^ 2) := by
      rw [hb_eq]
      field_simp
      ring
    have hnn : 0 ≤ (a : ℝ) / ((b : ℝ) * (q : ℝ) ^ 2) := by positivity
    linarith
  have hL_ge : ((a : ℝ) + 1) / b ≤ gridShift b a + 1 / (q : ℝ) := by
    unfold gridShift
    have hqeq : ((b - 1 : ℕ) : ℝ) = (q : ℝ) := rfl
    rw [hqeq, hbm2]
    have ha_le : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : a ≤ q)
    have hdiff : (a : ℝ) * ((q : ℝ) - 1) / (q : ℝ) ^ 2 + 1 / (q : ℝ) - ((a : ℝ) + 1) / b =
        ((q : ℝ) - (a : ℝ)) / ((b : ℝ) * (q : ℝ) ^ 2) := by
      rw [hb_eq]
      field_simp
      ring
    have hnn : 0 ≤ ((q : ℝ) - (a : ℝ)) / ((b : ℝ) * (q : ℝ) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  set k : ℤ := ⌊gridPt b a j⌋
  set m : ℤ := (j : ℤ) - k * (q : ℤ)
  have hfract : Int.fract (gridPt b a j) = gridShift b a + (m : ℝ) / (q : ℝ) := by
    rw [Int.fract]
    change gridPt b a j - (k : ℝ) = gridShift b a + (m : ℝ) / (q : ℝ)
    unfold gridPt
    have hqeq : ((b - 1 : ℕ) : ℝ) = (q : ℝ) := rfl
    rw [hqeq]
    have hmR : (m : ℝ) = (j : ℝ) - (k : ℝ) * (q : ℝ) := by push_cast [m]; ring
    rw [hmR]
    field_simp
    ring
  rw [hfract, Set.mem_Ioo]
  rintro ⟨hlt1, hlt2⟩
  rcases le_or_gt m 0 with hm | hm
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have hdiv : (m : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmR hqR.le
    linarith
  · have hm1 : (1 : ℤ) ≤ m := by omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hdiv : 1 / (q : ℝ) ≤ (m : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right hmR hqR.le
    linarith

/-- Any `1`-periodic coboundary sums to zero over the `T_b`-invariant grid `Γ_a`. -/
theorem grid_coboundary_sum_zero {b a : ℕ} (hb : 3 ≤ b) (g : ℝ → ℝ) (hg : IsPeriodicOne g) :
    ∑ j ∈ Finset.range (b - 1), (g ((b : ℝ) * gridPt b a j) - g (gridPt b a j)) = 0 := by
  set q : ℕ := b - 1
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hb_eq : (b : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (by omega : b = q + 1)
  have hbm2 : ((b - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have : b - 2 + 1 = q := by omega
    have hR : ((b - 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
    linarith
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  let σ : ℕ → ℕ := fun j => if a % q ≤ j then j - a % q else j + q - a % q
  refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    have hmod : a % q < q := Nat.mod_lt a hqpos
    rw [Finset.mem_range]
    dsimp only [σ]
    split_ifs <;> omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < q := Finset.mem_range.mp hj₁
    have h2 : j₂ < q := Finset.mem_range.mp hj₂
    have hmod : a % q < q := Nat.mod_lt a hqpos
    dsimp only [σ] at heq
    split_ifs at heq <;> omega
  · intro y hy
    have hyq : y < q := Finset.mem_range.mp hy
    have hmod : a % q < q := Nat.mod_lt a hqpos
    refine ⟨if y + a % q < q then y + a % q else y + a % q - q, ?_, ?_⟩
    · rw [Finset.mem_range]; split_ifs <;> omega
    · dsimp only [σ]; split_ifs <;> omega
  · intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    have hmod : a % q < q := Nat.mod_lt a hqpos
    have hdiv_int : ∃ t : ℤ, ((j : ℤ) - (a : ℤ)) = (σ j : ℤ) + t * (q : ℤ) := by
      have ha_eq : (a : ℤ) = (q : ℤ) * (a / q : ℤ) + (a % q : ℤ) := by
        exact_mod_cast (Nat.div_add_mod a q).symm
      dsimp only [σ]
      split_ifs with hle
      · refine ⟨-(a / q : ℤ), ?_⟩
        have hsub : ((j - a % q : ℕ) : ℤ) = (j : ℤ) - (a % q : ℤ) := by omega
        linarith
      · refine ⟨-(a / q : ℤ) - 1, ?_⟩
        have hsub : ((j + q - a % q : ℕ) : ℤ) = (j : ℤ) + (q : ℤ) - (a % q : ℤ) := by omega
        linarith
    obtain ⟨t, ht⟩ := hdiv_int
    have hshift : (b : ℝ) * gridPt b a j = gridPt b a (σ j) + ((a + j : ℤ) + t : ℤ) := by
      unfold gridPt gridShift
      have hqeq : ((b - 1 : ℕ) : ℝ) = (q : ℝ) := rfl
      rw [hqeq, hbm2, hb_eq]
      have htR : (j : ℝ) - (a : ℝ) = (σ j : ℝ) + (t : ℝ) * (q : ℝ) := by exact_mod_cast ht
      push_cast
      field_simp
      nlinarith
    rw [hshift, isPeriodicOne_add_int hg]

private theorem complex_geom_sum_grid_zero {q h : ℕ} (hq : 2 ≤ q) (hh1 : 1 ≤ h) (hh2 : h < q)
    (L : ℝ) :
    ∑ j ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (L + (j : ℝ) / (q : ℝ))) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) / (q : ℝ))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (L + (j : ℝ) / (q : ℝ))) =
        Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * L) * ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    obtain ⟨n, hn⟩ := heq
    have hmul : (h : ℂ) / (q : ℂ) = (n : ℂ) := by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn' : (2 * Real.pi * Complex.I) * ((h : ℂ) / (q : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((h : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * (h : ℝ) / (q : ℝ) := by push_cast; ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ h2piI hn'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hEq : (h : ℂ) = (n : ℂ) * (q : ℂ) := by
      rw [div_eq_iff hqC] at hmul; exact hmul
    have hInt : (h : ℤ) = n * (q : ℤ) := by exact_mod_cast hEq
    have hpos : (0 : ℤ) < (h : ℤ) := by omega
    have hlt : (h : ℤ) < (q : ℤ) := by omega
    have hn_pos : 0 < n := by nlinarith
    have : (q : ℤ) ≤ n * (q : ℤ) := by nlinarith
    omega
  have hζ_pow : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hexp : (q : ℂ) * (2 * Real.pi * Complex.I * (h : ℝ) / (q : ℝ)) =
        ((h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

/-- Discrete orthogonality: the translated grid `Γ_a` annihilates every mean-zero
trigonometric polynomial of degree at most `b - 2`. -/
theorem grid_trigPoly_sum_zero {b a H : ℕ} (hb : 3 ≤ b) (hH : H ≤ b - 2) (c s : ℕ → ℝ) :
    ∑ j ∈ Finset.range (b - 1), trigPoly c s H (gridPt b a j) = 0 := by
  unfold trigPoly
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hh2 : h < b - 1 := by have := (Finset.mem_Icc.mp hh).2; omega
  have hC := complex_geom_sum_grid_zero (q := b - 1) (h := h) (by omega) hh1 hh2 (gridShift b a)
  have hre : ∑ j ∈ Finset.range (b - 1), Real.cos (2 * Real.pi * (h : ℝ) * gridPt b a j) = 0 := by
    have h0 := congrArg Complex.re hC
    simp only [Complex.zero_re, Complex.re_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro j _
    unfold gridPt
    have : 2 * Real.pi * Complex.I * (h : ℝ) * (gridShift b a + (j : ℝ) / ((b - 1 : ℕ) : ℝ)) =
        ((2 * Real.pi * (h : ℝ) * (gridShift b a + (j : ℝ) / ((b - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have him : ∑ j ∈ Finset.range (b - 1), Real.sin (2 * Real.pi * (h : ℝ) * gridPt b a j) = 0 := by
    have h0 := congrArg Complex.im hC
    simp only [Complex.zero_im, Complex.im_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro j _
    unfold gridPt
    have : 2 * Real.pi * Complex.I * (h : ℝ) * (gridShift b a + (j : ℝ) / ((b - 1 : ℕ) : ℝ)) =
        ((2 * Real.pi * (h : ℝ) * (gridShift b a + (j : ℝ) / ((b - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hre, him, mul_zero, mul_zero,
    add_zero]

/-- **Strict Bandwidth Lower Bound (`P1` Theorem 1):** For every base `b ≥ 3`, digit `a < b`,
bandwidth `H ≤ b - 2`, mean-zero trigonometric polynomial `P` of degree `H`, and `1`-periodic
function `g`, there exists a point `x ∈ [0, 1) \ I_a` where `P(x) + g(b x) - g(x) ≤ 0`. -/
theorem strict_bandwidth_lower_bound {b a H : ℕ} (hb : 3 ≤ b) (ha : a < b) (hH : H ≤ b - 2)
    (c s : ℕ → ℝ) (g : ℝ → ℝ) (hg : IsPeriodicOne g) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1,
      x ∉ Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b) ∧
      trigPoly c s H x + g ((b : ℝ) * x) - g x ≤ 0 := by
  have hsum :
      ∑ j ∈ Finset.range (b - 1),
        (trigPoly c s H (gridPt b a j) + g ((b : ℝ) * gridPt b a j) - g (gridPt b a j)) = 0 := by
    have h1 :
        ∑ j ∈ Finset.range (b - 1),
          (trigPoly c s H (gridPt b a j) + g ((b : ℝ) * gridPt b a j) - g (gridPt b a j)) =
        (∑ j ∈ Finset.range (b - 1), trigPoly c s H (gridPt b a j)) +
        (∑ j ∈ Finset.range (b - 1), (g ((b : ℝ) * gridPt b a j) - g (gridPt b a j))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h1, grid_trigPoly_sum_zero hb hH c s, grid_coboundary_sum_zero hb g hg, add_zero]
  have hne : (Finset.range (b - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hex : ∃ j ∈ Finset.range (b - 1),
      trigPoly c s H (gridPt b a j) + g ((b : ℝ) * gridPt b a j) - g (gridPt b a j) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hgt : 0 < ∑ j ∈ Finset.range (b - 1),
        (trigPoly c s H (gridPt b a j) + g ((b : ℝ) * gridPt b a j) - g (gridPt b a j)) :=
      Finset.sum_pos hpos hne
    linarith
  obtain ⟨j, _, hj⟩ := hex
  refine ⟨Int.fract (gridPt b a j), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    grid_avoids_digit_interval hb ha j, ?_⟩
  have hP := isPeriodicOne_add_int (trigPoly_periodicOne c s H) (gridPt b a j) (-⌊gridPt b a j⌋)
  have hg0 := isPeriodicOne_add_int hg (gridPt b a j) (-⌊gridPt b a j⌋)
  have hgb := isPeriodicOne_add_int hg ((b : ℝ) * gridPt b a j) (-(b : ℤ) * ⌊gridPt b a j⌋)
  have hfr : Int.fract (gridPt b a j) = gridPt b a j + ((-⌊gridPt b a j⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have hbfr : (b : ℝ) * Int.fract (gridPt b a j) =
      (b : ℝ) * gridPt b a j + ((-(b : ℤ) * ⌊gridPt b a j⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [hbfr, hfr, hP, hg0, hgb]
  exact hj

/-- Fejér–cosine weight `s_j = sin(j π / (b + 1))` (`1 ≤ j ≤ b`). -/
noncomputable def fejerWeight (b j : ℕ) : ℝ :=
  Real.sin ((j : ℝ) * Real.pi / ((b + 1 : ℕ) : ℝ))

private theorem fejerWeight_pos {b j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b) :
    0 < fejerWeight b j := by
  unfold fejerWeight
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hlt : (j : ℝ) < ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j < b + 1)
    have hpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]

private theorem fejerWeight_sum_pos {b : ℕ} (hb : 3 ≤ b) :
    0 < ∑ j ∈ Finset.Icc 1 b, fejerWeight b j := by
  apply Finset.sum_pos
  · intro j hj
    exact fejerWeight_pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩

private theorem fejerWeight_sq_sum_pos {b : ℕ} (hb : 3 ≤ b) :
    0 < ∑ j ∈ Finset.Icc 1 b, (fejerWeight b j) ^ 2 := by
  apply Finset.sum_pos
  · intro j hj
    exact sq_pos_of_pos (fejerWeight_pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩

/-- Exact trigonometric identity `∑_{j=1}^{b-1} s_j s_{j+1} = cos(π/(b+1)) ∑_{j=1}^b s_j^2`. -/
theorem fejerWeight_adj_sum {b : ℕ} (hb : 2 ≤ b) :
    ∑ j ∈ Finset.Icc 1 (b - 1), fejerWeight b j * fejerWeight b (j + 1) =
      Real.cos (Real.pi / ((b + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 b, (fejerWeight b j) ^ 2 := by
  have hstep : ∀ j ∈ Finset.Icc 1 b,
      2 * Real.cos (Real.pi / ((b + 1 : ℕ) : ℝ)) * (fejerWeight b j) ^ 2 =
        fejerWeight b j * fejerWeight b (j + 1) + fejerWeight b j * fejerWeight b (j - 1) := by
    intro j _
    unfold fejerWeight
    have hpos : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((j + 1 : ℕ) : ℝ) * Real.pi / ((b + 1 : ℕ) : ℝ) =
        (j : ℝ) * Real.pi / ((b + 1 : ℕ) : ℝ) + Real.pi / ((b + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    have h2 : ((j - 1 : ℕ) : ℝ) * Real.pi / ((b + 1 : ℕ) : ℝ) =
        (j : ℝ) * Real.pi / ((b + 1 : ℕ) : ℝ) - Real.pi / ((b + 1 : ℕ) : ℝ) := by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp ‹_›).1
      rw [Nat.cast_sub hj1, Nat.cast_one]
      field_simp
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have htot := Finset.sum_congr rfl hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  have hzero_top : fejerWeight b (b + 1) = 0 := by
    unfold fejerWeight
    have hpos : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hpos, Real.sin_pi]
  have hzero_bot : fejerWeight b 0 = 0 := by
    unfold fejerWeight; simp
  have hsum1 :
      ∑ j ∈ Finset.Icc 1 b, fejerWeight b j * fejerWeight b (j + 1) =
        ∑ j ∈ Finset.Icc 1 (b - 1), fejerWeight b j * fejerWeight b (j + 1) := by
    have hs : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnb : b ∉ Finset.Icc 1 (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert hnb, hzero_top, mul_zero, zero_add]
  have hsum2 :
      ∑ j ∈ Finset.Icc 1 b, fejerWeight b j * fejerWeight b (j - 1) =
        ∑ j ∈ Finset.Icc 1 (b - 1), fejerWeight b j * fejerWeight b (j + 1) := by
    have hs : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : 1 ∉ Finset.Icc 2 b := by simp only [Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert hn1, show (1 - 1 : ℕ) = 0 by omega, hzero_bot, mul_zero, zero_add]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [show j - 1 + 1 = j by omega, mul_comm]
  rw [hsum1, hsum2] at htot
  linarith

/-- Denominator `(1 - cos(π/b)) (∑ s_j)^2` of the Fejér–cosine minorant. -/
noncomputable def fejerDenom (b : ℕ) : ℝ :=
  (1 - Real.cos (Real.pi / (b : ℝ))) * (∑ j ∈ Finset.Icc 1 b, fejerWeight b j) ^ 2

private theorem fejerDenom_pos {b : ℕ} (hb : 3 ≤ b) : 0 < fejerDenom b := by
  unfold fejerDenom
  have hcos : Real.cos (Real.pi / (b : ℝ)) < 1 := by
    have h1 : 0 < Real.pi / (b : ℝ) := by positivity
    have h2 : Real.pi / (b : ℝ) ≤ Real.pi := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      exact div_le_self Real.pi_pos.le hb1
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
  exact mul_pos (by linarith) (sq_pos_of_pos (fejerWeight_sum_pos hb))

/-- Exact positive mean `κ_b` of the degree-`b` Fejér–cosine minorant `A_b ≤ 1_{I_a}`. -/
noncomputable def fejerMean (b : ℕ) : ℝ :=
  ((Real.cos (Real.pi / ((b + 1 : ℕ) : ℝ)) - Real.cos (Real.pi / (b : ℝ))) *
    ∑ j ∈ Finset.Icc 1 b, (fejerWeight b j) ^ 2) / fejerDenom b

theorem fejerMean_pos {b : ℕ} (hb : 3 ≤ b) : 0 < fejerMean b := by
  unfold fejerMean
  apply div_pos _ (fejerDenom_pos hb)
  apply mul_pos _ (fejerWeight_sq_sum_pos hb)
  have hlt : Real.pi / ((b + 1 : ℕ) : ℝ) < Real.pi / (b : ℝ) := by
    apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
    exact_mod_cast (by omega : b < b + 1)
  have hle : Real.pi / (b : ℝ) ≤ Real.pi := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    exact div_le_self Real.pi_pos.le hb1
  have hcos := Real.strictAntiOn_cos ⟨by positivity, (hlt.trans_le hle).le⟩ ⟨by positivity, hle⟩ hlt
  linarith

/-- The degree-`b` Fejér–cosine static minorant `A_b(x)` for the open interval `I_a`. -/
noncomputable def fejerMinorant (b a : ℕ) (x : ℝ) : ℝ :=
  let t : ℝ := x - ((a : ℝ) + 1 / 2) / (b : ℝ)
  ((Real.cos (2 * Real.pi * t) - Real.cos (Real.pi / (b : ℝ))) *
    ‖∑ j ∈ Finset.Icc 1 b,
        (fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖ ^ 2) /
    fejerDenom b

/-- Outside `I_a`, the Fejér–cosine minorant satisfies `A_b(x) ≤ 0`. -/
theorem fejerMinorant_le_zero_outside {b a : ℕ} (hb : 3 ≤ b) (ha : a < b)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : x ∉ Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b)) :
    fejerMinorant b a x ≤ 0 := by
  unfold fejerMinorant
  dsimp only
  apply div_nonpos_of_nonpos_of_nonneg _ (fejerDenom_pos hb).le
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  set t : ℝ := x - ((a : ℝ) + 1 / 2) / (b : ℝ)
  have hbR : (0 : ℝ) < (b : ℝ) := by positivity
  have hcases : x ≤ (a : ℝ) / b ∨ ((a : ℝ) + 1) / b ≤ x := by
    rw [Set.mem_Ioo] at hx
    push Not at hx
    rcases le_or_gt x ((a : ℝ) / b) with h | h
    · exact Or.inl h
    · exact Or.inr (hx h)
  -- Show `cos(2π t) ≤ cos(π / b)` by reducing `2π t` to `[π / b, 2π - π / b]`.
  have hcos_le : Real.cos (2 * Real.pi * t) ≤ Real.cos (Real.pi / (b : ℝ)) := by
    rcases hcases with hle | hge
    · -- `-1 < t ≤ -1/(2b)` so `π/b ≤ -2π t < 2π - π/b`
      have hxb : x * (b : ℝ) ≤ (a : ℝ) := (le_div_iff₀ hbR).mp hle
      have ht_hi : t ≤ -(1 / (2 * (b : ℝ))) := by
        dsimp only [t]; field_simp; linarith
      have ht_lo : -(1 - 1 / (2 * (b : ℝ))) ≤ t := by
        have ha1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
        dsimp only [t]; field_simp; nlinarith
      rw [← Real.cos_neg]
      have hu1 : Real.pi / (b : ℝ) ≤ -(2 * Real.pi * t) := by
        have := mul_le_mul_of_nonneg_left ht_hi (by positivity : 0 ≤ 2 * Real.pi)
        have hcalc : 2 * Real.pi * -(1 / (2 * (b : ℝ))) = -(Real.pi / (b : ℝ)) := by field_simp
        linarith
      have hu2 : -(2 * Real.pi * t) ≤ 2 * Real.pi - Real.pi / (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ 2 * Real.pi)
        have hcalc : 2 * Real.pi * -(1 - 1 / (2 * (b : ℝ))) = -(2 * Real.pi - Real.pi / (b : ℝ)) := by
          field_simp
        linarith
      rcases le_or_gt (-(2 * Real.pi * t)) Real.pi with hmid | hmid
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
            exact div_le_self Real.pi_pos.le hb1⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (b : ℝ) by positivity], hmid⟩ hu1
      · rw [← Real.cos_two_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
            exact div_le_self Real.pi_pos.le hb1⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (b : ℝ) by positivity], by linarith⟩
          (by linarith)
    · -- `1/(2b) ≤ t < 1 - 1/(2b)` so `π/b ≤ 2π t < 2π - π/b`
      have hxb : (a : ℝ) + 1 ≤ x * (b : ℝ) := (div_le_iff₀ hbR).mp hge
      have ht_lo : 1 / (2 * (b : ℝ)) ≤ t := by
        dsimp only [t]; field_simp; linarith
      have ht_hi : t ≤ 1 - 1 / (2 * (b : ℝ)) := by
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        dsimp only [t]; field_simp; nlinarith
      have hu1 : Real.pi / (b : ℝ) ≤ 2 * Real.pi * t := by
        have := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ 2 * Real.pi)
        have hcalc : 2 * Real.pi * (1 / (2 * (b : ℝ))) = Real.pi / (b : ℝ) := by field_simp
        linarith
      have hu2 : 2 * Real.pi * t ≤ 2 * Real.pi - Real.pi / (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht_hi (by positivity : 0 ≤ 2 * Real.pi)
        have hcalc : 2 * Real.pi * (1 - 1 / (2 * (b : ℝ))) = 2 * Real.pi - Real.pi / (b : ℝ) := by
          field_simp
        linarith
      rcases le_or_gt (2 * Real.pi * t) Real.pi with hmid | hmid
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
            exact div_le_self Real.pi_pos.le hb1⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (b : ℝ) by positivity], hmid⟩ hu1
      · rw [← Real.cos_two_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
            exact div_le_self Real.pi_pos.le hb1⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (b : ℝ) by positivity], by linarith⟩
          (by linarith)
  linarith

/-- Globally on `ℝ`, the Fejér–cosine minorant satisfies `A_b(x) ≤ 1`. -/
theorem fejerMinorant_le_one {b a : ℕ} (hb : 3 ≤ b) (x : ℝ) :
    fejerMinorant b a x ≤ 1 := by
  unfold fejerMinorant
  dsimp only
  rw [div_le_one (fejerDenom_pos hb)]
  unfold fejerDenom
  set t : ℝ := x - ((a : ℝ) + 1 / 2) / (b : ℝ)
  have hnorm :
      ‖∑ j ∈ Finset.Icc 1 b,
        (fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖ ≤
      ∑ j ∈ Finset.Icc 1 b, fejerWeight b j := by
    calc ‖∑ j ∈ Finset.Icc 1 b,
          (fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖
        ≤ ∑ j ∈ Finset.Icc 1 b,
          ‖(fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖ :=
            norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 b, fejerWeight b j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (fejerWeight_pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le]
            have hexp : 2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t =
                ((2 * Real.pi * ((j - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq :
      ‖∑ j ∈ Finset.Icc 1 b,
        (fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖ ^ 2 ≤
      (∑ j ∈ Finset.Icc 1 b, fejerWeight b j) ^ 2 := by
    nlinarith [norm_nonneg (∑ j ∈ Finset.Icc 1 b,
      (fejerWeight b j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)),
      fejerWeight_sum_pos hb]
  have hcos : Real.cos (2 * Real.pi * t) - Real.cos (Real.pi / (b : ℝ)) ≤
      1 - Real.cos (Real.pi / (b : ℝ)) := by
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  have hpos1 : 0 ≤ 1 - Real.cos (Real.pi / (b : ℝ)) := by
    linarith [Real.cos_le_one (Real.pi / (b : ℝ))]
  rcases le_or_gt (Real.cos (2 * Real.pi * t) - Real.cos (Real.pi / (b : ℝ))) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)).trans
      (mul_nonneg hpos1 (sq_nonneg _))
  · exact mul_le_mul hcos hsq (sq_nonneg _) hpos1

private theorem norm_sq_trig_sum {b : ℕ} (s : ℕ → ℝ) (t : ℝ) :
    ‖∑ j ∈ Finset.Icc 1 b,
        (s j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)‖ ^ 2 =
      (∑ j ∈ Finset.Icc 1 b, (s j) ^ 2) +
      2 * ∑ k ∈ Finset.Icc 1 (b - 1),
        (∑ j ∈ Finset.Icc 1 (b - k), s j * s (j + k)) * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
  set E : ℕ → ℂ := fun j =>
    (s j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t)
  have hpair : ∀ i j : ℕ,
      (E i * starRingEnd ℂ (E j)).re =
        s i * s j * Real.cos (2 * Real.pi * (((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)) * t) := by
    intro i j
    dsimp only [E]
    have hci : 2 * Real.pi * Complex.I * ((i - 1 : ℕ) : ℝ) * t =
        ((2 * Real.pi * ((i - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hcj : 2 * Real.pi * Complex.I * ((j - 1 : ℕ) : ℝ) * t =
        ((2 * Real.pi * ((j - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hci, hcj, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have hmul :
        (s i : ℂ) * Complex.exp (((2 * Real.pi * ((i - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) *
        ((s j : ℂ) * Complex.exp (((2 * Real.pi * ((j - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * -Complex.I)) =
        ((s i * s j : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have hexp :
          ((2 * Real.pi * ((i - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * ((j - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * -Complex.I =
          ((2 * Real.pi * (((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [mul_mul_mul_comm, ← Complex.exp_add, hexp]
      push_cast; rfl
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hns : ‖∑ j ∈ Finset.Icc 1 b, E j‖ ^ 2 =
      ∑ i ∈ Finset.Icc 1 b, ∑ j ∈ Finset.Icc 1 b,
        s i * s j * Real.cos (2 * Real.pi * (((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)) * t) := by
    have hre : ‖∑ j ∈ Finset.Icc 1 b, E j‖ ^ 2 =
        ((∑ i ∈ Finset.Icc 1 b, E i) * starRingEnd ℂ (∑ j ∈ Finset.Icc 1 b, E j)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      simp
    rw [hre, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hpair i j
  rw [hns]
  -- Split double sum over `Icc 1 b × Icc 1 b` into diagonal (`i = j`), upper (`i < j`), and lower (`j < i`).
  set S := Finset.Icc 1 b
  have hsplit :
      ∑ i ∈ S, ∑ j ∈ S,
        s i * s j * Real.cos (2 * Real.pi * (((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)) * t) =
      (∑ i ∈ S, (s i) ^ 2) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
        s p.1 * s p.2 * Real.cos (2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t)) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1),
        s p.1 * s p.2 * Real.cos (2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t)) := by
    rw [← Finset.sum_product']
    have hpart : S ×ˢ S =
        ((S ×ˢ S).filter (fun p => p.1 = p.2)) ∪
        ((S ×ˢ S).filter (fun p => p.1 < p.2)) ∪
        ((S ×ˢ S).filter (fun p => p.2 < p.1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h; rcases lt_trichotomy i j with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨h, hlt⟩)
        · exact Or.inl (Or.inl ⟨h, heq⟩)
        · exact Or.inr ⟨h, hgt⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint ((S ×ˢ S).filter (fun p => p.1 = p.2))
        ((S ×ˢ S).filter (fun p => p.1 < p.2)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint
        (((S ×ˢ S).filter (fun p => p.1 = p.2)) ∪ ((S ×ˢ S).filter (fun p => p.1 < p.2)))
        ((S ×ˢ S).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    congr 2
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (e1.symm.trans (heq.trans e2))
    · intro i hi
      exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [heq, sub_self, mul_zero, zero_mul, Real.cos_zero, mul_one, sq]
  rw [hsplit]
  have hsym :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1),
        s p.1 * s p.2 * Real.cos (2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
        s p.1 * s p.2 * Real.cos (2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, h2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, h2⟩, rfl⟩
    · intro p _
      have hneg : 2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t =
          -(2 * Real.pi * (((p.2 - 1 : ℕ) : ℝ) - ((p.1 - 1 : ℕ) : ℝ)) * t) := by ring
      rw [hneg, Real.cos_neg, mul_comm (s p.1) (s p.2)]
  have hupper :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
        s p.1 * s p.2 * Real.cos (2 * Real.pi * (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) * t) =
      ∑ k ∈ Finset.Icc 1 (b - 1),
        (∑ j ∈ Finset.Icc 1 (b - k), s j * s (j + k)) * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_sigma, Finset.mem_Icc, S] at h1 ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 := (Finset.mem_filter.mp hp₁).2
      have hlt2 := (Finset.mem_filter.mp hp₂).2
      have hf := congrArg Sigma.fst heq
      have hs := congrArg Sigma.snd heq
      dsimp only at hf hs
      exact Prod.ext hs (by omega)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨(q.2, q.2 + q.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S]
        omega
      · ext
        · dsimp only; omega
        · rfl
    · intro p hp
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_Icc, S] at h1
      have hadd : p.1 + (p.2 - p.1) = p.2 := by omega
      have hsub : (((p.1 - 1 : ℕ) : ℝ) - ((p.2 - 1 : ℕ) : ℝ)) = -((p.2 - p.1 : ℕ) : ℝ) := by
        have h1' : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub h1.1.1]; simp
        have h2' : ((p.2 - 1 : ℕ) : ℝ) = (p.2 : ℝ) - 1 := by rw [Nat.cast_sub h1.2.1]; simp
        have h3' : ((p.2 - p.1 : ℕ) : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) := Nat.cast_sub hlt.le
        linarith
      rw [hadd, hsub, show 2 * Real.pi * -((p.2 - p.1 : ℕ) : ℝ) * t =
        -(2 * Real.pi * ((p.2 - p.1 : ℕ) : ℝ) * t) by ring, Real.cos_neg]
  rw [hsym, hupper]
  ring

/-- Helper: shifting `cos(2π h (x - c))` into linear combination of `cos(2π h x)` and `sin(2π h x)`. -/
private theorem cos_shift_to_trig (h : ℕ) (c x : ℝ) :
    Real.cos (2 * Real.pi * (h : ℝ) * (x - c)) =
      Real.cos (2 * Real.pi * (h : ℝ) * c) * Real.cos (2 * Real.pi * (h : ℝ) * x) +
      Real.sin (2 * Real.pi * (h : ℝ) * c) * Real.sin (2 * Real.pi * (h : ℝ) * x) := by
  have heq : 2 * Real.pi * (h : ℝ) * (x - c) =
      2 * Real.pi * (h : ℝ) * x - 2 * Real.pi * (h : ℝ) * c := by ring
  rw [heq, Real.cos_sub]
  ring

private theorem cos_mul_cosine_series {b : ℕ} (hb : 3 ≤ b) (α : ℕ → ℝ) (hαb : α b = 0)
    (γ t : ℝ) :
    let coeff : ℕ → ℝ := fun h =>
      if h = 1 then α 0 + α 2 - 2 * γ * α 1
      else if h ≤ b - 1 then α (h - 1) + α (h + 1) - 2 * γ * α h
      else α (b - 1)
    (Real.cos (2 * Real.pi * t) - γ) *
      (α 0 + 2 * ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
    (α 1 - γ * α 0) +
    ∑ h ∈ Finset.Icc 1 b, coeff h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
  intro coeff
  have hps :
      2 * Real.cos (2 * Real.pi * t) *
        ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t) =
      (∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)) +
      (∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * t)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have ha1 : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t =
        2 * Real.pi * (k : ℝ) * t + 2 * Real.pi * t := by push_cast; ring
    have ha2 : 2 * Real.pi * ((k - 1 : ℕ) : ℝ) * t =
        2 * Real.pi * (k : ℝ) * t - 2 * Real.pi * t := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    rw [ha1, ha2, Real.cos_add, Real.cos_sub]
    ring
  have hup :
      ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) =
      α (b - 1) * Real.cos (2 * Real.pi * (b : ℝ) * t) +
      ∑ h ∈ Finset.Icc 2 (b - 1), α (h - 1) * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
    have hbij :
        ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) =
        ∑ h ∈ Finset.Icc 2 b, α (h - 1) * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro h hh; simp only [Finset.mem_Icc] at hh
        refine ⟨h - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k _; simp
    have s2 : Finset.Icc 2 b = insert b (Finset.Icc 2 (b - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnb : b ∉ Finset.Icc 2 (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hbij, s2, Finset.sum_insert hnb]
  have hdn :
      ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * t) =
      α 1 + α 2 * Real.cos (2 * Real.pi * t) +
      ∑ h ∈ Finset.Icc 2 (b - 1), α (h + 1) * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
    have hs : Finset.Icc 1 (b - 1) = insert 1 (Finset.Icc 2 (b - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : 1 ∉ Finset.Icc 2 (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert hn1]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hbij :
        ∑ k ∈ Finset.Icc 2 (b - 1), α k * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * t) =
        ∑ h ∈ Finset.Icc 1 (b - 2), α (h + 1) * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro h hh; refine ⟨h + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show k - 1 + 1 = k by omega]
    have s1 : Finset.Icc 1 (b - 2) = insert 1 (Finset.Icc 2 (b - 2)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1' : 1 ∉ Finset.Icc 2 (b - 2) := by simp only [Finset.mem_Icc]; omega
    have s2 : Finset.Icc 2 (b - 1) = insert (b - 1) (Finset.Icc 2 (b - 2)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnb1 : b - 1 ∉ Finset.Icc 2 (b - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hbij, s1, Finset.sum_insert hn1', s2, Finset.sum_insert hnb1,
      show b - 1 + 1 = b by omega, hαb, zero_mul, zero_add]
    simp only [Nat.cast_one, mul_one]
    ring
  have hmid_γ :
      ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t) =
      α 1 * Real.cos (2 * Real.pi * t) +
      ∑ h ∈ Finset.Icc 2 (b - 1), α h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
    have s1 : Finset.Icc 1 (b - 1) = insert 1 (Finset.Icc 2 (b - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : 1 ∉ Finset.Icc 2 (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [s1, Finset.sum_insert hn1]
    simp only [Nat.cast_one, mul_one]
  have hrhs_split :
      ∑ h ∈ Finset.Icc 1 b, coeff h * Real.cos (2 * Real.pi * (h : ℝ) * t) =
      (α 0 + α 2 - 2 * γ * α 1) * Real.cos (2 * Real.pi * t) +
      (∑ h ∈ Finset.Icc 2 (b - 1), α (h - 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)) +
      (∑ h ∈ Finset.Icc 2 (b - 1), α (h + 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)) -
      2 * γ * (∑ h ∈ Finset.Icc 2 (b - 1), α h * Real.cos (2 * Real.pi * (h : ℝ) * t)) +
      α (b - 1) * Real.cos (2 * Real.pi * (b : ℝ) * t) := by
    have s1 : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have s2 : Finset.Icc 2 b = insert b (Finset.Icc 2 (b - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : 1 ∉ Finset.Icc 2 b := by simp only [Finset.mem_Icc]; omega
    have hnb : b ∉ Finset.Icc 2 (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [s1, Finset.sum_insert hn1, s2, Finset.sum_insert hnb]
    have hmid :
        ∑ h ∈ Finset.Icc 2 (b - 1), coeff h * Real.cos (2 * Real.pi * (h : ℝ) * t) =
        (∑ h ∈ Finset.Icc 2 (b - 1), α (h - 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)) +
        (∑ h ∈ Finset.Icc 2 (b - 1), α (h + 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)) -
        2 * γ * ∑ h ∈ Finset.Icc 2 (b - 1), α h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      have hlo := (Finset.mem_Icc.mp hh).1
      have hhi := (Finset.mem_Icc.mp hh).2
      dsimp only [coeff]
      simp only [show h ≠ 1 by omega, hhi, ↓reduceIte]
      ring
    have hc1 : coeff 1 = α 0 + α 2 - 2 * γ * α 1 := by simp [coeff]
    have hcb : coeff b = α (b - 1) := by
      dsimp only [coeff]
      simp only [show b ≠ 1 by omega, show ¬(b ≤ b - 1) by omega, ↓reduceIte]
    rw [hc1, hcb, hmid]
    simp only [Nat.cast_one, mul_one]
    ring
  rw [hrhs_split]
  set S_up := ∑ h ∈ Finset.Icc 2 (b - 1), α (h - 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)
  set S_dn := ∑ h ∈ Finset.Icc 2 (b - 1), α (h + 1) * Real.cos (2 * Real.pi * (h : ℝ) * t)
  set S_mid := ∑ h ∈ Finset.Icc 2 (b - 1), α h * Real.cos (2 * Real.pi * (h : ℝ) * t)
  have h1 :
      (Real.cos (2 * Real.pi * t) - γ) *
        (α 0 + 2 * ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      α 0 * Real.cos (2 * Real.pi * t) - γ * α 0 +
        2 * Real.cos (2 * Real.pi * t) *
          (∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t)) -
        2 * γ * ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
    ring
  rw [h1, hps, hup, hdn, hmid_γ]
  ring

/-- Expansion of `fejerMinorant b a x` as `fejerMean b + trigPoly c s b x`. -/
theorem fejerMinorant_eq_mean_add_trigPoly {b a : ℕ} (hb : 3 ≤ b) :
    ∃ c s : ℕ → ℝ, ∀ x : ℝ, fejerMinorant b a x = fejerMean b + trigPoly c s b x := by
  let α : ℕ → ℝ := fun k =>
    if k = 0 then ∑ j ∈ Finset.Icc 1 b, (fejerWeight b j) ^ 2
    else if k ≤ b - 1 then ∑ j ∈ Finset.Icc 1 (b - k), fejerWeight b j * fejerWeight b (j + k)
    else 0
  let γ : ℝ := Real.cos (Real.pi / (b : ℝ))
  let D : ℝ := fejerDenom b
  let shift : ℝ := ((a : ℝ) + 1 / 2) / (b : ℝ)
  let coeff : ℕ → ℝ := fun h =>
    if h = 1 then α 0 + α 2 - 2 * γ * α 1
    else if h ≤ b - 1 then α (h - 1) + α (h + 1) - 2 * γ * α h
    else α (b - 1)
  let β : ℕ → ℝ := fun h => coeff h / D
  refine ⟨fun h => β h * Real.cos (2 * Real.pi * (h : ℝ) * shift),
          fun h => β h * Real.sin (2 * Real.pi * (h : ℝ) * shift), ?_⟩
  intro x
  set t : ℝ := x - shift
  have htrig :
      trigPoly (fun h => β h * Real.cos (2 * Real.pi * (h : ℝ) * shift))
               (fun h => β h * Real.sin (2 * Real.pi * (h : ℝ) * shift)) b x =
      ∑ h ∈ Finset.Icc 1 b, β h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
    unfold trigPoly
    apply Finset.sum_congr rfl
    intro h _
    rw [show t = x - shift from rfl, cos_shift_to_trig]
    ring
  rw [htrig]
  unfold fejerMinorant fejerMean
  dsimp only
  rw [show x - ((a : ℝ) + 1 / 2) / (b : ℝ) = t from rfl, norm_sq_trig_sum (fejerWeight b) t]
  conv_rhs => rw [sub_mul, ← fejerWeight_adj_sum (by omega)]
  have hαb : α b = 0 := by
    dsimp only [α]
    simp only [show b ≠ 0 by omega, show ¬(b ≤ b - 1) by omega, ↓reduceIte]
  have hα0 : ∑ j ∈ Finset.Icc 1 b, (fejerWeight b j) ^ 2 = α 0 := by simp [α]
  have hα1 : ∑ j ∈ Finset.Icc 1 (b - 1), fejerWeight b j * fejerWeight b (j + 1) = α 1 := by
    dsimp only [α]
    simp only [show (1 : ℕ) ≠ 0 by decide, show 1 ≤ b - 1 by omega, ↓reduceIte]
  have hαk :
      ∑ k ∈ Finset.Icc 1 (b - 1),
        (∑ j ∈ Finset.Icc 1 (b - k), fejerWeight b j * fejerWeight b (j + k)) *
          Real.cos (2 * Real.pi * (k : ℝ) * t) =
      ∑ k ∈ Finset.Icc 1 (b - 1), α k * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    dsimp only [α]
    simp only [show k ≠ 0 by omega, hk2, ↓reduceIte]
  rw [hα0, hα1, hαk, cos_mul_cosine_series hb α hαb γ t, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  dsimp only [β, D]
  ring

/-- **Strict Bandwidth Upper Bound (`P1` Theorem 1):** For every base `b ≥ 3` and every digit
`a < b`, there exist a mean-zero trigonometric polynomial `P` of bandwidth `b - 1`, a degree-`1`
`1`-periodic coboundary `g`, and `κ = fejerMean b > 0` such that
`P(x) + g(b x) - g(x) ≥ κ - 1_{I_a}(x)` for all `x ∈ [0, 1)`. -/
theorem strict_bandwidth_upper_bound {b a : ℕ} (hb : 3 ≤ b) (ha : a < b) :
    ∃ (c s : ℕ → ℝ) (g : ℝ → ℝ),
      IsPeriodicOne g ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        fejerMean b - (if x ∈ Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b) then (1 : ℝ) else 0) ≤
          trigPoly c s (b - 1) x + g ((b : ℝ) * x) - g x) := by
  obtain ⟨c0, s0, hA⟩ := fejerMinorant_eq_mean_add_trigPoly (b := b) (a := a) hb
  -- Set `V(x) = fejerMean b - fejerMinorant b a x = -trigPoly c0 s0 b x = trigPoly (-c0) (-s0) b x`.
  let c : ℕ → ℝ := fun h => -c0 h
  let s : ℕ → ℝ := fun h => -s0 h
  let c' : ℕ → ℝ := fun h => if h = 1 then c 1 + c b else c h
  let s' : ℕ → ℝ := fun h => if h = 1 then s 1 + s b else s h
  let g : ℝ → ℝ := fun y => c b * Real.cos (2 * Real.pi * y) + s b * Real.sin (2 * Real.pi * y)
  refine ⟨c', s', g, ?_, ?_⟩
  · intro x
    dsimp only [g]
    have hc := cos_two_pi_mul_add_int 1 x 1
    have hs := sin_two_pi_mul_add_int 1 x 1
    simp only [Nat.cast_one, mul_one, Int.cast_one] at hc hs
    rw [hc, hs]
  · intro x hx
    have hred := degree_reduction_coboundary (by omega : 2 ≤ b) c s x
    dsimp only at hred
    rw [hred]
    have hneg : trigPoly c s b x = -trigPoly c0 s0 b x := by
      unfold trigPoly
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h _
      dsimp only [c, s]; ring
    have hV : trigPoly c s b x = fejerMean b - fejerMinorant b a x := by
      rw [hneg, hA x]; ring
    rw [hV]
    by_cases hmem : x ∈ Set.Ioo ((a : ℝ) / b) (((a : ℝ) + 1) / b)
    · simp only [hmem, ↓reduceIte]
      linarith [fejerMinorant_le_one (a := a) hb x]
    · simp only [hmem, ↓reduceIte, sub_zero]
      linarith [fejerMinorant_le_zero_outside hb ha hx.1 hx.2 hmem]

/-- **Universal `1/(b - 1)` Bernoulli Cantor Spectral Ceiling (`Neon R3` Theorem 3.3):**
For every base `b ≥ 3`, omitted digit `a < b`, and frequency `m` not divisible by `b`,
the first-digit characteristic factor of the uniform missing-digit Bernoulli measure has
exact modulus `1 / (b - 1)`. -/
theorem bernoulli_cantor_fourier_bound {b a m : ℕ} (hb : 3 ≤ b) (ha : a < b) (hm : ¬ b ∣ m) :
    ‖(((b - 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      ∑ d ∈ (Finset.range b).erase a,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (b : ℝ))‖ =
    1 / ((b - 1 : ℕ) : ℝ) := by
  have ha_mem : a ∈ Finset.range b := Finset.mem_range.mpr ha
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / (b : ℝ))
  have hfull : ∑ d ∈ Finset.range b,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (b : ℝ)) = 0 := by
    have hterm : ∀ d : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (b : ℝ)) = ζ ^ d := by
      intro d
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (m : ℂ) / (b : ℂ) = (n : ℂ) := by
        have hn' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (b : ℂ)) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (b : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℝ) / (b : ℝ) := by push_cast; ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hn'
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hEq : (m : ℂ) = (n : ℂ) * (b : ℂ) := by rw [div_eq_iff hbC] at hmul; exact hmul
      have hInt : (m : ℤ) = n * (b : ℤ) := by exact_mod_cast hEq
      have hn_nn : 0 ≤ n := by nlinarith [show (0 : ℤ) < (b : ℤ) by omega]
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn_nn
      have hNat : m = b * k := by
        have hmk : m = k * b := by omega
        linarith
      exact hm ⟨k, hNat⟩
    have hζ_pow : ζ ^ b = 1 := by
      rw [← Complex.exp_nat_mul]
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hexp : (b : ℂ) * (2 * Real.pi * Complex.I * (m : ℝ) / (b : ℝ)) =
          ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have herase :
      ∑ d ∈ (Finset.range b).erase a,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (b : ℝ)) =
      -Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (a : ℝ) / (b : ℝ)) := by
    have hsplit := Finset.add_sum_erase (Finset.range b)
      (fun d => Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (b : ℝ))) ha_mem
    rw [hfull] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  rw [herase, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hexp : 2 * Real.pi * Complex.I * (m : ℝ) * (a : ℝ) / (b : ℝ) =
      ((2 * Real.pi * (m : ℝ) * (a : ℝ) / (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, one_div]

/-- Degree-`(b - 2)` edge-digit weak-bandwidth polynomial (`P1` eq. (5)) for omitting digit `b - 1`. -/
noncomputable def edgeWeakPoly (b : ℕ) (x : ℝ) : ℝ :=
  let q : ℕ := b - 1
  let c : ℝ := 1 - 1 / (2 * (q : ℝ))
  (Real.cos (Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (x - c))) *
    ∏ j ∈ Finset.Icc 1 (q - 2), (1 - Real.cos (2 * Real.pi * (x - (j : ℝ) / (q : ℝ))))

/-- `edgeWeakPoly b` is nonnegative on the allowed edge-omitting interval `[0, (b - 2)/(b - 1)]`. -/
theorem edge_digit_weak_poly_nonneg {b : ℕ} (hb : 3 ≤ b) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ ((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)) :
    0 ≤ edgeWeakPoly b x := by
  unfold edgeWeakPoly
  dsimp only
  set q : ℕ := b - 1
  have hq : 2 ≤ q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  apply mul_nonneg
  · -- Show `cos(2π(x - c)) ≤ cos(π/q)` on `0 ≤ x ≤ (q - 1) / q`.
    set c : ℝ := 1 - 1 / (2 * (q : ℝ))
    have hq_sub : ((b - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : b - 2 + 1 = q := by omega
      have hR : ((b - 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
      linarith
    rw [hq_sub] at hx1
    have hxq : x * (q : ℝ) ≤ (q : ℝ) - 1 := (le_div_iff₀ hqR).mp hx1
    have ht_hi : x - c ≤ -(1 / (2 * (q : ℝ))) := by
      dsimp only [c]; field_simp; linarith
    have ht_lo : -(1 - 1 / (2 * (q : ℝ))) ≤ x - c := by
      dsimp only [c]; linarith
    rw [← Real.cos_neg (2 * Real.pi * (x - c))]
    have hu1 : Real.pi / (q : ℝ) ≤ -(2 * Real.pi * (x - c)) := by
      have := mul_le_mul_of_nonneg_left ht_hi (by positivity : 0 ≤ 2 * Real.pi)
      have hcalc : 2 * Real.pi * -(1 / (2 * (q : ℝ))) = -(Real.pi / (q : ℝ)) := by field_simp
      linarith
    have hu2 : -(2 * Real.pi * (x - c)) ≤ 2 * Real.pi - Real.pi / (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ 2 * Real.pi)
      have hcalc : 2 * Real.pi * -(1 - 1 / (2 * (q : ℝ))) = -(2 * Real.pi - Real.pi / (q : ℝ)) := by
        field_simp
      linarith
    have hpiq_le : Real.pi / (q : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ q))
    have hcos_le : Real.cos (-(2 * Real.pi * (x - c))) ≤ Real.cos (Real.pi / (q : ℝ)) := by
      rcases le_or_gt (-(2 * Real.pi * (x - c))) Real.pi with hmid | hmid
      · exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpiq_le⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (q : ℝ) by positivity], hmid⟩ hu1
      · rw [← Real.cos_two_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpiq_le⟩
          ⟨by linarith [show (0 : ℝ) < Real.pi / (q : ℝ) by positivity], by linarith⟩
          (by linarith)
    linarith
  · apply Finset.prod_nonneg
    intro j _
    linarith [Real.cos_le_one (2 * Real.pi * (x - (j : ℝ) / (q : ℝ)))]

/-- `edgeWeakPoly b` vanishes at every grid point `k / (b - 1)` (`0 ≤ k < b - 1`). -/
theorem edge_digit_weak_poly_vanish_grid {b k : ℕ} (hb : 3 ≤ b) (hk : k < b - 1) :
    edgeWeakPoly b ((k : ℝ) / ((b - 1 : ℕ) : ℝ)) = 0 := by
  unfold edgeWeakPoly
  dsimp only
  set q : ℕ := b - 1
  have hq : 2 ≤ q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases h0 : k = 0
  · subst h0
    have harg : 2 * Real.pi * ((0 : ℝ) / (q : ℝ) - (1 - 1 / (2 * (q : ℝ)))) =
        Real.pi / (q : ℝ) - 2 * Real.pi := by field_simp; ring
    rw [Nat.cast_zero, harg, Real.cos_sub_two_pi, sub_self, zero_mul]
  · by_cases htop : k = q - 1
    · rw [htop]
      have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have harg : 2 * Real.pi * (((q - 1 : ℕ) : ℝ) / (q : ℝ) - (1 - 1 / (2 * (q : ℝ)))) =
          -(Real.pi / (q : ℝ)) := by
        rw [hqsub]; field_simp; ring
      rw [harg, Real.cos_neg, sub_self, zero_mul]
    · have hmem : k ∈ Finset.Icc 1 (q - 2) := by
        simp only [Finset.mem_Icc]; omega
      have hprod0 :
          ∏ j ∈ Finset.Icc 1 (q - 2),
            (1 - Real.cos (2 * Real.pi * ((k : ℝ) / (q : ℝ) - (j : ℝ) / (q : ℝ)))) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hprod0, mul_zero]

end CantorGauss
