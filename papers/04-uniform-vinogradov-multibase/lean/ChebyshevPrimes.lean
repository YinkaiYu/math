import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace UniformVinogradov

/-!
# Elementary Chebyshev Prime Counting, Finite Irrationality Type, and High Taylor Coefficients

This module provides the arithmetic and Diophantine foundation for the uniform-in-degree
Vinogradov Mean Value Theorem and polynomial Weyl sum bound in `UniformVMVT.lean`:

1. **Elementary Chebyshev prime supply (`primorial_le_four_pow`, `chebyshev_quad_primes_pow`,
   `chebyshev_primes_in_quad_interval`, `chebyshev_enough_primes`, `chebyshev_primes_log_lower`)**:
   completely self-contained proof via central binomial coefficients that `(Y, 4Y]` contains at
   least `Nat.sqrt Y` (and at least `d^3` once `Y ≥ max 4096 (d^6)`) primes, with no appeal to the
   Prime Number Theorem.
2. **Nearest-integer distance `distInt`, finite irrationality type `FiniteIrrationalityType α τ`,
   and Dirichlet's approximation theorem (`dirichlet_approx`)**, including the Zeilberger–Zudilin
   specialization (`τ = 7.11 → τ = 8`, `‖v α‖ ≥ κ v^{-7}`).
3. **High Taylor coefficient extraction `taylorCoeff P j` (`G_j(t)`), root-count exclusion
   (`badTaylorShifts_card_le`), coefficient upper bound (`taylorCoeff_abs_le`), and simultaneous
   Diophantine denominator lower bounds (`high_taylor_dirichlet_lower`)** across all high indices
   `j ≥ (1 - 1/K_τ) d` (with `K_τ = 1024` for all `τ ≤ 16`, including `π`).
-/

/-! ## Section 1: Elementary Chebyshev Prime Supply in `(Y, 4Y]` -/

/-- The primorial `∏_{1 ≤ p ≤ n, p prime} p`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

theorem odd_middle_choose_le_four_pow (k : ℕ) :
    Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    simpa [show k + (k + 1) = 2 * k + 1 by omega] using Nat.choose_symm_add (a := k) (b := k + 1)
  have hsum : ∑ r ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) r = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have hle : ∑ r ∈ ({k, k + 1} : Finset ℕ), Nat.choose (2 * k + 1) r ≤
      ∑ r ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) r :=
    Finset.sum_le_sum_of_subset hsub
  have hne : k ≠ k + 1 := by omega
  rw [Finset.sum_pair hne, ← hsym, hsum] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

/-- Erdős's elementary primorial bound: `∏_{p ≤ n} p ≤ 4^n` for every `n : ℕ`. -/
theorem primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      by_cases heven : Even (m + 3)
      · -- Even `n = m + 3 ≥ 4` is not prime
        have hnotp : ¬ Nat.Prime (m + 3) := by
          intro hp
          rcases heven with ⟨t, ht⟩
          have h2 : 2 ∣ m + 3 := ⟨t, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        have hfilt : (Finset.Icc 1 (m + 3)).filter Nat.Prime =
            (Finset.Icc 1 (m + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have : p = m + 3 := by omega
            subst this; exact hnotp hp
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        calc primorial (m + 3) = primorial (m + 2) := by dsimp [primorial]; rw [hfilt]
          _ ≤ 4 ^ (m + 2) := ih (m + 2) (by omega)
          _ ≤ 4 ^ (m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      · -- Odd `n = 2*k + 1` with `k ≥ 1`
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
        have hk1 : 1 ≤ k := by omega
        have hpart : (Finset.Icc 1 (2 * k + 1)).filter Nat.Prime =
            (Finset.Icc 1 (k + 1)).filter Nat.Prime ∪
            (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ k + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (k + 1)).filter Nat.Prime)
            ((Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          omega
        have hdvd_choose : (∏ p ∈ (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * k + 1) k := by
          have hgen : ∀ s : Finset ℕ,
              (∀ p ∈ s, p.Prime ∧ p ∣ Nat.choose (2 * k + 1) k) →
              (∏ p ∈ s, p) ∣ Nat.choose (2 * k + 1) k := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a t ha ih =>
              intro hall
              rw [Finset.prod_insert ha]
              have ha' := hall a (Finset.mem_insert_self a t)
              have ht' := ih (fun p hp => hall p (Finset.mem_insert_of_mem hp))
              have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
                apply Nat.Coprime.prod_right
                intro p hp
                have hp' := hall p (Finset.mem_insert_of_mem hp)
                exact (Nat.coprime_primes ha'.1 hp'.1).mpr (fun h => ha (h ▸ hp))
              exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 ht'
          apply hgen
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          exact ⟨hp.2, Nat.Prime.dvd_choose hp.2 (by omega) (by omega) hp.1.2⟩
        have hpos_choose : 0 < Nat.choose (2 * k + 1) k := Nat.choose_pos (by omega)
        have hprod_le : (∏ p ∈ (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime, p) ≤ 4 ^ k :=
          (Nat.le_of_dvd hpos_choose hdvd_choose).trans (odd_middle_choose_le_four_pow k)
        have hih : primorial (k + 1) ≤ 4 ^ (k + 1) := ih (k + 1) (by omega)
        rw [hk]
        calc primorial (2 * k + 1)
            = primorial (k + 1) * ∏ p ∈ (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime, p := by
                dsimp [primorial]; rw [hpart, Finset.prod_union hdisj]
          _ ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hih hprod_le
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

theorem centralBinom_prime_pow_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n := by
  have hlog : (Nat.centralBinom n).factorization p ≤ Nat.log p (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  calc p ^ ((Nat.centralBinom n).factorization p)
      ≤ p ^ (Nat.log p (2 * n)) := Nat.pow_le_pow_right hp.pos hlog
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

theorem centralBinom_factorization_le_one_of_sq_gt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hgt : 2 * n < p * p) : (Nat.centralBinom n).factorization p ≤ 1 := by
  by_contra h2
  have hge2 : 2 ≤ (Nat.centralBinom n).factorization p := by omega
  have hsq : p * p ≤ p ^ ((Nat.centralBinom n).factorization p) := by
    rw [← sq]
    exact Nat.pow_le_pow_right hp.pos hge2
  have hle := centralBinom_prime_pow_le hp hn
  omega

/-- Pure-`ℕ` Chebyshev central-binomial inequality on `(Y, 4Y]`:
`4^Y ≤ (4Y)^(⌊√(4Y)⌋ + 2 + π(Y, 4Y])` for every `Y ≥ 4`. -/
theorem chebyshev_quad_primes_pow (Y : ℕ) (hY : 4 ≤ Y) :
    4 ^ Y ≤ (4 * Y) ^ (Nat.sqrt (4 * Y) + 2 + ((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card) := by
  set C := Nat.centralBinom (2 * Y)
  have hCpos : C ≠ 0 := (Nat.centralBinom_pos (2 * Y)).ne'
  set S := (Finset.Icc 1 (4 * Y)).filter Nat.Prime
  have hsupp : C.factorization.support ⊆ S := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ 4 * Y := by
      have h1 : 1 ≤ C.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 : p ≤ p ^ (C.factorization p) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (C.factorization p) := Nat.pow_le_pow_right hprime.pos h1
      have h3 : p ^ (C.factorization p) ≤ 4 * Y := by
        have := centralBinom_prime_pow_le hprime (show 1 ≤ 2 * Y by omega)
        simpa [C, show 2 * (2 * Y) = 4 * Y by ring] using this
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  have hCeq : C = ∏ p ∈ S, p ^ (C.factorization p) := by
    have hprod : C.factorization.prod (fun p e => p ^ e) = C := by
      apply Nat.factorization_inj
      · rw [Finsupp.prod]
        exact (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
      · exact hCpos
      · exact Nat.factorization_prod_pow_eq_self (fun p hp => Nat.prime_of_mem_primeFactors hp)
    conv_lhs => rw [← hprod, Finsupp.prod]
    apply Finset.prod_subset hsupp
    intro p _ hpnot
    have hz : C.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
    rw [hz, pow_zero]
  set S1 := S.filter (fun p => p ≤ Nat.sqrt (4 * Y))
  set S2 := S.filter (fun p => Nat.sqrt (4 * Y) < p ∧ p ≤ Y)
  set S3 := (Finset.Ioc Y (4 * Y)).filter Nat.Prime
  have hsq_le : Nat.sqrt (4 * Y) ≤ Y := by
    by_contra hgt
    have h1 : Nat.sqrt (4 * Y) * Nat.sqrt (4 * Y) ≤ 4 * Y := Nat.sqrt_le (4 * Y)
    nlinarith
  have hsplit : S = (S1 ∪ S2) ∪ S3 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, S1, S2, S3]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle1 : p ≤ Nat.sqrt (4 * Y)
      · exact Or.inl (Or.inl ⟨⟨⟨h1, h2⟩, hp⟩, hle1⟩)
      · by_cases hle2 : p ≤ Y
        · exact Or.inl (Or.inr ⟨⟨⟨h1, h2⟩, hp⟩, by omega, hle2⟩)
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro ((⟨⟨⟨h1, h2⟩, hp⟩, _⟩ | ⟨⟨⟨h1, h2⟩, hp⟩, _, _⟩) | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2⟩, hp⟩
      · exact ⟨⟨h1, h2⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, S1, S2] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, S1, S2, S3] at h1 h2
    rcases h1 with ⟨_, hle⟩ | ⟨_, _, hle⟩ <;> omega
  have hprod1 : (∏ p ∈ S1, p ^ (C.factorization p)) ≤ (4 * Y) ^ (Nat.sqrt (4 * Y)) := by
    have hterm : ∀ p ∈ S1, p ^ (C.factorization p) ≤ 4 * Y := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have h := centralBinom_prime_pow_le hpr (show 1 ≤ 2 * Y by omega)
      simpa [show 2 * (2 * Y) = 4 * Y by ring] using h
    have hcard : S1.card ≤ Nat.sqrt (4 * Y) := by
      have hsub : S1 ⊆ Finset.Icc 1 (Nat.sqrt (4 * Y)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc, S1, S] at hp ⊢
        exact ⟨hp.1.1.1, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc (∏ p ∈ S1, p ^ (C.factorization p))
        ≤ ∏ _p ∈ S1, (4 * Y) := Finset.prod_le_prod hterm
      _ = (4 * Y) ^ S1.card := Finset.prod_const _
      _ ≤ (4 * Y) ^ (Nat.sqrt (4 * Y)) := Nat.pow_le_pow_right (by omega) hcard
  have hprod2 : (∏ p ∈ S2, p ^ (C.factorization p)) ≤ 4 ^ Y := by
    have hterm : ∀ p ∈ S2, p ^ (C.factorization p) ≤ p := by
      intro p hp
      simp only [Finset.mem_filter, S2, S] at hp
      have hgt : 4 * Y < p * p := by
        have := Nat.sqrt_lt'.mp hp.2.1; nlinarith
      have he1 := centralBinom_factorization_le_one_of_sq_gt hp.1.2 (show 1 ≤ 2 * Y by omega)
        (by omega)
      calc p ^ (C.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos he1
        _ = p := pow_one p
    have hsub : S2 ⊆ (Finset.Icc 1 Y).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, S2, S] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2.2⟩, hp.1.2⟩
    calc (∏ p ∈ S2, p ^ (C.factorization p))
        ≤ ∏ p ∈ S2, p := Finset.prod_le_prod hterm
      _ ≤ primorial Y := by
          dsimp [primorial]
          exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
            (Finset.mem_filter.mp hp).2.pos)
      _ ≤ 4 ^ Y := primorial_le_four_pow Y
  have hprod3 : (∏ p ∈ S3, p ^ (C.factorization p)) ≤ (4 * Y) ^ S3.card := by
    have hterm : ∀ p ∈ S3, p ^ (C.factorization p) ≤ 4 * Y := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have h := centralBinom_prime_pow_le hpr (show 1 ≤ 2 * Y by omega)
      simpa [show 2 * (2 * Y) = 4 * Y by ring] using h
    calc (∏ p ∈ S3, p ^ (C.factorization p))
        ≤ ∏ _p ∈ S3, (4 * Y) := Finset.prod_le_prod hterm
      _ = (4 * Y) ^ S3.card := Finset.prod_const _
  have hC_le : C ≤ (4 * Y) ^ (Nat.sqrt (4 * Y)) * 4 ^ Y * (4 * Y) ^ S3.card := by
    rw [hCeq, hsplit, Finset.prod_union hd123, Finset.prod_union hd12]
    exact Nat.mul_le_mul (Nat.mul_le_mul hprod1 hprod2) hprod3
  have hlow := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * Y)
  have h4Y1 : 4 * Y + 1 ≤ (4 * Y) ^ 2 := by nlinarith
  have hbig : 4 ^ Y * 4 ^ Y ≤
      4 ^ Y * ((4 * Y) ^ (Nat.sqrt (4 * Y) + 2 + S3.card)) := by
    calc 4 ^ Y * 4 ^ Y = 4 ^ (2 * Y) := by rw [← pow_add, two_mul]
      _ ≤ (4 * Y + 1) * C := by simpa [show 2 * (2 * Y) = 4 * Y by ring] using hlow
      _ ≤ (4 * Y) ^ 2 * ((4 * Y) ^ (Nat.sqrt (4 * Y)) * 4 ^ Y * (4 * Y) ^ S3.card) :=
            Nat.mul_le_mul h4Y1 hC_le
      _ = 4 ^ Y * ((4 * Y) ^ (Nat.sqrt (4 * Y) + 2 + S3.card)) := by
            rw [pow_add, pow_add]; ring
  exact Nat.le_of_mul_le_mul_left hbig (pow_pos (by decide) Y)

private theorem four_mul_sq_le_two_pow_quarter :
    ∀ s : ℕ, 64 ≤ s → 4 * (s + 1) ^ 2 ≤ 2 ^ (s / 4) := by
  intro s hs
  -- Prove for all k ≥ 16 that 4 * (4*k + 4)^2 ≤ 2^k, then apply to k = s / 4
  have hkey : ∀ k : ℕ, 16 ≤ k → 4 * (4 * k + 4) ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hstep : 4 * (4 * (k + 1) + 4) ^ 2 ≤ 2 * (4 * (4 * k + 4) ^ 2) := by nlinarith
      calc 4 * (4 * (k + 1) + 4) ^ 2 ≤ 2 * (4 * (4 * k + 4) ^ 2) := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hle : s + 1 ≤ 4 * (s / 4) + 4 := by omega
  have hsq : 4 * (s + 1) ^ 2 ≤ 4 * (4 * (s / 4) + 4) ^ 2 := by nlinarith
  exact hsq.trans (hkey (s / 4) (by omega))

/-- **Elementary Chebyshev prime counting bound in `(Y, 4Y]`:**
for every `Y ≥ 4096`, there are at least `Nat.sqrt Y` primes in `(Y, 4Y]`. -/
theorem chebyshev_primes_in_quad_interval (Y : ℕ) (hY : 4096 ≤ Y) :
    Nat.sqrt Y ≤ ((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card := by
  set s := Nat.sqrt Y
  set πq := ((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card
  have hs64 : 64 ≤ s := by
    dsimp [s]; rw [Nat.le_sqrt]; omega
  have hs_sq_le : s * s ≤ Y := Nat.sqrt_le Y
  have hY_lt : Y < (s + 1) * (s + 1) := Nat.lt_succ_sqrt Y
  have h4Y_le : 4 * Y ≤ 2 ^ (s / 4) := by
    have h1 : 4 * Y ≤ 4 * (s + 1) ^ 2 := by nlinarith
    exact h1.trans (four_mul_sq_le_two_pow_quarter s hs64)
  have hsq4 : Nat.sqrt (4 * Y) ≤ 2 * s + 1 := by
    by_contra hgt
    have h1 := Nat.sqrt_le (4 * Y)
    nlinarith
  have hpow := chebyshev_quad_primes_pow Y (by omega)
  have h2pow : 2 ^ (2 * s * s) ≤ 2 ^ ((s / 4) * (2 * s + 3 + πq)) := by
    calc 2 ^ (2 * s * s) ≤ 2 ^ (2 * Y) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ = 4 ^ Y := by rw [pow_mul]; norm_num
      _ ≤ (4 * Y) ^ (Nat.sqrt (4 * Y) + 2 + πq) := hpow
      _ ≤ (2 ^ (s / 4)) ^ (Nat.sqrt (4 * Y) + 2 + πq) := Nat.pow_le_pow_left h4Y_le _
      _ = 2 ^ ((s / 4) * (Nat.sqrt (4 * Y) + 2 + πq)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ ((s / 4) * (2 * s + 3 + πq)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have hexp : 2 * s * s ≤ (s / 4) * (2 * s + 3 + πq) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  have hmul4 : 4 * (s / 4) ≤ s := Nat.mul_div_le s 4
  have h8 : 8 * s * s ≤ s * (2 * s + 3 + πq) := by nlinarith
  have hlin : 8 * s ≤ 2 * s + 3 + πq := by nlinarith
  omega

/-- **Chebyshev prime supply for Vinogradov congruencing:**
whenever `d ≥ 2` and `Y ≥ max 4096 (d ^ 6)`, the interval `(Y, 4Y]` contains at least `d ^ 3`
primes. -/
theorem chebyshev_enough_primes {d Y : ℕ} (hY : max 4096 (d ^ 6) ≤ Y) :
    d ^ 3 ≤ ((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card := by
  have hd3 : d ^ 3 ≤ Nat.sqrt Y := by
    rw [Nat.le_sqrt]
    have h6 : d ^ 6 ≤ Y := le_trans (le_max_right _ _) hY
    have : d ^ 3 * d ^ 3 = d ^ 6 := by ring
    omega
  exact hd3.trans (chebyshev_primes_in_quad_interval Y (le_trans (le_max_left _ _) hY))

/-- Real logarithmic form of Chebyshev's prime counting lower bound in `(Y, 4Y]`:
for every `Y ≥ 4096`, `Y / (2 * log(4Y)) ≤ #{p prime : Y < p ≤ 4Y}`. -/
theorem chebyshev_primes_log_lower (Y : ℕ) (hY : 4096 ≤ Y) :
    (Y : ℝ) / (2 * Real.log (4 * (Y : ℝ))) ≤
      (((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card : ℝ) := by
  set πq := ((Finset.Ioc Y (4 * Y)).filter Nat.Prime).card
  have hpow := chebyshev_quad_primes_pow Y (by omega)
  have h4Y_gt1 : (1 : ℝ) < 4 * (Y : ℝ) := by
    have : (4096 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hlog4Y : 0 < Real.log (4 * (Y : ℝ)) := Real.log_pos h4Y_gt1
  have hpowR : ((4 : ℝ) ^ Y) ≤ (4 * (Y : ℝ)) ^ (Nat.sqrt (4 * Y) + 2 + πq) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos (by norm_num) Y) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  -- Bound log 4 ≥ 1 and (Nat.sqrt (4*Y) + 2) * log(4*Y) ≤ Y / 2
  have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have h1 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) h1
  -- Show (Nat.sqrt (4*Y) + 2) * log(4*Y) ≤ Y / 2 via 4*Y ≤ 2^(s/4) where s = Nat.sqrt Y
  set s := Nat.sqrt Y
  have hs64 : 64 ≤ s := by dsimp [s]; rw [Nat.le_sqrt]; omega
  have h4Y_le : (4 * (Y : ℝ)) ≤ (2 : ℝ) ^ (s / 4) := by
    have h1 : 4 * Y ≤ 4 * (s + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt Y; nlinarith
    exact_mod_cast h1.trans (four_mul_sq_le_two_pow_quarter s hs64)
  have hlog_le : Real.log (4 * (Y : ℝ)) ≤ ((s / 4 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (4 * (Y : ℝ)) ≤ Real.log ((2 : ℝ) ^ (s / 4)) :=
          Real.log_le_log (by positivity) h4Y_le
      _ = ((s / 4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog4Y_le_s4 : Real.log (4 * (Y : ℝ)) ≤ (s : ℝ) / 4 := by
    have hsd : ((s / 4 : ℕ) : ℝ) ≤ (s : ℝ) / 4 := by
      have : 4 * (s / 4) ≤ s := Nat.mul_div_le s 4
      have hR : (4 : ℝ) * ((s / 4 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    have hnn : (0 : ℝ) ≤ ((s / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq4 : ((Nat.sqrt (4 * Y) + 2 : ℕ) : ℝ) ≤ 2 * (s : ℝ) + 3 := by
    have h1 : Nat.sqrt (4 * Y) ≤ 2 * s + 1 := by
      by_contra hgt
      have h2 := Nat.sqrt_le (4 * Y)
      have h3 := Nat.lt_succ_sqrt Y
      nlinarith
    exact_mod_cast (show Nat.sqrt (4 * Y) + 2 ≤ 2 * s + 3 by omega)
  have hs_sq : (s : ℝ) * (s : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le Y
  have hs64R : (64 : ℝ) ≤ s := by exact_mod_cast hs64
  have hlog4_gt : (1.3 : ℝ) ≤ Real.log 4 := by
    have h2 : (0.65 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have htail : ((Nat.sqrt (4 * Y) + 2 : ℕ) : ℝ) * Real.log (4 * (Y : ℝ)) ≤ 0.8 * (Y : ℝ) := by
    calc ((Nat.sqrt (4 * Y) + 2 : ℕ) : ℝ) * Real.log (4 * (Y : ℝ))
        ≤ (2 * (s : ℝ) + 3) * ((s : ℝ) / 4) :=
          mul_le_mul hsq4 hlog4Y_le_s4 hlog4Y.le (by positivity)
      _ ≤ 0.8 * ((s : ℝ) * (s : ℝ)) := by nlinarith
      _ ≤ 0.8 * (Y : ℝ) := by nlinarith
  have hYpos : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log (4 * (Y : ℝ)))]
  push_cast at hlog htail
  nlinarith

/-! ## Section 2: Nearest-Integer Distance, Finite Irrationality Type, and Dirichlet Approximation -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = min({x}, 1 - {x})`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  dsimp [distInt]
  rcases le_or_gt (Int.fract x) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem distInt_eq_abs_sub_exists (x : ℝ) :
    ∃ k : ℤ, distInt x = |x - (k : ℝ)| := by
  dsimp [distInt]
  rcases le_or_gt (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h, Int.fract, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right h.le, Int.fract]
    have hlt : x - (⌊x⌋ : ℝ) < 1 := Int.fract_lt_one x
    push_cast
    rw [abs_of_neg (by linarith)]
    ring

theorem distInt_le_abs_sub (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  dsimp [distInt]
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rcases le_or_gt k ⌊x⌋ with hk | hk
  · have hkR : (k : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hk
    have h1 : Int.fract x ≤ x - (k : ℝ) := by rw [Int.fract]; linarith
    have h2 : 0 ≤ x - (k : ℝ) := by linarith
    exact (min_le_left _ _).trans (by rwa [abs_of_nonneg h2])
  · have hk1 : ⌊x⌋ + 1 ≤ k := by omega
    have hkR : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1 : 1 - Int.fract x ≤ (k : ℝ) - x := by rw [Int.fract]; linarith
    have h2 : x - (k : ℝ) ≤ 0 := by linarith
    exact (min_le_right _ _).trans (by rw [abs_of_nonpos h2]; linarith)

theorem distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  simp [distInt, Int.fract_add_intCast]

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  obtain ⟨k, hk⟩ := distInt_eq_abs_sub_exists x
  obtain ⟨m, hm⟩ := distInt_eq_abs_sub_exists (-x)
  apply le_antisymm
  · have h1 := distInt_le_abs_sub (-x) (-k)
    have h2 : |-x - ((-k : ℤ) : ℝ)| = |x - (k : ℝ)| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    linarith
  · have h1 := distInt_le_abs_sub x (-m)
    have h2 : |x - ((-m : ℤ) : ℝ)| = |-x - (m : ℝ)| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    linarith

theorem distInt_triangle (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  obtain ⟨k₁, hk₁⟩ := distInt_eq_abs_sub_exists x
  obtain ⟨k₂, hk₂⟩ := distInt_eq_abs_sub_exists y
  calc distInt (x + y) ≤ |(x + y) - ((k₁ + k₂ : ℤ) : ℝ)| := distInt_le_abs_sub _ _
    _ = |(x - (k₁ : ℝ)) + (y - (k₂ : ℝ))| := by push_cast; congr 1; ring
    _ ≤ |x - (k₁ : ℝ)| + |y - (k₂ : ℝ)| := abs_add_le _ _
    _ = distInt x + distInt y := by rw [hk₁, hk₂]

theorem distInt_sub_ge (x y : ℝ) : distInt x - distInt y ≤ distInt (x - y) := by
  have h := distInt_triangle (x - y) y
  rw [sub_add_cancel] at h
  linarith

theorem distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa using distInt_le_abs_sub x 0

/-- A real number `α` has finite irrationality type at most `τ` (`τ ≥ 2`) if there exists `κ > 0`
such that `|α - p / q| ≥ κ * q ^ (-τ)` for all integers `p` and all positive integers `q ≥ 1`.
In particular, Zeilberger–Zudilin's `μ(π) ≤ 7.103205...` yields `FiniteIrrationalityType π 7.11`
(and hence `FiniteIrrationalityType π 8`). -/
def FiniteIrrationalityType (α τ : ℝ) : Prop :=
  2 ≤ τ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (p : ℤ),
    κ * (q : ℝ) ^ (-τ) ≤ |α - (p : ℝ) / (q : ℝ)|

theorem FiniteIrrationalityType.mono {α τ₁ τ₂ : ℝ} (h : FiniteIrrationalityType α τ₁)
    (hle : τ₁ ≤ τ₂) : FiniteIrrationalityType α τ₂ := by
  rcases h with ⟨h2, κ, hκ, hbd⟩
  refine ⟨by linarith, κ, hκ, fun q hq p => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrpow : (q : ℝ) ^ (-τ₂) ≤ (q : ℝ) ^ (-τ₁) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hrpow hκ.le).trans (hbd q hq p)

theorem FiniteIrrationalityType.distInt_lower {α τ : ℝ} (h : FiniteIrrationalityType α τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ), 1 ≤ q →
      κ * (q : ℝ) ^ (-(τ - 1)) ≤ distInt ((q : ℝ) * α) := by
  rcases h with ⟨_, κ, hκ, hbd⟩
  refine ⟨κ, hκ, fun q hq => ?_⟩
  obtain ⟨p, hp⟩ := distInt_eq_abs_sub_exists ((q : ℝ) * α)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hmul : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
    have h1 : (q : ℝ) * (α - (p : ℝ) / (q : ℝ)) = (q : ℝ) * α - (p : ℝ) := by field_simp
    rw [← h1, abs_mul, abs_of_pos hqpos]
  have hpow : (q : ℝ) * (q : ℝ) ^ (-τ) = (q : ℝ) ^ (-(τ - 1)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqpos]
    congr 1; ring
  calc κ * (q : ℝ) ^ (-(τ - 1)) = (q : ℝ) * (κ * (q : ℝ) ^ (-τ)) := by rw [← hpow]; ring
    _ ≤ (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := mul_le_mul_of_nonneg_left (hbd q hq p) hqpos.le
    _ = distInt ((q : ℝ) * α) := by rw [hp, hmul]

/-- Zeilberger–Zudilin specialization (`τ = 7.11 ⇒ τ = 8`, matching `‖q α‖ ≥ κ q^{-7}`). -/
theorem FiniteIrrationalityType.of_zeilberger_zudilin {α : ℝ}
    (h : FiniteIrrationalityType α (711 / 100)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ), 1 ≤ q → κ * (q : ℝ) ^ (-(7 : ℝ)) ≤ distInt ((q : ℝ) * α) := by
  have h8 := h.mono (by norm_num : (711 / 100 : ℝ) ≤ 8)
  simpa [show (8 : ℝ) - 1 = 7 by norm_num] using h8.distInt_lower

/-- **Dirichlet's Approximation Theorem (self-contained pigeonhole proof):**
for any `x : ℝ` and integer `Q ≥ 1`, there exist coprime `a : ℤ` and `q : ℕ` with `1 ≤ q ≤ Q`
and `|q * x - a| ≤ 1 / Q`. -/
theorem dirichlet_approx (x : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |(q : ℝ) * x - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  -- Map `k ∈ Fin (Q + 1)` to bucket `⌊Q * fract(k * x)⌋ ∈ Fin Q`
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.val : ℝ) * x)), by
      rw [Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))]
      calc (Q : ℝ) * Int.fract ((k.val : ℝ) * x) < (Q : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hQpos
        _ = (Q : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- WLOG k₁.val < k₂.val
  have hpair : ∃ u v : ℕ, u < v ∧ v ≤ Q ∧
      |Int.fract ((v : ℝ) * x) - Int.fract ((u : ℝ) * x)| ≤ 1 / (Q : ℝ) := by
    have hbuck : ∀ a b : Fin (Q + 1), bucket a = bucket b →
        |Int.fract ((b.val : ℝ) * x) - Int.fract ((a.val : ℝ) * x)| ≤ 1 / (Q : ℝ) := by
      intro a b hab
      have hfl : Nat.floor ((Q : ℝ) * Int.fract ((a.val : ℝ) * x)) =
          Nat.floor ((Q : ℝ) * Int.fract ((b.val : ℝ) * x)) := congrArg Fin.val hab
      set m := Nat.floor ((Q : ℝ) * Int.fract ((a.val : ℝ) * x))
      have ha1 : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((a.val : ℝ) * x) :=
        Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
      have ha2 : (Q : ℝ) * Int.fract ((a.val : ℝ) * x) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hb1 : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((b.val : ℝ) * x) := by
        rw [hfl]; exact Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
      have hb2 : (Q : ℝ) * Int.fract ((b.val : ℝ) * x) < (m : ℝ) + 1 := by
        rw [hfl]; exact Nat.lt_floor_add_one _
      have habs : |(Q : ℝ) * (Int.fract ((b.val : ℝ) * x) - Int.fract ((a.val : ℝ) * x))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hQpos] at habs
      exact (le_div_iff₀' hQpos).mpr habs
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.le_of_lt_succ k₂.isLt, hbuck k₁ k₂ heq⟩
    · exact ⟨k₂.val, k₁.val, hlt, Nat.le_of_lt_succ k₁.isLt, hbuck k₂ k₁ heq.symm⟩
  rcases hpair with ⟨u, v, huv, hvQ, hdiff⟩
  set q₀ : ℕ := v - u
  set a₀ : ℤ := ⌊(v : ℝ) * x⌋ - ⌊(u : ℝ) * x⌋
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by omega
  have happrox₀ : |(q₀ : ℝ) * x - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hrew : (q₀ : ℝ) * x - (a₀ : ℝ) =
        Int.fract ((v : ℝ) * x) - Int.fract ((u : ℝ) * x) := by
      dsimp [q₀, a₀]
      rw [Nat.cast_sub huv.le, Int.cast_sub, Int.fract, Int.fract]
      ring
    rwa [hrew]
  -- Reduce (a₀, q₀) by their gcd g ≥ 1
  set g := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_aZ : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set q := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hq_mul : g * q = q₀ := Nat.mul_div_cancel' hg_dvd_q
  have ha_mul : (g : ℤ) * a = a₀ := Int.mul_ediv_cancel' hg_dvd_aZ
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hq0, mul_zero] at hq_mul; omega
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq₀_le
  have ha_natAbs : a.natAbs = a₀.natAbs / g := by
    have h1 : g * a.natAbs = a₀.natAbs := by
      have := congrArg Int.natAbs ha_mul
      simpa [Int.natAbs_mul] using this
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
  have hcop : Nat.Coprime a.natAbs q := by
    rw [ha_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have happrox : |(q : ℝ) * x - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hfac : (g : ℝ) * ((q : ℝ) * x - (a : ℝ)) = (q₀ : ℝ) * x - (a₀ : ℝ) := by
      have hqR : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq_mul
      have haR : (g : ℝ) * (a : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha_mul
      rw [mul_sub, ← mul_assoc, hqR, haR]
    have habs : (g : ℝ) * |(q : ℝ) * x - (a : ℝ)| = |(q₀ : ℝ) * x - (a₀ : ℝ)| := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < g), ← abs_mul, hfac]
    calc |(q : ℝ) * x - (a : ℝ)|
        ≤ (g : ℝ) * |(q : ℝ) * x - (a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hg1
      _ = |(q₀ : ℝ) * x - (a₀ : ℝ)| := habs
      _ ≤ 1 / (Q : ℝ) := happrox₀
  exact ⟨q, a, hq_pos, hq_le, hcop, happrox⟩

/-! ## Section 3: Integer Polynomial Taylor Coefficients `G_j(t)` & Simultaneous Separation -/

/-- The `j`-th integer Taylor coefficient polynomial `G_j(T) = ∑_{i=j}^d P_i * C(i, j) * T^(i - j)`
satisfying `P(t + z) = ∑_{j=0}^d G_j(t) z^j`. -/
noncomputable def taylorCoeff (P : Polynomial ℤ) (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.Icc j P.natDegree,
    Polynomial.C (P.coeff i * (Nat.choose i j : ℤ)) * Polynomial.X ^ (i - j)

/-- Exact integer Taylor shift identity: `P(t + z) = ∑_{j=0}^d G_j(t) z^j`. -/
theorem taylor_shift_identity (P : Polynomial ℤ) (t z : ℤ) :
    P.eval (t + z) =
      ∑ j ∈ Finset.range (P.natDegree + 1), (taylorCoeff P j).eval t * z ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ∀ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (t + z) ^ i =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          if j ≤ i then P.coeff i * (Nat.choose i j : ℤ) * t ^ (i - j) * z ^ j else 0 := by
    intro i hi
    have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [add_comm t z, add_pow, Finset.mul_sum]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (P.natDegree + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hji, ↓reduceIte]; ring
    · intro j _ hjnot
      have : ¬ j ≤ i := by simp only [Finset.mem_range] at hjnot; omega
      simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [taylorCoeff]
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
  have hsub : Finset.Icc j P.natDegree ⊆ Finset.range (P.natDegree + 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
    simp only [hji, ↓reduceIte, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  · intro i hi hnot
    have : ¬ j ≤ i := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hi hnot; omega
    simp [this]

theorem taylorCoeff_coeff (P : Polynomial ℤ) (j k : ℕ) :
    (taylorCoeff P j).coeff k =
      if j + k ≤ P.natDegree then P.coeff (j + k) * (Nat.choose (j + k) j : ℤ) else 0 := by
  dsimp [taylorCoeff]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hjk : j + k ≤ P.natDegree
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single (j + k)]
    · simp
    · intro i hi hne
      have hi1 := (Finset.mem_Icc.mp hi).1
      have : k ≠ i - j := by omega
      simp [this]
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hjk⟩)
  · simp only [hjk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hi2 := (Finset.mem_Icc.mp hi).2
    have : k ≠ i - j := by omega
    simp [this]

theorem taylorCoeff_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) {j : ℕ} (hj : j ≤ P.natDegree) :
    taylorCoeff P j ≠ 0 := by
  intro hzero
  have hc := congrArg (fun Q : Polynomial ℤ => Q.coeff (P.natDegree - j)) hzero
  rw [taylorCoeff_coeff, Polynomial.coeff_zero] at hc
  have heq : j + (P.natDegree - j) = P.natDegree := by omega
  rw [heq] at hc
  simp only [le_refl, ↓reduceIte] at hc
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hch : (Nat.choose P.natDegree j : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  exact mul_ne_zero hlead hch hc

theorem taylorCoeff_natDegree_le (P : Polynomial ℤ) (j : ℕ) :
    (taylorCoeff P j).natDegree ≤ P.natDegree - j := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [taylorCoeff_coeff]
  have : ¬ j + k ≤ P.natDegree := by omega
  simp [this]

open Classical in
/-- Set of shifts `t ∈ [1, B]` where at least one `G_j(t)` (`1 ≤ j ≤ d`) vanishes. -/
noncomputable def badTaylorShifts (P : Polynomial ℤ) (B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter fun t : ℕ =>
    ∃ j ∈ Finset.Icc 1 P.natDegree, (taylorCoeff P j).eval (t : ℤ) = 0

theorem mem_badTaylorShifts {P : Polynomial ℤ} {B t : ℕ} :
    t ∈ badTaylorShifts P B ↔
      t ∈ Finset.Icc 1 B ∧ ∃ j ∈ Finset.Icc 1 P.natDegree, (taylorCoeff P j).eval (t : ℤ) = 0 := by
  classical
  simp [badTaylorShifts]

/-- At most `d * (d - 1) / 2 ≤ d^2` shifts `t ∈ [1, B]` can vanish any `G_j(t)` (`1 ≤ j ≤ d`). -/
theorem badTaylorShifts_card_le {P : Polynomial ℤ} (hP : P ≠ 0) (B : ℕ) :
    (badTaylorShifts P B).card ≤ P.natDegree ^ 2 := by
  set d := P.natDegree
  have hsub : badTaylorShifts P B ⊆
      (Finset.Icc 1 d).biUnion (fun j =>
        (Finset.Icc 1 B).filter (fun t : ℕ => (taylorCoeff P j).eval (t : ℤ) = 0)) := by
    intro t ht
    rw [mem_badTaylorShifts] at ht
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    rcases ht.2 with ⟨j, hj, hzero⟩
    exact ⟨j, hj, ht.1, hzero⟩
  have hcard_j : ∀ j ∈ Finset.Icc 1 d,
      ((Finset.Icc 1 B).filter (fun t : ℕ => (taylorCoeff P j).eval (t : ℤ) = 0)).card ≤ d - j := by
    intro j hj
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hne : taylorCoeff P j ≠ 0 := taylorCoeff_ne_zero hP hjd
    set F := (Finset.Icc 1 B).filter (fun t : ℕ => (taylorCoeff P j).eval (t : ℤ) = 0)
    have hcard_map : F.card = (F.image (fun t : ℕ => (t : ℤ))).card :=
      (Finset.card_image_of_injective F Nat.cast_injective).symm
    rw [hcard_map]
    have hsub_roots : (F.image (fun t : ℕ => (t : ℤ))) ⊆ (taylorCoeff P j).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp ht).2
    calc (F.image (fun t : ℕ => (t : ℤ))).card
        ≤ (taylorCoeff P j).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (taylorCoeff P j).roots.card := Multiset.toFinset_card_le _
      _ ≤ (taylorCoeff P j).natDegree := Polynomial.card_roots' _
      _ ≤ d - j := taylorCoeff_natDegree_le P j
  calc (badTaylorShifts P B).card
      ≤ ((Finset.Icc 1 d).biUnion (fun j =>
          (Finset.Icc 1 B).filter (fun t : ℕ => (taylorCoeff P j).eval (t : ℤ) = 0))).card :=
            Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Icc 1 d,
          ((Finset.Icc 1 B).filter (fun t : ℕ => (taylorCoeff P j).eval (t : ℤ) = 0)).card :=
            Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 d, (d - j) := Finset.sum_le_sum hcard_j
    _ ≤ ∑ _j ∈ Finset.Icc 1 d, d := Finset.sum_le_sum fun j _ => Nat.sub_le d j
    _ = d ^ 2 := by simp [sq]

/-- Uniform Taylor coefficient upper bound (R2 eq. (7)):
if `|P_i| ≤ H` for all `1 ≤ i ≤ d`, then `|G_j(t)| ≤ H * 4^d * B^(d - j)` for all `1 ≤ t ≤ B`
and `1 ≤ j ≤ d`. -/
theorem taylorCoeff_abs_le (P : Polynomial ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hheight : ∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ H)
    {B t j : ℕ} (hB : 1 ≤ B) (_ht1 : 1 ≤ t) (htB : t ≤ B)
    (hj1 : 1 ≤ j) (hjd : j ≤ P.natDegree) :
    |(((taylorCoeff P j).eval (t : ℤ) : ℤ) : ℝ)| ≤
      H * (4 : ℝ) ^ P.natDegree * (B : ℝ) ^ (P.natDegree - j) := by
  set d := P.natDegree
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ht_le_B : (t : ℝ) ≤ (B : ℝ) := by exact_mod_cast htB
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have heval : (((taylorCoeff P j).eval (t : ℤ) : ℤ) : ℝ) =
      ∑ i ∈ Finset.Icc j d, (P.coeff i : ℝ) * (Nat.choose i j : ℝ) * (t : ℝ) ^ (i - j) := by
    have hZ : (taylorCoeff P j).eval (t : ℤ) =
        ∑ i ∈ Finset.Icc j d, P.coeff i * (Nat.choose i j : ℤ) * (t : ℤ) ^ (i - j) := by
      dsimp [taylorCoeff]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [hZ]; push_cast; rfl
  rw [heval]
  calc |∑ i ∈ Finset.Icc j d, (P.coeff i : ℝ) * (Nat.choose i j : ℝ) * (t : ℝ) ^ (i - j)|
      ≤ ∑ i ∈ Finset.Icc j d, |(P.coeff i : ℝ) * (Nat.choose i j : ℝ) * (t : ℝ) ^ (i - j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc j d, H * (2 : ℝ) ^ i * (B : ℝ) ^ (d - j) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi_lo := (Finset.mem_Icc.mp hi).1
          have hi_hi := (Finset.mem_Icc.mp hi).2
          have hch_nn : (0 : ℝ) ≤ (Nat.choose i j : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_mul, abs_of_nonneg hch_nn, abs_of_nonneg (pow_nonneg ht_nn _)]
          have hc_le : |(P.coeff i : ℝ)| ≤ H := hheight i (Finset.mem_Icc.mpr ⟨by omega, hi_hi⟩)
          have hch_le : (Nat.choose i j : ℝ) ≤ (2 : ℝ) ^ i := by
            have h1 : Nat.choose i j ≤ ∑ r ∈ Finset.range (i + 1), Nat.choose i r :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            rw [Nat.sum_range_choose] at h1
            exact_mod_cast h1
          have htpow : (t : ℝ) ^ (i - j) ≤ (B : ℝ) ^ (d - j) := by
            calc (t : ℝ) ^ (i - j) ≤ (B : ℝ) ^ (i - j) := pow_le_pow_left₀ ht_nn ht_le_B _
              _ ≤ (B : ℝ) ^ (d - j) := pow_le_pow_right₀ hB1 (by omega)
          have h12 : |(P.coeff i : ℝ)| * (Nat.choose i j : ℝ) ≤ H * (2 : ℝ) ^ i :=
            mul_le_mul hc_le hch_le (Nat.cast_nonneg _) hH
          exact mul_le_mul h12 htpow (pow_nonneg ht_nn _) (by positivity)
    _ = H * (∑ i ∈ Finset.Icc j d, (2 : ℝ) ^ i) * (B : ℝ) ^ (d - j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ H * (4 : ℝ) ^ d * (B : ℝ) ^ (d - j) := by
          have hsum2 : ∑ i ∈ Finset.Icc j d, (2 : ℝ) ^ i ≤ (4 : ℝ) ^ d := by
            have hsub : Finset.Icc j d ⊆ Finset.range (d + 1) := by
              intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
            have h1 : ∑ i ∈ Finset.Icc j d, (2 : ℝ) ^ i ≤ ∑ i ∈ Finset.range (d + 1), (2 : ℝ) ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            have h2 : ∑ i ∈ Finset.range (d + 1), (2 : ℝ) ^ i = (2 : ℝ) ^ (d + 1) - 1 := by
              have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (d + 1)
              linarith
            have h3 : (2 : ℝ) ^ (d + 1) ≤ (4 : ℝ) ^ d := by
              have hN : 2 ^ (d + 1) ≤ 4 ^ d := by
                have hd1 : 1 ≤ d := by omega
                calc 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
                  _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ (by
                      calc 2 = 2 ^ 1 := (pow_one 2).symm
                        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1)
                  _ = 4 ^ d := by rw [← mul_pow]; norm_num
              exact_mod_cast hN
            linarith
          have hmul1 : H * (∑ i ∈ Finset.Icc j d, (2 : ℝ) ^ i) ≤ H * (4 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hsum2 hH
          exact mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (by positivity) _)

/-- Set of high Taylor indices `j ∈ [1, d]` with `(K - 1) * d ≤ K * j` (i.e., `j ≥ (1 - 1/K) d`). -/
def highIndices (d K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 d).filter (fun j => (K - 1) * d ≤ K * j)

/-- For every `d ≥ 1` and `K ≥ 1`, there are strictly more than `d / K` high indices
(`d ≤ K * (highIndices d K).card`). -/
theorem highIndices_card_lower {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) :
    d ≤ K * (highIndices d K).card := by
  by_cases hK1 : K = 1
  · subst hK1
    have hsub : Finset.Icc 1 d ⊆ highIndices d 1 := by
      intro j hj; simp only [highIndices, Finset.mem_filter] at *; exact ⟨hj, by omega⟩
    have := Finset.card_le_card hsub
    simp at this; omega
  · set lo := d - d / K
    have hlo1 : 1 ≤ lo := by
      have : d / K < d := Nat.div_lt_self (by omega) (by omega)
      omega
    have hsub : Finset.Icc lo d ⊆ highIndices d K := by
      intro j hj
      simp only [highIndices, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, hj.2⟩, ?_⟩
      have hdiv : K * (d / K) ≤ d := Nat.mul_div_le d K
      have : K * lo = K * d - K * (d / K) := by dsimp [lo]; rw [Nat.mul_sub]
      have h1 : (K - 1) * d = K * d - d := by rw [Nat.sub_mul, one_mul]
      have h2 : K * lo ≤ K * j := Nat.mul_le_mul_left K hj.1
      omega
    have hcard : d / K + 1 ≤ (highIndices d K).card := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have : d / K < d := Nat.div_lt_self (by omega) (by omega)
      dsimp [lo] at h1; omega
    have hmod : d < K * (d / K + 1) := by
      have := Nat.div_add_mod d K
      have := Nat.mod_lt d (by omega : 0 < K)
      nlinarith
    have hmul : K * (d / K + 1) ≤ K * (highIndices d K).card := Nat.mul_le_mul_left K hcard
    omega

/-- Standard high-index parameter `K_τ = max 1024 (64 * ⌈τ⌉)`.
For all `τ ≤ 16` (including Zeilberger–Zudilin's `τ = 7.11` and `τ = 8`), `K_τ = 1024`,
matching R2's exact band `j ≥ (1 - 2^{-10}) d`. -/
noncomputable def highBandParam (τ : ℝ) : ℕ :=
  max 1024 (64 * Nat.ceil τ)

theorem highBandParam_eq_1024 {τ : ℝ} (hτ : τ ≤ 16) : highBandParam τ = 1024 := by
  dsimp [highBandParam]
  have h1 : Nat.ceil τ ≤ 16 := Nat.ceil_le.mpr (by exact_mod_cast hτ)
  omega

theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hR : (z : ℝ) = (z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- **Simultaneous Diophantine separation for all high Taylor coefficients `G_j(t)` (R2 eq. (8)):**
for any `α` of finite irrationality type `τ ≥ 2`, once `B ≥ B₀(α, τ)`, every polynomial `P ∈ ℤ[X]`
of degree `2 ≤ d ≤ log B` and nonconstant height `≤ B^{1/(32 ⌈τ⌉)}` and every good shift
`t ∈ [1, B] \ badTaylorShifts P B` admits, for EVERY high index `j ∈ highIndices d (highBandParam τ)`,
a coprime Dirichlet approximation `(a, q')` to `α * G_j(t)` with `1 ≤ q' ≤ M^j` (`M = ⌊B^{1/4}⌋`),
`|q' α G_j(t) - a| ≤ M^{-j}`, and `q' ≥ M^{d / (2 ⌈τ⌉)}`. -/
theorem high_taylor_dirichlet_lower {α τ : ℝ} (htype : FiniteIrrationalityType α τ) :
    ∃ B₀ : ℕ, 16 ≤ B₀ ∧ ∀ (B : ℕ), B₀ ≤ B →
      let M := Nat.floor ((B : ℝ) ^ (1 / 4 : ℝ))
      ∀ (P : Polynomial ℤ), 2 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
        (∀ i ∈ Finset.Icc 1 P.natDegree,
          |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil τ : ℝ)))) →
        ∀ (t : ℕ), t ∈ Finset.Icc 1 B → t ∉ badTaylorShifts P B →
          ∀ j ∈ highIndices P.natDegree (highBandParam τ),
            ∃ (q' : ℕ) (a : ℤ),
              1 ≤ q' ∧ q' ≤ M ^ j ∧ Nat.Coprime a.natAbs q' ∧
              |(q' : ℝ) * (α * (((taylorCoeff P j).eval (t : ℤ) : ℤ) : ℝ)) - (a : ℝ)| ≤
                1 / ((M : ℝ) ^ j) ∧
              (M : ℝ) ^ ((P.natDegree : ℝ) / (2 * (Nat.ceil τ : ℝ))) ≤ (q' : ℝ) := by
  obtain ⟨κ, hκ, hdist⟩ := htype.distInt_lower
  have hτ2 : 2 ≤ τ := htype.1
  set T : ℕ := Nat.ceil τ
  have hT2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ (T : ℝ) := hτ2.trans (Nat.le_ceil τ)
    exact_mod_cast this
  have hT_ge : τ ≤ (T : ℝ) := Nat.le_ceil τ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  set K : ℕ := highBandParam τ
  have hK_ge : 64 * T ≤ K := le_max_right _ _
  have hKpos : 1 ≤ K := by omega
  -- Threshold B₀: ensure M = ⌊B^(1/4)⌋ ≥ 2, B ≤ M^5, 4 ≤ M^(1/(16*T)), κ ≥ M^(-1/(16*T))
  obtain ⟨B₁, hB₁⟩ := exists_nat_gt (max (Real.exp (320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4))) (2 ^ 20 : ℝ))
  refine ⟨max B₁ 16, le_max_right _ _, fun B hB => ?_⟩
  intro M P hd2 hd_log hheight t ht_Icc ht_good j hj_high
  have hB16 : 16 ≤ B := le_trans (le_max_right _ _) hB
  have hB_ge_220 : (2 ^ 20 : ℝ) < (B : ℝ) := by
    have h1 : (B₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hB)
    have h2 : (2 ^ 20 : ℝ) ≤ max (Real.exp (320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4))) (2 ^ 20 : ℝ) :=
      le_max_right _ _
    linarith
  have hB_gt_exp : Real.exp (320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4)) < (B : ℝ) := by
    have h1 : (B₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hB)
    have h2 : Real.exp (320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4)) ≤
        max (Real.exp (320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4))) (2 ^ 20 : ℝ) :=
      le_max_left _ _
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hlogB_gt : 320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4) < Real.log (B : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hB_gt_exp
    rwa [Real.log_exp] at this
  have hB14_ge : (32 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := by
    have h32 : (32 : ℝ) = ((2 ^ 20 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [show (2 ^ 20 : ℝ) = (32 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by positivity) hB_ge_220.le (by norm_num)
  have hM_ge_32 : 32 ≤ M := by
    dsimp [M]; exact Nat.le_floor hB14_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_le_B14 : (M : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hBpos.le _)
  have hB14_lt_M1 : (B : ℝ) ^ (1 / 4 : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Check B ≤ M^5: (M + 1)^4 ≤ M^5 for M ≥ 32!
  have hB_le_M5 : (B : ℝ) ≤ (M : ℝ) ^ 5 := by
    have h1 : (B : ℝ) = ((B : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
    have h2 : ((B : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((M : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hBpos.le _) hB14_lt_M1.le 4
    have hM32R : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_32
    have h3 : ((M : ℝ) + 1) ^ 4 ≤ (M : ℝ) ^ 5 := by nlinarith [sq_nonneg ((M : ℝ) - 32)]
    linarith
  have hlogM_ge : Real.log (B : ℝ) / 5 ≤ Real.log (M : ℝ) := by
    have h := Real.log_le_log hBpos hB_le_M5
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  -- Unpack high index j
  simp only [highIndices, Finset.mem_filter, Finset.mem_Icc] at hj_high
  set d := P.natDegree
  have hj1 : 1 ≤ j := hj_high.1.1
  have hjd : j ≤ d := hj_high.1.2
  have hj_band : (K - 1) * d ≤ K * j := hj_high.2
  -- Good shift: G_j(t) ≠ 0
  have hGj_ne : (taylorCoeff P j).eval (t : ℤ) ≠ 0 := by
    intro hzero
    apply ht_good
    rw [mem_badTaylorShifts]
    exact ⟨ht_Icc, j, Finset.mem_Icc.mpr ⟨hj1, hjd⟩, hzero⟩
  set G : ℤ := (taylorCoeff P j).eval (t : ℤ)
  have hG_abs_pos : (1 : ℝ) ≤ |(G : ℝ)| := by
    have h1 : 1 ≤ G.natAbs := Int.natAbs_pos.mpr hGj_ne
    have h2 : (1 : ℝ) ≤ (G.natAbs : ℝ) := by exact_mod_cast h1
    have h3 : (G.natAbs : ℝ) = |(G : ℝ)| := natAbs_cast_real G
    linarith
  -- Upper bound |G| ≤ M^(d / (4 * T))
  have hG_upper : |(G : ℝ)| ≤ (M : ℝ) ^ ((d : ℝ) / (4 * (T : ℝ))) := by
    have hB_ht := taylorCoeff_abs_le P (Real.rpow_nonneg hBpos.le _) hheight
      (by omega : 1 ≤ B) (Finset.mem_Icc.mp ht_Icc).1 (Finset.mem_Icc.mp ht_Icc).2 hj1 hjd
    have hdj_le : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) / (64 * (T : ℝ)) := by
      have h1 : K * (d - j) ≤ d := by
        have hKm : (K - 1) * d = K * d - d := by rw [Nat.sub_mul, one_mul]
        rw [Nat.mul_sub]; omega
      have h2 : 64 * T * (d - j) ≤ d := (Nat.mul_le_mul_right _ hK_ge).trans h1
      have h2R : (64 * (T : ℝ)) * ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
      exact (le_div_iff₀' (by positivity)).mpr h2R
    have hlogG : Real.log |(G : ℝ)| ≤ ((d : ℝ) / (4 * (T : ℝ))) * Real.log (M : ℝ) := by
      have h1 : Real.log |(G : ℝ)| ≤
          Real.log ((B : ℝ) ^ (1 / (32 * (T : ℝ))) * (4 : ℝ) ^ d * (B : ℝ) ^ (d - j)) :=
        Real.log_le_log (by linarith) hB_ht
      have h2 : Real.log ((B : ℝ) ^ (1 / (32 * (T : ℝ))) * (4 : ℝ) ^ d * (B : ℝ) ^ (d - j)) =
          (1 / (32 * (T : ℝ))) * Real.log (B : ℝ) + (d : ℝ) * Real.log 4 +
            ((d - j : ℕ) : ℝ) * Real.log (B : ℝ) := by
        rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hBpos _) (pow_pos (by norm_num) d)).ne'
              (pow_pos hBpos _).ne',
            Real.log_mul (Real.rpow_pos_of_pos hBpos _).ne' (pow_pos (by norm_num) d).ne',
            Real.log_rpow hBpos, Real.log_pow, Real.log_pow]
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hlogB_le_5M : Real.log (B : ℝ) ≤ 5 * Real.log (M : ℝ) := by linarith
      have hlog4_bound : Real.log 4 ≤ Real.log (M : ℝ) / (64 * (T : ℝ)) := by
        have h1' : 64 * (T : ℝ) * Real.log 4 ≤ Real.log (B : ℝ) / 5 := by
          have : (0 : ℝ) ≤ |Real.log κ| := abs_nonneg _
          nlinarith
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hterm1 : (1 / (32 * (T : ℝ))) * Real.log (B : ℝ) ≤
          ((d : ℝ) / (12 * (T : ℝ))) * Real.log (M : ℝ) := by
        have hcoef : 1 / (32 * (T : ℝ)) * 5 ≤ (d : ℝ) / (12 * (T : ℝ)) := by
          have : (5 : ℝ) / 32 ≤ (d : ℝ) / 12 := by linarith
          calc 1 / (32 * (T : ℝ)) * 5 = (5 / 32) / (T : ℝ) := by ring
            _ ≤ ((d : ℝ) / 12) / (T : ℝ) := div_le_div_of_nonneg_right this hTpos.le
            _ = (d : ℝ) / (12 * (T : ℝ)) := by ring
        calc (1 / (32 * (T : ℝ))) * Real.log (B : ℝ)
            ≤ (1 / (32 * (T : ℝ))) * (5 * Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogB_le_5M (by positivity)
          _ = (1 / (32 * (T : ℝ)) * 5) * Real.log (M : ℝ) := by ring
          _ ≤ ((d : ℝ) / (12 * (T : ℝ))) * Real.log (M : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef hlogM_pos.le
      have hterm2 : (d : ℝ) * Real.log 4 ≤ ((d : ℝ) / (64 * (T : ℝ))) * Real.log (M : ℝ) := by
        calc (d : ℝ) * Real.log 4 ≤ (d : ℝ) * (Real.log (M : ℝ) / (64 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog4_bound (by positivity)
          _ = ((d : ℝ) / (64 * (T : ℝ))) * Real.log (M : ℝ) := by ring
      have hterm3 : ((d - j : ℕ) : ℝ) * Real.log (B : ℝ) ≤
          (5 * (d : ℝ) / (64 * (T : ℝ))) * Real.log (M : ℝ) := by
        calc ((d - j : ℕ) : ℝ) * Real.log (B : ℝ)
            ≤ ((d : ℝ) / (64 * (T : ℝ))) * (5 * Real.log (M : ℝ)) :=
              mul_le_mul hdj_le hlogB_le_5M (Real.log_nonneg (by linarith)) (by positivity)
          _ = (5 * (d : ℝ) / (64 * (T : ℝ))) * Real.log (M : ℝ) := by ring
      have hfrac : (d : ℝ) / (12 * (T : ℝ)) + (d : ℝ) / (64 * (T : ℝ)) + 5 * (d : ℝ) / (64 * (T : ℝ)) ≤
          (d : ℝ) / (4 * (T : ℝ)) := by
        have hpos : (0 : ℝ) ≤ (d : ℝ) / (T : ℝ) := by positivity
        have : (1 / 12 + 1 / 64 + 5 / 64 : ℝ) ≤ 1 / 4 := by norm_num
        calc (d : ℝ) / (12 * (T : ℝ)) + (d : ℝ) / (64 * (T : ℝ)) + 5 * (d : ℝ) / (64 * (T : ℝ))
            = (1 / 12 + 1 / 64 + 5 / 64) * ((d : ℝ) / (T : ℝ)) := by ring
          _ ≤ (1 / 4) * ((d : ℝ) / (T : ℝ)) := mul_le_mul_of_nonneg_right this hpos
          _ = (d : ℝ) / (4 * (T : ℝ)) := by ring
      have hcomb : ((d : ℝ) / (12 * (T : ℝ)) + (d : ℝ) / (64 * (T : ℝ)) + 5 * (d : ℝ) / (64 * (T : ℝ))) *
          Real.log (M : ℝ) ≤ ((d : ℝ) / (4 * (T : ℝ))) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac hlogM_pos.le
      linarith
    calc |(G : ℝ)| = Real.exp (Real.log |(G : ℝ)|) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((d : ℝ) / (4 * (T : ℝ))) * Real.log (M : ℝ)) := Real.exp_le_exp.mpr hlogG
      _ = (M : ℝ) ^ ((d : ℝ) / (4 * (T : ℝ))) := by
          rw [Real.rpow_def_of_pos hM_pos, mul_comm]
  -- Apply Dirichlet's approximation theorem with Q = M^j
  have hQ1 : 1 ≤ M ^ j := pow_pos (by omega : 0 < M) j
  obtain ⟨q', a, hq'1, hq'le, hcop, hdir⟩ := dirichlet_approx (α * (G : ℝ)) hQ1
  refine ⟨q', a, hq'1, hq'le, hcop, by simpa [Nat.cast_pow] using hdir, ?_⟩
  -- Deduce lower bound on q' from FiniteIrrationalityType α τ
  set v : ℕ := q' * G.natAbs
  have hv1 : 1 ≤ v := Nat.mul_pos hq'1 (Int.natAbs_pos.mpr hGj_ne)
  have hvR : (v : ℝ) = (q' : ℝ) * |(G : ℝ)| := by
    dsimp [v]; push_cast; rw [natAbs_cast_real G]
  have hdist_v : distInt ((v : ℝ) * α) ≤ 1 / ((M : ℝ) ^ j) := by
    have hsign : (v : ℝ) * α = (q' : ℝ) * (α * (G : ℝ)) ∨
        (v : ℝ) * α = -((q' : ℝ) * (α * (G : ℝ))) := by
      rw [hvR]
      rcases le_or_gt (0 : ℝ) (G : ℝ) with hGnn | hGneg
      · left; rw [abs_of_nonneg hGnn]; ring
      · right; rw [abs_of_neg hGneg]; ring
    rcases hsign with hs | hs
    · rw [hs]
      exact (distInt_le_abs_sub _ a).trans (by simpa [Nat.cast_pow] using hdir)
    · rw [hs, distInt_neg]
      exact (distInt_le_abs_sub _ a).trans (by simpa [Nat.cast_pow] using hdir)
  have hlow_v := (hdist v hv1).trans hdist_v
  -- Now κ * v^(-(τ - 1)) ≤ M^(-j) and τ - 1 ≤ T ⇒ κ * M^j ≤ v^T = (q' * |G|)^T
  have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (show 0 < q' by omega)
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hv1R : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  have hT_rpow : (v : ℝ) ^ (-(T : ℝ)) ≤ (v : ℝ) ^ (-(τ - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hv1R (by linarith)
  have hlow_T : κ * (v : ℝ) ^ (-(T : ℝ)) ≤ ((M : ℝ) ^ j)⁻¹ := by
    calc κ * (v : ℝ) ^ (-(T : ℝ)) ≤ κ * (v : ℝ) ^ (-(τ - 1)) :=
          mul_le_mul_of_nonneg_left hT_rpow hκ.le
      _ ≤ 1 / ((M : ℝ) ^ j) := hlow_v
      _ = ((M : ℝ) ^ j)⁻¹ := one_div _
  -- Take logs: log κ - T * log v ≤ -j * log M ⇒ T * (log q' + log |G|) ≥ j * log M + log κ
  have hlog_ineq : Real.log κ - (T : ℝ) * Real.log (v : ℝ) ≤ -(j : ℝ) * Real.log (M : ℝ) := by
    have hl := Real.log_le_log (mul_pos hκ (Real.rpow_pos_of_pos hvpos _)) hlow_T
    rw [Real.log_mul hκ.ne' (Real.rpow_pos_of_pos hvpos _).ne', Real.log_rpow hvpos,
        Real.log_inv, Real.log_pow] at hl
    linarith
  have hlogv : Real.log (v : ℝ) = Real.log (q' : ℝ) + Real.log |(G : ℝ)| := by
    rw [hvR, Real.log_mul hq'pos.ne' (by linarith)]
  have hlogG_le : Real.log |(G : ℝ)| ≤ ((d : ℝ) / (4 * (T : ℝ))) * Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hG_upper
    rwa [Real.log_rpow hM_pos] at h1
  -- Also j ≥ (63/64) d and log κ ≥ -(1/64) * d * log M!
  have hj_ge_R : (63 / 64 : ℝ) * (d : ℝ) ≤ (j : ℝ) := by
    have h1 : (K - 1) * d ≤ K * j := hj_band
    have h2 : 63 * d ≤ 64 * j := by
      have hK64 : 64 ≤ K := by omega
      have hKm : (K - 1) * d = K * d - d := by rw [Nat.sub_mul, one_mul]
      have hKd : K * (d - j) ≤ d := by rw [Nat.mul_sub]; omega
      have h64 : 64 * (d - j) ≤ d := (Nat.mul_le_mul_right _ hK64).trans hKd
      omega
    have h2R : (63 : ℝ) * (d : ℝ) ≤ (64 : ℝ) * (j : ℝ) := by exact_mod_cast h2
    linarith
  have hlogκ_ge : -((d : ℝ) / 64) * Real.log (M : ℝ) ≤ Real.log κ := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    have h4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have habs_nn : (0 : ℝ) ≤ |Real.log κ| := abs_nonneg _
    have hmid : 320 * |Real.log κ| ≤ 320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4) := by
      calc 320 * |Real.log κ| ≤ 320 * (Real.log 4 + |Real.log κ| + 4) := by
            exact mul_le_mul_of_nonneg_left (by linarith [h4nn]) (by norm_num)
        _ = (320 * (Real.log 4 + |Real.log κ| + 4)) * 1 := (mul_one _).symm
        _ ≤ (320 * (Real.log 4 + |Real.log κ| + 4)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ = 320 * (T : ℝ) * (Real.log 4 + |Real.log κ| + 4) := by ring
    have h1 : |Real.log κ| ≤ Real.log (M : ℝ) / 64 := by
      have hlt : 320 * |Real.log κ| < Real.log (B : ℝ) := lt_of_le_of_lt hmid hlogB_gt
      have hle5 : 64 * |Real.log κ| ≤ Real.log (B : ℝ) / 5 := by linarith only [hlt]
      linarith only [hle5, hlogM_ge]
    have h2 := neg_abs_le (Real.log κ)
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have h3 : Real.log (M : ℝ) / 64 ≤ ((d : ℝ) / 64) * Real.log (M : ℝ) := by
      calc Real.log (M : ℝ) / 64 = 1 * (Real.log (M : ℝ) / 64) := (one_mul _).symm
        _ ≤ (d : ℝ) * (Real.log (M : ℝ) / 64) :=
            mul_le_mul_of_nonneg_right hd1R (div_nonneg hlogM_pos.le (by norm_num))
        _ = ((d : ℝ) / 64) * Real.log (M : ℝ) := by ring
    linarith only [h1, h2, h3]
  have hlogq'_ge : ((d : ℝ) / (2 * (T : ℝ))) * Real.log (M : ℝ) ≤ Real.log (q' : ℝ) := by
    have h1 : (j : ℝ) * Real.log (M : ℝ) + Real.log κ - (T : ℝ) * Real.log |(G : ℝ)| ≤
        (T : ℝ) * Real.log (q' : ℝ) := by
      rw [hlogv, mul_add] at hlog_ineq
      linarith only [hlog_ineq]
    have h2 : (T : ℝ) * Real.log |(G : ℝ)| ≤ ((d : ℝ) / 4) * Real.log (M : ℝ) := by
      calc (T : ℝ) * Real.log |(G : ℝ)|
          ≤ (T : ℝ) * (((d : ℝ) / (4 * (T : ℝ))) * Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogG_le hTpos.le
        _ = (((T : ℝ) / (T : ℝ)) * ((d : ℝ) / 4)) * Real.log (M : ℝ) := by ring
        _ = ((d : ℝ) / 4) * Real.log (M : ℝ) := by rw [div_self hTpos.ne', one_mul]
    have h3 : ((d : ℝ) / 2) * Real.log (M : ℝ) ≤ (T : ℝ) * Real.log (q' : ℝ) := by
      have h4 : (63 / 64 : ℝ) * (d : ℝ) * Real.log (M : ℝ) ≤ (j : ℝ) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_right hj_ge_R hlogM_pos.le
      have hdm : (0 : ℝ) ≤ (d : ℝ) * Real.log (M : ℝ) :=
        mul_nonneg (Nat.cast_nonneg d) hlogM_pos.le
      linarith only [h1, h2, h4, hlogκ_ge, hdm]
    have h4 : ((d : ℝ) / (2 * (T : ℝ))) * Real.log (M : ℝ) =
        (((d : ℝ) / 2) * Real.log (M : ℝ)) / (T : ℝ) := by ring
    rw [h4, div_le_iff₀' hTpos]
    exact h3
  calc (M : ℝ) ^ ((d : ℝ) / (2 * (T : ℝ)))
      = Real.exp (((d : ℝ) / (2 * (T : ℝ))) * Real.log (M : ℝ)) := by
        rw [Real.rpow_def_of_pos hM_pos, mul_comm]
    _ ≤ Real.exp (Real.log (q' : ℝ)) := Real.exp_le_exp.mpr hlogq'_ge
    _ = (q' : ℝ) := Real.exp_log hq'pos

end UniformVinogradov
