import ChebyshevPrimes
import UniformVMVT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UniformVinogradov

open MeasureTheory
open scoped Classical

/-!
# Multi-Base Discrepancy, Complex Gaussian CLT Moments, and Simultaneous Word Counts

This module formalizes the discrepancy, equidistribution, moment-CLT, and two-resolution
word-frequency theory of Paper 2 completely from first principles:

1. **Additive character integrals and the Jackson kernel** (`jacksonKernel`, `jacksonCoeff`,
   `integral_jacksonKernel_eq_one`, `integral_jacksonKernel_tail_le`).
2. **Self-contained Erdős–Turán (1D) and Erdős–Turán–Koksma–Szüsz (`k`-D) inequalities**
   (`erdos_turan_1D`, `erdos_turan_koksma`, `koksma_weyl_lower_bound`) proved without any
   external harmonic-analysis axioms via the product Jackson kernel bootstrap.
3. **Uniform polynomial Weyl interface and base-ensemble discrepancy** (`UniformPolyWeylBound`,
   `weyl_second_moment_bound`, `expected_discrepancy_erdos_turan`,
   `discrepancy_in_probability_sqrt_log` for `N = o(√(log B))`).
4. **Complex Gaussian CLT moments** (`mixed_weyl_moment_bound`, `clt_moments_tendsto_gaussian`
   for `N² log(2N) = o(log B)`).
5. **Sharp expected discrepancy `O(N^{-1/2})`** via `r ≤ 4` joint box discrepancy and dyadic
   4th-moment chaining.
6. **Pairwise-distinct initial `N` digits and exact word-law TV distance `1 - m / b^k`**
   via the Fejér kernel lower bound `K_H(x) ≥ 4 / π²`.
7. **Simultaneous coarse-bin word concentration** for all lengths
   `1 ≤ k ≤ (1/2 - η) log N / log log N`.
8. **Unconditional instantiation via `UniformVMVT`** (`UniformPolyWeylBound.of_finiteIrrationalityType`,
   `UniformPolyWeylBound.of_zeilberger_zudilin`, and unconditional Paper 2 Theorems 6–7 directly
   from `FiniteIrrationalityType α τ`).
-/

/-! ## Section 1: Additive Character Integrals and the Jackson Kernel -/

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * starRingEnd ℂ (eC y) := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

lemma eC_int (m : ℤ) : eC (m : ℝ) = 1 := by
  unfold eC
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma eC_add_int (x : ℝ) (m : ℤ) : eC (x + (m : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma eC_fract (x : ℝ) : eC (Int.fract x) = eC x := by
  have hx : x = Int.fract x + ((⌊x⌋ : ℤ) : ℝ) := by
    unfold Int.fract; ring
  conv_rhs => rw [hx, eC_add_int]

lemma eC_int_mul_periodic (m : ℤ) : Function.Periodic (fun x : ℝ => eC ((m : ℝ) * x)) 1 := by
  intro x
  dsimp only
  have h : (m : ℝ) * (x + 1) = (m : ℝ) * x + (m : ℝ) := by ring
  rw [h, eC_add_int]

lemma continuous_eC : Continuous eC := by
  unfold eC
  fun_prop

lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_finset_sum_interval {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have hfj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j t)
    have hft : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b :=
      intervalIntegrable_finset_sum t f hft
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj hsum_int, ih hft]

lemma integral_eC_int_mul (m : ℤ) (hm : m ≠ 0) (a b : ℝ) :
    ∫ x in a..b, eC ((m : ℝ) * x) =
      (eC ((m : ℝ) * b) - eC ((m : ℝ) * a)) /
        ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) := by
  set c : ℂ := (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I
  have hc : c ≠ 0 := by
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have h1 : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) Complex.I_ne_zero
  have hexp : ∀ x : ℝ, eC ((m : ℝ) * x) = Complex.exp (c * (x : ℂ)) := by
    intro x
    unfold eC
    congr 1
    simp only [c, Complex.ofReal_mul]
    ring
  have heq : (fun x : ℝ => eC ((m : ℝ) * x)) = fun x : ℝ => Complex.exp (c * (x : ℂ)) :=
    funext hexp
  rw [heq, integral_exp_mul_complex hc, ← hexp b, ← hexp a]

lemma integral_eC_int_mul_zero_one (m : ℤ) :
    ∫ x in (0 : ℝ)..1, eC ((m : ℝ) * x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [eC_zero]
  · simp only [hm, ↓reduceIte]
    rw [integral_eC_int_mul m hm 0 1, mul_one, mul_zero, eC_int, eC_zero, sub_self, zero_div]

lemma norm_integral_eC_neg_int_mul_le (m : ℤ) (hm : m ≠ 0) (a b : ℝ) :
    ‖∫ y in a..b, eC (-(m : ℝ) * y)‖ ≤ 1 / (Real.pi * |(m : ℝ)|) := by
  have hneg : (fun y : ℝ => eC (-(m : ℝ) * y)) = fun y : ℝ => eC (((-m : ℤ) : ℝ) * y) := by
    ext y; simp
  rw [hneg, integral_eC_int_mul (-m) (neg_ne_zero.mpr hm) a b, norm_div]
  have hnum : ‖eC (((-m : ℤ) : ℝ) * b) - eC (((-m : ℤ) : ℝ) * a)‖ ≤ 2 := by
    calc ‖eC (((-m : ℤ) : ℝ) * b) - eC (((-m : ℤ) : ℝ) * a)‖
        ≤ ‖eC (((-m : ℤ) : ℝ) * b)‖ + ‖eC (((-m : ℤ) : ℝ) * a)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_eC]; norm_num
  have hden : ‖(((2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ) : ℂ)) * Complex.I‖ =
      2 * Real.pi * |(m : ℝ)| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [Int.cast_neg, mul_neg, abs_neg]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rw [hden]
  have hpos : 0 < Real.pi * |(m : ℝ)| :=
    mul_pos Real.pi_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  rw [div_le_div_iff₀ (by linarith) hpos]
  nlinarith

/-- The degree-`M` Dirichlet/Fejér exponential sum `∑_{r<M} e(r u)`. -/
noncomputable def fejerSum (M : ℕ) (u : ℝ) : ℂ :=
  ∑ r ∈ Finset.range M, eC ((r : ℝ) * u)

/-- Exact integer Fourier coefficients of `‖fejerSum M u‖^4`:
number of 4-tuples `(r₁, s₁, r₂, s₂) ∈ {0,...,M-1}^4` with `r₁ - s₁ + r₂ - s₂ = h`. -/
def jacksonCoeff (M : ℕ) (h : ℤ) : ℕ :=
  (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
    (q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ) = h)).card

/-- Number of pairs `(r, s) ∈ {0,...,M-1}^2` with `r - s = d`. -/
def diffCount (M : ℕ) (d : ℤ) : ℕ :=
  (Finset.univ.filter (fun p : Fin M × Fin M => (p.1.1 : ℤ) - (p.2.1 : ℤ) = d)).card

lemma diffCount_eq_zero_of_not_mem (M : ℕ) {d : ℤ}
    (hd : d ∉ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)) :
    diffCount M d = 0 := by
  unfold diffCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  apply hd
  rw [Finset.mem_Icc]
  have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
  have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
  omega

lemma sum_diffCount (M : ℕ) :
    ∑ d ∈ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ), diffCount M d = M ^ 2 := by
  unfold diffCount
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin M)),
      ((p.1.1 : ℤ) - (p.2.1 : ℤ)) ∈ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) := by
    intro p _
    rw [Finset.mem_Icc]
    have h1 : p.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.1.2
    have h2 : p.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt p.2.2
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [← sq] at hcard
  exact hcard.symm

lemma jacksonCoeff_eq_sum_diffCount (M : ℕ) (h : ℤ) :
    jacksonCoeff M h =
      ∑ d ∈ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ),
        diffCount M d * diffCount M (d - h) := by
  unfold jacksonCoeff diffCount
  let S := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
  have hmaps : ∀ q ∈ (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      (q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ) = h)),
      ((q.1.1 : ℤ) - (q.2.1.1 : ℤ)) ∈ S := by
    intro q _
    rw [Finset.mem_Icc]
    have h1 : q.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.1.2
    have h2 : q.2.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.2.1.2
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.card_product]
  apply Finset.card_bij (fun q _ => ((q.1, q.2.1), (q.2.2.2, q.2.2.1)))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.2, by linarith [hq.1, hq.2]⟩
  · intro q₁ _ q₂ _ heq
    rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro p hp
    rcases p with ⟨⟨a, b⟩, ⟨e, c⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(a, b, c, e), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by linarith [hp.1, hp.2], hp.1⟩

lemma jacksonCoeff_zero_ge (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) ^ 3 / 2 ≤ (jacksonCoeff M 0 : ℝ) := by
  have h0 := jacksonCoeff_eq_sum_diffCount M 0
  simp only [sub_zero, ← sq] at h0
  let S := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun d => (diffCount M d : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ d ∈ S, (diffCount M d : ℝ) = (M : ℝ) ^ 2 := by
    exact_mod_cast sum_diffCount M
  have hsq : ∑ d ∈ S, (diffCount M d : ℝ) ^ 2 = (jacksonCoeff M 0 : ℝ) := by
    exact_mod_cast h0.symm
  have hScard : S.card = 2 * M - 1 := by
    simp only [S, Int.card_Icc]
    omega
  rw [hsum, hsq, hScard] at hcs
  have hcard_le : ((2 * M - 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    have : 2 * M - 1 ≤ 2 * M := Nat.sub_le _ _
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hJ0 : (0 : ℝ) ≤ (jacksonCoeff M 0 : ℝ) := Nat.cast_nonneg _
  have h4 : (M : ℝ) ^ 4 ≤ 2 * (M : ℝ) * (jacksonCoeff M 0 : ℝ) := by
    calc (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((2 * M - 1 : ℕ) : ℝ) * (jacksonCoeff M 0 : ℝ) := hcs
      _ ≤ (2 * (M : ℝ)) * (jacksonCoeff M 0 : ℝ) := mul_le_mul_of_nonneg_right hcard_le hJ0
  nlinarith

lemma jacksonCoeff_zero_pos (M : ℕ) (hM : 1 ≤ M) : 0 < jacksonCoeff M 0 := by
  have h := jacksonCoeff_zero_ge M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have : (0 : ℝ) < (jacksonCoeff M 0 : ℝ) := by nlinarith [pow_pos hMpos 3]
  exact_mod_cast this

lemma jacksonCoeff_le_zero (M : ℕ) (h : ℤ) :
    jacksonCoeff M h ≤ jacksonCoeff M 0 := by
  let S := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
  have hh := jacksonCoeff_eq_sum_diffCount M h
  have h0 := jacksonCoeff_eq_sum_diffCount M 0
  simp only [sub_zero, ← sq] at h0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun d => (diffCount M d : ℝ)) (fun d => (diffCount M (d - h) : ℝ))
  have hshift : ∑ d ∈ S, (diffCount M (d - h) : ℝ) ^ 2 ≤ ∑ d ∈ S, (diffCount M d : ℝ) ^ 2 := by
    let T := S.filter (fun d => d - h ∈ S)
    have hsplit : ∑ d ∈ S, (diffCount M (d - h) : ℝ) ^ 2 =
        ∑ d ∈ T, (diffCount M (d - h) : ℝ) ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun d => d - h ∈ S) S)]
      intro d hd hnot
      have hnotS : d - h ∉ S := fun hmem => hnot (Finset.mem_filter.mpr ⟨hd, hmem⟩)
      rw [diffCount_eq_zero_of_not_mem M hnotS]; simp
    rw [hsplit]
    have hmap : ∑ d ∈ T, (diffCount M (d - h) : ℝ) ^ 2 =
        ∑ e ∈ T.image (fun d => d - h), (diffCount M e : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      intro a _ b _ hab; linarith
    rw [hmap]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
      exact (Finset.mem_filter.mp hd).2
    · intro _ _ _; positivity
  have hJ0_nonneg : (0 : ℝ) ≤ ∑ d ∈ S, (diffCount M d : ℝ) ^ 2 := by positivity
  have hsq_le : ((jacksonCoeff M h : ℝ)) ^ 2 ≤ ((jacksonCoeff M 0 : ℝ)) ^ 2 := by
    have h1 : (jacksonCoeff M h : ℝ) = ∑ d ∈ S, (diffCount M d : ℝ) * (diffCount M (d - h) : ℝ) := by
      exact_mod_cast hh
    have h2 : (jacksonCoeff M 0 : ℝ) = ∑ d ∈ S, (diffCount M d : ℝ) ^ 2 := by
      exact_mod_cast h0
    rw [h1, h2]
    calc (∑ d ∈ S, (diffCount M d : ℝ) * (diffCount M (d - h) : ℝ)) ^ 2
        ≤ (∑ d ∈ S, (diffCount M d : ℝ) ^ 2) * (∑ d ∈ S, (diffCount M (d - h) : ℝ) ^ 2) := hcs
      _ ≤ (∑ d ∈ S, (diffCount M d : ℝ) ^ 2) * (∑ d ∈ S, (diffCount M d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hshift hJ0_nonneg
      _ = (∑ d ∈ S, (diffCount M d : ℝ) ^ 2) ^ 2 := by rw [sq]
  have hleR : (jacksonCoeff M h : ℝ) ≤ (jacksonCoeff M 0 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (jacksonCoeff M h),
               Nat.cast_nonneg (α := ℝ) (jacksonCoeff M 0)]
  exact_mod_cast hleR

lemma fejerSum_norm_pow_four_eq (M : ℕ) (u : ℝ) :
    ((‖fejerSum M u‖ ^ 4 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)),
        (jacksonCoeff M h : ℂ) * eC ((h : ℝ) * u) := by
  have hsq : ((‖fejerSum M u‖ ^ 2 : ℝ) : ℂ) =
      ∑ r : Fin M, ∑ s : Fin M, eC ((((r.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) * u) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    have hsum : fejerSum M u = ∑ r : Fin M, eC ((r.1 : ℝ) * u) := by
      unfold fejerSum
      rw [← Fin.sum_univ_eq_sum_range (fun r => eC ((r : ℝ) * u))]
    rw [hsum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← eC_sub]
    congr 1
    push_cast
    ring
  have h4 : ((‖fejerSum M u‖ ^ 4 : ℝ) : ℂ) =
      ∑ q : Fin M × Fin M × Fin M × Fin M,
        eC (((((q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ)) : ℤ) : ℝ) * u) := by
    have hp : (‖fejerSum M u‖ ^ 4 : ℝ) = (‖fejerSum M u‖ ^ 2) * (‖fejerSum M u‖ ^ 2) := by ring
    rw [hp, Complex.ofReal_mul, hsq]
    have hrhs : ∑ q : Fin M × Fin M × Fin M × Fin M,
        eC (((((q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ)) : ℤ) : ℝ) * u) =
        ∑ r1 : Fin M, ∑ s1 : Fin M, ∑ r2 : Fin M, ∑ s2 : Fin M,
          eC (((((r1.1 : ℤ) - (s1.1 : ℤ) + (r2.1 : ℤ) - (s2.1 : ℤ)) : ℤ) : ℝ) * u) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r1 _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s1 _
      rw [Fintype.sum_prod_type]
    rw [hrhs, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s2 _
    rw [← eC_add]
    congr 1
    push_cast
    ring
  rw [h4]
  let S := Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ))
  have hmaps : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)),
      ((q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ)) ∈ S := by
    intro q _
    rw [Finset.mem_Icc]
    have h1 : q.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.1.2
    have h2 : q.2.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.2.1.2
    have h3 : q.2.2.1.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.2.2.1.2
    have h4' : q.2.2.2.1 ≤ M - 1 := Nat.le_sub_one_of_lt q.2.2.2.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro h _
  have hcongr : ∑ q ∈ Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      (q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ) = h),
      eC (((((q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ)) : ℤ) : ℝ) * u) =
      ∑ _q ∈ Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      (q.1.1 : ℤ) - (q.2.1.1 : ℤ) + (q.2.2.1.1 : ℤ) - (q.2.2.2.1 : ℤ) = h),
      eC ((h : ℝ) * u) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [(Finset.mem_filter.mp hq).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The normalized Jackson kernel `J_M(u) = ‖∑_{r<M} e(r u)‖^4 / a_M(0)`. -/
noncomputable def jacksonKernel (M : ℕ) (u : ℝ) : ℝ :=
  ‖fejerSum M u‖ ^ 4 / (jacksonCoeff M 0 : ℝ)

lemma jacksonKernel_nonneg (M : ℕ) (u : ℝ) : 0 ≤ jacksonKernel M u := by
  unfold jacksonKernel
  positivity

lemma continuous_fejerSum (M : ℕ) : Continuous (fejerSum M) := by
  unfold fejerSum
  induction (Finset.range M) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_eC.comp (continuous_const.mul continuous_id)).add ih

lemma continuous_jacksonKernel (M : ℕ) : Continuous (jacksonKernel M) := by
  unfold jacksonKernel
  exact ((continuous_fejerSum M).norm.pow 4).div_const _

lemma jacksonKernel_periodic (M : ℕ) : Function.Periodic (jacksonKernel M) 1 := by
  intro u
  have hfejer : fejerSum M (u + 1) = fejerSum M u := by
    unfold fejerSum
    apply Finset.sum_congr rfl
    intro r _
    have h : (r : ℝ) * (u + 1) = (r : ℝ) * u + ((r : ℤ) : ℝ) := by push_cast; ring
    rw [h, eC_add_int]
  unfold jacksonKernel
  rw [hfejer]

lemma jacksonKernel_neg (M : ℕ) (u : ℝ) : jacksonKernel M (-u) = jacksonKernel M u := by
  have hfejer : fejerSum M (-u) = starRingEnd ℂ (fejerSum M u) := by
    unfold fejerSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_neg, eC_neg]
  unfold jacksonKernel
  rw [hfejer, Complex.norm_conj]

lemma jacksonKernel_one_sub (M : ℕ) (u : ℝ) : jacksonKernel M (1 - u) = jacksonKernel M u := by
  have h1 : (1 - u : ℝ) = -u + 1 := by ring
  rw [h1, jacksonKernel_periodic M (-u), jacksonKernel_neg]

lemma jacksonKernel_fourier (M : ℕ) (u : ℝ) :
    ((jacksonKernel M u : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)),
        (((jacksonCoeff M h : ℝ) / (jacksonCoeff M 0 : ℝ)) : ℂ) * eC ((h : ℝ) * u) := by
  unfold jacksonKernel
  rw [Complex.ofReal_div, fejerSum_norm_pow_four_eq M u, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  push_cast
  ring

lemma integral_jacksonKernel_eq_one (M : ℕ) (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..1, jacksonKernel M u = 1 := by
  have hC : ((∫ u in (0 : ℝ)..1, jacksonKernel M u : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [jacksonKernel_fourier M]
    rw [integral_finset_sum_interval]
    · have h0 : (0 : ℤ) ∈ Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single 0]
      · rw [intervalIntegral.integral_const_mul, integral_eC_int_mul_zero_one]
        simp only [↓reduceIte, mul_one]
        have hpos : ((jacksonCoeff M 0 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by exact_mod_cast (jacksonCoeff_zero_pos M hM).ne')
        exact div_self hpos
      · intro h _ hh0
        rw [intervalIntegral.integral_const_mul, integral_eC_int_mul_zero_one]
        simp [hh0]
      · intro hnot; exact absurd h0 hnot
    · intro h _
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))
  exact_mod_cast hC

lemma jacksonKernel_le_inv_pow_four (M : ℕ) (hM : 1 ≤ M) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    jacksonKernel M u ≤ 1 / (8 * (M : ℝ) ^ 3 * u ^ 4) := by
  unfold jacksonKernel
  have hdist : distInt u = u := by
    unfold distInt
    rw [Int.fract_eq_self.mpr ⟨hu0.le, by linarith⟩, min_eq_left (by linarith)]
  have hsum : ‖fejerSum M u‖ ≤ 1 / (2 * u) := by
    unfold fejerSum
    have h := geom_sum_eC_le u M (by rw [hdist]; exact hu0)
    rwa [hdist] at h
  have h4 : ‖fejerSum M u‖ ^ 4 ≤ 1 / (16 * u ^ 4) := by
    calc ‖fejerSum M u‖ ^ 4 ≤ (1 / (2 * u)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hsum 4
      _ = 1 / (16 * u ^ 4) := by ring
  have hJ0 := jacksonCoeff_zero_ge M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc ‖fejerSum M u‖ ^ 4 / (jacksonCoeff M 0 : ℝ)
      ≤ (1 / (16 * u ^ 4)) / ((M : ℝ) ^ 3 / 2) := by
        apply div_le_div₀ (by positivity) h4 (by positivity) hJ0
    _ = 1 / (8 * (M : ℝ) ^ 3 * u ^ 4) := by field_simp; ring

lemma integral_jacksonKernel_tail_half_le (M : ℕ) (hM : 1 ≤ M) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫ u in δ..(1 / 2 : ℝ), jacksonKernel M u ≤ 1 / (24 * (M : ℝ) ^ 3 * δ ^ 3) := by
  have hmono : ∫ u in δ..(1 / 2 : ℝ), jacksonKernel M u ≤
      ∫ u in δ..(1 / 2 : ℝ), (1 / (8 * (M : ℝ) ^ 3)) * (u ^ 4)⁻¹ := by
    apply intervalIntegral.integral_mono_on hδ1
    · exact (continuous_jacksonKernel M).intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply (continuousOn_id.pow 4).inv₀
      intro u hu
      rw [Set.uIcc_of_le hδ1] at hu
      exact pow_ne_zero 4 (by change u ≠ 0; linarith [hu.1])
    · intro u hu
      have hle := jacksonKernel_le_inv_pow_four M hM (lt_of_lt_of_le hδ0 hu.1) hu.2
      have hne : u ≠ 0 := by linarith [hu.1]
      have heq : (1 / (8 * (M : ℝ) ^ 3)) * (u ^ 4)⁻¹ = 1 / (8 * (M : ℝ) ^ 3 * u ^ 4) := by
        field_simp
      rw [heq]
      exact hle
  have hnot0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le hδ1, Set.mem_Icc]
    intro h; linarith [h.1]
  have hzpow_eq : (fun u : ℝ => (1 / (8 * (M : ℝ) ^ 3)) * (u ^ 4)⁻¹) =
      fun u : ℝ => (1 / (8 * (M : ℝ) ^ 3)) * u ^ (-4 : ℤ) := by
    ext u; rw [zpow_neg, zpow_ofNat]
  have heval : ∫ u in δ..(1 / 2 : ℝ), (1 / (8 * (M : ℝ) ^ 3)) * (u ^ 4)⁻¹ =
      (1 / (8 * (M : ℝ) ^ 3)) * (((1 / 2 : ℝ) ^ (-3 : ℤ) - δ ^ (-3 : ℤ)) / (-3 : ℝ)) := by
    rw [hzpow_eq, intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnot0⟩)]
    norm_num
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc ∫ u in δ..(1 / 2 : ℝ), jacksonKernel M u
      ≤ (1 / (8 * (M : ℝ) ^ 3)) * (((1 / 2 : ℝ) ^ (-3 : ℤ) - δ ^ (-3 : ℤ)) / (-3 : ℝ)) := by
        linarith [hmono, heval]
    _ = (1 / (24 * (M : ℝ) ^ 3)) * (1 / δ ^ 3 - 8) := by
        have h1 : (1 / 2 : ℝ) ^ (-3 : ℤ) = 8 := by norm_num
        have h2 : δ ^ (-3 : ℤ) = 1 / δ ^ 3 := by rw [zpow_neg, zpow_ofNat, one_div]
        rw [h1, h2]; ring
    _ ≤ (1 / (24 * (M : ℝ) ^ 3)) * (1 / δ ^ 3) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / (24 * (M : ℝ) ^ 3 * δ ^ 3) := by ring

lemma integral_jacksonKernel_tail_le (M : ℕ) (hM : 1 ≤ M) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫ u in δ..(1 - δ), jacksonKernel M u ≤ 1 / (12 * (M : ℝ) ^ 3 * δ ^ 3) := by
  have hsplit : ∫ u in δ..(1 - δ), jacksonKernel M u =
      (∫ u in δ..(1 / 2 : ℝ), jacksonKernel M u) +
      (∫ u in (1 / 2 : ℝ)..(1 - δ), jacksonKernel M u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_jacksonKernel M).intervalIntegrable _ _)
      ((continuous_jacksonKernel M).intervalIntegrable _ _)).symm
  have hsym : ∫ u in (1 / 2 : ℝ)..(1 - δ), jacksonKernel M u =
      ∫ u in δ..(1 / 2 : ℝ), jacksonKernel M u := by
    have h := intervalIntegral.integral_comp_sub_left (jacksonKernel M) (1 : ℝ)
      (a := δ) (b := (1 / 2 : ℝ))
    have heq : (fun x => jacksonKernel M (1 - x)) = jacksonKernel M := by
      ext x; exact jacksonKernel_one_sub M x
    rw [heq] at h
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at h
    exact h.symm
  rw [hsplit, hsym]
  have hhalf := integral_jacksonKernel_tail_half_le M hM hδ0 hδ1
  have halg : 1 / (24 * (M : ℝ) ^ 3 * δ ^ 3) + 1 / (24 * (M : ℝ) ^ 3 * δ ^ 3) =
      1 / (12 * (M : ℝ) ^ 3 * δ ^ 3) := by ring
  linarith

/-! ## Section 2: Self-Contained 1D Erdős–Turán and `k`-D Erdős–Turán–Koksma–Szüsz -/

/-- Circular arc membership on `ℝ / ℤ`: `x` lies in `[a, a + L) (mod 1)`. -/
def inArc (x a L : ℝ) : Prop :=
  Int.fract (x - a) < L

lemma inArc_iff_Ico {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    inArc x a (b - a) ↔ a ≤ Int.fract x ∧ Int.fract x < b := by
  unfold inArc
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfx : Int.fract (x - a) = Int.fract (Int.fract x - a) := by
    have h : x - a = (Int.fract x - a) + ((⌊x⌋ : ℤ) : ℝ) := by unfold Int.fract; ring
    rw [h, Int.fract_add_intCast]
  rw [hfx]
  by_cases hxa : a ≤ Int.fract x
  · have hfl : Int.fract (Int.fract x - a) = Int.fract x - a :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfl]
    exact ⟨fun h => ⟨hxa, by linarith⟩, fun ⟨_, hlt⟩ => by linarith⟩
  · push Not at hxa
    have hfl : Int.fract (Int.fract x - a) = Int.fract x - a + 1 := by
      have h1 : Int.fract x - a + 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h2 : Int.fract x - a = (Int.fract x - a + 1) + ((-1 : ℤ) : ℝ) := by norm_num
      conv_lhs => rw [h2]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr h1]
    rw [hfl]
    exact ⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩

lemma not_inArc_iff (x a : ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    ¬ inArc x a L ↔ inArc x (a + L) (1 - L) := by
  unfold inArc
  set r := Int.fract (x - a)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hshift : Int.fract (x - (a + L)) = Int.fract (r - L) := by
    have h : x - (a + L) = (r - L) + ((⌊x - a⌋ : ℤ) : ℝ) := by
      simp only [r, Int.fract]; ring
    rw [h, Int.fract_add_intCast]
  rw [hshift]
  by_cases hrl : r < L
  · have hfl : Int.fract (r - L) = r - L + 1 := by
      have h1 : r - L + 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h2 : r - L = (r - L + 1) + ((-1 : ℤ) : ℝ) := by norm_num
      conv_lhs => rw [h2]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr h1]
    rw [hfl]
    exact ⟨fun h => absurd hrl h, fun h => by linarith⟩
  · push Not at hrl
    have hfl : Int.fract (r - L) = r - L :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfl]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

lemma inArc_sub_int (x a L : ℝ) (m : ℤ) : inArc (x - (m : ℝ)) a L ↔ inArc x a L := by
  unfold inArc
  have h : x - (m : ℝ) - a = (x - a) + ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.fract_add_intCast]

lemma inArc_expand_shift {x a L u δ : ℝ} (hu : |u| ≤ δ)
    (hx : inArc x a L) : inArc (x - u) (a - δ) (min 1 (L + 2 * δ)) := by
  unfold inArc at hx ⊢
  by_cases hcap : 1 ≤ L + 2 * δ
  · rw [min_eq_left hcap]
    exact Int.fract_lt_one _
  · push Not at hcap
    rw [min_eq_right hcap.le]
    have hu1 : -δ ≤ u ∧ u ≤ δ := abs_le.mp hu
    set r := Int.fract (x - a)
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hshift : Int.fract (x - u - (a - δ)) = Int.fract (r + (δ - u)) := by
      have h : x - u - (a - δ) = (r + (δ - u)) + ((⌊x - a⌋ : ℤ) : ℝ) := by
        simp only [r, Int.fract]; ring
      rw [h, Int.fract_add_intCast]
    rw [hshift, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    linarith

lemma inArc_shrink_shift {x a L u δ : ℝ} (hL1 : L ≤ 1) (hu : |u| ≤ δ)
    (hx : inArc (x - u) (a + δ) (max 0 (L - 2 * δ))) : inArc x a L := by
  by_cases h0 : L - 2 * δ ≤ 0
  · rw [max_eq_left h0] at hx
    unfold inArc at hx
    linarith [Int.fract_nonneg (x - u - (a + δ))]
  · push Not at h0
    rw [max_eq_right h0.le] at hx
    have h := inArc_expand_shift (x := x - u) (a := a + δ) (L := L - 2 * δ) (u := -u) (δ := δ)
      (by rwa [abs_neg]) hx
    have hmin : min 1 (L - 2 * δ + 2 * δ) = L := by
      rw [sub_add_cancel, min_eq_right hL1]
    have hsub1 : x - u - -u = x := by ring
    have hsub2 : a + δ - δ = a := by ring
    rwa [hmin, hsub1, hsub2] at h

lemma inArc_expand_shift_unit {x a L u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hgood : u ≤ δ ∨ 1 - δ ≤ u) (hx : inArc x a L) :
    inArc (x - u) (a - δ) (min 1 (L + 2 * δ)) := by
  rcases hgood with h1 | h2
  · exact inArc_expand_shift (abs_le.mpr ⟨by linarith, h1⟩) hx
  · have heq : inArc (x - u) (a - δ) (min 1 (L + 2 * δ)) ↔
        inArc (x - (u - 1)) (a - δ) (min 1 (L + 2 * δ)) := by
      have h := inArc_sub_int (x - u) (a - δ) (min 1 (L + 2 * δ)) (-1)
      have h' : x - u - ((-1 : ℤ) : ℝ) = x - (u - 1) := by push_cast; ring
      rw [h'] at h
      exact h.symm
    rw [heq]
    exact inArc_expand_shift (abs_le.mpr ⟨by linarith, by linarith⟩) hx

lemma inArc_shrink_shift_unit {x a L u δ : ℝ} (hL1 : L ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hgood : u ≤ δ ∨ 1 - δ ≤ u)
    (hx : inArc (x - u) (a + δ) (max 0 (L - 2 * δ))) : inArc x a L := by
  rcases hgood with h1 | h2
  · exact inArc_shrink_shift hL1 (abs_le.mpr ⟨by linarith, h1⟩) hx
  · have heq : inArc (x - u) (a + δ) (max 0 (L - 2 * δ)) ↔
        inArc (x - (u - 1)) (a + δ) (max 0 (L - 2 * δ)) := by
      have h := inArc_sub_int (x - u) (a + δ) (max 0 (L - 2 * δ)) (-1)
      have h' : x - u - ((-1 : ℤ) : ℝ) = x - (u - 1) := by push_cast; ring
      rw [h'] at h
      exact h.symm
    rw [heq] at hx
    exact inArc_shrink_shift hL1 (abs_le.mpr ⟨by linarith, by linarith⟩) hx

lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := Finset.prod_le_prod₀ h0 h1
    _ = 1 := Finset.prod_const_one

/-- Telescoping product Lipschitz bound on `[0, 1]^k`. -/
lemma prod_sub_prod_le_sum {k : ℕ} {a b : Fin k → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) (hb : ∀ j, b j ≤ 1) :
    ∏ j, b j - ∏ j, a j ≤ ∑ j, (b j - a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hih := ih (fun j => ha j.succ) (fun j => hab j.succ) (fun j => hb j.succ)
    have hpb1 : ∏ j : Fin k, b j.succ ≤ 1 :=
      prod_le_one_of_nonneg Finset.univ (fun j _ => (ha j.succ).trans (hab j.succ)) (fun j _ => hb j.succ)
    have hpa_le_pb : ∏ j : Fin k, a j.succ ≤ ∏ j : Fin k, b j.succ :=
      Finset.prod_le_prod₀ (fun j _ => ha j.succ) (fun j _ => hab j.succ)
    have h1 : b 0 * ∏ j : Fin k, b j.succ - a 0 * ∏ j : Fin k, a j.succ =
        (b 0 - a 0) * ∏ j : Fin k, b j.succ + a 0 * (∏ j : Fin k, b j.succ - ∏ j : Fin k, a j.succ) := by
      ring
    rw [h1]
    have ht1 : (b 0 - a 0) * ∏ j : Fin k, b j.succ ≤ b 0 - a 0 :=
      mul_le_of_le_one_right (by linarith [hab 0]) hpb1
    have ht2 : a 0 * (∏ j : Fin k, b j.succ - ∏ j : Fin k, a j.succ) ≤
        ∏ j : Fin k, b j.succ - ∏ j : Fin k, a j.succ :=
      mul_le_of_le_one_left (by linarith) ((hab 0).trans (hb 0))
    linarith

lemma ae_ne_real (c : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ c := by
  rw [ae_iff]
  simp

/-- Indicator `u ↦ 1_{u ∈ [0, δ] ∪ [1-δ, 1]}` multiplied by `J_M(u)` is `IntervalIntegrable` on `[0, 1]`. -/
lemma intervalIntegrable_jackson_good (M : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    IntervalIntegrable (fun u : ℝ =>
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ =>
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) volume 0 δ := by
    apply ((continuous_jacksonKernel M).intervalIntegrable 0 δ).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hδ0] at hu
    simp [hu.2]
  have h2 : IntervalIntegrable (fun u : ℝ =>
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) volume δ (1 - δ) := by
    apply (IntervalIntegrable.zero (μ := volume) (a := δ) (b := 1 - δ)).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real (1 - δ))] with u hu hne
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hnot1 : ¬ u ≤ δ := not_le.mpr hu.1
    have hnot2 : ¬ 1 - δ ≤ u := not_le.mpr (lt_of_le_of_ne hu.2 hne)
    simp only [hnot1, hnot2, or_self, ↓reduceIte, mul_zero]; rfl
  have h3 : IntervalIntegrable (fun u : ℝ =>
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) volume (1 - δ) 1 := by
    apply ((continuous_jacksonKernel M).intervalIntegrable (1 - δ) 1).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hge : 1 - δ ≤ u := hu.1.le
    simp only [hge, or_true, ↓reduceIte, mul_one]
  exact (h1.trans h2).trans h3

lemma integral_jackson_good_ge (M : ℕ) (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - 1 / (12 * (M : ℝ) ^ 3 * δ ^ 3) ≤
      ∫ u in (0 : ℝ)..1, jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0) := by
  set g : ℝ → ℝ := fun u => jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)
  have hg1 : IntervalIntegrable g volume 0 δ := by
    apply ((continuous_jacksonKernel M).intervalIntegrable 0 δ).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hδ0.le] at hu
    simp only [g, hu.2, true_or, ↓reduceIte, mul_one]
  have hg2 : IntervalIntegrable g volume δ (1 - δ) := by
    apply (IntervalIntegrable.zero (μ := volume) (a := δ) (b := 1 - δ)).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real (1 - δ))] with u hu hne
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hnot1 : ¬ u ≤ δ := not_le.mpr hu.1
    have hnot2 : ¬ 1 - δ ≤ u := not_le.mpr (lt_of_le_of_ne hu.2 hne)
    simp only [g, hnot1, hnot2, or_self, ↓reduceIte, mul_zero]; rfl
  have hg3 : IntervalIntegrable g volume (1 - δ) 1 := by
    apply ((continuous_jacksonKernel M).intervalIntegrable (1 - δ) 1).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hge : 1 - δ ≤ u := hu.1.le
    simp only [g, hge, or_true, ↓reduceIte, mul_one]
  have hsplit_g : ∫ u in (0 : ℝ)..1, g u =
      (∫ u in (0 : ℝ)..δ, g u) + (∫ u in δ..(1 - δ), g u) + (∫ u in (1 - δ)..1, g u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg1 hg2,
        intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3]
  have hsplit_J : ∫ u in (0 : ℝ)..1, jacksonKernel M u =
      (∫ u in (0 : ℝ)..δ, jacksonKernel M u) + (∫ u in δ..(1 - δ), jacksonKernel M u) +
      (∫ u in (1 - δ)..1, jacksonKernel M u) := by
    have hJ := fun a b => (continuous_jacksonKernel M).intervalIntegrable (μ := volume) a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hJ 0 δ) (hJ δ (1 - δ)),
        intervalIntegral.integral_add_adjacent_intervals (hJ 0 (1 - δ)) (hJ (1 - δ) 1)]
  have heq1 : ∫ u in (0 : ℝ)..δ, g u = ∫ u in (0 : ℝ)..δ, jacksonKernel M u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le hδ0.le] at hu
    simp only [g, hu.2, true_or, ↓reduceIte, mul_one]
  have heq2 : ∫ u in δ..(1 - δ), g u = 0 := by
    rw [← intervalIntegral.integral_zero (a := δ) (b := 1 - δ)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_real (1 - δ)] with u hne hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hnot1 : ¬ u ≤ δ := not_le.mpr hmem.1
    have hnot2 : ¬ 1 - δ ≤ u := not_le.mpr (lt_of_le_of_ne hmem.2 hne)
    simp only [g, hnot1, hnot2, or_self, ↓reduceIte, mul_zero]
  have heq3 : ∫ u in (1 - δ)..1, g u = ∫ u in (1 - δ)..1, jacksonKernel M u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hge : 1 - δ ≤ u := hu.1.le
    simp only [g, hge, or_true, ↓reduceIte, mul_one]
  have htot := integral_jacksonKernel_eq_one M hM
  have htail := integral_jacksonKernel_tail_le M hM hδ0 hδ1
  linarith

/-- Helper: `t ↦ J_M(x - a - t) * 1_{inArc(x - (x - a - t), a, L)}` is integrable on `[0, 1]`. -/
lemma intervalIntegrable_jackson_inArc_shifted (M : ℕ) (x a L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    IntervalIntegrable (fun t : ℝ =>
      jacksonKernel M (x - a - t) * (if inArc (x - (x - a - t)) a L then (1 : ℝ) else 0))
      volume 0 1 := by
  have hcont : Continuous (fun t : ℝ => jacksonKernel M (x - a - t)) :=
    (continuous_jacksonKernel M).comp (continuous_const.sub continuous_id)
  have h1 : IntervalIntegrable (fun t : ℝ =>
      jacksonKernel M (x - a - t) * (if inArc (x - (x - a - t)) a L then (1 : ℝ) else 0))
      volume 0 L := by
    apply (hcont.intervalIntegrable 0 L).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real L)] with t ht hne
    rw [Set.uIoc_of_le hL0] at ht
    have hlt : t < L := lt_of_le_of_ne ht.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith⟩
    have harc : inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; exact hlt
    simp [harc]
  have h2 : IntervalIntegrable (fun t : ℝ =>
      jacksonKernel M (x - a - t) * (if inArc (x - (x - a - t)) a L then (1 : ℝ) else 0))
      volume L 1 := by
    apply (IntervalIntegrable.zero (μ := volume) (a := L) (b := 1)).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real (1 : ℝ))] with t ht hne
    rw [Set.uIoc_of_le hL1] at ht
    have hlt1 : t < 1 := lt_of_le_of_ne ht.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [ht.1], hlt1⟩
    have harc : ¬ inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; linarith [ht.1]
    simp [harc]
  exact h1.trans h2

/-- Indicator of `inArc (x - u) a L` multiplied by `J_M(u)` is `IntervalIntegrable` on `[0, 1]`. -/
lemma intervalIntegrable_jackson_inArc (M : ℕ) (x a L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    IntervalIntegrable (fun u : ℝ =>
      jacksonKernel M u * (if inArc (x - u) a L then (1 : ℝ) else 0)) volume 0 1 := by
  set f : ℝ → ℝ := fun u => jacksonKernel M u * (if inArc (x - u) a L then (1 : ℝ) else 0)
  have hf_per : Function.Periodic f 1 := by
    intro u
    simp only [f]
    rw [jacksonKernel_periodic M u]
    have h1 : inArc (x - (u + 1)) a L ↔ inArc (x - u) a L := by
      have h := inArc_sub_int (x - u) a L 1
      have h' : x - u - ((1 : ℤ) : ℝ) = x - (u + 1) := by push_cast; ring
      rwa [h'] at h
    simp [h1]
  have hsub : IntervalIntegrable (fun t : ℝ => f (x - a - t)) volume 0 1 :=
    intervalIntegrable_jackson_inArc_shifted M x a L hL0 hL1
  have hbase : IntervalIntegrable f volume (x - a - 1) (x - a) := by
    have h := hsub.comp_sub_left (x - a)
    have hfun : (fun u : ℝ => f (x - a - (x - a - u))) = f := by
      ext u; congr 1; ring
    rw [hfun, sub_zero] at h
    exact h.symm
  set k : ℤ := ⌊x - a⌋
  have hshift_int : ∀ m : ℤ, IntervalIntegrable f volume (x - a - 1 - (m : ℝ)) (x - a - (m : ℝ)) := by
    intro m
    have h1 : (fun u => f (u + (m : ℝ))) = f := by
      ext u
      have hp := hf_per.int_mul m u
      simpa [mul_one] using hp
    have h2 := hbase.comp_add_right (m : ℝ)
    rw [h1] at h2
    exact h2
  have hA := hshift_int k
  have hB := hshift_int (k - 1)
  have hBeq1 : x - a - 1 - ((k - 1 : ℤ) : ℝ) = x - a - (k : ℝ) := by push_cast; ring
  have hBeq2 : x - a - ((k - 1 : ℤ) : ℝ) = x - a + 1 - (k : ℝ) := by push_cast; ring
  rw [hBeq1, hBeq2] at hB
  have hbig : IntervalIntegrable f volume (x - a - 1 - (k : ℝ)) (x - a + 1 - (k : ℝ)) := hA.trans hB
  apply hbig.mono_set
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le (by linarith)]
  have hk1 : (k : ℝ) ≤ x - a := Int.floor_le (x - a)
  have hk2 : x - a < (k : ℝ) + 1 := Int.lt_floor_add_one (x - a)
  intro u hu
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Exact convolution identity for `J_M` against a circular arc `inArc (x - u) a L`. -/
lemma integral_jackson_inArc (M : ℕ) (x a L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    ∫ u in (0 : ℝ)..1, jacksonKernel M u * (if inArc (x - u) a L then (1 : ℝ) else 0) =
      ∫ y in a..(a + L), jacksonKernel M (x - y) := by
  set f : ℝ → ℝ := fun u => jacksonKernel M u * (if inArc (x - u) a L then (1 : ℝ) else 0)
  have hf_per : Function.Periodic f 1 := by
    intro u
    simp only [f]
    rw [jacksonKernel_periodic M u]
    have h1 : inArc (x - (u + 1)) a L ↔ inArc (x - u) a L := by
      have h := inArc_sub_int (x - u) a L 1
      have h' : x - u - ((1 : ℤ) : ℝ) = x - (u + 1) := by push_cast; ring
      rwa [h'] at h
    simp [h1]
  have hper := hf_per.intervalIntegral_add_eq 0 (x - a - 1)
  rw [zero_add, sub_add_cancel] at hper
  rw [hper]
  have hcomp := intervalIntegral.integral_comp_sub_left f (x - a) (a := (0 : ℝ)) (b := 1)
  rw [sub_zero] at hcomp
  rw [← hcomp]
  have hcont : Continuous (fun t : ℝ => jacksonKernel M (x - a - t)) :=
    (continuous_jacksonKernel M).comp (continuous_const.sub continuous_id)
  have h1 : IntervalIntegrable (fun t : ℝ => f (x - a - t)) volume 0 L := by
    apply (hcont.intervalIntegrable 0 L).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real L)] with t ht hne
    rw [Set.uIoc_of_le hL0] at ht
    have hlt : t < L := lt_of_le_of_ne ht.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith⟩
    have harc : inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; exact hlt
    simp [f, harc]
  have h2 : IntervalIntegrable (fun t : ℝ => f (x - a - t)) volume L 1 := by
    apply (IntervalIntegrable.zero (μ := volume) (a := L) (b := 1)).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real (1 : ℝ))] with t ht hne
    rw [Set.uIoc_of_le hL1] at ht
    have hlt1 : t < 1 := lt_of_le_of_ne ht.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [ht.1], hlt1⟩
    have harc : ¬ inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; linarith [ht.1]
    simp [f, harc]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hI2 : ∫ t in L..1, f (x - a - t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := L) (b := 1)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_real (1 : ℝ)] with t hne hmem
    rw [Set.uIoc_of_le hL1] at hmem
    have hlt1 : t < 1 := lt_of_le_of_ne hmem.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [hmem.1], hlt1⟩
    have harc : ¬ inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; linarith [hmem.1]
    simp [f, harc]
  have hI1 : ∫ t in (0 : ℝ)..L, f (x - a - t) = ∫ t in (0 : ℝ)..L, jacksonKernel M (x - (a + t)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_real L] with t hne hmem
    rw [Set.uIoc_of_le hL0] at hmem
    have hlt : t < L := lt_of_le_of_ne hmem.2 hne
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨hmem.1.le, by linarith⟩
    have harc : inArc (x - (x - a - t)) a L := by
      unfold inArc; rw [show x - (x - a - t) - a = t by ring, hfr]; exact hlt
    simp only [f, harc, ↓reduceIte, mul_one]
    congr 1; ring
  rw [hI2, add_zero, hI1]
  have hadd := intervalIntegral.integral_comp_add_left (fun y => jacksonKernel M (x - y)) a
    (a := (0 : ℝ)) (b := L)
  rwa [add_zero] at hadd

/-- Exact Fourier expansion of the Jackson-smoothed arc indicator. -/
lemma integral_jackson_arc_fourier (M : ℕ) (x a L : ℝ) :
    ((∫ y in a..(a + L), jacksonKernel M (x - y) : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)),
        (((jacksonCoeff M h : ℝ) / (jacksonCoeff M 0 : ℝ)) : ℂ) *
          (∫ y in a..(a + L), eC (-(h : ℝ) * y)) * eC ((h : ℝ) * x) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [jacksonKernel_fourier M]
  rw [integral_finset_sum_interval]
  · apply Finset.sum_congr rfl
    intro h _
    have hsep : (fun y : ℝ => (((jacksonCoeff M h : ℝ) / (jacksonCoeff M 0 : ℝ)) : ℂ) *
        eC ((h : ℝ) * (x - y))) =
        fun y : ℝ => ((((jacksonCoeff M h : ℝ) / (jacksonCoeff M 0 : ℝ)) : ℂ) *
          eC ((h : ℝ) * x)) * eC (-(h : ℝ) * y) := by
      ext y
      have h1 : (h : ℝ) * (x - y) = (h : ℝ) * x + (-(h : ℝ) * y) := by ring
      rw [h1, eC_add]; ring
    rw [hsep, intervalIntegral.integral_const_mul]
    ring
  · intro h _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_eC.comp (continuous_const.mul (continuous_const.sub continuous_id)))

/-- Elementary induction-on-`k` Fubini/monotonicity engine for linear combinations of product
functions on `[0, 1]^k`, using only 1D `intervalIntegral`. -/
lemma iterInt_prod_sum_le {k : ℕ} {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (w₁ : ι₁ → ℝ) (φ₁ : ι₁ → Fin k → ℝ → ℝ)
    (w₂ : ι₂ → ℝ) (φ₂ : ι₂ → Fin k → ℝ → ℝ)
    (h₁ : ∀ i ∈ S₁, ∀ j, IntervalIntegrable (φ₁ i j) volume 0 1)
    (h₂ : ∀ i ∈ S₂, ∀ j, IntervalIntegrable (φ₂ i j) volume 0 1)
    (hle : ∀ u : Fin k → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) →
      ∑ i ∈ S₁, w₁ i * ∏ j, φ₁ i j (u j) ≤ ∑ i ∈ S₂, w₂ i * ∏ j, φ₂ i j (u j)) :
    ∑ i ∈ S₁, w₁ i * ∏ j, ∫ t in (0 : ℝ)..1, φ₁ i j t ≤
      ∑ i ∈ S₂, w₂ i * ∏ j, ∫ t in (0 : ℝ)..1, φ₂ i j t := by
  induction k generalizing w₁ w₂ with
  | zero =>
    simpa using hle Fin.elim0 (fun j => Fin.elim0 j)
  | succ k ih =>
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∑ i ∈ S₁, (w₁ i * ∏ j : Fin k, ∫ s in (0 : ℝ)..1, φ₁ i j.succ s) * φ₁ i 0 t ≤
        ∑ i ∈ S₂, (w₂ i * ∏ j : Fin k, ∫ s in (0 : ℝ)..1, φ₂ i j.succ s) * φ₂ i 0 t := by
      intro t ht
      have hstep := ih (fun i => w₁ i * φ₁ i 0 t) (fun i j => φ₁ i j.succ)
        (fun i => w₂ i * φ₂ i 0 t) (fun i j => φ₂ i j.succ)
        (fun i hi j => h₁ i hi j.succ) (fun i hi j => h₂ i hi j.succ)
        (fun v hv => by
          have h0 := hle (Fin.cons t v) (Fin.cases ht hv)
          simpa [Fin.prod_univ_succ, mul_assoc] using h0)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hstep
    have hint1 : IntervalIntegrable (fun t =>
        ∑ i ∈ S₁, (w₁ i * ∏ j : Fin k, ∫ s in (0 : ℝ)..1, φ₁ i j.succ s) * φ₁ i 0 t)
        volume 0 1 :=
      intervalIntegrable_finset_sum S₁ _ (fun i hi => (h₁ i hi 0).const_mul _)
    have hint2 : IntervalIntegrable (fun t =>
        ∑ i ∈ S₂, (w₂ i * ∏ j : Fin k, ∫ s in (0 : ℝ)..1, φ₂ i j.succ s) * φ₂ i 0 t)
        volume 0 1 :=
      intervalIntegrable_finset_sum S₂ _ (fun i hi => (h₂ i hi 0).const_mul _)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hpt
    rw [integral_finset_sum_interval S₁ _ (fun i hi => (h₁ i hi 0).const_mul _),
        integral_finset_sum_interval S₂ _ (fun i hi => (h₂ i hi 0).const_mul _)] at hmono
    simp_rw [intervalIntegral.integral_const_mul] at hmono
    simpa [Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm] using hmono

/-- Signed torus-box discrepancy of `x : Fin N → Fin k → ℝ` on `∏ j, inArc (·) (a j) (L j)`. -/
noncomputable def boxSignedErr {N k : ℕ} (x : Fin N → Fin k → ℝ)
    (a L : Fin k → ℝ) : ℝ :=
  (((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ)) -
    ∏ j, L j

/-- `k`-dimensional torus-box discrepancy `D_N^{(k)}(x)`. -/
noncomputable def boxDiscrepancy {N k : ℕ} (x : Fin N → Fin k → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ (a L : Fin k → ℝ), (∀ j, 0 ≤ L j ∧ L j ≤ 1) ∧ d = |boxSignedErr x a L|}

/-- 1D interval discrepancy `D_N(x) = sup_{0 ≤ a ≤ b ≤ 1} |#{n : {x_n} ∈ [a, b)}/N - (b - a)|`. -/
noncomputable def discrepancy1D {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    d = |(((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) /
      (N : ℝ)) - (b - a)|}

/-- 1D Weyl exponential average `W_h(x) = (1/N) ∑_{n<N} e(h x_n)`. -/
noncomputable def weylAvg1D {N : ℕ} (x : Fin N → ℝ) (h : ℤ) : ℂ :=
  (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ n : Fin N, eC ((h : ℝ) * x n)

/-- `k`-D Weyl exponential average `W_h(x) = (1/N) ∑_{n<N} e(∑_j h_j x_n(j))`. -/
noncomputable def weylAvgKD {N k : ℕ} (x : Fin N → Fin k → ℝ) (h : Fin k → ℤ) : ℂ :=
  (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ n : Fin N, eC (∑ j : Fin k, (h j : ℝ) * x n j)

/-- Hyperbolic weight `r(h) = ∏_j max(1, |h_j|)`. -/
def hypWeight {k : ℕ} (h : Fin k → ℤ) : ℝ :=
  ∏ j : Fin k, (max 1 (h j).natAbs : ℝ)

lemma hypWeight_pos {k : ℕ} (h : Fin k → ℤ) : 0 < hypWeight h := by
  unfold hypWeight
  apply Finset.prod_pos
  intro j _
  have : 1 ≤ max 1 (h j).natAbs := le_max_left 1 _
  exact_mod_cast this

lemma boxSignedErr_abs_le_one {N k : ℕ} (hN : 1 ≤ N) (x : Fin N → Fin k → ℝ)
    (a L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1) :
    |boxSignedErr x a L| ≤ 1 := by
  unfold boxSignedErr
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard : (Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card ≤ N := by
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Fintype.card_fin N
  have h1 : 0 ≤ ((Finset.univ.filter (fun n : Fin N =>
      ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ) := by positivity
  have h2 : ((Finset.univ.filter (fun n : Fin N =>
      ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hcard
  have h3 : 0 ≤ ∏ j, L j := Finset.prod_nonneg (fun j _ => (hL j).1)
  have h4 : ∏ j, L j ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ (fun j _ => (hL j).1) (fun j _ => (hL j).2)
  rw [abs_le]
  constructor <;> linarith

lemma boxDiscrepancy_nonneg {N k : ℕ} (x : Fin N → Fin k → ℝ) :
    0 ≤ boxDiscrepancy x := by
  unfold boxDiscrepancy
  apply Real.sSup_nonneg
  rintro d ⟨_, _, _, rfl⟩
  exact abs_nonneg _

lemma boxDiscrepancy_le_one {N k : ℕ} (hN : 1 ≤ N) (x : Fin N → Fin k → ℝ) :
    boxDiscrepancy x ≤ 1 := by
  unfold boxDiscrepancy
  apply csSup_le
  · exact ⟨|boxSignedErr x (fun _ => 0) (fun _ => 0)|, fun _ => 0, fun _ => 0,
      fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro d ⟨a, L, hL, rfl⟩
    exact boxSignedErr_abs_le_one hN x a L hL

lemma abs_boxSignedErr_le_boxDiscrepancy {N k : ℕ} (hN : 1 ≤ N) (x : Fin N → Fin k → ℝ)
    (a L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1) :
    |boxSignedErr x a L| ≤ boxDiscrepancy x := by
  unfold boxDiscrepancy
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro d ⟨a', L', hL', rfl⟩
    exact boxSignedErr_abs_le_one hN x a' L' hL'
  · exact ⟨a, L, hL, rfl⟩

lemma card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  by_cases hp : p x <;> simp [hp]

lemma discrepancy1D_eq_boxDiscrepancy {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    discrepancy1D x = boxDiscrepancy (fun n (_ : Fin 1) => x n) := by
  have hbdd1 : BddAbove {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      d = |(((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) /
        (N : ℝ)) - (b - a)|} := by
    refine ⟨1, ?_⟩
    rintro d ⟨a, b, ha, hab, hb, rfl⟩
    have h := boxSignedErr_abs_le_one hN (fun n (_ : Fin 1) => x n) (fun _ => a) (fun _ => b - a)
      (fun _ => ⟨by linarith, by linarith⟩)
    unfold boxSignedErr at h
    have hfilt : (Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)) =
        (Finset.univ.filter (fun n : Fin N => ∀ _ : Fin 1, inArc (x n) a (b - a))) := by
      ext n; simp [inArc_iff_Ico ha hab hb]
    rw [hfilt]
    simpa [Fin.prod_univ_one] using h
  apply le_antisymm
  · apply csSup_le
    · refine ⟨|(((Finset.univ.filter (fun n : Fin N => (0 : ℝ) ≤ Int.fract (x n) ∧ Int.fract (x n) < 0)).card : ℝ) /
        (N : ℝ)) - (0 - 0)|, 0, 0, le_rfl, le_rfl, zero_le_one, rfl⟩
    · rintro d ⟨a, b, ha, hab, hb, rfl⟩
      have h := abs_boxSignedErr_le_boxDiscrepancy hN (fun n (_ : Fin 1) => x n)
        (fun _ => a) (fun _ => b - a) (fun _ => ⟨by linarith, by linarith⟩)
      unfold boxSignedErr at h
      have hfilt : (Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)) =
          (Finset.univ.filter (fun n : Fin N => ∀ _ : Fin 1, inArc (x n) a (b - a))) := by
        ext n; simp [inArc_iff_Ico ha hab hb]
      rw [hfilt]
      simpa [Fin.prod_univ_one] using h
  · apply csSup_le
    · exact ⟨|boxSignedErr (fun n (_ : Fin 1) => x n) (fun _ => 0) (fun _ => 0)|,
        fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
    · rintro d ⟨a, L, hL, rfl⟩
      set a0 := Int.fract (a 0)
      set L0 := L 0
      have ha0_0 : 0 ≤ a0 := Int.fract_nonneg _
      have ha0_1 : a0 < 1 := Int.fract_lt_one _
      have hL0 : 0 ≤ L0 ∧ L0 ≤ 1 := hL 0
      have harc_shift : ∀ n : Fin N, inArc (x n) (a 0) L0 ↔ inArc (x n) a0 L0 := by
        intro n
        unfold inArc
        have h : x n - a 0 = (x n - a0) + ((-⌊a 0⌋ : ℤ) : ℝ) := by
          simp only [a0, Int.fract]; push_cast; ring
        rw [h, Int.fract_add_intCast]
      have hfilt_eq : Finset.univ.filter (fun n : Fin N => ∀ j : Fin 1, inArc (x n) (a j) (L j)) =
          Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one]
        exact harc_shift n
      have hserr : boxSignedErr (fun n (_ : Fin 1) => x n) a L =
          (((Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0)).card : ℝ) / (N : ℝ)) - L0 := by
        unfold boxSignedErr
        rw [hfilt_eq, Fin.prod_univ_one]
      rw [hserr]
      by_cases hwrap : a0 + L0 ≤ 1
      · apply le_csSup hbdd1
        refine ⟨a0, a0 + L0, ha0_0, by linarith, hwrap, ?_⟩
        rw [add_sub_cancel_left]
        have hf : Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0) =
            Finset.univ.filter (fun n : Fin N => a0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a0 + L0) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h := inArc_iff_Ico (x := x n) ha0_0 (by linarith : a0 ≤ a0 + L0) hwrap
          rwa [add_sub_cancel_left] at h
        rw [hf]
      · push Not at hwrap
        set c := a0 + L0 - 1
        have hc0 : 0 ≤ c := by linarith
        have hca : c ≤ a0 := by linarith
        have hcomp : ∀ n : Fin N, ¬ inArc (x n) a0 L0 ↔ c ≤ Int.fract (x n) ∧ Int.fract (x n) < a0 := by
          intro n
          rw [not_inArc_iff (x n) a0 hL0.1 hL0.2]
          have h1 : inArc (x n) (a0 + L0) (1 - L0) ↔ inArc (x n) c (a0 - c) := by
            unfold inArc
            have h2 : x n - (a0 + L0) = (x n - c) + ((-1 : ℤ) : ℝ) := by
              simp only [c]; push_cast; ring
            have h3 : 1 - L0 = a0 - c := by simp only [c]; ring
            rw [h2, Int.fract_add_intCast, h3]
          rw [h1, inArc_iff_Ico hc0 hca ha0_1.le]
        have hcard_sum :
            (Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0)).card +
            (Finset.univ.filter (fun n : Fin N => c ≤ Int.fract (x n) ∧ Int.fract (x n) < a0)).card = N := by
          have h2 : (Finset.univ.filter (fun n : Fin N => c ≤ Int.fract (x n) ∧ Int.fract (x n) < a0)) =
              (Finset.univ.filter (fun n : Fin N => ¬ inArc (x n) a0 L0)) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hcomp n).symm
          rw [h2, card_filter_add_card_filter_not', Finset.card_univ, Fintype.card_fin]
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hneg : (((Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0)).card : ℝ) / (N : ℝ)) - L0 =
            -((((Finset.univ.filter (fun n : Fin N => c ≤ Int.fract (x n) ∧ Int.fract (x n) < a0)).card : ℝ) /
              (N : ℝ)) - (a0 - c)) := by
          have hcsR : ((Finset.univ.filter (fun n : Fin N => inArc (x n) a0 L0)).card : ℝ) +
              ((Finset.univ.filter (fun n : Fin N => c ≤ Int.fract (x n) ∧ Int.fract (x n) < a0)).card : ℝ) =
              (N : ℝ) := by exact_mod_cast hcard_sum
          field_simp [hNpos.ne']
          simp only [c]
          linarith
        rw [hneg, abs_neg]
        apply le_csSup hbdd1
        exact ⟨c, a0, hc0, hca, ha0_1.le, rfl⟩

lemma eC_fin_sum {k : ℕ} (f : Fin k → ℝ) :
    ∏ j : Fin k, eC (f j) = eC (∑ j : Fin k, f j) := by
  induction k with
  | zero => simp [eC_zero]
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, eC_add, ih]

/-- Fourier upper bound for the `k`-D Jackson-smoothed box discrepancy. -/
lemma jackson_smoothed_box_fourier_le {N k : ℕ} (hN : 1 ≤ N) (M : ℕ) (hM : 1 ≤ M)
    (x : Fin N → Fin k → ℝ) (a L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1) :
    |((1 / (N : ℝ)) * ∑ n : Fin N, ∏ j : Fin k, ∫ y in (a j)..(a j + L j), jacksonKernel M (x n j - y)) -
      ∏ j : Fin k, L j| ≤
      ∑ h ∈ (Fintype.piFinset (fun _ : Fin k =>
          Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)))).erase 0,
        (∏ j : Fin k, if h j = 0 then (1 : ℝ) else 1 / (Real.pi * |(h j : ℝ)|)) * ‖weylAvgKD x h‖ := by
  set I := Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ))
  set B := Fintype.piFinset (fun _ : Fin k => I)
  set c : Fin k → ℤ → ℂ := fun j m =>
    (((jacksonCoeff M m : ℝ) / (jacksonCoeff M 0 : ℝ)) : ℂ) *
      (∫ y in (a j)..(a j + L j), eC (-(m : ℝ) * y))
  have hc0 : ∀ j, c j 0 = ((L j : ℝ) : ℂ) := by
    intro j
    simp only [c, Int.cast_zero, neg_zero, zero_mul, eC_zero, intervalIntegral.integral_const,
      add_sub_cancel_left]
    have hpos : ((jacksonCoeff M 0 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by exact_mod_cast (jacksonCoeff_zero_pos M hM).ne')
    rw [div_self hpos, one_mul, Complex.real_smul, mul_one]
  have hcm : ∀ j m, m ≠ 0 → ‖c j m‖ ≤ 1 / (Real.pi * |(m : ℝ)|) := by
    intro j m hm
    simp only [c, norm_mul]
    have hcoeff_le : (jacksonCoeff M m : ℝ) / (jacksonCoeff M 0 : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast jacksonCoeff_zero_pos M hM)]
      exact_mod_cast jacksonCoeff_le_zero M m
    have hcn : ‖(((jacksonCoeff M m : ℝ) : ℂ) / ((jacksonCoeff M 0 : ℝ) : ℂ))‖ =
        (jacksonCoeff M m : ℝ) / (jacksonCoeff M 0 : ℝ) := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hcn]
    calc ((jacksonCoeff M m : ℝ) / (jacksonCoeff M 0 : ℝ)) *
            ‖∫ y in (a j)..(a j + L j), eC (-(m : ℝ) * y)‖
        ≤ 1 * (1 / (Real.pi * |(m : ℝ)|)) :=
          mul_le_mul hcoeff_le (norm_integral_eC_neg_int_mul_le m hm _ _) (norm_nonneg _) zero_le_one
      _ = 1 / (Real.pi * |(m : ℝ)|) := one_mul _
  have hCeq : (((((1 / (N : ℝ)) * ∑ n : Fin N,
      ∏ j : Fin k, ∫ y in (a j)..(a j + L j), jacksonKernel M (x n j - y)) -
      ∏ j : Fin k, L j) : ℝ) : ℂ) =
      ∑ h ∈ B.erase 0, (∏ j : Fin k, c j (h j)) * weylAvgKD x h := by
    have hprod_expand : ∀ n : Fin N,
        ((∏ j : Fin k, ∫ y in (a j)..(a j + L j), jacksonKernel M (x n j - y) : ℝ) : ℂ) =
        ∑ h ∈ B, (∏ j : Fin k, c j (h j)) * eC (∑ j : Fin k, (h j : ℝ) * x n j) := by
      intro n
      rw [Complex.ofReal_prod]
      simp_rw [integral_jackson_arc_fourier M]
      change ∏ j ∈ (Finset.univ : Finset (Fin k)), ∑ m ∈ I, c j m * eC ((m : ℝ) * x n j) = _
      rw [Finset.prod_univ_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.prod_mul_distrib, eC_fin_sum]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod]
    simp_rw [hprod_expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hzero_mem : (0 : Fin k → ℤ) ∈ B := by
      rw [Fintype.mem_piFinset]
      intro _; rw [Pi.zero_apply, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase B _ hzero_mem]
    have hzero_term : ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ n : Fin N, (∏ j : Fin k, c j ((0 : Fin k → ℤ) j)) *
          eC (∑ j : Fin k, (((0 : Fin k → ℤ) j : ℤ) : ℝ) * x n j) =
        ∏ j : Fin k, ((L j : ℝ) : ℂ) := by
      have hterm0 : ∀ n : Fin N,
          (∏ j : Fin k, c j ((0 : Fin k → ℤ) j)) *
            eC (∑ j : Fin k, (((0 : Fin k → ℤ) j : ℤ) : ℝ) * x n j) =
          ∏ j : Fin k, ((L j : ℝ) : ℂ) := by
        intro n
        change (∏ j : Fin k, c j 0) * eC (∑ j : Fin k, ((0 : ℤ) : ℝ) * x n j) = _
        simp [hc0, eC_zero]
      simp_rw [hterm0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      push_cast
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    rw [hzero_term, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro h _
    unfold weylAvgKD
    rw [← Finset.mul_sum]
    ring
  have hnorm_eq : |((1 / (N : ℝ)) * ∑ n : Fin N,
      ∏ j : Fin k, ∫ y in (a j)..(a j + L j), jacksonKernel M (x n j - y)) - ∏ j : Fin k, L j| =
      ‖((((1 / (N : ℝ)) * ∑ n : Fin N,
      ∏ j : Fin k, ∫ y in (a j)..(a j + L j), jacksonKernel M (x n j - y)) - ∏ j : Fin k, L j : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hCeq]
  calc ‖∑ h ∈ B.erase 0, (∏ j : Fin k, c j (h j)) * weylAvgKD x h‖
      ≤ ∑ h ∈ B.erase 0, ‖(∏ j : Fin k, c j (h j)) * weylAvgKD x h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ B.erase 0,
          (∏ j : Fin k, if h j = 0 then (1 : ℝ) else 1 / (Real.pi * |(h j : ℝ)|)) *
            ‖weylAvgKD x h‖ := by
        apply Finset.sum_le_sum
        intro h _
        rw [norm_mul, norm_prod]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
        intro j _
        by_cases hj : h j = 0
        · simp only [hj, ↓reduceIte, hc0 j, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hL j).1]
          exact (hL j).2
        · simp only [hj, ↓reduceIte]
          exact hcm j (h j) hj

/-- Helper: positive-error bootstrap step for `erdos_turan_koksma`. -/
lemma erdos_turan_koksma_pos_step {N k M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : Fin N → Fin k → ℝ) {δ S_H : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hpk : (11 / 12 : ℝ) ≤ (∫ u in (0 : ℝ)..1,
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) ^ k)
    (hS : ∀ (a' L' : Fin k → ℝ), (∀ j, 0 ≤ L' j ∧ L' j ≤ 1) →
      |((1 / (N : ℝ)) * ∑ n : Fin N, ∏ j : Fin k, ∫ y in (a' j)..(a' j + L' j), jacksonKernel M (x n j - y)) -
        ∏ j : Fin k, L' j| ≤ S_H)
    (a L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1)
    (hpos : 2 * (k : ℝ) * δ < boxSignedErr x a L) :
    boxSignedErr x a L ≤ (1 / 6 : ℝ) * boxDiscrepancy x + 2 * (k : ℝ) * δ + S_H := by
  set D := boxDiscrepancy x
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hD0 : 0 ≤ D := boxDiscrepancy_nonneg x
  set a' : Fin k → ℝ := fun j => a j - δ
  set L' : Fin k → ℝ := fun j => min 1 (L j + 2 * δ)
  have hL' : ∀ j, 0 ≤ L' j ∧ L' j ≤ 1 := fun j =>
    ⟨le_min zero_le_one (by linarith [(hL j).1]), min_le_left _ _⟩
  have hvol_diff : ∏ j, L' j - ∏ j, L j ≤ 2 * (k : ℝ) * δ := by
    calc ∏ j, L' j - ∏ j, L j
        ≤ ∑ j : Fin k, (L' j - L j) :=
          prod_sub_prod_le_sum (fun j => (hL j).1)
            (fun j => le_min (hL j).2 (by linarith)) (fun j => (hL' j).2)
      _ ≤ ∑ _j : Fin k, (2 * δ) :=
          Finset.sum_le_sum (fun j _ => by linarith [min_le_right 1 (L j + 2 * δ)])
      _ = 2 * (k : ℝ) * δ := by simp; ring
  set Cpos := boxSignedErr x a L - 2 * (k : ℝ) * δ + D
  have hCpos : 0 ≤ Cpos := by linarith
  have hpt : ∀ u : Fin k → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) →
      Cpos * (∏ j : Fin k, jacksonKernel M (u j) *
          (if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0)) +
        (-D) * (∏ j : Fin k, jacksonKernel M (u j)) ≤
      (∑ n : Fin N, (1 / (N : ℝ)) *
          ∏ j : Fin k, jacksonKernel M (u j) *
            (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0)) +
        (-(∏ j, L' j)) * (∏ j : Fin k, jacksonKernel M (u j)) := by
    intro u hu
    have hJnn : 0 ≤ ∏ j : Fin k, jacksonKernel M (u j) :=
      Finset.prod_nonneg (fun j _ => jacksonKernel_nonneg M (u j))
    have hfac_good : ∏ j : Fin k, jacksonKernel M (u j) *
        (if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) =
        (∏ j : Fin k, jacksonKernel M (u j)) *
        (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) :=
      Finset.prod_mul_distrib
    have hfac_arc : ∀ n : Fin N,
        ∏ j : Fin k, jacksonKernel M (u j) *
          (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
        (∏ j : Fin k, jacksonKernel M (u j)) *
        (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) := by
      intro n
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases hall : ∀ j, inArc (x n j - u j) (a' j) (L' j)
      · have h1 : (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h => absurd hall h)
        rw [h1]
        exact Finset.prod_eq_one (fun j _ => ite_eq_left_iff.mpr (fun h => absurd (hall j) h))
      · have h0 : (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hall)
        rw [h0]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h => absurd h hj₀))
    have hsum_arc : ∑ n : Fin N, (1 / (N : ℝ)) *
        ∏ j : Fin k, jacksonKernel M (u j) *
          (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
        (∏ j : Fin k, jacksonKernel M (u j)) *
        (((Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) := by
      simp_rw [hfac_arc]
      rw [← Finset.mul_sum]
      have h2 : ∑ n : Fin N, (∏ j : Fin k, jacksonKernel M (u j)) *
          (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
          (∏ j : Fin k, jacksonKernel M (u j)) *
          ((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
      rw [h2]; ring
    rw [hfac_good, hsum_arc]
    have hfilt_shift : Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a' j + u j) (L' j)) =
        Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j - u j) (a' j) (L' j)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply forall_congr'; intro j; unfold inArc; rw [sub_sub, add_comm (a' j) (u j)]
    have hshift_err : boxSignedErr x (fun j => a' j + u j) L' =
        (((Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) - ∏ j, L' j := by
      unfold boxSignedErr; rw [hfilt_shift]
    have hge_negD : -D ≤ boxSignedErr x (fun j => a' j + u j) L' := by
      have h := abs_boxSignedErr_le_boxDiscrepancy hN x (fun j => a' j + u j) L' hL'
      linarith [(abs_le.mp h).1]
    by_cases hgood : ∀ j, u j ≤ δ ∨ 1 - δ ≤ u j
    · have hprod1 : (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one (fun j _ => by simp only [hgood j, ↓reduceIte])
      rw [hprod1, mul_one]
      have hcard_ge : (Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card ≤
          (Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j - u j) (a' j) (L' j))).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
        intro j
        exact inArc_expand_shift_unit (hu j).1 (hu j).2 (hgood j) (hn j)
      have hdiv : ((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ) ≤
          ((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) hNpos.le
      have hmono_err : boxSignedErr x a L - 2 * (k : ℝ) * δ ≤
          (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) - ∏ j, L' j := by
        have hdef : boxSignedErr x a L =
            (((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ)) -
              ∏ j, L j := rfl
        linarith
      have hrew : Cpos * (∏ j : Fin k, jacksonKernel M (u j)) +
          (-D) * (∏ j : Fin k, jacksonKernel M (u j)) =
          (∏ j : Fin k, jacksonKernel M (u j)) * (boxSignedErr x a L - 2 * (k : ℝ) * δ) := by
        simp only [Cpos]; ring
      rw [hrew]
      have hrhs : (∏ j : Fin k, jacksonKernel M (u j)) *
          (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) +
          -(∏ j, L' j) * (∏ j : Fin k, jacksonKernel M (u j)) =
          (∏ j : Fin k, jacksonKernel M (u j)) *
          ((((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) - ∏ j, L' j) := by
        ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hmono_err hJnn
    · push Not at hgood
      rcases hgood with ⟨j₀, hj₀⟩
      have hprod0 : (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_le.mpr hj₀.1, not_le.mpr hj₀.2])
      rw [hprod0, mul_zero, mul_zero, zero_add]
      have hrhs : (∏ j : Fin k, jacksonKernel M (u j)) *
          (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) +
          -(∏ j, L' j) * (∏ j : Fin k, jacksonKernel M (u j)) =
          (∏ j : Fin k, jacksonKernel M (u j)) * boxSignedErr x (fun j => a' j + u j) L' := by
        rw [hshift_err]; ring
      rw [hrhs]
      calc (-D) * (∏ j : Fin k, jacksonKernel M (u j))
          = (∏ j : Fin k, jacksonKernel M (u j)) * (-D) := mul_comm _ _
        _ ≤ (∏ j : Fin k, jacksonKernel M (u j)) * boxSignedErr x (fun j => a' j + u j) L' :=
            mul_le_mul_of_nonneg_left hge_negD hJnn
  have hint := iterInt_prod_sum_le (k := k)
    (S₁ := (Finset.univ : Finset (Fin 2)))
    (S₂ := (Finset.univ : Finset (Option (Fin N))))
    (w₁ := fun i => if i = 0 then Cpos else -D)
    (φ₁ := fun i _ t => if i = 0 then
      jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0) else jacksonKernel M t)
    (w₂ := fun o => match o with | none => -(∏ j, L' j) | some _ => 1 / (N : ℝ))
    (φ₂ := fun o j t => match o with
      | none => jacksonKernel M t
      | some n => jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0))
    (fun i _ _ => by
      fin_cases i
      · exact intervalIntegrable_jackson_good M hδ0.le hδ1
      · exact (continuous_jacksonKernel M).intervalIntegrable 0 1)
    (fun o _ j => by
      cases o with
      | none => exact (continuous_jacksonKernel M).intervalIntegrable 0 1
      | some n => exact intervalIntegrable_jackson_inArc M (x n j) (a' j) (L' j) (hL' j).1 (hL' j).2)
    (fun u hu => by
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, Fintype.sum_option]
      linarith [hpt u hu])
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, Fintype.sum_option, integral_jacksonKernel_eq_one M hM,
    Finset.prod_const_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_pow] at hint
  have hrhs_eq : ∑ n : Fin N, (1 / (N : ℝ)) *
      ∏ j : Fin k, ∫ t in (0 : ℝ)..1,
        jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0) =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        ∏ j : Fin k, ∫ y in (a' j)..(a' j + L' j), jacksonKernel M (x n j - y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply congrArg ((1 / (N : ℝ)) * ·)
    apply Finset.prod_congr rfl; intro j _
    exact integral_jackson_inArc M (x n j) (a' j) (L' j) (hL' j).1 (hL' j).2
  have hupper : -(∏ j, L' j) + ∑ n : Fin N, (1 / (N : ℝ)) *
      ∏ j : Fin k, ∫ t in (0 : ℝ)..1,
        jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0) ≤ S_H := by
    rw [hrhs_eq]
    have h1 := (abs_le.mp (hS a' L' hL')).2
    linarith only [h1]
  have hlower : Cpos * (11 / 12 : ℝ) + (-D) ≤
      Cpos * (∫ t in (0 : ℝ)..1, jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0)) ^ k + (-D) := by
    have hmul : Cpos * (11 / 12 : ℝ) ≤
        Cpos * (∫ t in (0 : ℝ)..1, jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0)) ^ k :=
      mul_le_mul_of_nonneg_left hpk hCpos
    linarith only [hmul]
  have hleD : boxSignedErr x a L ≤ D := by
    have h := abs_boxSignedErr_le_boxDiscrepancy hN x a L hL
    exact (le_abs_self _).trans h
  have hcomb : Cpos * (11 / 12 : ℝ) - D ≤ S_H := by linarith only [hint, hupper, hlower]
  have hCdef : Cpos = boxSignedErr x a L - 2 * (k : ℝ) * δ + D := rfl
  have hkδ : 0 ≤ 2 * (k : ℝ) * δ := by positivity
  linarith only [hcomb, hCdef, hleD, hkδ]

/-- Helper: negative-error bootstrap step for `erdos_turan_koksma`. -/
lemma erdos_turan_koksma_neg_step {N k M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : Fin N → Fin k → ℝ) {δ S_H : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hpk : (11 / 12 : ℝ) ≤ (∫ u in (0 : ℝ)..1,
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)) ^ k)
    (hS : ∀ (a' L' : Fin k → ℝ), (∀ j, 0 ≤ L' j ∧ L' j ≤ 1) →
      |((1 / (N : ℝ)) * ∑ n : Fin N, ∏ j : Fin k, ∫ y in (a' j)..(a' j + L' j), jacksonKernel M (x n j - y)) -
        ∏ j : Fin k, L' j| ≤ S_H)
    (a L : Fin k → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1)
    (hneg : 2 * (k : ℝ) * δ < -boxSignedErr x a L) :
    -boxSignedErr x a L ≤ (1 / 6 : ℝ) * boxDiscrepancy x + 2 * (k : ℝ) * δ + S_H := by
  set D := boxDiscrepancy x
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hD0 : 0 ≤ D := boxDiscrepancy_nonneg x
  set a' : Fin k → ℝ := fun j => a j + δ
  set L' : Fin k → ℝ := fun j => max 0 (L j - 2 * δ)
  have hL' : ∀ j, 0 ≤ L' j ∧ L' j ≤ 1 := fun j =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hL j).2])⟩
  have hvol_diff : ∏ j, L j - ∏ j, L' j ≤ 2 * (k : ℝ) * δ := by
    calc ∏ j, L j - ∏ j, L' j
        ≤ ∑ j : Fin k, (L j - L' j) :=
          prod_sub_prod_le_sum (fun j => (hL' j).1)
            (fun j => max_le (hL j).1 (by linarith)) (fun j => (hL j).2)
      _ ≤ ∑ _j : Fin k, (2 * δ) :=
          Finset.sum_le_sum (fun j _ => by linarith [le_max_right (0 : ℝ) (L j - 2 * δ)])
      _ = 2 * (k : ℝ) * δ := by simp; ring
  set Cneg := (-boxSignedErr x a L) - 2 * (k : ℝ) * δ + D
  have hCneg : 0 ≤ Cneg := by linarith
  have hpt : ∀ u : Fin k → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) →
      Cneg * (∏ j : Fin k, jacksonKernel M (u j) *
          (if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0)) +
        (-D) * (∏ j : Fin k, jacksonKernel M (u j)) ≤
      (∏ j, L' j) * (∏ j : Fin k, jacksonKernel M (u j)) +
        ∑ n : Fin N, (-(1 / (N : ℝ))) *
          ∏ j : Fin k, jacksonKernel M (u j) *
            (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) := by
    intro u hu
    have hJnn : 0 ≤ ∏ j : Fin k, jacksonKernel M (u j) :=
      Finset.prod_nonneg (fun j _ => jacksonKernel_nonneg M (u j))
    have hfac_good : ∏ j : Fin k, jacksonKernel M (u j) *
        (if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) =
        (∏ j : Fin k, jacksonKernel M (u j)) *
        (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) :=
      Finset.prod_mul_distrib
    have hfac_arc : ∀ n : Fin N,
        ∏ j : Fin k, jacksonKernel M (u j) *
          (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
        (∏ j : Fin k, jacksonKernel M (u j)) *
        (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) := by
      intro n
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases hall : ∀ j, inArc (x n j - u j) (a' j) (L' j)
      · have h1 : (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h => absurd hall h)
        rw [h1]
        exact Finset.prod_eq_one (fun j _ => ite_eq_left_iff.mpr (fun h => absurd (hall j) h))
      · have h0 : (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hall)
        rw [h0]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h => absurd h hj₀))
    have hsum_arc : ∑ n : Fin N, (-(1 / (N : ℝ))) *
        ∏ j : Fin k, jacksonKernel M (u j) *
          (if inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
        -(∏ j : Fin k, jacksonKernel M (u j)) *
        (((Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) := by
      simp_rw [hfac_arc]
      rw [← Finset.mul_sum]
      have h2 : ∑ n : Fin N, (∏ j : Fin k, jacksonKernel M (u j)) *
          (if ∀ j, inArc (x n j - u j) (a' j) (L' j) then (1 : ℝ) else 0) =
          (∏ j : Fin k, jacksonKernel M (u j)) *
          ((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
      rw [h2]; ring
    rw [hfac_good, hsum_arc]
    have hfilt_shift : Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a' j + u j) (L' j)) =
        Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j - u j) (a' j) (L' j)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply forall_congr'; intro j; unfold inArc; rw [sub_sub, add_comm (a' j) (u j)]
    have hshift_err : -boxSignedErr x (fun j => a' j + u j) L' =
        ∏ j, L' j - (((Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) := by
      unfold boxSignedErr; rw [hfilt_shift, neg_sub]
    have hge_negD : -D ≤ -boxSignedErr x (fun j => a' j + u j) L' := by
      have h := abs_boxSignedErr_le_boxDiscrepancy hN x (fun j => a' j + u j) L' hL'
      linarith [(abs_le.mp h).2]
    by_cases hgood : ∀ j, u j ≤ δ ∨ 1 - δ ≤ u j
    · have hprod1 : (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one (fun j _ => by simp only [hgood j, ↓reduceIte])
      rw [hprod1, mul_one]
      have hcard_le : (Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card ≤
          (Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
        intro j
        exact inArc_shrink_shift_unit (hL j).2 (hu j).1 (hu j).2 (hgood j) (hn j)
      have hdiv : ((Finset.univ.filter (fun n : Fin N =>
          ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ) ≤
          ((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hNpos.le
      have hmono_err : (-boxSignedErr x a L) - 2 * (k : ℝ) * δ ≤
          ∏ j, L' j - (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) := by
        have hdef : boxSignedErr x a L =
            (((Finset.univ.filter (fun n : Fin N => ∀ j, inArc (x n j) (a j) (L j))).card : ℝ) / (N : ℝ)) -
              ∏ j, L j := rfl
        linarith
      have hrew : Cneg * (∏ j : Fin k, jacksonKernel M (u j)) +
          (-D) * (∏ j : Fin k, jacksonKernel M (u j)) =
          (∏ j : Fin k, jacksonKernel M (u j)) * ((-boxSignedErr x a L) - 2 * (k : ℝ) * δ) := by
        simp only [Cneg]; ring
      rw [hrew]
      have hrhs : (∏ j, L' j) * (∏ j : Fin k, jacksonKernel M (u j)) +
          -(∏ j : Fin k, jacksonKernel M (u j)) *
          (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) =
          (∏ j : Fin k, jacksonKernel M (u j)) *
          (∏ j, L' j - (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ))) := by
        ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hmono_err hJnn
    · push Not at hgood
      rcases hgood with ⟨j₀, hj₀⟩
      have hprod0 : (∏ j : Fin k, if u j ≤ δ ∨ 1 - δ ≤ u j then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_le.mpr hj₀.1, not_le.mpr hj₀.2])
      rw [hprod0, mul_zero, mul_zero, zero_add]
      have hrhs : (∏ j, L' j) * (∏ j : Fin k, jacksonKernel M (u j)) +
          -(∏ j : Fin k, jacksonKernel M (u j)) *
          (((Finset.univ.filter (fun n : Fin N =>
            ∀ j, inArc (x n j - u j) (a' j) (L' j))).card : ℝ) / (N : ℝ)) =
          (∏ j : Fin k, jacksonKernel M (u j)) * (-boxSignedErr x (fun j => a' j + u j) L') := by
        rw [hshift_err]; ring
      rw [hrhs]
      calc (-D) * (∏ j : Fin k, jacksonKernel M (u j))
          = (∏ j : Fin k, jacksonKernel M (u j)) * (-D) := mul_comm _ _
        _ ≤ (∏ j : Fin k, jacksonKernel M (u j)) * (-boxSignedErr x (fun j => a' j + u j) L') :=
            mul_le_mul_of_nonneg_left hge_negD hJnn
  have hint := iterInt_prod_sum_le (k := k)
    (S₁ := (Finset.univ : Finset (Fin 2)))
    (S₂ := (Finset.univ : Finset (Option (Fin N))))
    (w₁ := fun i => if i = 0 then Cneg else -D)
    (φ₁ := fun i _ t => if i = 0 then
      jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0) else jacksonKernel M t)
    (w₂ := fun o => match o with | none => ∏ j, L' j | some _ => -(1 / (N : ℝ)))
    (φ₂ := fun o j t => match o with
      | none => jacksonKernel M t
      | some n => jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0))
    (fun i _ _ => by
      fin_cases i
      · exact intervalIntegrable_jackson_good M hδ0.le hδ1
      · exact (continuous_jacksonKernel M).intervalIntegrable 0 1)
    (fun o _ j => by
      cases o with
      | none => exact (continuous_jacksonKernel M).intervalIntegrable 0 1
      | some n => exact intervalIntegrable_jackson_inArc M (x n j) (a' j) (L' j) (hL' j).1 (hL' j).2)
    (fun u hu => by
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, Fintype.sum_option]
      exact hpt u hu)
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, Fintype.sum_option, integral_jacksonKernel_eq_one M hM,
    Finset.prod_const_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_pow] at hint
  have hrhs_eq : ∑ n : Fin N, (-(1 / (N : ℝ))) *
      ∏ j : Fin k, ∫ t in (0 : ℝ)..1,
        jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0) =
      -((1 / (N : ℝ)) * ∑ n : Fin N,
        ∏ j : Fin k, ∫ y in (a' j)..(a' j + L' j), jacksonKernel M (x n j - y)) := by
    rw [← Finset.mul_sum, neg_mul]
    apply congrArg (fun z : ℝ => -((1 / (N : ℝ)) * z))
    apply Finset.sum_congr rfl; intro n _
    apply Finset.prod_congr rfl; intro j _
    exact integral_jackson_inArc M (x n j) (a' j) (L' j) (hL' j).1 (hL' j).2
  have hupper : (∏ j, L' j) + ∑ n : Fin N, (-(1 / (N : ℝ))) *
      ∏ j : Fin k, ∫ t in (0 : ℝ)..1,
        jacksonKernel M t * (if inArc (x n j - t) (a' j) (L' j) then (1 : ℝ) else 0) ≤ S_H := by
    rw [hrhs_eq]
    have h1 := (abs_le.mp (hS a' L' hL')).1
    linarith only [h1]
  have hlower : Cneg * (11 / 12 : ℝ) + (-D) ≤
      Cneg * (∫ t in (0 : ℝ)..1, jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0)) ^ k + (-D) := by
    have hmul : Cneg * (11 / 12 : ℝ) ≤
        Cneg * (∫ t in (0 : ℝ)..1, jacksonKernel M t * (if t ≤ δ ∨ 1 - δ ≤ t then (1 : ℝ) else 0)) ^ k :=
      mul_le_mul_of_nonneg_left hpk hCneg
    linarith only [hmul]
  have hleD : -boxSignedErr x a L ≤ D := by
    have h := abs_boxSignedErr_le_boxDiscrepancy hN x a L hL
    exact (neg_le_abs _).trans h
  have hcomb : Cneg * (11 / 12 : ℝ) - D ≤ S_H := by linarith only [hint, hupper, hlower]
  have hCdef : Cneg = (-boxSignedErr x a L) - 2 * (k : ℝ) * δ + D := rfl
  have hkδ : 0 ≤ 2 * (k : ℝ) * δ := by positivity
  linarith only [hcomb, hCdef, hleD, hkδ]

/-- **Self-contained `k`-dimensional Erdős–Turán–Koksma–Szüsz inequality.**
Proved completely from first principles via the product Jackson kernel bootstrap. -/
theorem erdos_turan_koksma {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (H : ℕ) (hH : 1 ≤ H)
    (x : Fin N → Fin k → ℝ) :
    boxDiscrepancy x ≤
      5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
        (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin k =>
            Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
          (∏ j : Fin k, if h j = 0 then (1 : ℝ) else 1 / (Real.pi * |(h j : ℝ)|)) *
            ‖weylAvgKD x h‖ := by
  set M := H / 2 + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have h2M_le : 2 * (M - 1) ≤ H := by omega
  have h2M_ge : H + 1 ≤ 2 * M := by omega
  set S_H : ℝ := ∑ h ∈ (Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
    (∏ j : Fin k, if h j = 0 then (1 : ℝ) else 1 / (Real.pi * |(h j : ℝ)|)) * ‖weylAvgKD x h‖
  have hS_nonneg : 0 ≤ S_H := by
    apply Finset.sum_nonneg
    intro h _
    apply mul_nonneg _ (norm_nonneg _)
    apply Finset.prod_nonneg
    intro j _
    split_ifs
    · exact zero_le_one
    · positivity
  have hS_M_le : ∑ h ∈ (Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc (-(2 * ((M - 1 : ℕ) : ℤ))) (2 * ((M - 1 : ℕ) : ℤ)))).erase 0,
      (∏ j : Fin k, if h j = 0 then (1 : ℝ) else 1 / (Real.pi * |(h j : ℝ)|)) * ‖weylAvgKD x h‖ ≤
      S_H := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro h hh
      rw [Finset.mem_erase, Fintype.mem_piFinset] at hh ⊢
      refine ⟨hh.1, fun j => ?_⟩
      have hj := hh.2 j
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro h _ _
      apply mul_nonneg _ (norm_nonneg _)
      apply Finset.prod_nonneg
      intro j _
      split_ifs
      · exact zero_le_one
      · positivity
  by_cases hMsmall : M < 2 * k
  · have hD1 := boxDiscrepancy_le_one hN x
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hHR : (H : ℝ) + 1 ≤ 4 * (k : ℝ) := by
      have : H + 1 ≤ 4 * k := by omega
      exact_mod_cast this
    have h5k : (1 : ℝ) ≤ 5 * (k : ℝ) ^ 2 / ((H : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · push Not at hMsmall
    set D := boxDiscrepancy x
    set δ : ℝ := (k : ℝ) / (M : ℝ)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hδ0 : 0 < δ := div_pos hkpos hMpos
    have hδ1 : δ ≤ 1 / 2 := by
      simp only [δ]
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
      have hR : 2 * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMsmall
      linarith
    set p : ℝ := ∫ u in (0 : ℝ)..1,
      jacksonKernel M u * (if u ≤ δ ∨ 1 - δ ≤ u then (1 : ℝ) else 0)
    have hp_ge : 1 - 1 / (12 * (k : ℝ) ^ 3) ≤ p := by
      have h := integral_jackson_good_ge M hM1 hδ0 hδ1
      have heq : 12 * (M : ℝ) ^ 3 * δ ^ 3 = 12 * (k : ℝ) ^ 3 := by
        simp only [δ]; field_simp
      rwa [heq] at h
    have h12k : 1 / (12 * (k : ℝ) ^ 3) ≤ 1 / 12 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpk_ge : (11 / 12 : ℝ) ≤ p ^ k := by
      have hbern := one_add_mul_le_pow (a := -(1 / (12 * (k : ℝ) ^ 3))) (by linarith) k
      have h1 : 1 - (k : ℝ) * (1 / (12 * (k : ℝ) ^ 3)) ≤ (1 - 1 / (12 * (k : ℝ) ^ 3)) ^ k := by
        simpa [sub_eq_add_neg, mul_neg] using hbern
      have h2 : (1 - 1 / (12 * (k : ℝ) ^ 3)) ^ k ≤ p ^ k :=
        pow_le_pow_left₀ (by linarith) hp_ge k
      have h3 : (k : ℝ) * (1 / (12 * (k : ℝ) ^ 3)) ≤ 1 / 12 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
        have heq : (k : ℝ) * (1 / (12 * (k : ℝ) ^ 3)) = 1 / (12 * (k : ℝ) ^ 2) := by
          field_simp
        rw [heq]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hS_bound : ∀ (a' L' : Fin k → ℝ), (∀ j, 0 ≤ L' j ∧ L' j ≤ 1) →
        |((1 / (N : ℝ)) * ∑ n : Fin N, ∏ j : Fin k, ∫ y in (a' j)..(a' j + L' j), jacksonKernel M (x n j - y)) -
          ∏ j : Fin k, L' j| ≤ S_H :=
      fun a' L' hL' => (jackson_smoothed_box_fourier_le hN M hM1 x a' L' hL').trans hS_M_le
    have hD_le : D ≤ (1 / 6 : ℝ) * D + 2 * (k : ℝ) * δ + S_H := by
      apply csSup_le
      · exact ⟨|boxSignedErr x (fun _ => 0) (fun _ => 0)|,
          fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
      · rintro d ⟨a, L, hL, rfl⟩
        have hD0 : 0 ≤ D := boxDiscrepancy_nonneg x
        by_cases hsmall : |boxSignedErr x a L| ≤ 2 * (k : ℝ) * δ
        · linarith
        · push Not at hsmall
          rcases le_or_gt 0 (boxSignedErr x a L) with hpos | hneg
          · rw [abs_of_nonneg hpos] at hsmall ⊢
            exact erdos_turan_koksma_pos_step hN hM1 x hδ0 hδ1 hpk_ge hS_bound a L hL hsmall
          · rw [abs_of_neg hneg] at hsmall ⊢
            exact erdos_turan_koksma_neg_step hN hM1 x hδ0 hδ1 hpk_ge hS_bound a L hL hsmall
    have h2M_R : (H : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast h2M_ge
    have h12 : (12 / 5 : ℝ) * ((k : ℝ) * δ) ≤ 5 * (k : ℝ) ^ 2 / ((H : ℝ) + 1) := by
      simp only [δ]
      have heq : (12 / 5 : ℝ) * ((k : ℝ) * ((k : ℝ) / (M : ℝ))) = 12 * (k : ℝ) ^ 2 / (5 * (M : ℝ)) := by
        ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Coarser form of `erdos_turan_koksma` using the standard hyperbolic weight `1 / r(h)`. -/
theorem erdos_turan_koksma_hyp {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (H : ℕ) (hH : 1 ≤ H)
    (x : Fin N → Fin k → ℝ) :
    boxDiscrepancy x ≤
      5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
        (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin k =>
            Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
          ‖weylAvgKD x h‖ / hypWeight h := by
  have h := erdos_turan_koksma hN hk H hH x
  refine h.trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro v _
  rw [div_eq_mul_inv, mul_comm (‖weylAvgKD x v‖)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold hypWeight
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod₀
  · intro j _
    split_ifs <;> positivity
  · intro j _
    by_cases hj : v j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hpos : 1 ≤ (v j).natAbs := Int.natAbs_pos.mpr hj
      have hposR : (1 : ℝ) ≤ ((v j).natAbs : ℝ) := by exact_mod_cast hpos
      rw [max_eq_right hposR, one_div]
      have habs : ((v j).natAbs : ℝ) = |(v j : ℝ)| := natAbs_cast_real (v j)
      rw [habs]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have ha_pos : (0 : ℝ) < |(v j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
      exact inv_anti₀ ha_pos (le_mul_of_one_le_left ha_pos.le hpi1)

/-- **Self-contained 1D Erdős–Turán inequality** with explicit constants:
`D_N(x) ≤ 5 / (H + 1) + (12 / (5 π)) ∑_{h=1}^H |W_h(x)| / h`. -/
theorem erdos_turan_1D {N : ℕ} (hN : 1 ≤ N) (H : ℕ) (hH : 1 ≤ H) (x : Fin N → ℝ) :
    discrepancy1D x ≤
      5 / ((H : ℝ) + 1) +
        (12 / (5 * Real.pi)) * ∑ h ∈ Finset.Icc 1 H, ‖weylAvg1D x (h : ℤ)‖ / (h : ℝ) := by
  rw [discrepancy1D_eq_boxDiscrepancy hN x]
  have h := erdos_turan_koksma hN (k := 1) le_rfl H hH (fun n _ => x n)
  simp only [Nat.cast_one, one_pow, mul_one] at h
  refine h.trans ?_
  have hbij : ∑ v ∈ (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
      (∏ j : Fin 1, if v j = 0 then (1 : ℝ) else 1 / (Real.pi * |(v j : ℝ)|)) *
        ‖weylAvgKD (fun n _ => x n) v‖ =
      ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (1 / (Real.pi * |(m : ℝ)|)) * ‖weylAvg1D x m‖ := by
    apply Finset.sum_bij (fun v _ => v 0)
    · intro v hv
      rw [Finset.mem_erase, Fintype.mem_piFinset] at hv
      rw [Finset.mem_erase]
      exact ⟨fun h0 => hv.1 (by ext j; fin_cases j; exact h0), hv.2 0⟩
    · intro v₁ _ v₂ _ heq
      ext j; fin_cases j; exact heq
    · intro m hm
      rw [Finset.mem_erase] at hm
      refine ⟨fun _ => m, ?_, rfl⟩
      rw [Finset.mem_erase, Fintype.mem_piFinset]
      exact ⟨fun h0 => hm.1 (congr_fun h0 0), fun _ => hm.2⟩
    · intro v hv
      rw [Finset.mem_erase] at hv
      have hv0 : v 0 ≠ 0 := fun h0 => hv.1 (by ext j; fin_cases j; exact h0)
      have hprod : (∏ j : Fin 1, if v j = 0 then (1 : ℝ) else 1 / (Real.pi * |(v j : ℝ)|)) =
          1 / (Real.pi * |(v 0 : ℝ)|) := by
        rw [Fin.prod_univ_one]
        simp only [hv0, ↓reduceIte]
      have hW : weylAvgKD (fun n _ => x n) v = weylAvg1D x (v 0) := by
        unfold weylAvgKD weylAvg1D
        apply congrArg ((((1 / (N : ℝ) : ℝ) : ℂ)) * ·)
        apply Finset.sum_congr rfl; intro n _
        exact congrArg eC (Fin.sum_univ_one _)
      rw [hprod, hW]
  have hneg_norm : ∀ m : ℤ, ‖weylAvg1D x (-m)‖ = ‖weylAvg1D x m‖ := by
    intro m
    unfold weylAvg1D
    have hconj : (∑ n : Fin N, eC (((-m : ℤ) : ℝ) * x n)) =
        starRingEnd ℂ (∑ n : Fin N, eC ((m : ℝ) * x n)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [Int.cast_neg, neg_mul, eC_neg]
    rw [norm_mul, norm_mul, hconj, Complex.norm_conj]
  have hsplit : (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 =
      (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hz0, hlo, hhi⟩
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · right; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · left; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨m, ⟨hm1, hmH⟩, rfl⟩ | ⟨m, ⟨hm1, hmH⟩, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)))
      ((Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨m₂, hm₂, heq⟩
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  have hsum_eq : ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
      (1 / (Real.pi * |(m : ℝ)|)) * ‖weylAvg1D x m‖ =
      (2 / Real.pi) * ∑ m ∈ Finset.Icc 1 H, ‖weylAvg1D x (m : ℤ)‖ / (m : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab),
        Finset.sum_image (fun a _ b _ hab => by omega)]
    have hterm : ∀ m ∈ Finset.Icc 1 H,
        (1 / (Real.pi * |((m : ℤ) : ℝ)|)) * ‖weylAvg1D x (m : ℤ)‖ =
        (1 / Real.pi) * (‖weylAvg1D x (m : ℤ)‖ / (m : ℝ)) := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [Int.cast_natCast, abs_of_pos hmpos]; ring
    have hterm_neg : ∀ m ∈ Finset.Icc 1 H,
        (1 / (Real.pi * |((-(m : ℤ) : ℤ) : ℝ)|)) * ‖weylAvg1D x (-(m : ℤ))‖ =
        (1 / Real.pi) * (‖weylAvg1D x (m : ℤ)‖ / (m : ℝ)) := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hmpos, hneg_norm]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm_neg, ← Finset.mul_sum, ← two_mul]
    ring
  rw [hbij, hsum_eq]
  have heq : (6 / 5 : ℝ) * ((2 / Real.pi) * ∑ m ∈ Finset.Icc 1 H, ‖weylAvg1D x (m : ℤ)‖ / (m : ℝ)) =
      (12 / (5 * Real.pi)) * ∑ m ∈ Finset.Icc 1 H, ‖weylAvg1D x (m : ℤ)‖ / (m : ℝ) := by
    ring
  linarith

/-- Helper: `2πi ∫_0^1 t e(t) dt = 1`. -/
lemma integral_mul_eC_zero_one :
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ∫ t in (0 : ℝ)..1, (t : ℂ) * eC t = 1 := by
  set c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hc0 : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)) Complex.I_ne_zero
  have heC_eq : ∀ s : ℝ, eC s = Complex.exp (c * (s : ℂ)) := by
    intro s; unfold eC; congr 1; simp only [c, Complex.ofReal_mul]; ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s : ℂ) * eC s - eC s / c) (c * ((t : ℂ) * eC t)) t := by
    intro t _
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hmulc : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using hid.const_mul c
    have he : HasDerivAt eC (c * eC t) t := by
      have h1 : eC = fun s : ℝ => Complex.exp (c * (s : ℂ)) := funext heC_eq
      rw [h1]
      exact (hmulc.cexp).congr_deriv (mul_comm _ _)
    have hsub := (hid.mul he).sub (he.div_const c)
    convert hsub using 1
    field_simp [hc0]
    ring
  have hcont : Continuous (fun t : ℝ => c * ((t : ℂ) * eC t)) :=
    continuous_const.mul (Complex.continuous_ofReal.mul continuous_eC)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have h1 : eC 1 = 1 := by simpa using eC_int 1
  rw [hftc, Complex.ofReal_one, Complex.ofReal_zero, h1, eC_zero]
  ring

/-- Helper: step indicator `(if r < t then 1 else 0) * e(t)` is integrable on `[0, 1]` and
has `2πi ∫_0^1 = 1 - e(r)`. -/
lemma step_eC_integrable_and_val (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun t : ℝ => (if r < t then (1 : ℂ) else 0) * eC t) volume 0 1 ∧
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
      ∫ t in (0 : ℝ)..1, (if r < t then (1 : ℂ) else 0) * eC t = 1 - eC r := by
  have hc0 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)) Complex.I_ne_zero
  have hint1 : IntervalIntegrable (fun t : ℝ => (if r < t then (1 : ℂ) else 0) * eC t) volume 0 r := by
    apply (IntervalIntegrable.zero (μ := volume) (a := 0) (b := r)).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hr0] at ht
    simp [not_lt.mpr ht.2]
  have hint2 : IntervalIntegrable (fun t : ℝ => (if r < t then (1 : ℂ) else 0) * eC t) volume r 1 := by
    apply (continuous_eC.intervalIntegrable r 1).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hr1.le] at ht
    simp [ht.1]
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..r, (if r < t then (1 : ℂ) else 0) * eC t = 0 := by
    rw [← intervalIntegral.integral_zero (a := 0) (b := r)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le hr0] at ht; simp [not_lt.mpr ht.2]
  have hI2 : ∫ t in r..1, (if r < t then (1 : ℂ) else 0) * eC t = ∫ t in r..1, eC t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le hr1.le] at ht; simp [ht.1]
  rw [hI1, zero_add, hI2]
  have he := integral_eC_int_mul 1 one_ne_zero r 1
  simp only [Int.cast_one, one_mul, mul_one] at he
  rw [he, mul_div_cancel₀ _ hc0]
  have h1 : eC 1 = 1 := by simpa using eC_int 1
  rw [h1]

/-- **Koksma sharpness inequality (R2 Theorem 6):** `|W_1(x)| ≤ 2 π D_N(x)`.
Proved by exact integration by parts of `e(t)` against the empirical CDF. -/
theorem koksma_weyl_lower_bound {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    ‖weylAvg1D x 1‖ ≤ 2 * Real.pi * discrepancy1D x := by
  set empCDF : ℝ → ℝ := fun t =>
    (((Finset.univ.filter (fun n : Fin N => Int.fract (x n) < t)).card : ℝ) / (N : ℝ))
  have hstep : ∀ n : Fin N,
      IntervalIntegrable (fun t : ℝ => (if Int.fract (x n) < t then (1 : ℂ) else 0) * eC t) volume 0 1 ∧
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ∫ t in (0 : ℝ)..1, (if Int.fract (x n) < t then (1 : ℂ) else 0) * eC t = 1 - eC (x n) := by
    intro n
    have h := step_eC_integrable_and_val (Int.fract (x n)) (Int.fract_nonneg _) (Int.fract_lt_one _)
    rwa [eC_fract] at h
  have hemp_eq : ∀ t : ℝ, ((empCDF t : ℝ) : ℂ) * eC t =
      (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ n : Fin N, (if Int.fract (x n) < t then (1 : ℂ) else 0) * eC t := by
    intro t
    simp only [empCDF, ← Finset.sum_mul, Finset.sum_boole]
    push_cast
    ring
  have hint_emp : IntervalIntegrable (fun t : ℝ => ((empCDF t : ℝ) : ℂ) * eC t) volume 0 1 := by
    simp_rw [hemp_eq]
    exact (intervalIntegrable_finset_sum Finset.univ _ (fun n _ => (hstep n).1)).const_mul _
  have hint_lin : IntervalIntegrable (fun t : ℝ => (t : ℂ) * eC t) volume 0 1 :=
    (Complex.continuous_ofReal.mul continuous_eC).intervalIntegrable 0 1
  have hsub : ∀ t : ℝ, (((empCDF t - t : ℝ) : ℂ)) * eC t =
      ((empCDF t : ℝ) : ℂ) * eC t - (t : ℂ) * eC t := by
    intro t; push_cast; ring
  have hW_eq : weylAvg1D x 1 =
      -((((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ∫ t in (0 : ℝ)..1, (((empCDF t - t : ℝ) : ℂ)) * eC t) := by
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub hint_emp hint_lin, mul_sub, integral_mul_eC_zero_one]
    simp_rw [hemp_eq]
    rw [intervalIntegral.integral_const_mul,
        integral_finset_sum_interval Finset.univ _ (fun n _ => (hstep n).1)]
    have hsum : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ n : Fin N,
          ∫ t in (0 : ℝ)..1, (if Int.fract (x n) < t then (1 : ℂ) else 0) * eC t) =
        (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ n : Fin N, (1 - eC (x n)) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro n _; exact (hstep n).2
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    have h1 : (((1 / (N : ℝ) : ℝ) : ℂ)) * (N : ℂ) = 1 := by
      push_cast; exact one_div_mul_cancel hNne
    rw [h1]
    unfold weylAvg1D
    simp only [Int.cast_one, one_mul]
    ring
  rw [hW_eq, norm_neg, norm_mul]
  have hcnorm : ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
  rw [hcnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnorm_le : ‖∫ t in (0 : ℝ)..1, (((empCDF t - t : ℝ) : ℂ)) * eC t‖ ≤
      ∫ t in (0 : ℝ)..1, ‖(((empCDF t - t : ℝ) : ℂ)) * eC t‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  refine hnorm_le.trans ?_
  have hint_abs : IntervalIntegrable (fun t : ℝ => ‖(((empCDF t - t : ℝ) : ℂ)) * eC t‖) volume 0 1 := by
    have heq : (fun t : ℝ => ‖(((empCDF t - t : ℝ) : ℂ)) * eC t‖) =
        fun t : ℝ => ‖((empCDF t : ℝ) : ℂ) * eC t - (t : ℂ) * eC t‖ := by
      ext t; rw [hsub t]
    rw [heq]
    exact (hint_emp.sub hint_lin).norm
  have hbdd : BddAbove {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      d = |(((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) /
        (N : ℝ)) - (b - a)|} := by
    refine ⟨1, ?_⟩
    rintro d ⟨a, b, ha, hab, hb, rfl⟩
    have h := boxSignedErr_abs_le_one hN (fun n (_ : Fin 1) => x n) (fun _ => a) (fun _ => b - a)
      (fun _ => ⟨by linarith, by linarith⟩)
    unfold boxSignedErr at h
    have hfilt : (Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)) =
        (Finset.univ.filter (fun n : Fin N => ∀ _ : Fin 1, inArc (x n) a (b - a))) := by
      ext n; simp [inArc_iff_Ico ha hab hb]
    rw [hfilt]
    simpa [Fin.prod_univ_one] using h
  have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(((empCDF t - t : ℝ) : ℂ)) * eC t‖ ≤ discrepancy1D x := by
    intro t ht
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply le_csSup hbdd
    refine ⟨0, t, le_rfl, ht.1, ht.2, ?_⟩
    rw [sub_zero]
    have hf : Finset.univ.filter (fun n : Fin N => Int.fract (x n) < t) =
        Finset.univ.filter (fun n : Fin N => (0 : ℝ) ≤ Int.fract (x n) ∧ Int.fract (x n) < t) := by
      ext n; simp [Int.fract_nonneg]
    simp only [empCDF, hf]
  calc ∫ t in (0 : ℝ)..1, ‖(((empCDF t - t : ℝ) : ℂ)) * eC t‖
      ≤ ∫ _t in (0 : ℝ)..1, discrepancy1D x :=
        intervalIntegral.integral_mono_on (by norm_num) hint_abs intervalIntegrable_const hpt_le
    _ = discrepancy1D x := by simp

/-! ## Section 3: Uniform Polynomial Weyl Interface and Base-Ensemble Discrepancy -/

/-- Abstract uniform polynomial Weyl sum bound for a real number `α` (Paper 2, Theorem 5):
for all `B ≥ B₀` and every `P ∈ ℤ[X]` of degree `1 ≤ d ≤ log B` whose nonconstant coefficients
satisfy `|P.coeff i| ≤ B ^ η`,
`‖∑_{t ∈ [1, B]} e(α P(t))‖ / B ≤ C exp(-c log B / d²)`. -/
structure UniformPolyWeylBound (α : ℝ) where
  C : ℝ
  c : ℝ
  η : ℝ
  B₀ : ℕ
  hC : 0 < C
  hc : 0 < c
  hη_pos : 0 < η
  hη_le : η ≤ 1
  hB₀ : 2 ≤ B₀
  bound : ∀ (B : ℕ), B₀ ≤ B →
    ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
      (∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ η) →
      ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / (B : ℝ) ≤
        C * Real.exp (-c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2))

/-- Effective exponential off-diagonal error `ε_{B, N}` over bases `b ∈ {2, …, B}`. -/
noncomputable def UniformPolyWeylBound.eps {α : ℝ} (W : UniformPolyWeylBound α) (B N : ℕ) : ℝ :=
  (2 * W.C + 2) * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2))

lemma UniformPolyWeylBound.eps_pos {α : ℝ} (W : UniformPolyWeylBound α) (B N : ℕ) :
    0 < W.eps B N := by
  unfold UniformPolyWeylBound.eps
  have hC := W.hC
  positivity

/-- Transfer the uniform polynomial Weyl bound from `t ∈ [1, B]` to integer bases `b ∈ [2, B]`,
absorbing `b = 1` and monotonicity in degree `1 ≤ d ≤ N`. -/
theorem UniformPolyWeylBound.bound_bases {α : ℝ} (W : UniformPolyWeylBound α)
    {B N : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (P : Polynomial ℤ) (hdeg1 : 1 ≤ P.natDegree) (hdegN : P.natDegree ≤ N)
    (hheight : ∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ W.η) :
    ‖∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ))‖ / ((B - 1 : ℕ) : ℝ) ≤
      W.eps B N := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hdeg_log : (P.natDegree : ℝ) ≤ Real.log (B : ℝ) :=
    le_trans (by exact_mod_cast hdegN) hNlog
  have hW := W.bound B hB P hdeg1 hdeg_log hheight
  have hIcc : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 B := by simp
  have hsplit : ∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ)) =
      eC (α * ((P.eval (1 : ℤ) : ℤ) : ℝ)) +
        ∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ)) := by
    rw [hIcc, Finset.sum_insert hnot1]; simp only [Nat.cast_one]
  have htri : ‖∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ))‖ ≤
      ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ + 1 := by
    have hsub : ∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ)) =
        (∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))) -
          eC (α * ((P.eval (1 : ℤ) : ℤ) : ℝ)) := eq_sub_of_add_eq' hsplit.symm
    rw [hsub]
    calc ‖(∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))) -
            eC (α * ((P.eval (1 : ℤ) : ℤ) : ℝ))‖
        ≤ ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ +
            ‖eC (α * ((P.eval (1 : ℤ) : ℤ) : ℝ))‖ := norm_sub_le _ _
      _ = ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ + 1 := by rw [norm_eC]
  have hBm1_ge : (B : ℝ) ≤ 2 * ((B - 1 : ℕ) : ℝ) := by
    have : B ≤ 2 * (B - 1) := by omega
    exact_mod_cast this
  have hratio : (B : ℝ) / ((B - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hBm1_pos).mpr hBm1_ge
  have h1over : 1 / ((B - 1 : ℕ) : ℝ) ≤ 2 / (B : ℝ) := by
    rw [div_le_div_iff₀ hBm1_pos hBpos]; linarith
  have hexp1 : Real.exp (-W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) ≤
      Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hdpos : (0 : ℝ) < (P.natDegree : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg1
      positivity
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      positivity
    have hsq : (P.natDegree : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdegN) 2
    have hinv : 1 / ((N : ℝ) ^ 2) ≤ 1 / ((P.natDegree : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hdpos hsq
    have hmin_le : min W.c 1 ≤ W.c := min_le_left _ _
    have hmin_pos : 0 ≤ min W.c 1 := le_min W.hc.le zero_le_one
    have h1 : (min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2) ≤
        W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2) := by
      calc (min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)
          = ((min W.c 1) * Real.log (B : ℝ)) * (1 / ((N : ℝ) ^ 2)) := by ring
        _ ≤ (W.c * Real.log (B : ℝ)) * (1 / ((P.natDegree : ℝ) ^ 2)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hmin_le hlogB) hinv (by positivity)
            exact mul_nonneg W.hc.le hlogB
        _ = W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2) := by ring
    have ha : -W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2) =
        -(W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by ring
    have hb : -(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2) =
        -((min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by ring
    rw [ha, hb]; linarith
  have hexp2 : 1 / (B : ℝ) ≤ Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by
    conv_lhs => rw [one_div, ← Real.exp_log hBpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
    have hmin1 : min W.c 1 ≤ 1 := min_le_right _ _
    have hmin0 : 0 ≤ min W.c 1 := le_min W.hc.le zero_le_one
    have hfrac : (min W.c 1) / ((N : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hmul : ((min W.c 1) / ((N : ℝ) ^ 2)) * Real.log (B : ℝ) ≤ 1 * Real.log (B : ℝ) :=
      mul_le_mul_of_nonneg_right hfrac hlogB
    have heq : -(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2) =
        -(((min W.c 1) / ((N : ℝ) ^ 2)) * Real.log (B : ℝ)) := by ring
    rw [heq]; linarith
  have hterm1 : ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / ((B - 1 : ℕ) : ℝ) ≤
      2 * W.C * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by
    have hrewrite : ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / ((B - 1 : ℕ) : ℝ) =
        ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) *
          (‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / (B : ℝ)) := by
      field_simp [hBpos.ne', hBm1_pos.ne']
    rw [hrewrite]
    calc ((B : ℝ) / ((B - 1 : ℕ) : ℝ)) *
            (‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / (B : ℝ))
        ≤ 2 * (W.C * Real.exp (-W.c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2))) :=
          mul_le_mul hratio hW (div_nonneg (norm_nonneg _) hBpos.le) (by norm_num)
      _ ≤ 2 * (W.C * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 W.hC.le) (by norm_num)
      _ = 2 * W.C * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by ring
  unfold UniformPolyWeylBound.eps
  calc ‖∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ))‖ / ((B - 1 : ℕ) : ℝ)
      ≤ (‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ + 1) / ((B - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right htri hBm1_pos.le
    _ = ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ / ((B - 1 : ℕ) : ℝ) +
          1 / ((B - 1 : ℕ) : ℝ) := add_div _ _ _
    _ ≤ 2 * W.C * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) +
          2 * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by
        have h2 : 1 / ((B - 1 : ℕ) : ℝ) ≤ 2 * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by
          calc 1 / ((B - 1 : ℕ) : ℝ) ≤ 2 / (B : ℝ) := h1over
            _ = 2 * (1 / (B : ℝ)) := by ring
            _ ≤ 2 * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp2 (by norm_num)
        linarith
    _ = (2 * W.C + 2) * Real.exp (-(min W.c 1) * Real.log (B : ℝ) / ((N : ℝ) ^ 2)) := by ring

/-- Base-`b` orbit `(b^n α)_{0 ≤ n < N}`. -/
def baseOrbit (α : ℝ) (b N : ℕ) : Fin N → ℝ :=
  fun n => (b : ℝ) ^ (n : ℕ) * α

/-- Shifted base-`b` orbit `(b^{n+1} α)_{0 ≤ n < N}` (exponents `1, …, N`). -/
def baseOrbitShift (α : ℝ) (b N : ℕ) : Fin N → ℝ :=
  fun n => (b : ℝ) ^ ((n : ℕ) + 1) * α

/-- Normalized Weyl sum `W_{b,h}(α; N)` on exponents `0, …, N - 1`. -/
noncomputable def baseWeyl (α : ℝ) (b N : ℕ) (h : ℤ) : ℂ :=
  weylAvg1D (baseOrbit α b N) h

/-- Shifted Weyl sum `W^+_{b,h}(α; N)` on exponents `1, …, N`. -/
noncomputable def baseWeylShift (α : ℝ) (b N : ℕ) (h : ℤ) : ℂ :=
  weylAvg1D (baseOrbitShift α b N) h

/-- Interval discrepancy `D_N(b; α)` of `{b^n α}`, `0 ≤ n < N`. -/
noncomputable def baseDiscrepancy (α : ℝ) (b N : ℕ) : ℝ :=
  discrepancy1D (baseOrbit α b N)

/-- Uniform real expectation over bases `b ∈ {2, …, B}`. -/
noncomputable def baseAvg (B : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.Icc 2 B, f b) / ((B - 1 : ℕ) : ℝ)

/-- Uniform complex expectation over bases `b ∈ {2, …, B}`. -/
noncomputable def baseAvgC (B : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ b ∈ Finset.Icc 2 B, f b) / (((B - 1 : ℕ) : ℝ) : ℂ)

lemma baseAvg_nonneg {B : ℕ} {f : ℕ → ℝ} (hf : ∀ b ∈ Finset.Icc 2 B, 0 ≤ f b) :
    0 ≤ baseAvg B f := by
  unfold baseAvg
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

lemma baseAvg_mono {B : ℕ} {f g : ℕ → ℝ} (hfg : ∀ b ∈ Finset.Icc 2 B, f b ≤ g b) :
    baseAvg B f ≤ baseAvg B g := by
  unfold baseAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

lemma baseAvg_const {B : ℕ} (hB : 2 ≤ B) (c : ℝ) : baseAvg B (fun _ => c) = c := by
  unfold baseAvg
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : B + 1 - 2 = B - 1 := by omega
  have hne : ((B - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : B - 1 ≠ 0)
  rw [hcard, mul_div_cancel_left₀ _ hne]

lemma baseAvg_add {B : ℕ} (f g : ℕ → ℝ) :
    baseAvg B (fun b => f b + g b) = baseAvg B f + baseAvg B g := by
  unfold baseAvg
  rw [Finset.sum_add_distrib, add_div]

lemma baseAvg_const_mul {B : ℕ} (c : ℝ) (f : ℕ → ℝ) :
    baseAvg B (fun b => c * f b) = c * baseAvg B f := by
  unfold baseAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma baseAvg_finset_sum {ι : Type*} (s : Finset ι) (B : ℕ) (f : ι → ℕ → ℝ) :
    baseAvg B (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, baseAvg B (f i) := by
  unfold baseAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz on `baseAvg`: `E[f] ≤ √(E[f²])` for nonnegative `f`. -/
lemma baseAvg_le_sqrt_sq {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ b ∈ Finset.Icc 2 B, 0 ≤ f b) :
    baseAvg B f ≤ Real.sqrt (baseAvg B (fun b => f b ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 B) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hcs
  have hcard : B + 1 - 2 = B - 1 := by omega
  rw [hcard] at hcs
  have hpos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hsq : (baseAvg B f) ^ 2 ≤ baseAvg B (fun b => f b ^ 2) := by
    unfold baseAvg
    rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    nlinarith [hcs]
  calc baseAvg B f = Real.sqrt ((baseAvg B f) ^ 2) := (Real.sqrt_sq (baseAvg_nonneg hf)).symm
    _ ≤ Real.sqrt (baseAvg B (fun b => f b ^ 2)) := Real.sqrt_le_sqrt hsq

/-- Elementary Markov inequality on `{2, …, B}`. -/
lemma base_markov {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ b ∈ Finset.Icc 2 B, 0 ≤ f b) :
    (((Finset.Icc 2 B).filter (fun b => δ ≤ f b)).card : ℝ) / ((B - 1 : ℕ) : ℝ) ≤
      baseAvg B f / δ := by
  have hBm1 : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hsum : δ * (((Finset.Icc 2 B).filter (fun b => δ ≤ f b)).card : ℝ) ≤
      ∑ b ∈ Finset.Icc 2 B, f b := by
    calc δ * (((Finset.Icc 2 B).filter (fun b => δ ≤ f b)).card : ℝ)
        = ∑ _b ∈ (Finset.Icc 2 B).filter (fun b => δ ≤ f b), δ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ (Finset.Icc 2 B).filter (fun b => δ ≤ f b), f b :=
          Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp hb).2)
      _ ≤ ∑ b ∈ Finset.Icc 2 B, f b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b hb _ => hf b hb)
  unfold baseAvg
  rw [div_div, div_le_div_iff₀ hBm1 (mul_pos hBm1 hδ)]
  nlinarith

/-- Elementary harmonic sum bound `∑_{h=1}^H 1/h ≤ 1 + log H`. -/
lemma harmonic_sum_le_one_add_log (H : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) ≤ 1 + Real.log (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos (by positivity : (0 : ℝ) < (k : ℝ) + 1))
      rw [Real.log_div hkpos.ne' (by positivity)] at hlog
      have halg : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      rw [halg] at hlog
      push_cast
      linarith
    linarith

/-- **Second-moment Weyl bound over bases `b ∈ {2, …, B}`** (R2 Theorem 6). -/
theorem weyl_second_moment_bound {α : ℝ} (W : UniformPolyWeylBound α)
    {B N : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (h : ℤ) (hh0 : h ≠ 0) (hh : |(h : ℝ)| ≤ (B : ℝ) ^ W.η) :
    baseAvg B (fun b => ‖baseWeyl α b N h‖ ^ 2) ≤ 1 / (N : ℝ) + W.eps B N := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq_b : ∀ b : ℕ, ((‖baseWeyl α b N h‖ ^ 2 : ℝ) : ℂ) =
      (((1 / ((N : ℝ) ^ 2) : ℝ) : ℂ)) *
        ∑ n : Fin N, ∑ m : Fin N,
          eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ)) := by
    intro b
    unfold baseWeyl weylAvg1D baseOrbit
    rw [norm_mul, mul_pow, Complex.ofReal_mul]
    have hnormN : ((‖(((1 / (N : ℝ) : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) = (((1 / ((N : ℝ) ^ 2) : ℝ) : ℂ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
      congr 1; ring
    rw [hnormN, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [← eC_sub]
    congr 1; push_cast; ring
  have havgC : ((baseAvg B (fun b => ‖baseWeyl α b N h‖ ^ 2) : ℝ) : ℂ) =
      (((1 / ((N : ℝ) ^ 2) : ℝ) : ℂ)) *
        ∑ n : Fin N, ∑ m : Fin N,
          (∑ b ∈ Finset.Icc 2 B,
            eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ))) /
              (((B - 1 : ℕ) : ℝ) : ℂ) := by
    unfold baseAvg
    rw [Complex.ofReal_div, Complex.ofReal_sum]
    simp_rw [hsq_b]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : (∑ n : Fin N, ∑ b ∈ Finset.Icc 2 B, ∑ m : Fin N,
        eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ))) =
        ∑ n : Fin N, ∑ m : Fin N, ∑ b ∈ Finset.Icc 2 B,
          eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ)) := by
      apply Finset.sum_congr rfl; intro n _; exact Finset.sum_comm
    rw [hswap, mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.sum_div]
  have hterm_bound : ∀ n m : Fin N,
      ‖(∑ b ∈ Finset.Icc 2 B,
        eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ))) /
          (((B - 1 : ℕ) : ℝ) : ℂ)‖ ≤ if n = m then 1 else W.eps B N := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, sub_self, mul_zero, Int.cast_zero, eC_zero, Finset.sum_const,
        Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcard : B + 1 - 2 = B - 1 := by omega
      have hne : ((B - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : B - 1 ≠ 0)
      rw [hcard, Complex.ofReal_natCast, div_self hne, norm_one]
    · simp only [hnm, ↓reduceIte]
      set P : Polynomial ℤ := Polynomial.C h * (Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (m : ℕ))
      have heval : ∀ b : ℕ, P.eval (b : ℤ) = h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ)) := by
        intro b; simp [P]
      have hcoeff : ∀ i : ℕ, P.coeff i =
          (if i = (n : ℕ) then h else 0) - (if i = (m : ℕ) then h else 0) := by
        intro i
        simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        split_ifs <;> ring
      have hne_val : (n : ℕ) ≠ (m : ℕ) := fun heq => hnm (Fin.ext heq)
      have hdeg_le : P.natDegree ≤ max (n : ℕ) (m : ℕ) := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        rw [hcoeff k]
        have h1 : k ≠ (n : ℕ) := by omega
        have h2 : k ≠ (m : ℕ) := by omega
        simp [h1, h2]
      have hdeg_ge : max (n : ℕ) (m : ℕ) ≤ P.natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [hcoeff (max (n : ℕ) (m : ℕ))]
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · rw [max_eq_right hlt.le]
          have h1 : (m : ℕ) ≠ (n : ℕ) := hne_val.symm
          simp [h1, hh0]
        · rw [max_eq_left hgt.le]
          simp [hne_val, hh0]
      have hdeg_eq : P.natDegree = max (n : ℕ) (m : ℕ) := le_antisymm hdeg_le hdeg_ge
      have hdeg1 : 1 ≤ P.natDegree := by rw [hdeg_eq]; omega
      have hdegN : P.natDegree ≤ N := by rw [hdeg_eq]; omega
      have hheight : ∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ W.η := by
        intro i _
        rw [hcoeff i]
        by_cases hin : i = (n : ℕ)
        · subst hin
          simp only [↓reduceIte, hne_val, sub_zero]; exact hh
        · by_cases him : i = (m : ℕ)
          · subst him
            have hmn : (m : ℕ) ≠ (n : ℕ) := hne_val.symm
            simp only [hmn, ↓reduceIte, zero_sub, Int.cast_neg, abs_neg]; exact hh
          · simp only [hin, him, ↓reduceIte, sub_self, Int.cast_zero, abs_zero]
            exact Real.rpow_nonneg (Nat.cast_nonneg B) W.η
      have hW := W.bound_bases hB hN hNlog P hdeg1 hdegN hheight
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBm1_pos]
      simpa only [heval] using hW
  have hnorm_avg : baseAvg B (fun b => ‖baseWeyl α b N h‖ ^ 2) =
      ‖((baseAvg B (fun b => ‖baseWeyl α b N h‖ ^ 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (baseAvg_nonneg (fun _ _ => sq_nonneg _))]
  rw [hnorm_avg, havgC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)]
  calc (1 / (N : ℝ) ^ 2) *
        ‖∑ n : Fin N, ∑ m : Fin N,
          (∑ b ∈ Finset.Icc 2 B,
            eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ))) /
              (((B - 1 : ℕ) : ℝ) : ℂ)‖
      ≤ (1 / (N : ℝ) ^ 2) * ∑ n : Fin N, ∑ m : Fin N,
          ‖(∑ b ∈ Finset.Icc 2 B,
            eC (α * (((h * ((b : ℤ) ^ (n : ℕ) - (b : ℤ) ^ (m : ℕ))) : ℤ) : ℝ))) /
              (((B - 1 : ℕ) : ℝ) : ℂ)‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => norm_sum_le _ _))
    _ ≤ (1 / (N : ℝ) ^ 2) * ∑ n : Fin N, ∑ m : Fin N, (if n = m then (1 : ℝ) else W.eps B N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hterm_bound n m))
    _ ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) + (N : ℝ) ^ 2 * W.eps B N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsplit : ∑ n : Fin N, ∑ m : Fin N, (if n = m then (1 : ℝ) else W.eps B N) ≤
            ∑ n : Fin N, ((1 : ℝ) + ∑ _m : Fin N, W.eps B N) := by
          apply Finset.sum_le_sum; intro n _
          calc ∑ m : Fin N, (if n = m then (1 : ℝ) else W.eps B N)
              ≤ ∑ m : Fin N, ((if n = m then (1 : ℝ) else 0) + W.eps B N) := by
                apply Finset.sum_le_sum; intro m _
                by_cases hnm : n = m
                · simp only [hnm, ↓reduceIte]; linarith [(W.eps_pos B N).le]
                · simp only [hnm, ↓reduceIte, zero_add, le_rfl]
            _ = (∑ m : Fin N, if n = m then (1 : ℝ) else 0) + ∑ _m : Fin N, W.eps B N :=
                Finset.sum_add_distrib
            _ = 1 + ∑ _m : Fin N, W.eps B N := by simp
        refine hsplit.trans ?_
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith
    _ = 1 / (N : ℝ) + W.eps B N := by field_simp [hNpos.ne']

/-- **Expected interval discrepancy over bases `b ∈ {2, …, B}`** (Paper 2, Theorem 6, eq. (11)). -/
theorem expected_discrepancy_erdos_turan {α : ℝ} (W : UniformPolyWeylBound α)
    {B N H : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (hH1 : 1 ≤ H) (hH : (H : ℝ) ≤ (B : ℝ) ^ W.η) :
    baseAvg B (fun b => baseDiscrepancy α b N) ≤
      5 / ((H : ℝ) + 1) +
        (12 / (5 * Real.pi)) * (1 + Real.log (H : ℝ)) * Real.sqrt (1 / (N : ℝ) + W.eps B N) := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  calc baseAvg B (fun b => baseDiscrepancy α b N)
      ≤ baseAvg B (fun b => 5 / ((H : ℝ) + 1) +
          (12 / (5 * Real.pi)) * ∑ h ∈ Finset.Icc 1 H, ‖baseWeyl α b N (h : ℤ)‖ / (h : ℝ)) := by
        apply baseAvg_mono; intro b _
        exact erdos_turan_1D hN H hH1 (baseOrbit α b N)
    _ = 5 / ((H : ℝ) + 1) +
          (12 / (5 * Real.pi)) *
            ∑ h ∈ Finset.Icc 1 H, baseAvg B (fun b => ‖baseWeyl α b N (h : ℤ)‖) / (h : ℝ) := by
        rw [baseAvg_add, baseAvg_const hB2, baseAvg_const_mul, baseAvg_finset_sum]
        congr 2; apply Finset.sum_congr rfl; intro h _
        simp_rw [div_eq_mul_inv, mul_comm _ ((h : ℝ)⁻¹)]
        rw [baseAvg_const_mul]
    _ ≤ 5 / ((H : ℝ) + 1) +
          (12 / (5 * Real.pi)) *
            ∑ h ∈ Finset.Icc 1 H, (Real.sqrt (1 / (N : ℝ) + W.eps B N)) / (h : ℝ) := by
        gcongr with h hh
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
        have hhH : h ≤ H := (Finset.mem_Icc.mp hh).2
        have hcs := baseAvg_le_sqrt_sq hB2 (f := fun b => ‖baseWeyl α b N (h : ℤ)‖)
          (fun _ _ => norm_nonneg _)
        have h2 := weyl_second_moment_bound W hB hN hNlog (h : ℤ) (by omega) (by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)]
          exact le_trans (by exact_mod_cast hhH) hH)
        exact hcs.trans (Real.sqrt_le_sqrt h2)
    _ = 5 / ((H : ℝ) + 1) +
          (12 / (5 * Real.pi)) *
            (∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ))) * Real.sqrt (1 / (N : ℝ) + W.eps B N) := by
        have hpull : ∑ h ∈ Finset.Icc 1 H, Real.sqrt (1 / (N : ℝ) + W.eps B N) / (h : ℝ) =
            (∑ h ∈ Finset.Icc 1 H, 1 / (h : ℝ)) * Real.sqrt (1 / (N : ℝ) + W.eps B N) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro h _; ring
        rw [hpull]; ring
    _ ≤ 5 / ((H : ℝ) + 1) +
          (12 / (5 * Real.pi)) * (1 + Real.log (H : ℝ)) * Real.sqrt (1 / (N : ℝ) + W.eps B N) := by
        have hharm := harmonic_sum_le_one_add_log H hH1
        have hfac : 0 ≤ (12 / (5 * Real.pi)) * Real.sqrt (1 / (N : ℝ) + W.eps B N) := by positivity
        nlinarith

/-- **Multi-base discrepancy tends to zero in `L¹` and in probability for `N = o(√(log B))`**
(Paper 2, Theorem 6). -/
theorem discrepancy_in_probability_sqrt_log {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2) / Real.log (B t : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => baseAvg (B t) (fun b => baseDiscrepancy α b (N t)))
      Filter.atTop (nhds 0) ∧
    ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun t =>
        (((Finset.Icc 2 (B t)).filter (fun b => δ ≤ baseDiscrepancy α b (N t))).card : ℝ) /
          ((B t - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have hL1 : Filter.Tendsto (fun t => baseAvg (B t) (fun b => baseDiscrepancy α b (N t)))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set H : ℕ := Nat.ceil (10 / ε) + 1
    have hH1 : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
    have h5H : 5 / ((H : ℝ) + 1) ≤ ε / 2 := by
      have hceil : 10 / ε ≤ (Nat.ceil (10 / ε) : ℝ) := Nat.le_ceil _
      have hHR : 10 / ε + 1 ≤ (H : ℝ) := by simp only [H]; push_cast; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : 10 ≤ ε * (H : ℝ) := by
        have := (div_le_iff₀ hε).mp (le_trans (le_add_of_nonneg_right zero_le_one) hHR)
        linarith
      linarith
    set K : ℝ := (12 / (5 * Real.pi)) * (1 + Real.log (H : ℝ))
    have hKpos : 0 < K := by
      have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
      positivity
    -- Choose target η_val so K * √η_val < ε / 2
    set τ : ℝ := (ε / (4 * K)) ^ 2
    have hτpos : 0 < τ := by positivity
    -- Eventually: B t ≥ W.B₀, N t ≥ 1, (H : ℝ) ≤ (B t)^W.η, N t ≤ log (B t),
    -- 1 / N t < τ / 2, and W.eps (B t) (N t) < τ / 2
    have hB_ge : ∀ᶠ t in Filter.atTop, W.B₀ ≤ B t := by
      filter_upwards [hB_inf.eventually_ge_atTop (W.B₀ : ℝ)] with t ht
      exact_mod_cast ht
    have hN_ge : ∀ᶠ t in Filter.atTop, 1 ≤ N t ∧ (2 / τ) < (N t : ℝ) := by
      filter_upwards [hN_inf.eventually_ge_atTop (max 1 (2 / τ + 1))] with t ht
      exact ⟨by exact_mod_cast (le_trans (le_max_left _ _) ht),
             lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht)⟩
    have hB_H : ∀ᶠ t in Filter.atTop, (H : ℝ) ≤ (B t : ℝ) ^ W.η := by
      filter_upwards [hB_inf.eventually_ge_atTop ((H : ℝ) ^ (W.η⁻¹))] with t ht
      have hHpos : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      calc (H : ℝ) = ((H : ℝ) ^ (W.η⁻¹)) ^ W.η := by
            rw [← Real.rpow_mul hHpos, inv_mul_cancel₀ W.hη_pos.ne', Real.rpow_one]
        _ ≤ (B t : ℝ) ^ W.η := Real.rpow_le_rpow (by positivity) ht W.hη_pos.le
    have hB_gt1 : ∀ᶠ t in Filter.atTop, (2 : ℝ) ≤ (B t : ℝ) :=
      hB_inf.eventually_ge_atTop 2
    set L_need : ℝ := max 1 (Real.log ((4 * (2 * W.C + 2)) / τ) / (min W.c 1))
    have hmin_pos : 0 < min W.c 1 := lt_min W.hc zero_lt_one
    have hL_pos : 0 < L_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hwin_ev : ∀ᶠ t in Filter.atTop, ((N t : ℝ) ^ 2) / Real.log (B t : ℝ) < (L_need)⁻¹ := by
      have h := (Metric.tendsto_atTop.mp hwin) ((L_need)⁻¹) (inv_pos.mpr hL_pos)
      rw [Filter.eventually_atTop]
      rcases h with ⟨T, hT⟩
      refine ⟨T, fun t ht => ?_⟩
      have hd := hT t ht
      rw [Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have hall : ∀ᶠ t in Filter.atTop,
        dist (baseAvg (B t) (fun b => baseDiscrepancy α b (N t))) 0 < ε := by
      filter_upwards [hB_ge, hN_ge, hB_H, hB_gt1, hwin_ev] with t hBt hNt hBH hB2 hwt
      have hlog_pos : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith)
      have hNpos : (0 : ℝ) < (N t : ℝ) := by exact_mod_cast hNt.1
      have hNsq_le : (N t : ℝ) ^ 2 * L_need ≤ Real.log (B t : ℝ) := by
        have h1 : (N t : ℝ) ^ 2 < (L_need)⁻¹ * Real.log (B t : ℝ) :=
          (div_lt_iff₀ hlog_pos).mp hwt
        have h2 := mul_lt_mul_of_pos_left h1 hL_pos
        rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at h2
        linarith
      have hNlog : (N t : ℝ) ≤ Real.log (B t : ℝ) := by
        have hN1 : (N t : ℝ) ≤ (N t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (N t : ℝ) := by exact_mod_cast hNt.1
          nlinarith
        have hL1 : (1 : ℝ) ≤ L_need := le_max_left _ _
        nlinarith
      have h1N : 1 / (N t : ℝ) < τ / 2 := by
        rw [div_lt_iff₀ hNpos]
        have h := (div_lt_iff₀ hτpos).mp hNt.2
        linarith
      have heps : W.eps (B t) (N t) < τ / 2 := by
        unfold UniformPolyWeylBound.eps
        have hCpos : 0 < 2 * W.C + 2 := by linarith [W.hC]
        have hdiv : L_need ≤ Real.log (B t : ℝ) / ((N t : ℝ) ^ 2) :=
          (le_div_iff₀ (pow_pos hNpos 2)).mpr (by linarith)
        have hlog_bound : Real.log ((4 * (2 * W.C + 2)) / τ) ≤
            (min W.c 1) * (Real.log (B t : ℝ) / ((N t : ℝ) ^ 2)) := by
          have h2 : Real.log ((4 * (2 * W.C + 2)) / τ) / (min W.c 1) ≤ L_need := le_max_right _ _
          have h3 := le_trans h2 hdiv
          exact (div_le_iff₀ hmin_pos).mp h3 |>.trans_eq (mul_comm _ _)
        have hexp_le : Real.exp (-(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2)) ≤
            τ / (4 * (2 * W.C + 2)) := by
          have harg : -(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2) ≤
              Real.log (τ / (4 * (2 * W.C + 2))) := by
            have hinv : Real.log (τ / (4 * (2 * W.C + 2))) =
                -Real.log ((4 * (2 * W.C + 2)) / τ) := by
              rw [← Real.log_inv, inv_div]
            rw [hinv]
            have heq : -(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2) =
                -((min W.c 1) * (Real.log (B t : ℝ) / ((N t : ℝ) ^ 2))) := by ring
            rw [heq]; linarith
          calc Real.exp (-(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2))
              ≤ Real.exp (Real.log (τ / (4 * (2 * W.C + 2)))) := Real.exp_le_exp.mpr harg
            _ = τ / (4 * (2 * W.C + 2)) := Real.exp_log (div_pos hτpos (mul_pos (by norm_num) hCpos))
        calc (2 * W.C + 2) * Real.exp (-(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2))
            ≤ (2 * W.C + 2) * (τ / (4 * (2 * W.C + 2))) :=
              mul_le_mul_of_nonneg_left hexp_le hCpos.le
          _ = τ / 4 := by
              rw [mul_div_assoc', mul_comm (2 * W.C + 2) τ, mul_div_mul_right _ _ hCpos.ne']
          _ < τ / 2 := by linarith
      have hdisc := expected_discrepancy_erdos_turan W hBt hNt.1 hNlog hH1 hBH
      have hsqrt : Real.sqrt (1 / (N t : ℝ) + W.eps (B t) (N t)) ≤ ε / (4 * K) := by
        calc Real.sqrt (1 / (N t : ℝ) + W.eps (B t) (N t))
            ≤ Real.sqrt τ := Real.sqrt_le_sqrt (by linarith)
          _ = ε / (4 * K) := Real.sqrt_sq (by positivity)
      have hKterm : K * Real.sqrt (1 / (N t : ℝ) + W.eps (B t) (N t)) ≤ ε / 4 := by
        calc K * Real.sqrt (1 / (N t : ℝ) + W.eps (B t) (N t))
            ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hsqrt hKpos.le
          _ = ε / 4 := by field_simp [hKpos.ne']
      have hnn : 0 ≤ baseAvg (B t) (fun b => baseDiscrepancy α b (N t)) :=
        baseAvg_nonneg (fun b _ => by
          unfold baseDiscrepancy; rw [discrepancy1D_eq_boxDiscrepancy hNt.1]; exact boxDiscrepancy_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      linarith
    exact Filter.eventually_atTop.mp hall
  refine ⟨hL1, fun δ hδ => ?_⟩
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun t => by positivity)
  · filter_upwards [hB_inf.eventually_ge_atTop 2, hN_inf.eventually_ge_atTop 1] with t hBt hNt
    have hB2 : 2 ≤ B t := by exact_mod_cast hBt
    have hN1 : 1 ≤ N t := by exact_mod_cast hNt
    exact base_markov hB2 hδ (fun b _ => by
      unfold baseDiscrepancy; rw [discrepancy1D_eq_boxDiscrepancy hN1]; exact boxDiscrepancy_nonneg _)
  · simpa using hL1.div_const δ

/-! ## Section 4: Complex Gaussian CLT Moments (`N² log(2N) = o(log B)`) -/

/-- Exact count of ordered index tuples `(n, m) ∈ (Fin u → Fin N) × (Fin v → Fin N)` having
identical entry multiplicities (equivalently, `∑ X^{n_i+1} = ∑ X^{m_j+1}`). -/
def matchingTupleCount (N u v : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) =>
    ∀ r : Fin N, (Finset.univ.filter (fun i : Fin u => p.1 i = r)).card =
      (Finset.univ.filter (fun j : Fin v => p.2 j = r)).card)).card

lemma matchingTupleCount_eq_zero_of_ne {N u v : ℕ} (huv : u ≠ v) :
    matchingTupleCount N u v = 0 := by
  unfold matchingTupleCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  apply huv
  have h1 : ∑ r : Fin N, (Finset.univ.filter (fun i : Fin u => p.1 i = r)).card = u := by
    have := Finset.card_eq_sum_card_fiberwise (f := p.1) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using this.symm
  have h2 : ∑ r : Fin N, (Finset.univ.filter (fun j : Fin v => p.2 j = r)).card = v := by
    have := Finset.card_eq_sum_card_fiberwise (f := p.2) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using this.symm
  calc u = ∑ r : Fin N, (Finset.univ.filter (fun i : Fin u => p.1 i = r)).card := h1.symm
    _ = ∑ r : Fin N, (Finset.univ.filter (fun j : Fin v => p.2 j = r)).card :=
        Finset.sum_congr rfl (fun r _ => hp r)
    _ = v := h2

lemma matchingTupleCount_le_factorial_mul_pow (N s : ℕ) :
    matchingTupleCount N s s ≤ Nat.factorial s * N ^ s := by
  unfold matchingTupleCount
  -- Every matching pair (n, m) satisfies m = n ∘ σ for some permutation σ : Equiv.Perm (Fin s).
  let f : (Fin s → Fin N) × Equiv.Perm (Fin s) → (Fin s → Fin N) × (Fin s → Fin N) :=
    fun q => (q.1, fun i => q.1 (q.2 i))
  have hsub : (Finset.univ.filter (fun p : (Fin s → Fin N) × (Fin s → Fin N) =>
      ∀ r : Fin N, (Finset.univ.filter (fun i : Fin s => p.1 i = r)).card =
        (Finset.univ.filter (fun j : Fin s => p.2 j = r)).card)) ⊆
      Finset.univ.image f := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_image]
    -- Build a permutation σ mapping each fiber {j | p.2 j = r} bijectively to {i | p.1 i = r}
    let e : ∀ r : Fin N, {j : Fin s // p.2 j = r} ≃ {i : Fin s // p.1 i = r} := fun r =>
      Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact (hp.2 r).symm)
    -- Assemble σ : Fin s ≃ Fin s from fiber equivalences
    let toFun : Fin s → Fin s := fun j => (e (p.2 j) ⟨j, rfl⟩).1
    let invFun : Fin s → Fin s := fun i => ((e (p.1 i)).symm ⟨i, rfl⟩).1
    have htrans1 : ∀ {r₁ r₂ : Fin N} (_ : r₁ = r₂) (i : Fin s) (hi1 : p.1 i = r₁) (hi2 : p.1 i = r₂),
        ((e r₁).symm ⟨i, hi1⟩).1 = ((e r₂).symm ⟨i, hi2⟩).1 := by
      rintro r₁ _ rfl i hi1 hi2; rfl
    have htrans2 : ∀ {r₁ r₂ : Fin N} (_ : r₁ = r₂) (j : Fin s) (hj1 : p.2 j = r₁) (hj2 : p.2 j = r₂),
        (e r₁ ⟨j, hj1⟩).1 = (e r₂ ⟨j, hj2⟩).1 := by
      rintro r₁ _ rfl j hj1 hj2; rfl
    have hleft : Function.LeftInverse invFun toFun := by
      intro j
      simp only [invFun, toFun]
      have hp1 : p.1 (e (p.2 j) ⟨j, rfl⟩).1 = p.2 j := (e (p.2 j) ⟨j, rfl⟩).2
      rw [htrans1 hp1 _ rfl hp1]
      exact congr_arg Subtype.val ((e (p.2 j)).symm_apply_apply ⟨j, rfl⟩)
    have hright : Function.RightInverse invFun toFun := by
      intro i
      simp only [invFun, toFun]
      have hp2 : p.2 ((e (p.1 i)).symm ⟨i, rfl⟩).1 = p.1 i := ((e (p.1 i)).symm ⟨i, rfl⟩).2
      rw [htrans2 hp2 _ rfl hp2]
      exact congr_arg Subtype.val ((e (p.1 i)).apply_symm_apply ⟨i, rfl⟩)
    let σ : Equiv.Perm (Fin s) := ⟨toFun, invFun, hleft, hright⟩
    refine ⟨(p.1, σ), Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl (funext fun j => (e (p.2 j) ⟨j, rfl⟩).2)
  calc (Finset.univ.filter (fun p : (Fin s → Fin N) × (Fin s → Fin N) =>
        ∀ r : Fin N, (Finset.univ.filter (fun i : Fin s => p.1 i = r)).card =
          (Finset.univ.filter (fun j : Fin s => p.2 j = r)).card)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin s → Fin N) × Equiv.Perm (Fin s))).card := Finset.card_image_le
    _ = N ^ s * Nat.factorial s := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    _ = Nat.factorial s * N ^ s := mul_comm _ _

lemma matchingTupleCount_ge_factorial_mul_desc (N s : ℕ) :
    Nat.factorial s * Nat.descFactorial N s ≤ matchingTupleCount N s s := by
  unfold matchingTupleCount
  let g : (Fin s ↪ Fin N) × Equiv.Perm (Fin s) → (Fin s → Fin N) × (Fin s → Fin N) :=
    fun q => (q.1, fun i => q.1 (q.2 i))
  have hg_inj : Function.Injective g := by
    intro ⟨a₁, σ₁⟩ ⟨a₂, σ₂⟩ heq
    simp only [g, Prod.mk.injEq] at heq
    have ha : a₁ = a₂ := Function.Embedding.ext (congr_fun heq.1)
    subst ha
    have hσ : σ₁ = σ₂ := Equiv.ext (fun i => a₁.injective (congr_fun heq.2 i))
    subst hσ
    rfl
  have hg_mem : ∀ q : (Fin s ↪ Fin N) × Equiv.Perm (Fin s),
      g q ∈ Finset.univ.filter (fun p : (Fin s → Fin N) × (Fin s → Fin N) =>
        ∀ r : Fin N, (Finset.univ.filter (fun i : Fin s => p.1 i = r)).card =
          (Finset.univ.filter (fun j : Fin s => p.2 j = r)).card) := by
    intro ⟨a, σ⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun r => ?_⟩
    symm
    apply Finset.card_bij (fun j _ => σ j)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j₁ _ j₂ _ heq; exact σ.injective heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨σ.symm i, ?_, Equiv.apply_symm_apply σ i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Equiv.apply_symm_apply]
      exact hi
  have hcard := Finset.card_le_card_of_injOn g
    (s := (Finset.univ : Finset ((Fin s ↪ Fin N) × Equiv.Perm (Fin s))))
    (fun q _ => Finset.mem_coe.mpr (hg_mem q))
    (fun q₁ _ q₂ _ heq => hg_inj heq)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm,
    Fintype.card_fin] at hcard
  linarith

/-- **Exact mixed complex moment bound for `√N W^+_{b,h}(α; N)`** (Paper 2, Theorem 6). -/
theorem mixed_weyl_moment_shift_bound {α : ℝ} (W : UniformPolyWeylBound α)
    {B N : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (h : ℤ) (hh0 : h ≠ 0) (u v : ℕ)
    (hheight : ((u + v : ℕ) : ℝ) * |(h : ℝ)| ≤ (B : ℝ) ^ W.η) :
    ‖baseAvgC B (fun b =>
        (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ v)) -
      (((matchingTupleCount N u v : ℝ) / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)‖ ≤
      (Real.sqrt (N : ℝ)) ^ (u + v) * W.eps B N := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  -- Rewrite √N * baseWeylShift as (1 / √N) * ∑ n : Fin N, e(h b^{n+1} α)
  have hscale : ∀ b : ℕ, (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) =
      (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
        ∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α)) := by
    intro b
    unfold baseWeylShift weylAvg1D baseOrbitShift
    rw [← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    field_simp [hNpos.ne', hsqN_pos.ne']
    linarith
  -- Expand power product for each b
  set phase : (Fin u → Fin N) → (Fin v → Fin N) → Polynomial ℤ := fun ns ms =>
    Polynomial.C h *
      ((∑ i : Fin u, Polynomial.X ^ ((ns i : ℕ) + 1)) -
       (∑ j : Fin v, Polynomial.X ^ ((ms j : ℕ) + 1)))
  have hexpand_b : ∀ b : ℕ,
      (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ u *
        starRingEnd ℂ ((((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ v) =
      (((1 / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)) *
        ∑ p : (Fin u → Fin N) × (Fin v → Fin N),
          eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ)) := by
    intro b
    rw [hscale b, mul_pow, mul_pow, map_mul, map_pow]
    have hconj_r : starRingEnd ℂ (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) := Complex.conj_ofReal _
    rw [hconj_r]
    have hpref : (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ u *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ v =
        (((1 / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)) := by
      rw [← pow_add, ← Complex.ofReal_pow]
      congr 1; rw [one_div_pow]
    have hpow_u : (∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ u =
        ∑ ns : Fin u → Fin N, ∏ i : Fin u, eC ((h : ℝ) * ((b : ℝ) ^ ((ns i : ℕ) + 1) * α)) := by
      rw [Fintype.sum_pow]
    have hpow_v : starRingEnd ℂ ((∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ v) =
        ∑ ms : Fin v → Fin N, ∏ j : Fin v, eC (-((h : ℝ) * ((b : ℝ) ^ ((ms j : ℕ) + 1) * α))) := by
      rw [Fintype.sum_pow, map_sum]
      apply Finset.sum_congr rfl; intro ms _
      rw [map_prod]
      apply Finset.prod_congr rfl; intro j _
      exact (eC_neg _).symm
    calc ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ u *
            (∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ u) *
          ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ v *
            starRingEnd ℂ ((∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ v))
        = ((((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ u *
            (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ v) *
          ((∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ u *
            starRingEnd ℂ ((∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) ^ v)) := by ring
      _ = (((1 / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)) *
            ∑ p : (Fin u → Fin N) × (Fin v → Fin N),
              eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ)) := by
          rw [hpref, hpow_u, hpow_v, Fintype.sum_prod_type, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro ns _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ms _
          rw [eC_fin_sum, eC_fin_sum, ← eC_add]
          congr 1
          have heval : (phase ns ms).eval (b : ℤ) =
              h * ((∑ i : Fin u, (b : ℤ) ^ ((ns i : ℕ) + 1)) -
                   (∑ j : Fin v, (b : ℤ) ^ ((ms j : ℕ) + 1))) := by
            simp only [phase, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
            rw [← Polynomial.coe_evalRingHom, map_sum, map_sum]
            simp [Polynomial.coe_evalRingHom]
          rw [heval]
          push_cast
          simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  -- Coefficient formula for phase ns ms
  have hphase_coeff : ∀ (ns : Fin u → Fin N) (ms : Fin v → Fin N) (k : ℕ),
      (phase ns ms).coeff k =
        h * (((Finset.univ.filter (fun i : Fin u => (ns i : ℕ) + 1 = k)).card : ℤ) -
             ((Finset.univ.filter (fun j : Fin v => (ms j : ℕ) + 1 = k)).card : ℤ)) := by
    intro ns ms k
    simp only [phase, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    congr 1
    have hc1 : ∑ i : Fin u, (if k = (ns i : ℕ) + 1 then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun i : Fin u => (ns i : ℕ) + 1 = k)).card : ℤ) := by
      have hcomm : (fun i : Fin u => if k = (ns i : ℕ) + 1 then (1 : ℤ) else 0) =
          fun i : Fin u => if (ns i : ℕ) + 1 = k then (1 : ℤ) else 0 := by
        ext i; simp [eq_comm]
      rw [hcomm, Finset.sum_boole]
    have hc2 : ∑ j : Fin v, (if k = (ms j : ℕ) + 1 then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun j : Fin v => (ms j : ℕ) + 1 = k)).card : ℤ) := by
      have hcomm : (fun j : Fin v => if k = (ms j : ℕ) + 1 then (1 : ℤ) else 0) =
          fun j : Fin v => if (ms j : ℕ) + 1 = k then (1 : ℤ) else 0 := by
        ext j; simp [eq_comm]
      rw [hcomm, Finset.sum_boole]
    rw [hc1, hc2]
  -- Matching predicate coincides with phase ns ms = 0
  set isMatch : (Fin u → Fin N) × (Fin v → Fin N) → Prop := fun p =>
    ∀ r : Fin N, (Finset.univ.filter (fun i : Fin u => p.1 i = r)).card =
      (Finset.univ.filter (fun j : Fin v => p.2 j = r)).card
  have hzero_iff : ∀ p : (Fin u → Fin N) × (Fin v → Fin N), phase p.1 p.2 = 0 ↔ isMatch p := by
    intro p
    constructor
    · intro hz r
      have hc := hphase_coeff p.1 p.2 ((r : ℕ) + 1)
      rw [hz, Polynomial.coeff_zero] at hc
      have hsub0 : (((Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = (r : ℕ) + 1)).card : ℤ) -
          ((Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = (r : ℕ) + 1)).card : ℤ)) = 0 :=
        (mul_eq_zero.mp hc.symm).resolve_left hh0
      have hf1 : Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = (r : ℕ) + 1) =
          Finset.univ.filter (fun i : Fin u => p.1 i = r) := by
        ext i; simp [Fin.ext_iff]
      have hf2 : Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = (r : ℕ) + 1) =
          Finset.univ.filter (fun j : Fin v => p.2 j = r) := by
        ext j; simp [Fin.ext_iff]
      rw [hf1, hf2] at hsub0
      omega
    · intro hm
      ext k
      rw [hphase_coeff p.1 p.2 k, Polynomial.coeff_zero]
      cases k with
      | zero => simp
      | succ r =>
        by_cases hr : r < N
        · have hf1 : Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = r + 1) =
              Finset.univ.filter (fun i : Fin u => p.1 i = ⟨r, hr⟩) := by
            ext i; simp [Fin.ext_iff]
          have hf2 : Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = r + 1) =
              Finset.univ.filter (fun j : Fin v => p.2 j = ⟨r, hr⟩) := by
            ext j; simp [Fin.ext_iff]
          rw [hf1, hf2, hm ⟨r, hr⟩, sub_self, mul_zero]
        · have hf1 : Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = r + 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; have := i.2; have := (p.1 i).2; omega
          have hf2 : Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = r + 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j _; have := (p.2 j).2; omega
          rw [hf1, hf2]; simp
  -- Separate matching and non-matching tuples in baseAvgC
  have hdiff_eq : baseAvgC B (fun b =>
      (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ u *
        starRingEnd ℂ ((((Real.sqrt (N : ℝ) : ℝ) : ℂ) * baseWeylShift α b N h) ^ v)) -
      (((matchingTupleCount N u v : ℝ) / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ) =
      (((1 / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)) *
        ∑ p ∈ Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p),
          (∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
            (((B - 1 : ℕ) : ℝ) : ℂ) := by
    unfold baseAvgC
    simp_rw [hexpand_b]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isMatch]
    have hmatch_sum : ∑ p ∈ Finset.univ.filter isMatch,
        (∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
          (((B - 1 : ℕ) : ℝ) : ℂ) =
        (matchingTupleCount N u v : ℂ) := by
      have hterm : ∀ p ∈ Finset.univ.filter isMatch,
          (∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
            (((B - 1 : ℕ) : ℝ) : ℂ) = 1 := by
        intro p hp
        have hz : phase p.1 p.2 = 0 := (hzero_iff p).mpr (Finset.mem_filter.mp hp).2
        simp only [hz, Polynomial.eval_zero, Int.cast_zero, mul_zero, eC_zero,
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have hcard : B + 1 - 2 = B - 1 := by omega
        have hne : ((B - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : B - 1 ≠ 0)
        rw [hcard, Complex.ofReal_natCast, div_self hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hmatch_sum, mul_add]
    have hm_eq : (((1 / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ)) * (matchingTupleCount N u v : ℂ) =
        (((matchingTupleCount N u v : ℝ) / (Real.sqrt (N : ℝ)) ^ (u + v) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hm_eq, add_sub_cancel_left]
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (Real.sqrt (N : ℝ)) ^ (u + v))]
  -- Bound each non-matching term by W.eps B N
  have hnonmatch : ∀ p ∈ Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p),
      ‖(∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
        (((B - 1 : ℕ) : ℝ) : ℂ)‖ ≤ W.eps B N := by
    intro p hp
    have hPne : phase p.1 p.2 ≠ 0 := fun hz => (Finset.mem_filter.mp hp).2 ((hzero_iff p).mp hz)
    have hdeg_le : (phase p.1 p.2).natDegree ≤ N := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hphase_coeff p.1 p.2 k]
      have hf1 : Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; have := (p.1 i).2; omega
      have hf2 : Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; have := (p.2 j).2; omega
      rw [hf1, hf2]; simp
    have hdeg1 : 1 ≤ (phase p.1 p.2).natDegree := by
      by_contra hlt
      have hd0 : (phase p.1 p.2).natDegree = 0 := by omega
      apply hPne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have hc0 : (phase p.1 p.2).coeff 0 = 0 := by rw [hphase_coeff p.1 p.2 0]; simp
      rw [hc0, map_zero]
    have hPheight : ∀ k ∈ Finset.Icc 1 (phase p.1 p.2).natDegree,
        |((phase p.1 p.2).coeff k : ℝ)| ≤ (B : ℝ) ^ W.η := by
      intro k _
      rw [hphase_coeff p.1 p.2 k]
      push_cast
      rw [abs_mul]
      have hc1 : ((Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k)).card : ℝ) ≤ (u : ℝ) := by
        have : (Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k)).card ≤ u := by
          calc _ ≤ (Finset.univ : Finset (Fin u)).card := Finset.card_filter_le _ _
            _ = u := Fintype.card_fin u
        exact_mod_cast this
      have hc2 : ((Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k)).card : ℝ) ≤ (v : ℝ) := by
        have : (Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k)).card ≤ v := by
          calc _ ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_filter_le _ _
            _ = v := Fintype.card_fin v
        exact_mod_cast this
      have hdiff_le : |((Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k)).card : ℝ) -
          ((Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k)).card : ℝ)| ≤
          ((u + v : ℕ) : ℝ) := by
        push_cast
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k)).card,
          Nat.cast_nonneg (α := ℝ) (Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k)).card]
      calc |(h : ℝ)| * |((Finset.univ.filter (fun i : Fin u => (p.1 i : ℕ) + 1 = k)).card : ℝ) -
              ((Finset.univ.filter (fun j : Fin v => (p.2 j : ℕ) + 1 = k)).card : ℝ)|
          ≤ |(h : ℝ)| * ((u + v : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
        _ = ((u + v : ℕ) : ℝ) * |(h : ℝ)| := mul_comm _ _
        _ ≤ (B : ℝ) ^ W.η := hheight
    have hW := W.bound_bases hB hN hNlog (phase p.1 p.2) hdeg1 hdeg_le hPheight
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBm1_pos]
    exact hW
  have hcard_le : ((Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p)).card : ℝ) ≤
      (N : ℝ) ^ (u + v) := by
    have h1 : (Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p)).card ≤
        N ^ (u + v) := by
      calc _ ≤ (Finset.univ : Finset ((Fin u → Fin N) × (Fin v → Fin N))).card := Finset.card_filter_le _ _
        _ = N ^ u * N ^ v := by simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
        _ = N ^ (u + v) := (pow_add N u v).symm
    exact_mod_cast h1
  calc (1 / (Real.sqrt (N : ℝ)) ^ (u + v)) *
        ‖∑ p ∈ Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p),
          (∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
            (((B - 1 : ℕ) : ℝ) : ℂ)‖
      ≤ (1 / (Real.sqrt (N : ℝ)) ^ (u + v)) *
          ∑ p ∈ Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p),
            ‖(∑ b ∈ Finset.Icc 2 B, eC (α * (((phase p.1 p.2).eval (b : ℤ) : ℤ) : ℝ))) /
              (((B - 1 : ℕ) : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Real.sqrt (N : ℝ)) ^ (u + v)) *
          ∑ _p ∈ Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p),
            W.eps B N :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnonmatch) (by positivity)
    _ = (1 / (Real.sqrt (N : ℝ)) ^ (u + v)) *
          (((Finset.univ.filter (fun p : (Fin u → Fin N) × (Fin v → Fin N) => ¬ isMatch p)).card : ℝ) *
            W.eps B N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (Real.sqrt (N : ℝ)) ^ (u + v)) * ((N : ℝ) ^ (u + v) * W.eps B N) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (W.eps_pos B N).le) (by positivity)
    _ = (Real.sqrt (N : ℝ)) ^ (u + v) * W.eps B N := by
        have hNpow : (N : ℝ) ^ (u + v) =
            (Real.sqrt (N : ℝ)) ^ (u + v) * (Real.sqrt (N : ℝ)) ^ (u + v) := by
          rw [← mul_pow, Real.mul_self_sqrt hNpos.le]
        have hne : (Real.sqrt (N : ℝ)) ^ (u + v) ≠ 0 := pow_ne_zero _ hsqN_pos.ne'
        rw [hNpow]
        field_simp [hne]

/-- Helper: under `N² log(2N) = o(log B)`, for every fixed `A ≥ 0`, `N^A * W.eps B N → 0`. -/
lemma eps_mul_pow_tendsto_zero {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (A : ℝ) :
    Filter.Tendsto (fun t => (N t : ℝ) ^ A * W.eps (B t) (N t)) Filter.atTop (nhds 0) := by
  have hmin_pos : 0 < min W.c 1 := lt_min W.hc zero_lt_one
  have hCpos : 0 < 2 * W.C + 2 := by linarith [W.hC]
  set M_ratio : ℝ := max 1 ((|A| + 1) / (min W.c 1))
  have hM_pos : 0 < M_ratio := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsmall : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < (M_ratio)⁻¹ := by
    have h := (Metric.tendsto_atTop.mp hwin) ((M_ratio)⁻¹) (inv_pos.mpr hM_pos)
    rw [Filter.eventually_atTop]
    rcases h with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have hd := hT t ht
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hdom : ∀ᶠ t in Filter.atTop,
      (N t : ℝ) ^ A * W.eps (B t) (N t) ≤ (2 * W.C + 2) / (N t : ℝ) := by
    filter_upwards [hN_inf.eventually_ge_atTop 2, hB_inf.eventually_ge_atTop 2, hsmall] with t hNt hBt hwt
    have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
    have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith)
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) * M_ratio ≤ Real.log (B t : ℝ) := by
      have ha : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < (M_ratio)⁻¹ * Real.log (B t : ℝ) :=
        (div_lt_iff₀ hlogB).mp hwt
      have hb := mul_lt_mul_of_pos_left ha hM_pos
      have hmul : M_ratio * ((M_ratio)⁻¹ * Real.log (B t : ℝ)) = Real.log (B t : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      rw [hmul] at hb
      linarith
    have h2 : (|A| + 1) * Real.log (N t : ℝ) ≤ (min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2) := by
      have hMge : (|A| + 1) / (min W.c 1) ≤ M_ratio := le_max_right _ _
      have hlog_le : Real.log (N t : ℝ) ≤ Real.log (2 * (N t : ℝ)) :=
        Real.log_le_log hNpos (by linarith)
      have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
      have h3 : (|A| + 1) * ((N t : ℝ) ^ 2 * Real.log (N t : ℝ)) ≤
          (min W.c 1) * Real.log (B t : ℝ) := by
        calc (|A| + 1) * ((N t : ℝ) ^ 2 * Real.log (N t : ℝ))
            = (min W.c 1) * (((|A| + 1) / (min W.c 1)) * ((N t : ℝ) ^ 2 * Real.log (N t : ℝ))) := by
              field_simp [hmin_pos.ne']
          _ ≤ (min W.c 1) * (M_ratio * ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ hmin_pos.le
              exact mul_le_mul hMge (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _))
                (by positivity) hM_pos.le
          _ ≤ (min W.c 1) * Real.log (B t : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ hmin_pos.le
              linarith
      rw [le_div_iff₀ (pow_pos hNpos 2)]
      linarith
    have hA_le : (A + 1) * Real.log (N t : ℝ) ≤ (|A| + 1) * Real.log (N t : ℝ) := by
      have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hlogN_nn
    unfold UniformPolyWeylBound.eps
    calc (N t : ℝ) ^ A * ((2 * W.C + 2) * Real.exp (-(min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2)))
        = (2 * W.C + 2) * Real.exp (A * Real.log (N t : ℝ) - (min W.c 1) * Real.log (B t : ℝ) / ((N t : ℝ) ^ 2)) := by
          rw [Real.rpow_def_of_pos hNpos, mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ (2 * W.C + 2) * Real.exp (-Real.log (N t : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCpos.le
      _ = (2 * W.C + 2) / (N t : ℝ) := by
          rw [Real.exp_neg, Real.exp_log hNpos, div_eq_mul_inv]
  apply squeeze_zero'
  · filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (W.eps_pos _ _).le
  · exact hdom
  · have hinv : Filter.Tendsto (fun t => (2 * W.C + 2) * (N t : ℝ)⁻¹) Filter.atTop (nhds ((2 * W.C + 2) * 0)) :=
      (tendsto_inv_atTop_zero.comp hN_inf).const_mul _
    simpa [div_eq_mul_inv] using hinv

/-- Helper: `(N.descFactorial s : ℝ) / N^s → 1` as `N → ∞`. -/
lemma descFactorial_div_pow_tendsto_one (s : ℕ) (N : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t => (Nat.descFactorial (N t) s : ℝ) / ((N t : ℝ) ^ s))
      Filter.atTop (nhds 1) := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hlim_fac : Filter.Tendsto (fun t => (((N t : ℝ) - (k : ℝ)) / (N t : ℝ)))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun t => (1 : ℝ) - (k : ℝ) * (N t : ℝ)⁻¹)
          Filter.atTop (nhds (1 - (k : ℝ) * 0)) :=
        tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hN_inf).const_mul _)
      simp only [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt
      have hne : (N t : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    have hprod := ih.mul hlim_fac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN_inf.eventually_ge_atTop (k + 1 : ℝ)] with t hNt
    have hNk : k ≤ N t := by exact_mod_cast (by linarith : (k : ℝ) ≤ (N t : ℝ))
    rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_sub hNk]
    ring

/-- **Complex Gaussian CLT moments for `√N W^+_{b,h}(α; N)` under `N² log(2N) = o(log B)`**
(Paper 2, Theorem 6, eq. (13a)): all mixed moments converge to the exact moments
`δ_{u,v} u!` of the moment-determinate standard complex Gaussian `π⁻¹ e^{-|z|²} d²z`. -/
theorem clt_moments_shift_tendsto_gaussian {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (h : ℤ) (hh0 : h ≠ 0) (u v : ℕ) :
    Filter.Tendsto (fun t => baseAvgC (B t) (fun b =>
        (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ v)))
      Filter.atTop (nhds (if u = v then (Nat.factorial u : ℂ) else 0)) := by
  -- Step 1: Error between actual moment and matchingTupleCount / (√N)^{u+v} tends to 0
  have herr_zero : Filter.Tendsto (fun t =>
      baseAvgC (B t) (fun b =>
        (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ v)) -
      (((matchingTupleCount (N t) u v : ℝ) / (Real.sqrt (N t : ℝ)) ^ (u + v) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_lim := eps_mul_pow_tendsto_zero W N B hN_inf hB_inf hwin ((u + v : ℕ) : ℝ)
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hpow_lim
    have hwin1 : ∀ᶠ t in Filter.atTop,
        ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < 1 := by
      have h0 := (Metric.tendsto_atTop.mp hwin) 1 zero_lt_one
      rw [Filter.eventually_atTop]
      rcases h0 with ⟨T, hT⟩
      refine ⟨T, fun t ht => ?_⟩
      have hd := hT t ht
      rw [Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have hB_H : ∀ᶠ t in Filter.atTop, (((u + v : ℕ) : ℝ) * |(h : ℝ)|) ≤ (B t : ℝ) ^ W.η := by
      filter_upwards [hB_inf.eventually_ge_atTop ((((u + v : ℕ) : ℝ) * |(h : ℝ)|) ^ (W.η⁻¹))] with t ht
      calc (((u + v : ℕ) : ℝ) * |(h : ℝ)|)
          = ((((u + v : ℕ) : ℝ) * |(h : ℝ)|) ^ (W.η⁻¹)) ^ W.η := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ W.hη_pos.ne', Real.rpow_one]
        _ ≤ (B t : ℝ) ^ W.η := Real.rpow_le_rpow (by positivity) ht W.hη_pos.le
    filter_upwards [hB_inf.eventually_ge_atTop (max (W.B₀ : ℝ) 2),
      hN_inf.eventually_ge_atTop 2, hwin1, hB_H] with t hBt hNt hwt hBH
    have hB0 : W.B₀ ≤ B t := by exact_mod_cast (le_trans (le_max_left _ _) hBt)
    have hN1 : 1 ≤ N t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N t : ℝ))
    have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith [le_max_right (W.B₀ : ℝ) 2])
    have hNlog : (N t : ℝ) ≤ Real.log (B t : ℝ) := by
      have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < Real.log (B t : ℝ) := by
        have := (div_lt_iff₀ hlogB).mp hwt; linarith
      have hlog4 : (1 : ℝ) ≤ Real.log (2 * (N t : ℝ)) := by
        have h2e : Real.exp 1 ≤ 2 * (N t : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log (Real.exp_pos 1) h2e
      have hNsq : (N t : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hm := mixed_weyl_moment_shift_bound W hB0 hN1 hNlog h hh0 u v hBH
    refine hm.trans ?_
    apply mul_le_mul_of_nonneg_right _ (W.eps_pos _ _).le
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) (u + v)
  -- Step 2: Matching count / (√N)^{u+v} tends to δ_{u,v} u!
  have hmain : Filter.Tendsto (fun t =>
      (((matchingTupleCount (N t) u v : ℝ) / (Real.sqrt (N t : ℝ)) ^ (u + v) : ℝ) : ℂ))
      Filter.atTop (nhds (if u = v then (Nat.factorial u : ℂ) else 0)) := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hreal : Filter.Tendsto (fun t =>
          (matchingTupleCount (N t) u u : ℝ) / (Real.sqrt (N t : ℝ)) ^ (u + u))
          Filter.atTop (nhds (Nat.factorial u : ℝ)) := by
        have hlo := (descFactorial_div_pow_tendsto_one u N hN_inf).const_mul (Nat.factorial u : ℝ)
        rw [mul_one] at hlo
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        · filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt
          have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
          have hsq : (Real.sqrt (N t : ℝ)) ^ (u + u) = (N t : ℝ) ^ u := by
            rw [← two_mul, pow_mul, Real.sq_sqrt hNpos.le]
          rw [hsq, ← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (pow_nonneg hNpos.le u)
          exact_mod_cast matchingTupleCount_ge_factorial_mul_desc (N t) u
        · filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt
          have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
          have hsq : (Real.sqrt (N t : ℝ)) ^ (u + u) = (N t : ℝ) ^ u := by
            rw [← two_mul, pow_mul, Real.sq_sqrt hNpos.le]
          rw [hsq, div_le_iff₀ (pow_pos hNpos u)]
          exact_mod_cast matchingTupleCount_le_factorial_mul_pow (N t) u
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa [Function.comp_def, Complex.ofReal_natCast] using hcomp
    · simp only [huv, ↓reduceIte]
      have hzero : (fun t => (((matchingTupleCount (N t) u v : ℝ) /
          (Real.sqrt (N t : ℝ)) ^ (u + v) : ℝ) : ℂ)) = fun _ => 0 := by
        ext t; rw [matchingTupleCount_eq_zero_of_ne huv]; simp
      rw [hzero]
      exact tendsto_const_nhds
  simpa using herr_zero.add hmain

/-- Difference between shifted (`1..N`) and unshifted (`0..N-1`) normalized Weyl sums is `≤ 2 / N`. -/
lemma norm_baseWeylShift_sub_baseWeyl_le (α : ℝ) (b N : ℕ) (hN : 1 ≤ N) (h : ℤ) :
    ‖baseWeylShift α b N h - baseWeyl α b N h‖ ≤ 2 / (N : ℝ) := by
  unfold baseWeylShift baseWeyl weylAvg1D baseOrbitShift baseOrbit
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  have htel : (∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ ((n : ℕ) + 1) * α))) -
      (∑ n : Fin N, eC ((h : ℝ) * ((b : ℝ) ^ (n : ℕ) * α))) =
      eC ((h : ℝ) * ((b : ℝ) ^ N * α)) - eC ((h : ℝ) * ((b : ℝ) ^ 0 * α)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => eC ((h : ℝ) * ((b : ℝ) ^ (k + 1) * α))),
        Fin.sum_univ_eq_sum_range (fun k => eC ((h : ℝ) * ((b : ℝ) ^ k * α))),
        ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k => eC ((h : ℝ) * ((b : ℝ) ^ k * α))) N]
  rw [htel]
  have h2 : ‖eC ((h : ℝ) * ((b : ℝ) ^ N * α)) - eC ((h : ℝ) * ((b : ℝ) ^ 0 * α))‖ ≤ 2 := by
    calc _ ≤ ‖eC ((h : ℝ) * ((b : ℝ) ^ N * α))‖ + ‖eC ((h : ℝ) * ((b : ℝ) ^ 0 * α))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_eC]; norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc (1 / (N : ℝ)) * ‖eC ((h : ℝ) * ((b : ℝ) ^ N * α)) - eC ((h : ℝ) * ((b : ℝ) ^ 0 * α))‖
      ≤ (1 / (N : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / (N : ℝ) := by ring

/-- Algebraic perturbation bound `‖z^k - w^k‖ ≤ k ‖z - w‖ (‖z‖ + 1)^k` whenever `‖z - w‖ ≤ 1`. -/
lemma norm_pow_sub_pow_le {z w : ℂ} (hzw : ‖z - w‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ k := by
  have hw : ‖w‖ ≤ ‖z‖ + 1 := by
    have h := norm_sub_le z (z - w)
    rw [sub_sub_cancel] at h
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - w ^ (k + 1) = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by ring
    rw [hsplit]
    have hz1 : ‖z‖ ≤ ‖z‖ + 1 := by linarith
    have hzpow : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg _) hz1 k
    have h1 : ‖(z - w) * z ^ k‖ ≤ ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := by
      rw [norm_mul, norm_pow]
      calc ‖z - w‖ * ‖z‖ ^ k ≤ ‖z - w‖ * (‖z‖ + 1) ^ k :=
            mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
        _ ≤ ‖z - w‖ * ((‖z‖ + 1) ^ k * (‖z‖ + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact le_mul_of_one_le_right (pow_nonneg (by positivity) k) (by linarith [norm_nonneg z])
        _ = ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := by rw [pow_succ]
    have h2 : ‖w * (z ^ k - w ^ k)‖ ≤ (k : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := by
      rw [norm_mul]
      calc ‖w‖ * ‖z ^ k - w ^ k‖
          ≤ (‖z‖ + 1) * ((k : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ k) :=
            mul_le_mul hw ih (norm_nonneg _) (by positivity)
        _ = (k : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := by rw [pow_succ]; ring
    calc ‖(z - w) * z ^ k + w * (z ^ k - w ^ k)‖
        ≤ ‖(z - w) * z ^ k‖ + ‖w * (z ^ k - w ^ k)‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) + (k : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ (k + 1) := by push_cast; ring

/-- **Complex Gaussian CLT moments for the unshifted `0..N-1` Weyl sum `√N W_{b,h}(α; N)`**
under `N² log(2N) = o(log B)` (Paper 2, Theorem 6, eq. (13a)). -/
theorem clt_moments_tendsto_gaussian {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (h : ℤ) (hh0 : h ≠ 0) (u v : ℕ) :
    Filter.Tendsto (fun t => baseAvgC (B t) (fun b =>
        (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ v)))
      Filter.atTop (nhds (if u = v then (Nat.factorial u : ℂ) else 0)) := by
  have hshift := clt_moments_shift_tendsto_gaussian W N B hN_inf hB_inf hwin h hh0 u v
  -- Show the difference between unshifted and shifted moments tends to 0
  have hdiff_zero : Filter.Tendsto (fun t =>
      baseAvgC (B t) (fun b =>
        (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ v)) -
      baseAvgC (B t) (fun b =>
        (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ u *
          starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ v)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- Upper bound by C_uv / √N * (E[|√N W^+|^{2(u+v)}] + 2) → 0
    set m := u + v
    have h2m_lim := clt_moments_shift_tendsto_gaussian W N B hN_inf hB_inf hwin h hh0 m m
    simp only [↓reduceIte] at h2m_lim
    have h2m_real : Filter.Tendsto (fun t =>
        baseAvg (B t) (fun b => ‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m)))
        Filter.atTop (nhds (Nat.factorial m : ℝ)) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp h2m_lim
      simp only [Complex.natCast_re] at hre
      refine hre.congr' ?_
      filter_upwards [hB_inf.eventually_ge_atTop 2] with t hBt
      dsimp only [Function.comp_def]
      unfold baseAvgC baseAvg
      have hsum_eq : ∑ b ∈ Finset.Icc 2 (B t),
          (((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ m *
            starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ m) =
          ((∑ b ∈ Finset.Icc 2 (B t),
            ‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, ← pow_mul, mul_comm m 2]
      rw [hsum_eq, ← Complex.ofReal_div, Complex.ofReal_re]
    have hinv_sqrt : Filter.Tendsto (fun t => (Real.sqrt (N t : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_inf)
    have hupper_lim : Filter.Tendsto (fun t =>
        (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ *
          (baseAvg (B t) (fun b =>
            ‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m)) + 2))
        Filter.atTop (nhds 0) := by
      have h1 := (hinv_sqrt.const_mul (2 * (m : ℝ) * (2 : ℝ) ^ m)).mul
        (h2m_real.add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using h1
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hupper_lim
    filter_upwards [hB_inf.eventually_ge_atTop 2, hN_inf.eventually_ge_atTop 4] with t hBt hNt
    have hB2 : 2 ≤ B t := by exact_mod_cast hBt
    have hN1 : 1 ≤ N t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N t : ℝ))
    have hBm1 : (0 : ℝ) < ((B t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B t - 1)
    have hsqN : 2 ≤ Real.sqrt (N t : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hpt : ∀ b ∈ Finset.Icc 2 (B t),
        ‖((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ u *
            starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ v)) -
          ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ u *
            starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h) ^ v))‖ ≤
        (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ *
          (‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m) + 2) := by
      intro b _
      set z := ((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h
      set w := ((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h
      have hzw_le : ‖z - w‖ ≤ 2 * (Real.sqrt (N t : ℝ))⁻¹ := by
        have hsub : z - w = ((Real.sqrt (N t : ℝ) : ℝ) : ℂ) *
            (baseWeylShift α b (N t) h - baseWeyl α b (N t) h) := by simp only [z, w]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (N t : ℝ) * ‖baseWeylShift α b (N t) h - baseWeyl α b (N t) h‖
            ≤ Real.sqrt (N t : ℝ) * (2 / (N t : ℝ)) :=
              mul_le_mul_of_nonneg_left (norm_baseWeylShift_sub_baseWeyl_le α b (N t) hN1 h)
                (Real.sqrt_nonneg _)
          _ = 2 * (Real.sqrt (N t : ℝ))⁻¹ := by
              have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
              have hsq : Real.sqrt (N t : ℝ) * Real.sqrt (N t : ℝ) = (N t : ℝ) := Real.mul_self_sqrt hNpos.le
              have hsqne : Real.sqrt (N t : ℝ) ≠ 0 := by linarith
              field_simp [hNpos.ne', hsqne]
              linarith
      have hzw1 : ‖z - w‖ ≤ 1 := by
        calc ‖z - w‖ ≤ 2 * (Real.sqrt (N t : ℝ))⁻¹ := hzw_le
          _ ≤ 2 * (2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hsqN) (by norm_num)
          _ = 1 := by norm_num
      have hsplit : w ^ u * starRingEnd ℂ (w ^ v) - z ^ u * starRingEnd ℂ (z ^ v) =
          -(z ^ u - w ^ u) * starRingEnd ℂ (z ^ v) - w ^ u * starRingEnd ℂ (z ^ v - w ^ v) := by
        rw [map_sub]; ring
      rw [hsplit]
      have hw1 : ‖w‖ ≤ ‖z‖ + 1 := by
        have h := norm_sub_le z (z - w); rw [sub_sub_cancel] at h; linarith
      have ht1 : ‖-(z ^ u - w ^ u) * starRingEnd ℂ (z ^ v)‖ ≤
          (u : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := by
        rw [norm_mul, norm_neg, Complex.norm_conj, norm_pow]
        calc ‖z ^ u - w ^ u‖ * ‖z‖ ^ v
            ≤ ((u : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ u) * (‖z‖ + 1) ^ v :=
              mul_le_mul (norm_pow_sub_pow_le hzw1 u)
                (pow_le_pow_left₀ (norm_nonneg _) (by linarith) v) (by positivity) (by positivity)
          _ = (u : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := by simp only [m, pow_add]; ring
      have ht2 : ‖w ^ u * starRingEnd ℂ (z ^ v - w ^ v)‖ ≤
          (v : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := by
        rw [norm_mul, Complex.norm_conj, norm_pow]
        calc ‖w‖ ^ u * ‖z ^ v - w ^ v‖
            ≤ (‖z‖ + 1) ^ u * ((v : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ v) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1 u)
                (norm_pow_sub_pow_le hzw1 v) (norm_nonneg _) (by positivity)
          _ = (v : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := by simp only [m, pow_add]; ring
      have hpow_m : (‖z‖ + 1) ^ m ≤ (2 : ℝ) ^ m * (‖z‖ ^ (2 * m) + 2) := by
        have hmax : (‖z‖ + 1) ^ m ≤ (2 * max ‖z‖ 1) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left ‖z‖ 1, le_max_right ‖z‖ 1]) m
        rw [mul_pow] at hmax
        have hmax_le : (max ‖z‖ 1) ^ m ≤ ‖z‖ ^ (2 * m) + 2 := by
          rcases le_total ‖z‖ 1 with hle | hge
          · rw [max_eq_right hle, one_pow]; linarith [pow_nonneg (norm_nonneg z) (2 * m)]
          · rw [max_eq_left hge]
            have h1 : ‖z‖ ^ m ≤ ‖z‖ ^ (2 * m) := pow_le_pow_right₀ hge (by omega)
            linarith
        exact hmax.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      calc ‖-(z ^ u - w ^ u) * starRingEnd ℂ (z ^ v) - w ^ u * starRingEnd ℂ (z ^ v - w ^ v)‖
          ≤ ‖-(z ^ u - w ^ u) * starRingEnd ℂ (z ^ v)‖ + ‖w ^ u * starRingEnd ℂ (z ^ v - w ^ v)‖ :=
            norm_sub_le _ _
        _ ≤ (u : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m + (v : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := add_le_add ht1 ht2
        _ = (m : ℝ) * ‖z - w‖ * (‖z‖ + 1) ^ m := by simp only [m]; push_cast; ring
        _ ≤ (m : ℝ) * (2 * (Real.sqrt (N t : ℝ))⁻¹) * ((2 : ℝ) ^ m * (‖z‖ ^ (2 * m) + 2)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hzw_le (Nat.cast_nonneg m)) hpow_m
              (by positivity) (by positivity)
        _ = (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ * (‖z‖ ^ (2 * m) + 2) := by ring
    -- Average over b ∈ Icc 2 (B t)
    unfold baseAvgC
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hBm1]
    calc ‖∑ b ∈ Finset.Icc 2 (B t), _‖ / ((B t - 1 : ℕ) : ℝ)
        ≤ (∑ b ∈ Finset.Icc 2 (B t), ‖_‖) / ((B t - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hBm1.le
      _ ≤ (∑ b ∈ Finset.Icc 2 (B t),
            (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ *
              (‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m) + 2)) /
            ((B t - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hBm1.le
      _ = (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ *
            (baseAvg (B t) (fun b =>
              ‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m)) + 2) := by
          change baseAvg (B t) (fun b => (2 * (m : ℝ) * (2 : ℝ) ^ m) * (Real.sqrt (N t : ℝ))⁻¹ *
            (‖(((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeylShift α b (N t) h)‖ ^ (2 * m) + 2)) = _
          rw [baseAvg_const_mul, baseAvg_add, baseAvg_const hB2]
  simpa using hdiff_zero.add hshift

/-! ## Section 5: Sharp Expected Discrepancy `O(N^{-1/2})` via Dyadic 4th-Moment Chaining -/

/-- Upper bound `∑_{h ∈ [-H, H]^k \ {0}} 1 / r(h) ≤ (3 + 2 log H)^k`. -/
lemma sum_inv_hypWeight_le {k : ℕ} (H : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
      (1 / hypWeight h) ≤ (3 + 2 * Real.log (H : ℝ)) ^ k := by
  set I := Finset.Icc (-(H : ℤ)) (H : ℤ)
  set B := Fintype.piFinset (fun _ : Fin k => I)
  have h1d : ∑ m ∈ I, (1 / (max 1 m.natAbs : ℝ)) ≤ 3 + 2 * Real.log (H : ℝ) := by
    have h0mem : (0 : ℤ) ∈ I := by simp only [I, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase I _ h0mem]
    have h0val : (1 / (max 1 (0 : ℤ).natAbs : ℝ)) = 1 := by simp
    rw [h0val]
    have hsplit : I.erase 0 =
        (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
        (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) := by
      ext z
      simp only [I, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hz0, hlo, hhi⟩
        rcases lt_or_gt_of_ne hz0 with hlt | hgt
        · right; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨m, ⟨hm1, hmH⟩, rfl⟩ | ⟨m, ⟨hm1, hmH⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)))
        ((Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨m₂, hm₂, heq⟩
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab),
        Finset.sum_image (fun a _ b _ hab => by omega)]
    have hpos_eq : ∀ m ∈ Finset.Icc 1 H, (1 / (max 1 (m : ℤ).natAbs : ℝ)) = 1 / (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hnat : (m : ℤ).natAbs = m := Int.natAbs_natCast m
      rw [hnat, max_eq_right (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]
    have hneg_eq : ∀ m ∈ Finset.Icc 1 H, (1 / (max 1 (-(m : ℤ)).natAbs : ℝ)) = 1 / (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hnat : (-(m : ℤ)).natAbs = m := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [hnat, max_eq_right (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]
    rw [Finset.sum_congr rfl hpos_eq, Finset.sum_congr rfl hneg_eq, ← two_mul]
    linarith [harmonic_sum_le_one_add_log H hH]
  calc ∑ h ∈ B.erase 0, (1 / hypWeight h)
      ≤ ∑ h ∈ B, (1 / hypWeight h) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 B) (fun _ _ _ => by
          exact div_nonneg zero_le_one (hypWeight_pos _).le)
    _ = ∑ h ∈ B, ∏ j : Fin k, (1 / (max 1 (h j).natAbs : ℝ)) := by
        apply Finset.sum_congr rfl; intro h _
        unfold hypWeight
        rw [one_div, ← Finset.prod_inv_distrib]
        simp_rw [← one_div]
    _ = ∏ _j : Fin k, ∑ m ∈ I, (1 / (max 1 m.natAbs : ℝ)) := by
        symm; exact Finset.prod_univ_sum (fun _ : Fin k => I) (fun _ m => 1 / (max 1 m.natAbs : ℝ))
    _ = (∑ m ∈ I, (1 / (max 1 m.natAbs : ℝ))) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (3 + 2 * Real.log (H : ℝ)) ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) h1d k

/-- Indicator `1_{inArc (b^e α) a L}` as a real number in `{0, 1}`. -/
noncomputable def arcInd (α : ℝ) (b e : ℕ) (a L : ℝ) : ℝ :=
  if inArc ((b : ℝ) ^ e * α) a L then 1 else 0

/-- **Joint `r`-tuple box discrepancy over bases `b ∈ {2, …, B}`** (R2 Theorem 6, line 330):
for any `r ≥ 1` distinct positive exponents `exps : Fin r → ℕ` in `[1, N]`, the joint empirical
frequency of `∏_{j<r} inArc (b^{exps j} α) (a j) (L j)` differs from `∏_{j<r} L j` by at most
`5 r² / (H + 1) + (6 / 5) (3 + 2 log H)^r W.eps B N`. -/
theorem joint_box_discrepancy_bound {α : ℝ} (W : UniformPolyWeylBound α)
    {B N H r : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (hH1 : 1 ≤ H) (hH : (H : ℝ) ≤ (B : ℝ) ^ W.η) (hr : 1 ≤ r)
    (exps : Fin r → ℕ) (hinj : Function.Injective exps)
    (hexps : ∀ j, 1 ≤ exps j ∧ exps j ≤ N)
    (a L : Fin r → ℝ) (hL : ∀ j, 0 ≤ L j ∧ L j ≤ 1) :
    |baseAvg B (fun b => ∏ j : Fin r, arcInd α b (exps j) (a j) (L j)) - ∏ j : Fin r, L j| ≤
      5 * ((r : ℝ) ^ 2) / ((H : ℝ) + 1) +
        (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ r * W.eps B N := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hBm1_pos : 1 ≤ B - 1 := by omega
  have hBm1_R : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hBm1_pos
  -- View b ∈ Icc 2 B as Fin (B - 1) via i ↦ i.1 + 2
  set pts : Fin (B - 1) → Fin r → ℝ := fun i j => ((i.1 + 2 : ℕ) : ℝ) ^ (exps j) * α
  have havg_eq : baseAvg B (fun b => ∏ j : Fin r, arcInd α b (exps j) (a j) (L j)) -
      ∏ j : Fin r, L j = boxSignedErr pts a L := by
    unfold baseAvg boxSignedErr
    congr 1
    congr 1
    have hsum_ind : ∑ b ∈ Finset.Icc 2 B, ∏ j : Fin r, arcInd α b (exps j) (a j) (L j) =
        (((Finset.Icc 2 B).filter (fun b : ℕ => ∀ j : Fin r, inArc ((b : ℝ) ^ (exps j) * α) (a j) (L j))).card : ℝ) := by
      have hprod : ∀ b : ℕ, ∏ j : Fin r, arcInd α b (exps j) (a j) (L j) =
          if ∀ j : Fin r, inArc ((b : ℝ) ^ (exps j) * α) (a j) (L j) then (1 : ℝ) else 0 := by
        intro b
        by_cases hall : ∀ j : Fin r, inArc ((b : ℝ) ^ (exps j) * α) (a j) (L j)
        · rw [ite_eq_left_iff.mpr (fun c => absurd hall c)]
          exact Finset.prod_eq_one (fun j _ => by unfold arcInd; exact ite_eq_left_iff.mpr (fun c => absurd (hall j) c))
        · rw [ite_eq_right_iff.mpr (fun c => absurd c hall)]
          push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold arcInd; exact ite_eq_right_iff.mpr (fun c => absurd c hj₀))
      simp_rw [hprod, Finset.sum_boole]
    rw [hsum_ind]
    congr 1
    apply Finset.card_bij (fun (b : ℕ) hb => ⟨b - 2, by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1; omega⟩)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hb1 := (Finset.mem_Icc.mp hb.1).1
      intro j
      have hadd : b - 2 + 2 = b := by omega
      simpa only [pts, hadd] using hb.2 j
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1).1
      have hval : b₁ - 2 = b₂ - 2 := congr_arg Fin.val heq
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.1 + 2, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hi⟩
  rw [havg_eq]
  have hle_disc := abs_boxSignedErr_le_boxDiscrepancy hBm1_pos pts a L hL
  have hetk := erdos_turan_koksma_hyp hBm1_pos hr H hH1 pts
  refine (hle_disc.trans hetk).trans ?_
  apply add_le_add le_rfl
  -- Bound every nonzero frequency h ∈ [-H, H]^r \ {0} by W.eps B N
  have hweyl_le : ∀ h ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
      ‖weylAvgKD pts h‖ ≤ W.eps B N := by
    intro h hh
    rw [Finset.mem_erase, Fintype.mem_piFinset] at hh
    set P : Polynomial ℤ := ∑ j : Fin r, Polynomial.C (h j) * Polynomial.X ^ (exps j)
    have hcoeff : ∀ k : ℕ, P.coeff k =
        ∑ j : Fin r, if k = exps j then h j else 0 := by
      intro k
      simp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> ring
    have hcoeff_at : ∀ j₀ : Fin r, P.coeff (exps j₀) = h j₀ := by
      intro j₀
      rw [hcoeff (exps j₀), Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        have : exps j₀ ≠ exps j := fun heq => hne (hinj heq).symm
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    have hne0 : ∃ j₀ : Fin r, h j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hh.1
      ext j; exact hall j
    rcases hne0 with ⟨j₀, hj₀⟩
    have hdeg1 : 1 ≤ P.natDegree := by
      have hge : exps j₀ ≤ P.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_at j₀]; exact hj₀)
      exact le_trans (hexps j₀).1 hge
    have hdegN : P.natDegree ≤ N := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hcoeff k]
      apply Finset.sum_eq_zero; intro j _
      have : k ≠ exps j := by have := (hexps j).2; omega
      simp [this]
    have hPheight : ∀ k ∈ Finset.Icc 1 P.natDegree, |(P.coeff k : ℝ)| ≤ (B : ℝ) ^ W.η := by
      intro k _
      by_cases hex : ∃ j : Fin r, exps j = k
      · rcases hex with ⟨j, rfl⟩
        rw [hcoeff_at j]
        have hjH := Finset.mem_Icc.mp (hh.2 j)
        have habs : |(h j : ℝ)| ≤ (H : ℝ) := by
          rw [abs_le]
          exact ⟨by exact_mod_cast hjH.1, by exact_mod_cast hjH.2⟩
        exact habs.trans hH
      · have hc0 : P.coeff k = 0 := by
          rw [hcoeff k]
          apply Finset.sum_eq_zero; intro j _
          have : k ≠ exps j := fun heq => hex ⟨j, heq.symm⟩
          simp [this]
        rw [hc0, Int.cast_zero, abs_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg B) W.η
    have hW := W.bound_bases hB hN hNlog P hdeg1 hdegN hPheight
    -- Relate weylAvgKD pts h to ∑ b ∈ Icc 2 B, eC (α * P(b))
    have hsum_eq : ∑ i : Fin (B - 1), eC (∑ j : Fin r, (h j : ℝ) * pts i j) =
        ∑ b ∈ Finset.Icc 2 B, eC (α * ((P.eval (b : ℤ) : ℤ) : ℝ)) := by
      apply Finset.sum_bij (fun (i : Fin (B - 1)) _ => i.1 + 2)
      · intro i _; rw [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ heq; ext; omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact ⟨⟨b - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        congr 1
        have heval : P.eval ((i.1 + 2 : ℕ) : ℤ) =
            ∑ j : Fin r, h j * ((i.1 + 2 : ℕ) : ℤ) ^ (exps j) := by
          simp only [P]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          apply Finset.sum_congr rfl; intro j _
          simp [Polynomial.coe_evalRingHom]
        rw [heval]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [pts]; push_cast; ring
    unfold weylAvgKD
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / ((B - 1 : ℕ) : ℝ)), one_div, inv_mul_eq_div]
    exact hW
  calc (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin r =>
          Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0, ‖weylAvgKD pts h‖ / hypWeight h
      ≤ (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin r =>
          Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0, W.eps B N / hypWeight h := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum (fun h hh => div_le_div_of_nonneg_right (hweyl_le h hh) (hypWeight_pos h).le)
    _ = (6 / 5 : ℝ) * ((∑ h ∈ (Fintype.piFinset (fun _ : Fin r =>
          Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0, 1 / hypWeight h) * W.eps B N) := by
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro h _; ring
    _ ≤ (6 / 5 : ℝ) * ((3 + 2 * Real.log (H : ℝ)) ^ r * W.eps B N) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (sum_inv_hypWeight_le H hH1) (W.eps_pos B N).le
    _ = (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ r * W.eps B N := by ring

/-- Exact i.i.d. `Bernoulli(L)` 4-tuple central moment term for index tuple `t : Fin 4 → Fin N`. -/
def bern4Term {N : ℕ} (t : Fin 4 → Fin N) (L : ℝ) : ℝ :=
  ∑ S : Finset (Fin 4), (-L) ^ (4 - S.card) * L ^ (S.image t).card

lemma bern4Term_eq_zero_of_singleton {N : ℕ} {t : Fin 4 → Fin N} {i₀ : Fin 4}
    (hsing : ∀ j : Fin 4, j ≠ i₀ → t j ≠ t i₀) (L : ℝ) :
    bern4Term t L = 0 := by
  unfold bern4Term
  let A := (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => i₀ ∉ S)
  let B := (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => i₀ ∈ S)
  have hsplit : ∑ S : Finset (Fin 4), (-L) ^ (4 - S.card) * L ^ (S.image t).card =
      (∑ S ∈ A, (-L) ^ (4 - S.card) * L ^ (S.image t).card) +
      (∑ S ∈ B, (-L) ^ (4 - S.card) * L ^ (S.image t).card) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) => i₀ ∈ S) _).symm
  rw [hsplit]
  have hbij : ∑ S ∈ B, (-L) ^ (4 - S.card) * L ^ (S.image t).card =
      ∑ S ∈ A, (-L) ^ (4 - (insert i₀ S).card) * L ^ ((insert i₀ S).image t).card := by
    symm
    apply Finset.sum_bij (fun S _ => insert i₀ S)
    · intro S _; simp [B]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : i₀ ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : i₀ ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      ext x
      by_cases hx : x = i₀
      · subst hx; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x
        simpa [hx] using this
    · intro T hT
      have hiT : i₀ ∈ T := (Finset.mem_filter.mp hT).2
      exact ⟨T.erase i₀, by simp [A], Finset.insert_erase hiT⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  have hiS : i₀ ∉ S := (Finset.mem_filter.mp hS).2
  have hcard_lt : S.card < 4 := by
    have hlt : S.card < (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq => hiS (heq.symm ▸ Finset.mem_univ i₀)⟩)
    simpa using hlt
  have hnot_img : t i₀ ∉ S.image t := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hjS, htj⟩
    exact hsing j (fun heq => hiS (heq ▸ hjS)) htj
  rw [Finset.card_insert_of_notMem hiS, Finset.image_insert, Finset.card_insert_of_notMem hnot_img]
  have hsub : 4 - S.card = (4 - (S.card + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  ring

lemma bern4Term_const {N : ℕ} (n : Fin N) (L : ℝ) :
    bern4Term (fun _ : Fin 4 => n) L ≤ L := by
  unfold bern4Term
  have h0 : (∅ : Finset (Fin 4)) ∈ (Finset.univ : Finset (Finset (Fin 4))) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have hnonempty : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase ∅,
      (-L) ^ (4 - S.card) * L ^ (S.image (fun _ : Fin 4 => n)).card = (-L) ^ (4 - S.card) * L := by
    intro S hS
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have himg : S.image (fun _ : Fin 4 => n) = {n} := Finset.image_const hne n
    rw [himg, Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl hnonempty, ← Finset.sum_mul]
  have hbinom : ∑ S : Finset (Fin 4), (-L) ^ (4 - S.card) = (1 - L) ^ 4 := by
    have h := Finset.prod_add (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => -L) Finset.univ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, one_mul,
      Finset.powerset_univ, ← sub_eq_add_neg] at h
    rw [h]
    apply Finset.sum_congr rfl; intro S _
    have hcomp : (Finset.univ \ S).card = 4 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hcomp]
  have herase : ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase ∅, (-L) ^ (4 - S.card) =
      (1 - L) ^ 4 - (-L) ^ 4 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin 4)))
      (fun S => (-L) ^ (4 - S.card)) h0
    simp only [Finset.card_empty, Nat.sub_zero] at this
    linarith
  rw [herase]
  simp only [Finset.card_empty, Nat.sub_zero, Finset.image_empty, pow_zero, mul_one]
  -- (-L)^4 + ((1 - L)^4 - (-L)^4) * L = L - L^2 * (3 * (L - 1)^2 + 1) ≤ L
  have halg : (-L) ^ 4 + ((1 - L) ^ 4 - (-L) ^ 4) * L =
      L - L ^ 2 * (3 * (L - 1) ^ 2 + 1) := by ring
  rw [halg]
  nlinarith [sq_nonneg L, sq_nonneg (L - 1)]

lemma bern4Term_pair {N : ℕ} (t : Fin 4 → Fin N) {a b : Fin N} (hab : a ≠ b)
    (i₁ i₂ j₁ j₂ : Fin 4) (hpart : ({i₁, i₂} : Finset (Fin 4)) ∪ {j₁, j₂} = Finset.univ)
    (hdisj : Disjoint ({i₁, i₂} : Finset (Fin 4)) {j₁, j₂})
    (hi12 : i₁ ≠ i₂) (hj12 : j₁ ≠ j₂)
    (hta : t i₁ = a ∧ t i₂ = a) (htb : t j₁ = b ∧ t j₂ = b)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    bern4Term t L ≤ L ^ 2 := by
  unfold bern4Term
  let P1 := ({i₁, i₂} : Finset (Fin 4))
  let P2 := ({j₁, j₂} : Finset (Fin 4))
  have hcard1 : P1.card = 2 := Finset.card_pair hi12
  have hcard2 : P2.card = 2 := Finset.card_pair hj12
  -- Biject S ∈ univ with (S ∩ P1, S ∩ P2) ∈ P1.powerset ×ˢ P2.powerset
  have hsum_eq : ∑ S : Finset (Fin 4), (-L) ^ (4 - S.card) * L ^ (S.image t).card =
      (∑ S₁ ∈ P1.powerset, (-L) ^ (2 - S₁.card) * L ^ (if S₁.Nonempty then 1 else 0)) *
      (∑ S₂ ∈ P2.powerset, (-L) ^ (2 - S₂.card) * L ^ (if S₂.Nonempty then 1 else 0)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_bij (fun S _ => (S ∩ P1, S ∩ P2))
    · intro S _
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro S₁ _ S₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hunion : ∀ S : Finset (Fin 4), S = (S ∩ P1) ∪ (S ∩ P2) := by
        intro S; rw [← Finset.inter_union_distrib_left, hpart, Finset.inter_univ]
      rw [hunion S₁, hunion S₂, h1, h2]
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [Finset.mem_powerset] at hq1 hq2
      refine ⟨q.1 ∪ q.2, Finset.mem_univ _, ?_⟩
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxP1⟩
          · exact hx1
          · exact absurd (hq2 hx2) (Finset.disjoint_left.mp hdisj hxP1)
        · intro hx; exact ⟨Or.inl hx, hq1 hx⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxP2⟩
          · exact absurd (hq1 hx1) (Finset.disjoint_right.mp hdisj hxP2)
          · exact hx2
        · intro hx; exact ⟨Or.inr hx, hq2 hx⟩
    · intro S _
      have hunion : S = (S ∩ P1) ∪ (S ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, hpart, Finset.inter_univ]
      have hdisjS : Disjoint (S ∩ P1) (S ∩ P2) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcardS : S.card = (S ∩ P1).card + (S ∩ P2).card := by
        conv_lhs => rw [hunion]
        exact Finset.card_union_of_disjoint hdisjS
      have hc1_le : (S ∩ P1).card ≤ 2 := by rw [← hcard1]; exact Finset.card_le_card Finset.inter_subset_right
      have hc2_le : (S ∩ P2).card ≤ 2 := by rw [← hcard2]; exact Finset.card_le_card Finset.inter_subset_right
      have hsub_eq : 4 - S.card = (2 - (S ∩ P1).card) + (2 - (S ∩ P2).card) := by omega
      have himg1 : (S ∩ P1).image t = if (S ∩ P1).Nonempty then {a} else ∅ := by
        by_cases hne : (S ∩ P1).Nonempty
        · simp only [hne, ↓reduceIte]
          ext y; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨x, ⟨_, hxP1⟩, rfl⟩
            rcases Finset.mem_insert.mp hxP1 with rfl | hx2
            · exact hta.1
            · rw [Finset.mem_singleton.mp hx2]; exact hta.2
          · rintro rfl
            rcases hne with ⟨x, hx⟩
            refine ⟨x, Finset.mem_inter.mp hx, ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hx2
            · exact hta.1
            · rw [Finset.mem_singleton.mp hx2]; exact hta.2
        · have hempty : S ∩ P1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty]; simp
      have himg2 : (S ∩ P2).image t = if (S ∩ P2).Nonempty then {b} else ∅ := by
        by_cases hne : (S ∩ P2).Nonempty
        · simp only [hne, ↓reduceIte]
          ext y; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨x, ⟨_, hxP2⟩, rfl⟩
            rcases Finset.mem_insert.mp hxP2 with rfl | hx2
            · exact htb.1
            · rw [Finset.mem_singleton.mp hx2]; exact htb.2
          · rintro rfl
            rcases hne with ⟨x, hx⟩
            refine ⟨x, Finset.mem_inter.mp hx, ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hx2
            · exact htb.1
            · rw [Finset.mem_singleton.mp hx2]; exact htb.2
        · have hempty : S ∩ P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty]; simp
      have hdisj_img : Disjoint ((S ∩ P1).image t) ((S ∩ P2).image t) := by
        rw [himg1, himg2]
        split_ifs <;> simp [hab]
      have himg_card : (S.image t).card =
          (if (S ∩ P1).Nonempty then 1 else 0) + (if (S ∩ P2).Nonempty then 1 else 0) := by
        conv_lhs => rw [hunion, Finset.image_union]
        rw [Finset.card_union_of_disjoint hdisj_img, himg1, himg2]
        split_ifs <;> simp
      rw [hsub_eq, himg_card, pow_add, pow_add]
      ring
  have hpair_eval : ∀ (u v : Fin 4), u ≠ v →
      ∑ S ∈ ({u, v} : Finset (Fin 4)).powerset,
        (-L) ^ (2 - S.card) * L ^ (if S.Nonempty then 1 else 0) = L * (1 - L) := by
    intro u v huv
    have hps : ({u, v} : Finset (Fin 4)).powerset = {∅, {u}, {v}, {u, v}} := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · right; right; right; ext x; constructor
          · intro hx; exact hS hx
          · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hu
            · rw [Finset.mem_singleton.mp hx2]; exact hv
        · right; left; ext x; constructor
          · intro hx; rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
            · simp
            · exact absurd (Finset.mem_singleton.mp hx2 ▸ hx) hv
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hu
        · right; right; left; ext x; constructor
          · intro hx; rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
            · exact absurd hx hu
            · exact hx2
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hv
        · left; ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
          · exact hu hx
          · exact hv (Finset.mem_singleton.mp hx2 ▸ hx)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Finset.empty_subset _
        · intro x hx; rw [Finset.mem_singleton.mp hx]; simp
        · intro x hx; rw [Finset.mem_singleton.mp hx]; simp
        · exact Finset.Subset.rfl
    rw [hps]
    have h1 : (∅ : Finset (Fin 4)) ∉ ({({u}), ({v}), ({u, v})} : Finset (Finset (Fin 4))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty u).symm, (Finset.singleton_ne_empty v).symm,
        (Finset.insert_ne_empty u {v}).symm⟩
    have h2 : ({u} : Finset (Fin 4)) ∉ ({({v}), ({u, v})} : Finset (Finset (Fin 4))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun heq => huv (Finset.singleton_injective heq), fun heq => huv ?_⟩
      have hv : v ∈ ({u} : Finset (Fin 4)) := heq.symm ▸ (by simp)
      exact (Finset.mem_singleton.mp hv).symm
    have h3 : ({v} : Finset (Fin 4)) ∉ ({({u, v})} : Finset (Finset (Fin 4))) := by
      simp only [Finset.mem_singleton]
      intro heq
      have hu : u ∈ ({v} : Finset (Fin 4)) := heq.symm ▸ (by simp)
      exact huv (Finset.mem_singleton.mp hu)
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    simp only [Finset.card_empty, Finset.not_nonempty_empty, Finset.card_singleton,
      Finset.singleton_nonempty, Finset.card_pair huv, Finset.insert_nonempty, ↓reduceIte]
    ring
  rw [hsum_eq, hpair_eval i₁ i₂ hi12, hpair_eval j₁ j₂ hj12]
  have h1mL : 0 ≤ 1 - L := by linarith
  have hnn : 0 ≤ L * (1 - L) := mul_nonneg hL0 h1mL
  have hle : L * (1 - L) ≤ L := by nlinarith
  have hmul : (L * (1 - L)) * (L * (1 - L)) ≤ L * L := mul_le_mul hle hle hnn hL0
  linarith [show L * L = L ^ 2 by ring]

/-- Exact upper bound `∑_{t : Fin 4 → Fin N} bern4Term t L ≤ 3 N² L² + N L`. -/
lemma sum_bern4Term_le (N : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    ∑ t : Fin 4 → Fin N, bern4Term t L ≤ 3 * (N : ℝ) ^ 2 * L ^ 2 + (N : ℝ) * L := by
  let S0 := Finset.univ.filter (fun t : Fin 4 → Fin N => t 0 = t 1 ∧ t 1 = t 2 ∧ t 2 = t 3)
  let S1 := Finset.univ.filter (fun t : Fin 4 → Fin N => t 0 = t 1 ∧ t 2 = t 3 ∧ t 0 ≠ t 2)
  let S2 := Finset.univ.filter (fun t : Fin 4 → Fin N => t 0 = t 2 ∧ t 1 = t 3 ∧ t 0 ≠ t 1)
  let S3 := Finset.univ.filter (fun t : Fin 4 → Fin N => t 0 = t 3 ∧ t 1 = t 2 ∧ t 0 ≠ t 1)
  have hsupp : ∀ t : Fin 4 → Fin N, t ∉ (S0 ∪ S1 ∪ S2 ∪ S3) → bern4Term t L = 0 := by
    intro t hnot
    -- Must have a singleton value among t 0, t 1, t 2, t 3
    by_cases h0 : ∀ j : Fin 4, j ≠ 0 → t j ≠ t 0
    · exact bern4Term_eq_zero_of_singleton h0 L
    by_cases h1 : ∀ j : Fin 4, j ≠ 1 → t j ≠ t 1
    · exact bern4Term_eq_zero_of_singleton h1 L
    by_cases h2 : ∀ j : Fin 4, j ≠ 2 → t j ≠ t 2
    · exact bern4Term_eq_zero_of_singleton h2 L
    by_cases h3 : ∀ j : Fin 4, j ≠ 3 → t j ≠ t 3
    · exact bern4Term_eq_zero_of_singleton h3 L
    exfalso
    apply hnot
    push Not at h0 h1 h2 h3
    have h0' : t 0 = t 1 ∨ t 0 = t 2 ∨ t 0 = t 3 := by
      rcases h0 with ⟨j, hne, heq⟩; fin_cases j <;> simp_all
    have h1' : t 1 = t 0 ∨ t 1 = t 2 ∨ t 1 = t 3 := by
      rcases h1 with ⟨j, hne, heq⟩; fin_cases j <;> simp_all
    have h2' : t 2 = t 0 ∨ t 2 = t 1 ∨ t 2 = t 3 := by
      rcases h2 with ⟨j, hne, heq⟩; fin_cases j <;> simp_all
    have h3' : t 3 = t 0 ∨ t 3 = t 1 ∨ t 3 = t 2 := by
      rcases h3 with ⟨j, hne, heq⟩; fin_cases j <;> simp_all
    simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h0' with h01 | h02 | h03
    · by_cases h23 : t 2 = t 3
      · by_cases h02 : t 0 = t 2
        · left; left; left; exact ⟨h01, h01.symm.trans h02, h23⟩
        · left; left; right; exact ⟨h01, h23, h02⟩
      · exfalso
        rcases h2' with h20 | h21 | h23'
        · rcases h3' with h30 | h31 | h32
          · exact h23 (h20.trans h30.symm)
          · exact h23 (h20.trans (h01.trans h31.symm))
          · exact h23 h32.symm
        · rcases h3' with h30 | h31 | h32
          · exact h23 (h21.trans (h01.symm.trans h30.symm))
          · exact h23 (h21.trans h31.symm)
          · exact h23 h32.symm
        · exact h23 h23'
    · by_cases h13 : t 1 = t 3
      · by_cases h01 : t 0 = t 1
        · left; left; left; exact ⟨h01, h01.symm.trans h02, h02.symm.trans (h01.trans h13)⟩
        · left; right; exact ⟨h02, h13, h01⟩
      · exfalso
        rcases h1' with h10 | h12 | h13'
        · rcases h3' with h30 | h31 | h32
          · exact h13 (h10.trans h30.symm)
          · exact h13 h31.symm
          · exact h13 (h10.trans (h02.trans h32.symm))
        · rcases h3' with h30 | h31 | h32
          · exact h13 (h12.trans (h02.symm.trans h30.symm))
          · exact h13 h31.symm
          · exact h13 (h12.trans h32.symm)
        · exact h13 h13'
    · by_cases h12 : t 1 = t 2
      · by_cases h01 : t 0 = t 1
        · left; left; left; exact ⟨h01, h12, h12.symm.trans (h01.symm.trans h03)⟩
        · right; exact ⟨h03, h12, h01⟩
      · exfalso
        rcases h1' with h10 | h12' | h13
        · rcases h2' with h20 | h21 | h23
          · exact h12 (h10.trans h20.symm)
          · exact h12 h21.symm
          · exact h12 (h10.trans (h03.trans h23.symm))
        · exact h12 h12'
        · rcases h2' with h20 | h21 | h23
          · exact h12 (h13.trans (h03.symm.trans h20.symm))
          · exact h12 h21.symm
          · exact h12 (h13.trans h23.symm)
  rw [← Finset.sum_subset (Finset.subset_univ (S0 ∪ S1 ∪ S2 ∪ S3)) (fun t _ hnt => hsupp t hnt)]
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => h1.2.2 (h0.1.trans h0.2.1))
  have hdisj02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr (fun _ _ h0 h2 => h2.2.2 h0.1)
  have hdisj03 : Disjoint S0 S3 := Finset.disjoint_filter.mpr (fun _ _ h0 h3 => h3.2.2 h0.1)
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2.2 h1.1)
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => h3.2.2 h1.1)
  have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ h2 h3 => h3.2.2 (h2.1.trans h3.2.1.symm))
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj03, hdisj13⟩, hdisj23⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.sum_union hdisj01]
  have hS0 : ∑ t ∈ S0, bern4Term t L ≤ (N : ℝ) * L := by
    have hcard : S0.card ≤ N := by
      have hinj : ∀ t₁ ∈ S0, ∀ t₂ ∈ S0, t₁ 0 = t₂ 0 → t₁ = t₂ := by
        intro t₁ h1 t₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        ext i; fin_cases i <;> simp_all
      calc S0.card = (S0.image (fun t => t 0)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := Fintype.card_fin N
    calc ∑ t ∈ S0, bern4Term t L
        ≤ ∑ _t ∈ S0, L := by
          apply Finset.sum_le_sum; intro t ht
          have h' := (Finset.mem_filter.mp ht).2
          have hconst : t = fun _ => t 0 := by ext i; fin_cases i <;> simp_all
          rw [hconst]; exact bern4Term_const (t 0) L
      _ = (S0.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL0
  have hS1 : ∑ t ∈ S1, bern4Term t L ≤ (N : ℝ) ^ 2 * L ^ 2 := by
    have hcard : S1.card ≤ N ^ 2 := by
      have hinj : ∀ t₁ ∈ S1, ∀ t₂ ∈ S1, (t₁ 0, t₁ 2) = (t₂ 0, t₂ 2) → t₁ = t₂ := by
        intro t₁ h1 t₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        ext i; fin_cases i <;> simp_all
      calc S1.card = (S1.image (fun t => (t 0, t 2))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    calc ∑ t ∈ S1, bern4Term t L
        ≤ ∑ _t ∈ S1, L ^ 2 := by
          apply Finset.sum_le_sum; intro t ht
          have h' := (Finset.mem_filter.mp ht).2
          exact bern4Term_pair t h'.2.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
            ⟨rfl, h'.1.symm⟩ ⟨rfl, h'.2.1.symm⟩ hL0 hL1
      _ = (S1.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg L)
  have hS2 : ∑ t ∈ S2, bern4Term t L ≤ (N : ℝ) ^ 2 * L ^ 2 := by
    have hcard : S2.card ≤ N ^ 2 := by
      have hinj : ∀ t₁ ∈ S2, ∀ t₂ ∈ S2, (t₁ 0, t₁ 1) = (t₂ 0, t₂ 1) → t₁ = t₂ := by
        intro t₁ h1 t₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        ext i; fin_cases i <;> simp_all
      calc S2.card = (S2.image (fun t => (t 0, t 1))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    calc ∑ t ∈ S2, bern4Term t L
        ≤ ∑ _t ∈ S2, L ^ 2 := by
          apply Finset.sum_le_sum; intro t ht
          have h' := (Finset.mem_filter.mp ht).2
          exact bern4Term_pair t h'.2.2 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
            ⟨rfl, h'.1.symm⟩ ⟨rfl, h'.2.1.symm⟩ hL0 hL1
      _ = (S2.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg L)
  have hS3 : ∑ t ∈ S3, bern4Term t L ≤ (N : ℝ) ^ 2 * L ^ 2 := by
    have hcard : S3.card ≤ N ^ 2 := by
      have hinj : ∀ t₁ ∈ S3, ∀ t₂ ∈ S3, (t₁ 0, t₁ 1) = (t₂ 0, t₂ 1) → t₁ = t₂ := by
        intro t₁ h1 t₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        ext i; fin_cases i <;> simp_all
      calc S3.card = (S3.image (fun t => (t 0, t 1))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    calc ∑ t ∈ S3, bern4Term t L
        ≤ ∑ _t ∈ S3, L ^ 2 := by
          apply Finset.sum_le_sum; intro t ht
          have h' := (Finset.mem_filter.mp ht).2
          exact bern4Term_pair t h'.2.2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
            ⟨rfl, h'.1.symm⟩ ⟨rfl, h'.2.1.symm⟩ hL0 hL1
      _ = (S3.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg L)
  linarith

/-- Centered empirical arc error on the shifted orbit `1..N`. -/
noncomputable def arcErrShift (α : ℝ) (b N : ℕ) (a L : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, (arcInd α b ((n : ℕ) + 1) a L - L)

/-- **Fourth moment of the centered empirical arc frequency** (Paper 2, Theorem 6, line 332). -/
theorem arcErrShift_fourth_moment_bound {α : ℝ} (W : UniformPolyWeylBound α)
    {B N H : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (hH1 : 1 ≤ H) (hH : (H : ℝ) ≤ (B : ℝ) ^ W.η)
    (a L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    baseAvg B (fun b => (arcErrShift α b N a L) ^ 4) ≤
      3 * L ^ 2 / ((N : ℝ) ^ 2) + L / ((N : ℝ) ^ 3) +
        16 * (80 / ((H : ℝ) + 1) + (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps B N) := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set Δ : ℝ := 80 / ((H : ℝ) + 1) + (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps B N
  have hΔnn : 0 ≤ Δ := by
    have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    have hE := (W.eps_pos B N).le
    positivity
  -- Expand (arcErrShift)^4 over Fin 4 → Fin N and S ⊆ Fin 4
  have hexp_b : ∀ b : ℕ, (arcErrShift α b N a L) ^ 4 =
      (1 / (N : ℝ) ^ 4) * ∑ t : Fin 4 → Fin N, ∑ S : Finset (Fin 4),
        (-L) ^ (4 - S.card) * ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L := by
    intro b
    unfold arcErrShift
    rw [mul_pow, one_div_pow, Fintype.sum_pow]
    congr 1
    apply Finset.sum_congr rfl; intro t _
    have hprod_sub : ∏ i : Fin 4, (arcInd α b ((t i : ℕ) + 1) a L - L) =
        ∑ S : Finset (Fin 4), (-L) ^ (4 - S.card) * ∏ i ∈ S, arcInd α b ((t i : ℕ) + 1) a L := by
      have h := Finset.prod_add (fun i : Fin 4 => arcInd α b ((t i : ℕ) + 1) a L) (fun _ => -L) Finset.univ
      simp_rw [← sub_eq_add_neg] at h
      rw [h]
      apply Finset.sum_congr rfl; intro S _
      have hcomp : (Finset.univ \ S).card = 4 - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, hcomp, mul_comm]
    rw [hprod_sub]
    apply Finset.sum_congr rfl; intro S _
    congr 1
    -- Idempotence of {0, 1}-valued indicator: ∏_{i ∈ S} Z_{t i} = ∏_{n ∈ S.image t} Z_n
    by_cases hall : ∀ i ∈ S, inArc ((b : ℝ) ^ ((t i : ℕ) + 1) * α) a L
    · have hl : ∏ i ∈ S, arcInd α b ((t i : ℕ) + 1) a L = 1 :=
        Finset.prod_eq_one (fun i hi => by unfold arcInd; exact ite_eq_left_iff.mpr (fun c => absurd (hall i hi) c))
      have hr : ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L = 1 :=
        Finset.prod_eq_one (fun n hn => by
          rcases Finset.mem_image.mp hn with ⟨i, hiS, rfl⟩
          unfold arcInd; exact ite_eq_left_iff.mpr (fun c => absurd (hall i hiS) c))
      rw [hl, hr]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀S, hnot⟩
      have hl : ∏ i ∈ S, arcInd α b ((t i : ℕ) + 1) a L = 0 :=
        Finset.prod_eq_zero hi₀S (by unfold arcInd; exact ite_eq_right_iff.mpr (fun c => absurd c hnot))
      have hr : ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L = 0 :=
        Finset.prod_eq_zero (Finset.mem_image_of_mem t hi₀S)
          (by unfold arcInd; exact ite_eq_right_iff.mpr (fun c => absurd c hnot))
      rw [hl, hr]
  -- Bound each U = S.image t (card ≤ 4) via joint_box_discrepancy_bound
  have hU_bound : ∀ U : Finset (Fin N), U.card ≤ 4 →
      |baseAvg B (fun b => ∏ n ∈ U, arcInd α b ((n : ℕ) + 1) a L) - L ^ U.card| ≤ Δ := by
    intro U hU4
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, baseAvg_const hB2, sub_self, abs_zero]
      exact hΔnn
    · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
      set r := U.card
      have hr1 : 1 ≤ r := Finset.Nonempty.card_pos hne
      let e : U ≃ Fin r := U.equivFin
      let exps : Fin r → ℕ := fun j => ((e.symm j).1 : ℕ) + 1
      have hinj : Function.Injective exps := by
        intro j₁ j₂ heq
        apply e.symm.injective
        ext; exact Nat.succ.inj heq
      have hexps : ∀ j : Fin r, 1 ≤ exps j ∧ exps j ≤ N := fun j =>
        ⟨Nat.succ_le_succ (Nat.zero_le _), (e.symm j).1.2⟩
      have hprod_eq : ∀ b : ℕ, ∏ n ∈ U, arcInd α b ((n : ℕ) + 1) a L =
          ∏ j : Fin r, arcInd α b (exps j) a L := by
        intro b
        symm
        apply Finset.prod_bij (fun (j : Fin r) _ => (e.symm j).1)
        · intro j _; exact (e.symm j).2
        · intro j₁ _ j₂ _ heq; exact e.symm.injective (Subtype.ext heq)
        · intro n hn; exact ⟨e ⟨n, hn⟩, Finset.mem_univ _, congr_arg Subtype.val (e.symm_apply_apply ⟨n, hn⟩)⟩
        · intro _ _; rfl
      have hjbox := joint_box_discrepancy_bound W hB hN hNlog hH1 hH hr1 exps hinj hexps
        (fun _ => a) (fun _ => L) (fun _ => ⟨hL0, hL1⟩)
      simp_rw [hprod_eq]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hjbox
      refine hjbox.trans ?_
      have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast hU4
      have hr2 : 5 * (r : ℝ) ^ 2 ≤ 80 := by nlinarith
      have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
      have hbase1 : (1 : ℝ) ≤ 3 + 2 * Real.log (H : ℝ) := by linarith
      have hpow_le : (3 + 2 * Real.log (H : ℝ)) ^ r ≤ (3 + 2 * Real.log (H : ℝ)) ^ 4 :=
        pow_le_pow_right₀ hbase1 hU4
      have h1 : 5 * (r : ℝ) ^ 2 / ((H : ℝ) + 1) ≤ 80 / ((H : ℝ) + 1) :=
        div_le_div_of_nonneg_right hr2 (by positivity)
      have h2 : (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ r * W.eps B N ≤
          (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps B N := by
        have hE := (W.eps_pos B N).le
        nlinarith
      change _ ≤ 80 / ((H : ℝ) + 1) + (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps B N
      linarith
  -- Compare baseAvg of each 4-tuple t against bern4Term t L
  have ht_bound : ∀ t : Fin 4 → Fin N,
      baseAvg B (fun b => ∑ S : Finset (Fin 4),
        (-L) ^ (4 - S.card) * ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) ≤
      bern4Term t L + 16 * Δ := by
    intro t
    rw [baseAvg_finset_sum]
    unfold bern4Term
    have hdiff : ∑ S : Finset (Fin 4),
        (baseAvg B (fun b => (-L) ^ (4 - S.card) * ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) -
          (-L) ^ (4 - S.card) * L ^ (S.image t).card) ≤ 16 * Δ := by
      calc ∑ S : Finset (Fin 4),
            (baseAvg B (fun b => (-L) ^ (4 - S.card) * ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) -
              (-L) ^ (4 - S.card) * L ^ (S.image t).card)
          ≤ ∑ _S : Finset (Fin 4), Δ := by
            apply Finset.sum_le_sum; intro S _
            rw [baseAvg_const_mul, ← mul_sub]
            have habs_le : (-L) ^ (4 - S.card) *
                (baseAvg B (fun b => ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) - L ^ (S.image t).card) ≤
                |(-L) ^ (4 - S.card)| *
                  |baseAvg B (fun b => ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) - L ^ (S.image t).card| := by
              rw [← abs_mul]; exact le_abs_self _
            have hLpow : |(-L) ^ (4 - S.card)| ≤ 1 := by
              rw [abs_pow, abs_neg, abs_of_nonneg hL0]; exact pow_le_one₀ hL0 hL1
            have hU4 : (S.image t).card ≤ 4 := by
              calc (S.image t).card ≤ S.card := Finset.card_image_le
                _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ S)
                _ = 4 := Fintype.card_fin 4
            calc (-L) ^ (4 - S.card) *
                    (baseAvg B (fun b => ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) - L ^ (S.image t).card)
                ≤ |(-L) ^ (4 - S.card)| *
                    |baseAvg B (fun b => ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) - L ^ (S.image t).card| := habs_le
              _ ≤ 1 * Δ := mul_le_mul hLpow (hU_bound (S.image t) hU4) (abs_nonneg _) zero_le_one
              _ = Δ := one_mul _
        _ = 16 * Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  -- Assemble the 4th moment bound
  calc baseAvg B (fun b => (arcErrShift α b N a L) ^ 4)
      = (1 / (N : ℝ) ^ 4) * ∑ t : Fin 4 → Fin N,
          baseAvg B (fun b => ∑ S : Finset (Fin 4),
            (-L) ^ (4 - S.card) * ∏ n ∈ S.image t, arcInd α b ((n : ℕ) + 1) a L) := by
        simp_rw [hexp_b]
        rw [baseAvg_const_mul, baseAvg_finset_sum]
    _ ≤ (1 / (N : ℝ) ^ 4) * ∑ t : Fin 4 → Fin N, (bern4Term t L + 16 * Δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => ht_bound t)) (by positivity)
    _ = (1 / (N : ℝ) ^ 4) * ((∑ t : Fin 4 → Fin N, bern4Term t L) + (N : ℝ) ^ 4 * (16 * Δ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (1 / (N : ℝ) ^ 4) * ((3 * (N : ℝ) ^ 2 * L ^ 2 + (N : ℝ) * L) + (N : ℝ) ^ 4 * (16 * Δ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [sum_bern4Term_le N hL0 hL1]
    _ = 3 * L ^ 2 / ((N : ℝ) ^ 2) + L / ((N : ℝ) ^ 3) + 16 * Δ := by
        field_simp [hNpos.ne']

/-- Maximum absolute centered empirical error across the `2^j` level-`j` dyadic intervals. -/
noncomputable def dyadicLevelMax (α : ℝ) (b N j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun m : Fin (2 ^ j) => |arcErrShift α b N ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)|)

private lemma le_univ_sup' {n : ℕ} [NeZero n] (g : Fin n → ℝ) (i : Fin n) :
    g i ≤ Finset.univ.sup' Finset.univ_nonempty g :=
  Finset.le_sup' (s := (Finset.univ : Finset (Fin n))) g (Finset.mem_univ i)

lemma le_dyadicLevelMax (α : ℝ) (b N j m : ℕ) (hm : m < 2 ^ j) :
    |arcErrShift α b N ((m : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)| ≤ dyadicLevelMax α b N j :=
  le_univ_sup' (fun r : Fin (2 ^ j) =>
    |arcErrShift α b N ((r.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)|) ⟨m, hm⟩

lemma dyadicLevelMax_nonneg (α : ℝ) (b N j : ℕ) : 0 ≤ dyadicLevelMax α b N j :=
  le_trans (abs_nonneg _) (le_dyadicLevelMax α b N j 0 (pow_pos (by norm_num) j))

lemma arcErrShift_add_adjacent (α : ℝ) (b N : ℕ) {a L₁ L₂ : ℝ}
    (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (hsum : L₁ + L₂ ≤ 1) :
    arcErrShift α b N a (L₁ + L₂) = arcErrShift α b N a L₁ + arcErrShift α b N (a + L₁) L₂ := by
  unfold arcErrShift
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro n _
  suffices hind : arcInd α b ((n : ℕ) + 1) a (L₁ + L₂) =
      arcInd α b ((n : ℕ) + 1) a L₁ + arcInd α b ((n : ℕ) + 1) (a + L₁) L₂ by linarith
  unfold arcInd inArc
  set x := (b : ℝ) ^ ((n : ℕ) + 1) * α
  set r := Int.fract (x - a)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hshift : Int.fract (x - (a + L₁)) = Int.fract (r - L₁) := by
    have h : x - (a + L₁) = (r - L₁) + ((⌊x - a⌋ : ℤ) : ℝ) := by simp only [r, Int.fract]; ring
    rw [h, Int.fract_add_intCast]
  rw [hshift]
  by_cases hrL1 : r < L₁
  · have hfl : Int.fract (r - L₁) = r - L₁ + 1 := by
      have h' : r - L₁ + 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have heq : r - L₁ = (r - L₁ + 1) + ((-1 : ℤ) : ℝ) := by norm_num
      conv_lhs => rw [heq]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr h']
    rw [hfl]
    have hlt12 : r < L₁ + L₂ := by linarith
    have hnot2 : ¬ (r - L₁ + 1 < L₂) := by linarith
    simp only [hlt12, hrL1, hnot2, ↓reduceIte, add_zero]
  · push Not at hrL1
    have hfl : Int.fract (r - L₁) = r - L₁ :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfl]
    have hnot1 : ¬ (r < L₁) := not_lt.mpr hrL1
    by_cases hlt : r < L₁ + L₂
    · have hlt2 : r - L₁ < L₂ := by linarith
      simp only [hlt, hnot1, hlt2, ↓reduceIte, zero_add]
    · have hnot2 : ¬ (r - L₁ < L₂) := by linarith
      simp only [hlt, hnot1, hnot2, ↓reduceIte, add_zero]

lemma arcErrShift_zero_len (α : ℝ) (b N : ℕ) (a : ℝ) : arcErrShift α b N a 0 = 0 := by
  unfold arcErrShift arcInd inArc
  have h : ∀ n : Fin N, (if Int.fract ((b : ℝ) ^ ((n : ℕ) + 1) * α - a) < 0 then (1 : ℝ) else 0) = 0 := by
    intro n; exact ite_eq_right_iff.mpr (fun c => absurd c (not_lt.mpr (Int.fract_nonneg _)))
  simp_rw [h]; simp

lemma arcErrShift_one_len (α : ℝ) (b N : ℕ) (a : ℝ) : arcErrShift α b N a 1 = 0 := by
  unfold arcErrShift arcInd inArc
  have h : ∀ n : Fin N, (if Int.fract ((b : ℝ) ^ ((n : ℕ) + 1) * α - a) < 1 then (1 : ℝ) else 0) = 1 := by
    intro n; exact ite_eq_left_iff.mpr (fun c => absurd (Int.fract_lt_one _) c)
  simp_rw [h]; simp

/-- Binary-expansion dyadic prefix bound: every dyadic prefix `[0, k / 2^j)` is controlled by
at most one dyadic interval per level `0 ≤ l ≤ j`. -/
lemma dyadic_prefix_err_le (α : ℝ) (b N : ℕ) :
    ∀ (j k : ℕ), k ≤ 2 ^ j →
      |arcErrShift α b N 0 ((k : ℝ) / (2 : ℝ) ^ j)| ≤
        ∑ l ∈ Finset.range (j + 1), dyadicLevelMax α b N l := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_div, arcErrShift_zero_len, abs_zero]
      exact dyadicLevelMax_nonneg α b N 0
    · rw [Finset.sum_range_one]
      simp only [Nat.cast_one, pow_zero, div_one, arcErrShift_one_len, abs_zero]
      exact dyadicLevelMax_nonneg α b N 0
  | succ j ih =>
    intro k hk
    set q := k / 2
    set r := k % 2
    have hq_le : q ≤ 2 ^ j := by omega
    rw [Finset.sum_range_succ]
    by_cases hr0 : r = 0
    · have hk2q : (k : ℝ) / (2 : ℝ) ^ (j + 1) = (q : ℝ) / (2 : ℝ) ^ j := by
        have hk_eq : k = 2 * q := by omega
        rw [hk_eq, pow_succ]; push_cast; ring
      rw [hk2q]
      linarith [ih q hq_le, dyadicLevelMax_nonneg α b N (j + 1)]
    · have hr1 : r = 1 := by omega
      have h2q_lt : 2 * q < 2 ^ (j + 1) := by omega
      have hk_split : (k : ℝ) / (2 : ℝ) ^ (j + 1) =
          (q : ℝ) / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ (j + 1) := by
        have hk_eq : k = 2 * q + 1 := by omega
        rw [hk_eq, pow_succ]; push_cast; ring
      have hsum1 : (q : ℝ) / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ (j + 1) ≤ 1 := by
        rw [← hk_split, div_le_one (by positivity)]
        exact_mod_cast hk
      rw [hk_split, arcErrShift_add_adjacent α b N (by positivity) (by positivity) hsum1, zero_add]
      have ha_eq : (q : ℝ) / (2 : ℝ) ^ j = ((2 * q : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; push_cast; ring
      have hlast : |arcErrShift α b N ((q : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ (j + 1))| ≤
          dyadicLevelMax α b N (j + 1) := by
        rw [ha_eq]
        exact le_dyadicLevelMax α b N (j + 1) (2 * q) h2q_lt
      have hprev := ih q hq_le
      calc |arcErrShift α b N 0 ((q : ℝ) / (2 : ℝ) ^ j) +
              arcErrShift α b N ((q : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ (j + 1))|
          ≤ |arcErrShift α b N 0 ((q : ℝ) / (2 : ℝ) ^ j)| +
              |arcErrShift α b N ((q : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ (j + 1))| :=
            abs_add_le _ _
        _ ≤ (∑ l ∈ Finset.range (j + 1), dyadicLevelMax α b N l) + dyadicLevelMax α b N (j + 1) :=
            add_le_add hprev hlast

/-- Arbitrary interval discrepancy bounded by the dyadic-level supremum sum plus grid and shift error. -/
lemma baseDiscrepancy_le_dyadic_sum (α : ℝ) (b N J : ℕ) (hN : 1 ≤ N) :
    baseDiscrepancy α b N ≤
      2 * (∑ l ∈ Finset.range (J + 1), dyadicLevelMax α b N l) +
        2 / (2 : ℝ) ^ J + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set S := ∑ l ∈ Finset.range (J + 1), dyadicLevelMax α b N l
  -- Step 1: every prefix [0, t) (0 ≤ t ≤ 1) satisfies |arcErrShift 0 t| ≤ S + 1 / 2^J
  have hprefix : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |arcErrShift α b N 0 t| ≤ S + 1 / (2 : ℝ) ^ J := by
    intro t ht0 ht1
    set k := Nat.floor (t * (2 : ℝ) ^ J)
    have hk_le : k ≤ 2 ^ J := by
      have : t * (2 : ℝ) ^ J ≤ (2 ^ J : ℕ) := by push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) J]
      exact Nat.floor_le_of_le this
    by_cases hkeq : k = 2 ^ J
    · have ht_eq : t = 1 := by
        have hfl : (k : ℝ) ≤ t * (2 : ℝ) ^ J :=
          Nat.floor_le (mul_nonneg ht0 (by positivity) : 0 ≤ t * (2 : ℝ) ^ J)
        have h1 : (2 : ℝ) ^ J ≤ t * (2 : ℝ) ^ J := by
          rw [hkeq] at hfl; exact_mod_cast hfl
        have h2p : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
        nlinarith
      rw [ht_eq, arcErrShift_one_len, abs_zero]
      have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l _ => dyadicLevelMax_nonneg α b N l)
      positivity
    · have hklt : k + 1 ≤ 2 ^ J := by omega
      have hlo : (k : ℝ) / (2 : ℝ) ^ J ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        exact Nat.floor_le (mul_nonneg ht0 (by positivity))
      have hhi : t ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J := by
        rw [le_div_iff₀ (by positivity)]
        have := (Nat.lt_floor_add_one (t * (2 : ℝ) ^ J)).le
        push_cast; linarith
      have hmono : ∀ u v : ℝ, u ≤ v →
          arcErrShift α b N 0 u + u ≤ arcErrShift α b N 0 v + v := by
        intro u v huv
        have hrew : ∀ w : ℝ, arcErrShift α b N 0 w + w =
            (1 / (N : ℝ)) * ∑ n : Fin N, arcInd α b ((n : ℕ) + 1) 0 w := by
          intro w
          unfold arcErrShift
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_sub]
          field_simp [hNpos.ne']; ring
        rw [hrew u, hrew v]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro n _
        unfold arcInd inArc
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · exact zero_le_one
        · exact le_rfl
      have h1 := hmono ((k : ℝ) / (2 : ℝ) ^ J) t hlo
      have h2 := hmono t (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J) hhi
      have hdk := dyadic_prefix_err_le α b N J k hk_le
      have hdk1 := dyadic_prefix_err_le α b N J (k + 1) hklt
      have hgap : (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J) - ((k : ℝ) / (2 : ℝ) ^ J) = 1 / (2 : ℝ) ^ J := by
        push_cast; ring
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp hdk).1]
      · linarith [(abs_le.mp hdk1).2]
  -- Step 2: bound baseDiscrepancy (0..N-1) via arcErrShift (1..N) + 1 / N
  unfold baseDiscrepancy discrepancy1D
  apply csSup_le
  · exact ⟨|(((Finset.univ.filter (fun n : Fin N =>
        (0 : ℝ) ≤ Int.fract (baseOrbit α b N n) ∧ Int.fract (baseOrbit α b N n) < 0)).card : ℝ) /
        (N : ℝ)) - (0 - 0)|, 0, 0, le_rfl, le_rfl, zero_le_one, rfl⟩
  · rintro d ⟨a, c, ha0, hac, hc1, rfl⟩
    -- Compare count on baseOrbit (0..N-1) with count on baseOrbitShift (1..N)
    have hcount_diff :
        |(((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (baseOrbit α b N n) ∧ Int.fract (baseOrbit α b N n) < c)).card : ℝ) / (N : ℝ)) -
          (((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ))| ≤
        1 / (N : ℝ) := by
      set P : ℕ → Prop := fun k => a ≤ Int.fract ((b : ℝ) ^ k * α) ∧ Int.fract ((b : ℝ) ^ k * α) < c
      have hsum_diff :
          ((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ) -
          ((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) =
          (if P N then (1 : ℝ) else 0) - (if P 0 then (1 : ℝ) else 0) := by
        have hc1' : ((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ) =
            ∑ k ∈ Finset.range N, if P (k + 1) then (1 : ℝ) else 0 := by
          rw [← Finset.sum_boole, Fin.sum_univ_eq_sum_range (fun k => if P (k + 1) then (1 : ℝ) else 0)]
        have hc2' : ((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) =
            ∑ k ∈ Finset.range N, if P k then (1 : ℝ) else 0 := by
          rw [← Finset.sum_boole, Fin.sum_univ_eq_sum_range (fun k => if P k then (1 : ℝ) else 0)]
        rw [hc1', hc2', ← Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k => if P k then (1 : ℝ) else 0) N]
      have h1 : |((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) -
          ((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ)| ≤ 1 := by
        rw [abs_sub_comm, hsum_diff]
        split_ifs <;> norm_num
      have hrew : (((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) / (N : ℝ)) -
          (((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ) / (N : ℝ)) =
          (((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) -
            ((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ)) / (N : ℝ) :=
        (sub_div _ _ _).symm
      change |(((Finset.univ.filter (fun n : Fin N => P (n : ℕ))).card : ℝ) / (N : ℝ)) -
          (((Finset.univ.filter (fun n : Fin N => P ((n : ℕ) + 1))).card : ℝ) / (N : ℝ))| ≤ 1 / (N : ℝ)
      rw [hrew, abs_div, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right h1 hNpos.le
    -- Express shifted interval error as arcErrShift 0 c - arcErrShift 0 a
    have hshift_eq : (((Finset.univ.filter (fun n : Fin N =>
        a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ)) - (c - a) =
        arcErrShift α b N 0 c - arcErrShift α b N 0 a := by
      have hadd := arcErrShift_add_adjacent α b N (a := 0) (L₁ := a) (L₂ := c - a) ha0 (by linarith) (by linarith)
      rw [add_sub_cancel, zero_add] at hadd
      have heq_ac : arcErrShift α b N a (c - a) =
          (((Finset.univ.filter (fun n : Fin N =>
            a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ)) - (c - a) := by
        unfold arcErrShift
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub]
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have h1 : (1 / (N : ℝ)) * ((N : ℝ) * (c - a)) = c - a := by field_simp [hNne]
        rw [h1]
        congr 1
        have hfilt : ∑ n : Fin N, arcInd α b ((n : ℕ) + 1) a (c - a) =
            ((Finset.univ.filter (fun n : Fin N =>
              a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) := by
          have hterm : ∀ n : Fin N, arcInd α b ((n : ℕ) + 1) a (c - a) =
              if a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c then 1 else 0 := by
            intro n; unfold arcInd baseOrbitShift
            simp [inArc_iff_Ico ha0 hac hc1]
          simp_rw [hterm, Finset.sum_boole]
        rw [hfilt]; ring
      linarith
    have hshift_bound : |arcErrShift α b N 0 c - arcErrShift α b N 0 a| ≤ 2 * S + 2 / (2 : ℝ) ^ J := by
      calc |arcErrShift α b N 0 c - arcErrShift α b N 0 a|
          ≤ |arcErrShift α b N 0 c| + |arcErrShift α b N 0 a| := abs_sub _ _
        _ ≤ (S + 1 / (2 : ℝ) ^ J) + (S + 1 / (2 : ℝ) ^ J) :=
            add_le_add (hprefix c (ha0.trans hac) hc1) (hprefix a ha0 (hac.trans hc1))
        _ = 2 * S + 2 / (2 : ℝ) ^ J := by ring
    have htri : |(((Finset.univ.filter (fun n : Fin N =>
          a ≤ Int.fract (baseOrbit α b N n) ∧ Int.fract (baseOrbit α b N n) < c)).card : ℝ) / (N : ℝ)) - (c - a)| ≤
        |(((Finset.univ.filter (fun n : Fin N =>
          a ≤ Int.fract (baseOrbit α b N n) ∧ Int.fract (baseOrbit α b N n) < c)).card : ℝ) / (N : ℝ)) -
          (((Finset.univ.filter (fun n : Fin N =>
          a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ))| +
        |(((Finset.univ.filter (fun n : Fin N =>
          a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ)) - (c - a)| := by
      have h := abs_add_le
        ((((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (baseOrbit α b N n) ∧ Int.fract (baseOrbit α b N n) < c)).card : ℝ) / (N : ℝ)) -
          (((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ)))
        ((((Finset.univ.filter (fun n : Fin N => a ≤ Int.fract (baseOrbitShift α b N n) ∧ Int.fract (baseOrbitShift α b N n) < c)).card : ℝ) / (N : ℝ)) - (c - a))
      simpa only [sub_add_sub_cancel] using h
    rw [hshift_eq] at htri
    linarith

/-- Fourth-power Jensen on `baseAvg`: `E[f] ≤ (E[f⁴])^(1/4)` for nonnegative `f`. -/
lemma baseAvg_le_rpow_fourth {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ b ∈ Finset.Icc 2 B, 0 ≤ f b) :
    baseAvg B f ≤ (baseAvg B (fun b => f b ^ 4)) ^ (1 / 4 : ℝ) := by
  have h1 := baseAvg_le_sqrt_sq hB hf
  have h2 := baseAvg_le_sqrt_sq hB (f := fun b => f b ^ 2) (fun _ _ => sq_nonneg _)
  have hpow4 : (fun b => (f b ^ 2) ^ 2) = fun b => f b ^ 4 := by ext b; ring
  rw [hpow4] at h2
  have hnn : 0 ≤ baseAvg B (fun b => f b ^ 4) := baseAvg_nonneg (fun _ _ => by positivity)
  calc baseAvg B f ≤ Real.sqrt (baseAvg B (fun b => f b ^ 2)) := h1
    _ ≤ Real.sqrt (Real.sqrt (baseAvg B (fun b => f b ^ 4))) := Real.sqrt_le_sqrt h2
    _ = (baseAvg B (fun b => f b ^ 4)) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
        norm_num

/-- **Sharp expected discrepancy `E_b D_N(b; α) ≤ 100 / √N` under `N² log(2N) = o(log B)`**
(Paper 2, Theorem 6, eq. (13b), proved by `r ≤ 4` ETK + dyadic 4th-moment chaining). -/
theorem sharp_expected_discrepancy {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ t in Filter.atTop,
      baseAvg (B t) (fun b => baseDiscrepancy α b (N t)) ≤ 100 / Real.sqrt (N t : ℝ) := by
  -- Set cutoff H_t = (N t)^12; eventually H_t ≤ (B t)^W.η and Δ_t ≤ 100 / (N t)^12
  have hwin1 : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < 1 := by
    have h0 := (Metric.tendsto_atTop.mp hwin) 1 zero_lt_one
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have hwin_H : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < W.η / 12 := by
    have h0 := (Metric.tendsto_atTop.mp hwin) (W.η / 12) (by linarith [W.hη_pos])
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have heps_16 : ∀ᶠ t in Filter.atTop, (N t : ℝ) ^ (16 : ℝ) * W.eps (B t) (N t) < 1 := by
    have h0 := (Metric.tendsto_atTop.mp (eps_mul_pow_tendsto_zero W N B hN_inf hB_inf hwin 16)) 1 zero_lt_one
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  filter_upwards [hB_inf.eventually_ge_atTop (max (W.B₀ : ℝ) 2),
    hN_inf.eventually_ge_atTop 16, hwin1, hwin_H, heps_16] with t hBt hNt hwt1 hwtH heps16
  have hB0 : W.B₀ ≤ B t := by exact_mod_cast (le_trans (le_max_left _ _) hBt)
  have hB2 : 2 ≤ B t := le_trans W.hB₀ hB0
  have hN1 : 1 ≤ N t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N t : ℝ))
  have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
  have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith [le_max_right (W.B₀ : ℝ) 2])
  have hNlog : (N t : ℝ) ≤ Real.log (B t : ℝ) := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < Real.log (B t : ℝ) := by
      have := (div_lt_iff₀ hlogB).mp hwt1; linarith
    have hlog4 : (1 : ℝ) ≤ Real.log (2 * (N t : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    nlinarith
  set H : ℕ := (N t) ^ 12
  have hH1 : 1 ≤ H := one_le_pow₀ hN1
  have hH_le_B : (H : ℝ) ≤ (B t : ℝ) ^ W.η := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < (W.η / 12) * Real.log (B t : ℝ) :=
      (div_lt_iff₀ hlogB).mp hwtH
    have hlogN : Real.log (N t : ℝ) ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log hNpos (by linarith)
    have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
    have h12 : 12 * Real.log (N t : ℝ) ≤ W.η * Real.log (B t : ℝ) := by
      have hNsq1 : (1 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hBpos : (0 : ℝ) < (B t : ℝ) := by linarith [le_max_right (W.B₀ : ℝ) 2]
    rw [Real.rpow_def_of_pos hBpos]
    calc (H : ℝ) = (N t : ℝ) ^ (12 : ℕ) := by simp only [H]; push_cast; rfl
      _ = Real.exp (12 * Real.log (N t : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos]; ring_nf
      _ ≤ Real.exp (W.η * Real.log (B t : ℝ)) := Real.exp_le_exp.mpr h12
      _ = Real.exp (Real.log (B t : ℝ) * W.η) := by ring_nf
  -- Bound Δ ≤ 100 / (N t)^12 (actually 81 / (N t)^12? Wait: (3 + 24 log N)^4 ≤ (27 N)^4 = 531441 N^4, times eps < 1/N^16 gives 531441 / N^12 ≤ 600000 / N^12, whose 4th root is < 28 / N^3!)
  set Δ : ℝ := 80 / ((H : ℝ) + 1) + (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps (B t) (N t)
  have hΔ_le : Δ ≤ 1000000 / ((N t : ℝ) ^ 12) := by
    have hlog_le : Real.log (H : ℝ) ≤ 12 * (N t : ℝ) := by
      have h1 : Real.log (H : ℝ) = 12 * Real.log (N t : ℝ) := by
        simp only [H]; push_cast; rw [Real.log_pow]; ring
      rw [h1]
      linarith [Real.log_le_sub_one_of_pos hNpos]
    have hpoly : 3 + 2 * Real.log (H : ℝ) ≤ 25 * (N t : ℝ) := by linarith
    have hpoly4 : (3 + 2 * Real.log (H : ℝ)) ^ 4 ≤ (25 * (N t : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hpoly 4
    have heps_bd : W.eps (B t) (N t) ≤ 1 / ((N t : ℝ) ^ 16) := by
      rw [le_div_iff₀ (pow_pos hNpos 16), mul_comm]
      have h16 : (N t : ℝ) ^ (16 : ℝ) = (N t : ℝ) ^ (16 : ℕ) := Real.rpow_natCast _ 16
      rw [h16] at heps16
      exact heps16.le
    have hterm1 : 80 / ((H : ℝ) + 1) ≤ 80 / ((N t : ℝ) ^ 12) := by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hNpos 12)
      simp only [H]; push_cast; linarith
    have hterm2 : (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps (B t) (N t) ≤
        500000 / ((N t : ℝ) ^ 12) := by
      calc (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps (B t) (N t)
          ≤ (6 / 5 : ℝ) * (25 * (N t : ℝ)) ^ 4 * (1 / ((N t : ℝ) ^ 16)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly4 (by norm_num)) heps_bd
              (W.eps_pos _ _).le (by positivity)
        _ = 468750 / ((N t : ℝ) ^ 12) := by field_simp [hNpos.ne']; ring
        _ ≤ 500000 / ((N t : ℝ) ^ 12) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hsum_le : 80 / ((N t : ℝ) ^ 12) + 500000 / ((N t : ℝ) ^ 12) ≤ 1000000 / ((N t : ℝ) ^ 12) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    change 80 / ((H : ℝ) + 1) + (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ 4 * W.eps (B t) (N t) ≤ _
    linarith
  -- Choose dyadic level J = Nat.log 2 (N t) + 1, so N t < 2^J ≤ 2 * N t
  set J : ℕ := Nat.log 2 (N t) + 1
  have h2J_gt : (N t : ℝ) ≤ (2 : ℝ) ^ J := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N t)
    exact_mod_cast h.le
  have h2J_le : (2 : ℝ) ^ J ≤ 2 * (N t : ℝ) := by
    have h := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hN1)
    have hR : (2 : ℝ) ^ (Nat.log 2 (N t)) ≤ (N t : ℝ) := by exact_mod_cast h
    simp only [J, pow_succ]; linarith
  -- Bound baseAvg (dyadicLevelMax j) for each j ≤ J
  have hlevel : ∀ j : ℕ, j ≤ J →
      baseAvg (B t) (fun b => dyadicLevelMax α b (N t) j) ≤
        (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 4) / Real.sqrt (N t : ℝ) +
        (N t : ℝ) ^ (-(3 / 4 : ℝ)) +
        (16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4) / ((N t : ℝ) ^ 3) := by
    intro j _
    have h4 : baseAvg (B t) (fun b => (dyadicLevelMax α b (N t) j) ^ 4) ≤
        3 * (2 : ℝ) ^ (-(j : ℝ)) / ((N t : ℝ) ^ 2) + 1 / ((N t : ℝ) ^ 3) +
          16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12)) := by
      have hsup4 : ∀ b : ℕ, (dyadicLevelMax α b (N t) j) ^ 4 ≤
          ∑ m : Fin (2 ^ j), (arcErrShift α b (N t) ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)) ^ 4 := by
        intro b
        obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun m : Fin (2 ^ j) => |arcErrShift α b (N t) ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)|)
        unfold dyadicLevelMax
        rw [hm₀]
        have heq4 : |arcErrShift α b (N t) ((m₀.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)| ^ 4 =
            (arcErrShift α b (N t) ((m₀.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)) ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, sq_abs, ← pow_mul]
        rw [heq4]
        exact Finset.single_le_sum
          (f := fun m : Fin (2 ^ j) => (arcErrShift α b (N t) ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)) ^ 4)
          (fun m _ => by positivity) (Finset.mem_univ m₀)
      calc baseAvg (B t) (fun b => (dyadicLevelMax α b (N t) j) ^ 4)
          ≤ baseAvg (B t) (fun b => ∑ m : Fin (2 ^ j),
              (arcErrShift α b (N t) ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)) ^ 4) :=
            baseAvg_mono (fun b _ => hsup4 b)
        _ = ∑ m : Fin (2 ^ j), baseAvg (B t) (fun b =>
              (arcErrShift α b (N t) ((m.1 : ℝ) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j)) ^ 4) :=
            baseAvg_finset_sum _ _ _
        _ ≤ ∑ _m : Fin (2 ^ j), (3 * (1 / (2 : ℝ) ^ j) ^ 2 / ((N t : ℝ) ^ 2) +
              (1 / (2 : ℝ) ^ j) / ((N t : ℝ) ^ 3) + 16 * Δ) := by
            apply Finset.sum_le_sum; intro m _
            have hL1 : 1 / (2 : ℝ) ^ j ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
            exact arcErrShift_fourth_moment_bound W hB0 hN1 hNlog hH1 hH_le_B _ _ (by positivity) hL1
        _ = (2 : ℝ) ^ j * (3 * (1 / (2 : ℝ) ^ j) ^ 2 / ((N t : ℝ) ^ 2) +
              (1 / (2 : ℝ) ^ j) / ((N t : ℝ) ^ 3) + 16 * Δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        _ ≤ 3 * (2 : ℝ) ^ (-(j : ℝ)) / ((N t : ℝ) ^ 2) + 1 / ((N t : ℝ) ^ 3) +
              16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12)) := by
            have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
            have h2neg : (2 : ℝ) ^ (-(j : ℝ)) = 1 / (2 : ℝ) ^ j := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
            rw [h2neg]
            have halg : (2 : ℝ) ^ j * (3 * (1 / (2 : ℝ) ^ j) ^ 2 / ((N t : ℝ) ^ 2) +
                (1 / (2 : ℝ) ^ j) / ((N t : ℝ) ^ 3) + 16 * Δ) =
                3 * (1 / (2 : ℝ) ^ j) / ((N t : ℝ) ^ 2) + 1 / ((N t : ℝ) ^ 3) + 16 * (2 : ℝ) ^ j * Δ := by
              field_simp [h2j_ne]
            rw [halg]
            have h16 : 16 * (2 : ℝ) ^ j * Δ ≤ 16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12)) :=
              mul_le_mul_of_nonneg_left hΔ_le (by positivity)
            linarith
    have hjens := baseAvg_le_rpow_fourth hB2 (f := fun b => dyadicLevelMax α b (N t) j)
      (fun b _ => dyadicLevelMax_nonneg α b (N t) j)
    have hrpow := Real.rpow_le_rpow (baseAvg_nonneg (fun _ _ => by positivity)) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsplit1 := Real.rpow_add_le_add_rpow
      (a := 3 * (2 : ℝ) ^ (-(j : ℝ)) / ((N t : ℝ) ^ 2) + 1 / ((N t : ℝ) ^ 3))
      (b := 16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12)))
      (p := (1 / 4 : ℝ)) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hsplit2 := Real.rpow_add_le_add_rpow
      (a := 3 * (2 : ℝ) ^ (-(j : ℝ)) / ((N t : ℝ) ^ 2))
      (b := 1 / ((N t : ℝ) ^ 3))
      (p := (1 / 4 : ℝ)) (by positivity) (by positivity) (by norm_num) (by norm_num)
    have htermA : (3 * (2 : ℝ) ^ (-(j : ℝ)) / ((N t : ℝ) ^ 2)) ^ (1 / 4 : ℝ) =
        (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 4) / Real.sqrt (N t : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (-(j : ℝ)) * (1 / 4 : ℝ) = -(j : ℝ) / 4 by ring,
          ← Real.rpow_natCast (N t : ℝ) 2, ← Real.rpow_mul hNpos.le, Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have htermB : (1 / ((N t : ℝ) ^ 3)) ^ (1 / 4 : ℝ) = (N t : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (N t : ℝ) 3, ← Real.rpow_neg hNpos.le,
          ← Real.rpow_mul hNpos.le]
      congr 1; norm_num
    have htermC : (16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12))) ^ (1 / 4 : ℝ) =
        (16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4) / ((N t : ℝ) ^ 3) := by
      have hrew : 16 * (2 : ℝ) ^ j * (1000000 / ((N t : ℝ) ^ 12)) =
          ((16 * 1000000 : ℝ) * (2 : ℝ) ^ j) / ((N t : ℝ) ^ 12) := by ring
      rw [hrew, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (j : ℝ) * (1 / 4 : ℝ) = (j : ℝ) / 4 by ring,
          ← Real.rpow_natCast (N t : ℝ) 12, ← Real.rpow_mul hNpos.le, Nat.cast_ofNat,
          show (12 : ℝ) * (1 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [hjens, hrpow, hsplit1, hsplit2, htermA, htermB, htermC]
  -- Sum the three dyadic terms over j ∈ range (J + 1)
  have hsum_A : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (-(j : ℝ) / 4) ≤ 7 := by
    set r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hr_lt : r < 6 / 7 := by
      have hr4 : r ^ 4 < (6 / 7 : ℝ) ^ 4 := by
        have h1 : r ^ 4 = 1 / 2 := by
          simp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h1]; norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 7) hge 4
      linarith
    have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 4) = r ^ j := by
      intro j; simp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    simp_rw [hterm]
    have hgeom := geom_sum_eq (ne_of_lt (lt_trans hr_lt (by norm_num : (6 / 7 : ℝ) < 1))) (J + 1)
    rw [hgeom]
    have hr_nn : 0 ≤ r := by positivity
    have h1mr : (1 / 7 : ℝ) ≤ 1 - r := by linarith
    have hnum : 1 - r ^ (J + 1) ≤ 1 := by linarith [pow_nonneg hr_nn (J + 1)]
    have hrew : (r ^ (J + 1) - 1) / (r - 1) = (1 - r ^ (J + 1)) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hrew]
    calc (1 - r ^ (J + 1)) / (1 - r) ≤ 1 / (1 / 7 : ℝ) :=
          div_le_div₀ zero_le_one hnum (by norm_num) h1mr
      _ = 7 := by norm_num
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ 6 * (N t : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2log : (2 : ℝ) ^ ((Nat.log 2 (N t) : ℝ) / 4) ≤ (N t : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (N t)) ≤ (N t : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hN1)
      have hrew : (2 : ℝ) ^ ((Nat.log 2 (N t) : ℝ) / 4) = ((2 : ℝ) ^ (Nat.log 2 (N t))) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hexp : 1 + ((Nat.log 2 (N t) : ℝ) / 4) * Real.log 2 ≤ (2 : ℝ) ^ ((Nat.log 2 (N t) : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (Real.log 2 * ((Nat.log 2 (N t) : ℝ) / 4))]
    have hJcast : ((J + 1 : ℕ) : ℝ) = (Nat.log 2 (N t) : ℝ) + 2 := by simp only [J]; push_cast; ring
    rw [hJcast]
    have hmul : (Nat.log 2 (N t) : ℝ) / 6 ≤ ((Nat.log 2 (N t) : ℝ) / 4) * Real.log 2 := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (N t) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hsum_B : ∑ _j ∈ Finset.range (J + 1), (N t : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 6 / Real.sqrt (N t : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((J + 1 : ℕ) : ℝ) * (N t : ℝ) ^ (-(3 / 4 : ℝ))
        ≤ (6 * (N t : ℝ) ^ (1 / 4 : ℝ)) * (N t : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ1_le (by positivity)
      _ = 6 * (N t : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ = 6 / Real.sqrt (N t : ℝ) := by
          rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hsum_C : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ ((j : ℝ) / 4) ≤ 12 * Real.sqrt (N t : ℝ) := by
    have hle_J : ∀ j ∈ Finset.range (J + 1), (2 : ℝ) ^ ((j : ℝ) / 4) ≤ 2 * (N t : ℝ) ^ (1 / 4 : ℝ) := by
      intro j hj
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc (2 : ℝ) ^ ((j : ℝ) / 4) ≤ (2 : ℝ) ^ ((J : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ J) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (2 * (N t : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2J_le (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (N t : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hNpos.le
        _ ≤ 2 * (N t : ℝ) ^ (1 / 4 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h21 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            simpa using h21
    calc ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ ((j : ℝ) / 4)
        ≤ ∑ _j ∈ Finset.range (J + 1), (2 * (N t : ℝ) ^ (1 / 4 : ℝ)) := Finset.sum_le_sum hle_J
      _ = ((J + 1 : ℕ) : ℝ) * (2 * (N t : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (6 * (N t : ℝ) ^ (1 / 4 : ℝ)) * (2 * (N t : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ1_le (by positivity)
      _ = 12 * Real.sqrt (N t : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have hadd : (N t : ℝ) ^ (1 / 4 : ℝ) * (N t : ℝ) ^ (1 / 4 : ℝ) = (N t : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hNpos]; congr 1; norm_num
          linarith
  -- Combine all contributions
  have h3_14 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have h16M : (16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) ≤ 64 := by
    have h : (16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) ≤ (64 ^ 4 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h64 : ((64 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    linarith
  have hsum_dyad : ∑ j ∈ Finset.range (J + 1),
      baseAvg (B t) (fun b => dyadicLevelMax α b (N t) j) ≤ 40 / Real.sqrt (N t : ℝ) := by
    calc ∑ j ∈ Finset.range (J + 1), baseAvg (B t) (fun b => dyadicLevelMax α b (N t) j)
        ≤ ∑ j ∈ Finset.range (J + 1),
            ((3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 4) / Real.sqrt (N t : ℝ) +
             (N t : ℝ) ^ (-(3 / 4 : ℝ)) +
             (16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4) / ((N t : ℝ) ^ 3)) :=
          Finset.sum_le_sum (fun j hj => hlevel j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((3 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N t : ℝ)) *
            (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (-(j : ℝ) / 4)) +
          (∑ _j ∈ Finset.range (J + 1), (N t : ℝ) ^ (-(3 / 4 : ℝ))) +
          ((16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) / ((N t : ℝ) ^ 3)) *
            (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ ((j : ℝ) / 4)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (2 / Real.sqrt (N t : ℝ)) * 7 + 6 / Real.sqrt (N t : ℝ) +
            (64 / ((N t : ℝ) ^ 3)) * (12 * Real.sqrt (N t : ℝ)) := by
          have hA : ((3 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N t : ℝ)) *
              (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (-(j : ℝ) / 4)) ≤
              (2 / Real.sqrt (N t : ℝ)) * 7 :=
            mul_le_mul (div_le_div_of_nonneg_right h3_14 (Real.sqrt_nonneg _)) hsum_A
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          have hC : ((16 * 1000000 : ℝ) ^ (1 / 4 : ℝ) / ((N t : ℝ) ^ 3)) *
              (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ ((j : ℝ) / 4)) ≤
              (64 / ((N t : ℝ) ^ 3)) * (12 * Real.sqrt (N t : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right h16M (by positivity)) hsum_C
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          linarith [hA, hsum_B, hC]
      _ ≤ 40 / Real.sqrt (N t : ℝ) := by
          have hsqN_pos : 0 < Real.sqrt (N t : ℝ) := Real.sqrt_pos.mpr hNpos
          have hlast : (64 / ((N t : ℝ) ^ 3)) * (12 * Real.sqrt (N t : ℝ)) ≤ 20 / Real.sqrt (N t : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hNpos 3) hsqN_pos]
            have hsq : Real.sqrt (N t : ℝ) * Real.sqrt (N t : ℝ) = (N t : ℝ) := Real.mul_self_sqrt hNpos.le
            have hN2 : (256 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
            nlinarith [hsq, hN2]
          have h1 : (2 / Real.sqrt (N t : ℝ)) * 7 + 6 / Real.sqrt (N t : ℝ) = 20 / Real.sqrt (N t : ℝ) := by ring
          have h2 : 20 / Real.sqrt (N t : ℝ) + 20 / Real.sqrt (N t : ℝ) = 40 / Real.sqrt (N t : ℝ) := by ring
          linarith
  -- Final assembly from baseDiscrepancy_le_dyadic_sum
  calc baseAvg (B t) (fun b => baseDiscrepancy α b (N t))
      ≤ baseAvg (B t) (fun b =>
          2 * (∑ l ∈ Finset.range (J + 1), dyadicLevelMax α b (N t) l) +
          2 / (2 : ℝ) ^ J + 1 / (N t : ℝ)) :=
        baseAvg_mono (fun b _ => baseDiscrepancy_le_dyadic_sum α b (N t) J hN1)
    _ = 2 * (∑ l ∈ Finset.range (J + 1), baseAvg (B t) (fun b => dyadicLevelMax α b (N t) l)) +
          2 / (2 : ℝ) ^ J + 1 / (N t : ℝ) := by
        rw [baseAvg_add, baseAvg_add, baseAvg_const_mul, baseAvg_finset_sum,
            baseAvg_const hB2, baseAvg_const hB2]
    _ ≤ 2 * (40 / Real.sqrt (N t : ℝ)) + 2 / (N t : ℝ) + 1 / (N t : ℝ) := by
        have h2J : 2 / (2 : ℝ) ^ J ≤ 2 / (N t : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hNpos h2J_gt
        linarith
    _ ≤ 100 / Real.sqrt (N t : ℝ) := by
        have hsqN_pos : 0 < Real.sqrt (N t : ℝ) := Real.sqrt_pos.mpr hNpos
        have hsqN_le : Real.sqrt (N t : ℝ) ≤ (N t : ℝ) := by
          rw [Real.sqrt_le_left hNpos.le]; nlinarith
        have h21 : 2 / (N t : ℝ) + 1 / (N t : ℝ) = 3 / (N t : ℝ) := by ring
        have h3N : 3 / (N t : ℝ) ≤ 3 / Real.sqrt (N t : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hsqN_pos hsqN_le
        have halg : 2 * (40 / Real.sqrt (N t : ℝ)) + 3 / Real.sqrt (N t : ℝ) =
            83 / Real.sqrt (N t : ℝ) := by ring
        have h83 : 83 / Real.sqrt (N t : ℝ) ≤ 100 / Real.sqrt (N t : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hsqN_pos.le
        linarith

/-! ## Section 6: Pairwise-Distinct Initial `N` Digits and Exact Word-Law TV Distance -/

/-- The `(n + 1)`-st fractional base-`b` digit `d_{n+1}(α) = ⌊b {b^n α}⌋ ∈ {0, …, b - 1}`. -/
noncomputable def baseDigit (α : ℝ) (b n : ℕ) : ℕ :=
  Nat.floor ((b : ℝ) * Int.fract ((b : ℝ) ^ n * α))

lemma baseDigit_lt (α : ℝ) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : baseDigit α b n < b := by
  unfold baseDigit
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (Nat.floor_lt (mul_nonneg hbpos.le (Int.fract_nonneg _))).mpr
    (by nlinarith [Int.fract_lt_one ((b : ℝ) ^ n * α)])

lemma baseDigit_approx (α : ℝ) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (baseDigit α b n : ℝ) / (b : ℝ) ≤ Int.fract ((b : ℝ) ^ n * α) ∧
    Int.fract ((b : ℝ) ^ n * α) < ((baseDigit α b n : ℝ) + 1) / (b : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · rw [div_le_iff₀ hbpos, mul_comm]
    exact Nat.floor_le (mul_nonneg hbpos.le (Int.fract_nonneg _))
  · rw [lt_div_iff₀ hbpos, mul_comm]
    exact Nat.lt_floor_add_one _

/-- Equal base-`b` digits at positions `i + 1` and `j + 1` force `‖α (b^i - b^j)‖ ≤ 1 / b`. -/
lemma distInt_of_eq_baseDigit {α : ℝ} {b i j : ℕ} (hb : 1 ≤ b)
    (heq : baseDigit α b i = baseDigit α b j) :
    distInt (α * (((b : ℤ) ^ i - (b : ℤ) ^ j : ℤ) : ℝ)) ≤ 1 / (b : ℝ) := by
  have hi := baseDigit_approx α hb i
  have hj := baseDigit_approx α hb j
  rw [heq] at hi
  have hdiff_abs : |Int.fract ((b : ℝ) ^ i * α) - Int.fract ((b : ℝ) ^ j * α)| ≤ 1 / (b : ℝ) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hgap : (((baseDigit α b j : ℝ) + 1) / (b : ℝ)) - ((baseDigit α b j : ℝ) / (b : ℝ)) = 1 / (b : ℝ) := by
      field_simp [hbpos.ne']; ring
    rw [abs_le]
    constructor <;> linarith
  set k : ℤ := ⌊(b : ℝ) ^ i * α⌋ - ⌊(b : ℝ) ^ j * α⌋
  have hdecomp : α * (((b : ℤ) ^ i - (b : ℤ) ^ j : ℤ) : ℝ) - (k : ℝ) =
      Int.fract ((b : ℝ) ^ i * α) - Int.fract ((b : ℝ) ^ j * α) := by
    simp only [k, Int.fract]
    push_cast; ring
  have hle := distInt_le_abs_sub (α * (((b : ℤ) ^ i - (b : ℤ) ^ j : ℤ) : ℝ)) k
  rw [hdecomp] at hle
  exact hle.trans hdiff_abs

/-- The normalized Fejér kernel `K_H(x) = |H⁻¹ ∑_{r<H} e(r x)|²`. -/
noncomputable def fejerKernel (H : ℕ) (x : ℝ) : ℝ :=
  (‖fejerSum H x‖ / (H : ℝ)) ^ 2

lemma fejerKernel_nonneg (H : ℕ) (x : ℝ) : 0 ≤ fejerKernel H x := sq_nonneg _

lemma fejerKernel_fourier (H : ℕ) (x : ℝ) :
    ((fejerKernel H x : ℝ) : ℂ) =
      ∑ r ∈ Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ),
        (((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) : ℂ) * eC ((r : ℝ) * x) := by
  unfold fejerKernel
  rw [div_pow, Complex.ofReal_div, Complex.sq_norm, ← Complex.mul_conj]
  have hsum : fejerSum H x = ∑ a : Fin H, eC ((a.1 : ℝ) * x) := by
    unfold fejerSum
    rw [← Fin.sum_univ_eq_sum_range (fun a => eC ((a : ℝ) * x))]
  have hprod : fejerSum H x * starRingEnd ℂ (fejerSum H x) =
      ∑ p : Fin H × Fin H, eC ((((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) * x) := by
    rw [hsum, map_sum, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [← eC_sub]; congr 1; push_cast; ring
  rw [hprod]
  let S := Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin H × Fin H)),
      ((p.1.1 : ℤ) - (p.2.1 : ℤ)) ∈ S := by
    intro p _
    rw [Finset.mem_Icc]
    have h1 : p.1.1 ≤ H - 1 := Nat.le_sub_one_of_lt p.1.2
    have h2 : p.2.1 ≤ H - 1 := Nat.le_sub_one_of_lt p.2.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  have hcongr : ∑ p ∈ Finset.univ.filter (fun p : Fin H × Fin H => (p.1.1 : ℤ) - (p.2.1 : ℤ) = r),
      eC ((((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) * x) =
      (diffCount H r : ℂ) * eC ((r : ℝ) * x) := by
    have h1 : ∑ p ∈ Finset.univ.filter (fun p : Fin H × Fin H => (p.1.1 : ℤ) - (p.2.1 : ℤ) = r),
        eC ((((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) * x) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin H × Fin H => (p.1.1 : ℤ) - (p.2.1 : ℤ) = r),
          eC ((r : ℝ) * x) :=
      Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [h1, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hcongr]
  push_cast; ring

lemma diffCount_zero (H : ℕ) : diffCount H 0 = H := by
  unfold diffCount
  have hfilt : Finset.univ.filter (fun p : Fin H × Fin H => (p.1.1 : ℤ) - (p.2.1 : ℤ) = 0) =
      Finset.univ.image (fun a : Fin H => (a, a)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; refine ⟨a, rfl, Fin.ext (by omega)⟩
    · rintro ⟨c, rfl, rfl⟩; simp
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]

/-- Exact modulus identity `‖1 - e(θ)‖ = 2 |sin(π θ)|`. -/
lemma norm_one_sub_eC_eq (θ : ℝ) : ‖1 - eC θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hsq : ‖1 - eC θ‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - eC θ).re = 1 - Real.cos (2 * Real.pi * θ) := by
      rw [Complex.sub_re, Complex.one_re, eC, Complex.exp_ofReal_mul_I_re]
    have him : (1 - eC θ).im = -Real.sin (2 * Real.pi * θ) := by
      rw [Complex.sub_im, Complex.one_im, eC, Complex.exp_ofReal_mul_I_im, zero_sub]
    rw [hre, him, mul_pow, sq_abs]
    have h2 : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  nlinarith [norm_nonneg (1 - eC θ), abs_nonneg (Real.sin (Real.pi * θ))]

/-- **Fejér kernel lower bound** (Paper 2, Theorem 7, line 355):
`K_H(x) ≥ 4 / π²` whenever `‖x‖ ≤ 1 / (2 H)`. -/
theorem fejerKernel_ge_four_div_pi_sq {H : ℕ} (hH : 1 ≤ H) {x : ℝ}
    (hx : distInt x ≤ 1 / (2 * (H : ℝ))) :
    4 / (Real.pi ^ 2) ≤ fejerKernel H x := by
  obtain ⟨k, hk⟩ := distInt_eq_abs_sub_exists x
  set u := x - (k : ℝ)
  have hu_le : |u| ≤ 1 / (2 * (H : ℝ)) := by rw [← hk]; exact hx
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hfejer_eq : fejerSum H x = fejerSum H u := by
    unfold fejerSum
    apply Finset.sum_congr rfl; intro r _
    have h : (r : ℝ) * x = (r : ℝ) * u + (((r : ℤ) * k : ℤ) : ℝ) := by
      simp only [u]; push_cast; ring
    rw [h, eC_add_int]
  unfold fejerKernel
  rw [hfejer_eq]
  by_cases hu0 : u = 0
  · rw [hu0]
    have hsum0 : fejerSum H 0 = (H : ℂ) := by
      unfold fejerSum; simp [eC_zero]
    rw [hsum0, Complex.norm_natCast, div_self hHpos.ne', one_pow]
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.two_le_pi]
  · have hu_pos : 0 < |u| := abs_pos.mpr hu0
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hu_half : |u| ≤ 1 / 2 := by
      calc |u| ≤ 1 / (2 * (H : ℝ)) := hu_le
        _ ≤ 1 / (2 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hdist_u : distInt u = |u| := by
      have h1 := distInt_le_abs_sub u 0
      rw [Int.cast_zero, sub_zero] at h1
      have h2 : distInt u = distInt x := by
        have hx' : x = u + (k : ℝ) := by simp only [u]; ring
        rw [hx', distInt_add_int]
      linarith [hk]
    have hne1 : eC u ≠ 1 := by
      intro heq
      have hlow := norm_one_sub_eC_ge u
      rw [heq, sub_self, norm_zero, hdist_u] at hlow
      linarith
    have hgeom : fejerSum H u = (eC u ^ H - 1) / (eC u - 1) := by
      unfold fejerSum
      simp_rw [eC_nat_mul]
      exact geom_sum_eq hne1 H
    rw [hgeom, norm_div, ← eC_nat_mul, norm_sub_rev (eC ((H : ℝ) * u)), norm_sub_rev (eC u)]
    -- Numerator ≥ 4 * distInt (H * u) = 4 * H * |u|
    have hHu_half : |(H : ℝ) * u| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hHpos]
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (H : ℝ))).mp hu_le
      linarith
    have hdist_Hu : distInt ((H : ℝ) * u) = (H : ℝ) * |u| := by
      set y := (H : ℝ) * u
      have hy_le : |y| ≤ 1 / 2 := hHu_half
      have hy_abs : |y| = (H : ℝ) * |u| := by rw [abs_mul, abs_of_pos hHpos]
      rw [← hy_abs]
      unfold distInt
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy_le ⊢
        have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy0, by linarith⟩
        rw [hfr, min_eq_left (by linarith)]
      · rw [abs_of_neg hy0] at hy_le ⊢
        have hfr : Int.fract y = y + 1 := by
          have h' : y + 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have heq : y = (y + 1) + ((-1 : ℤ) : ℝ) := by norm_num
          conv_lhs => rw [heq]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr h']
        rw [hfr, min_eq_right (by linarith)]; ring
    have hnum : 4 * (H : ℝ) * |u| ≤ ‖1 - eC ((H : ℝ) * u)‖ := by
      have h := norm_one_sub_eC_ge ((H : ℝ) * u)
      rw [hdist_Hu] at h; linarith
    have hden : ‖1 - eC u‖ ≤ 2 * Real.pi * |u| := by
      rw [norm_one_sub_eC_eq]
      have hsin : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
      linarith
    have hden_pos : 0 < ‖1 - eC u‖ := by
      have h := norm_one_sub_eC_ge u; rw [hdist_u] at h; linarith
    have hratio : 2 / Real.pi ≤ ‖1 - eC ((H : ℝ) * u)‖ / ‖1 - eC u‖ / (H : ℝ) := by
      have h1 : 2 * (H : ℝ) / Real.pi ≤ ‖1 - eC ((H : ℝ) * u)‖ / ‖1 - eC u‖ := by
        rw [div_le_div_iff₀ Real.pi_pos hden_pos]
        have hmul : 2 * (H : ℝ) * ‖1 - eC u‖ ≤ 2 * (H : ℝ) * (2 * Real.pi * |u|) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        have hmul2 : Real.pi * (4 * (H : ℝ) * |u|) ≤ Real.pi * ‖1 - eC ((H : ℝ) * u)‖ :=
          mul_le_mul_of_nonneg_left hnum Real.pi_pos.le
        linarith
      rw [le_div_iff₀ hHpos]
      have heq : 2 / Real.pi * (H : ℝ) = 2 * (H : ℝ) / Real.pi := by ring
      linarith
    calc 4 / (Real.pi ^ 2) = (2 / Real.pi) ^ 2 := by ring
      _ ≤ (‖1 - eC ((H : ℝ) * u)‖ / ‖1 - eC u‖ / (H : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio 2

/-- **Pairwise-distinct initial `N` digits bound** (Paper 2, Theorem 7, eq. (14)):
for `B ≥ W.B₀`, `1 ≤ N ≤ log B`, and `1 ≤ H ≤ B ^ W.η`, the fraction of bases `b ∈ {2, …, B}`
having a duplicate among their first `N` base-`b` digits of `α` is at most
`2 H / (B - 1) + (π² / 8) N² (1 / H + W.eps B N)`. -/
theorem pairwise_distinct_digits_bound {α : ℝ} (W : UniformPolyWeylBound α)
    {B N H : ℕ} (hB : W.B₀ ≤ B) (hN : 1 ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (hH1 : 1 ≤ H) (hH : (H : ℝ) ≤ (B : ℝ) ^ W.η) :
    (((Finset.Icc 2 B).filter (fun b => ¬ Function.Injective (fun n : Fin N => baseDigit α b n.1))).card : ℝ) /
      ((B - 1 : ℕ) : ℝ) ≤
      2 * (H : ℝ) / ((B - 1 : ℕ) : ℝ) +
        (Real.pi ^ 2 / 8) * ((N : ℝ) ^ 2) * (1 / (H : ℝ) + W.eps B N) := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  -- Average Fejér kernel over b ∈ Icc 2 B for any pair i < j < N
  have hpair_avg : ∀ i j : Fin N, i < j →
      baseAvg B (fun b => fejerKernel H (α * (((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ) : ℤ) : ℝ))) ≤
        1 / (H : ℝ) + W.eps B N := by
    intro i j hij
    set S := Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ)
    set F : ℕ → ℝ := fun b => fejerKernel H (α * (((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ) : ℤ) : ℝ))
    have hC : ((baseAvg B F : ℝ) : ℂ) =
        ∑ r ∈ S, (((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) : ℂ) *
          ((∑ b ∈ Finset.Icc 2 B, eC (α * (((r * ((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ)) : ℤ) : ℝ)))) /
            (((B - 1 : ℕ) : ℝ) : ℂ)) := by
      unfold baseAvg
      rw [Complex.ofReal_div, Complex.ofReal_sum]
      have hF_four : ∀ b : ℕ, ((F b : ℝ) : ℂ) =
          ∑ r ∈ S, (((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) : ℂ) *
            eC ((r : ℝ) * (α * (((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ) : ℤ) : ℝ))) :=
        fun b => fejerKernel_fourier H _
      simp_rw [hF_four]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.mul_sum, mul_div_assoc]
      apply congrArg (fun z : ℂ =>
        (((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) : ℂ) * (z / (((B - 1 : ℕ) : ℝ) : ℂ)))
      apply Finset.sum_congr rfl; intro b _
      apply congrArg eC; push_cast; ring
    have hnorm_eq : baseAvg B F = ‖((baseAvg B F : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (baseAvg_nonneg (fun _ _ => fejerKernel_nonneg _ _))]
    change baseAvg B F ≤ 1 / (H : ℝ) + W.eps B N
    rw [hnorm_eq, hC]
    have h0mem : (0 : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase S _ h0mem]
    have h0term : ‖(((diffCount H 0 : ℝ) / ((H : ℝ) ^ 2)) : ℂ) *
        ((∑ b ∈ Finset.Icc 2 B, eC (α * ((((0 : ℤ) * ((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ))) : ℤ) : ℝ))) /
          (((B - 1 : ℕ) : ℝ) : ℂ))‖ = 1 / (H : ℝ) := by
      simp only [zero_mul, Int.cast_zero, mul_zero, eC_zero, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, mul_one, diffCount_zero]
      have hcard : B + 1 - 2 = B - 1 := by omega
      have hne : ((B - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : B - 1 ≠ 0)
      have hcastB : (((B - 1 : ℕ) : ℝ) : ℂ) = ((B - 1 : ℕ) : ℂ) := Complex.ofReal_natCast _
      rw [hcard, hcastB, div_self hne, mul_one, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hHpos]
      field_simp [hHpos.ne']
    have hrest : ∀ r ∈ S.erase 0,
        ‖(((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) : ℂ) *
          ((∑ b ∈ Finset.Icc 2 B, eC (α * (((r * ((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ)) : ℤ) : ℝ)))) /
            (((B - 1 : ℕ) : ℝ) : ℂ))‖ ≤
        ((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) * W.eps B N := by
      intro r hr
      rw [Finset.mem_erase, Finset.mem_Icc] at hr
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos hHpos, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBm1_pos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      set P : Polynomial ℤ := Polynomial.C r * (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ))
      have heval : ∀ b : ℕ, P.eval (b : ℤ) = r * ((b : ℤ) ^ (i : ℕ) - (b : ℤ) ^ (j : ℕ)) := by
        intro b; simp [P]
      have hcoeff : ∀ k : ℕ, P.coeff k =
          (if k = (i : ℕ) then r else 0) - (if k = (j : ℕ) then r else 0) := by
        intro k; simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        split_ifs <;> ring
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      have hdeg_le : P.natDegree ≤ (j : ℕ) := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk; rw [hcoeff k]; simp [show k ≠ (i : ℕ) by omega, show k ≠ (j : ℕ) by omega]
      have hdeg_ge : (j : ℕ) ≤ P.natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [hcoeff (j : ℕ)]; simp [show (j : ℕ) ≠ (i : ℕ) by omega, hr.1]
      have hdeg_eq : P.natDegree = (j : ℕ) := le_antisymm hdeg_le hdeg_ge
      have hdeg1 : 1 ≤ P.natDegree := by rw [hdeg_eq]; omega
      have hdegN : P.natDegree ≤ N := by rw [hdeg_eq]; omega
      have hr_le : |(r : ℝ)| ≤ (B : ℝ) ^ W.η := by
        have habs : |(r : ℝ)| ≤ (H : ℝ) := by
          rw [abs_le]
          have hr1 : -((H : ℤ)) ≤ r := by omega
          have hr2 : r ≤ (H : ℤ) := by omega
          have hr1R : -((H : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hr2R : (r : ℝ) ≤ ((H : ℤ) : ℝ) := by exact_mod_cast hr2
          exact ⟨by simpa using hr1R, by simpa using hr2R⟩
        exact habs.trans hH
      have hheight : ∀ k ∈ Finset.Icc 1 P.natDegree, |(P.coeff k : ℝ)| ≤ (B : ℝ) ^ W.η := by
        intro k _
        rw [hcoeff k]
        by_cases hki : k = (i : ℕ)
        · subst hki; simp [show (i : ℕ) ≠ (j : ℕ) by omega]; exact hr_le
        · by_cases hkj : k = (j : ℕ)
          · subst hkj; simp [show (j : ℕ) ≠ (i : ℕ) by omega]; exact hr_le
          · simp [hki, hkj]; exact Real.rpow_nonneg (Nat.cast_nonneg B) W.η
      have hW := W.bound_bases hB hN hNlog P hdeg1 hdegN hheight
      simpa only [heval] using hW
    have hsum_w : ∑ r ∈ S.erase 0, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) ≤ 1 := by
      have htot : ∑ r ∈ S, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) = 1 := by
        rw [← Finset.sum_div]
        have hs : (∑ r ∈ S, (diffCount H r : ℝ)) = (H : ℝ) ^ 2 := by exact_mod_cast sum_diffCount H
        rw [hs, div_self (pow_ne_zero 2 hHpos.ne')]
      calc ∑ r ∈ S.erase 0, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2))
          ≤ ∑ r ∈ S, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 S) (fun _ _ _ => by positivity)
        _ = 1 := htot
    calc ‖_ + ∑ r ∈ S.erase 0, _‖
        ≤ ‖_‖ + ‖∑ r ∈ S.erase 0, _‖ := norm_add_le _ _
      _ ≤ 1 / (H : ℝ) + ∑ r ∈ S.erase 0, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2)) * W.eps B N := by
          rw [h0term]; exact add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum hrest))
      _ = 1 / (H : ℝ) + (∑ r ∈ S.erase 0, ((diffCount H r : ℝ) / ((H : ℝ) ^ 2))) * W.eps B N := by
          rw [Finset.sum_mul]
      _ ≤ 1 / (H : ℝ) + 1 * W.eps B N := by
          linarith [mul_le_mul_of_nonneg_right hsum_w (W.eps_pos B N).le]
      _ = 1 / (H : ℝ) + W.eps B N := by ring
  -- Union bound over small bases b < 2 H and pairs i < j < N
  let Small := (Finset.Icc 2 B).filter (fun b => b < 2 * H)
  let Pairs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  let Coll := fun p : Fin N × Fin N =>
    (Finset.Icc 2 B).filter (fun b => 2 * H ≤ b ∧ baseDigit α b p.1.1 = baseDigit α b p.2.1)
  have hsub : (Finset.Icc 2 B).filter (fun b => ¬ Function.Injective (fun n : Fin N => baseDigit α b n.1)) ⊆
      Small ∪ Pairs.biUnion Coll := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_union]
    by_cases hlt : b < 2 * H
    · left; exact Finset.mem_filter.mpr ⟨hb.1, hlt⟩
    · right
      push Not at hlt
      have hnotinj := hb.2
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, heq, hne⟩
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨hb.1, hlt, heq⟩⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
          Finset.mem_filter.mpr ⟨hb.1, hlt, heq.symm⟩⟩
  have hsmall_card : Small.card ≤ 2 * H := by
    have hss : Small ⊆ Finset.range (2 * H) := by
      intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    exact (Finset.card_le_card hss).trans (by rw [Finset.card_range])
  have hcoll_bound : ∀ p ∈ Pairs,
      ((Coll p).card : ℝ) / ((B - 1 : ℕ) : ℝ) ≤ (Real.pi ^ 2 / 4) * (1 / (H : ℝ) + W.eps B N) := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    set Fp : ℕ → ℝ := fun b => fejerKernel H (α * (((b : ℤ) ^ (p.1 : ℕ) - (b : ℤ) ^ (p.2 : ℕ) : ℤ) : ℝ))
    have hsub_f : Coll p ⊆ (Finset.Icc 2 B).filter (fun b => 4 / (Real.pi ^ 2) ≤ Fp b) := by
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨hb.1, fejerKernel_ge_four_div_pi_sq hH1 ?_⟩
      have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb.1).1; omega
      have hd := distInt_of_eq_baseDigit hb1 hb.2.2
      have h1b : 1 / (b : ℝ) ≤ 1 / (2 * (H : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb.2.1)
      exact hd.trans h1b
    have hmark := base_markov hB2 (by positivity : (0 : ℝ) < 4 / Real.pi ^ 2)
      (f := Fp) (fun _ _ => fejerKernel_nonneg _ _)
    calc ((Coll p).card : ℝ) / ((B - 1 : ℕ) : ℝ)
        ≤ (((Finset.Icc 2 B).filter (fun b => 4 / (Real.pi ^ 2) ≤ Fp b)).card : ℝ) /
            ((B - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_f) hBm1_pos.le
      _ ≤ baseAvg B Fp / (4 / Real.pi ^ 2) := hmark
      _ ≤ (1 / (H : ℝ) + W.eps B N) / (4 / Real.pi ^ 2) :=
          div_le_div_of_nonneg_right (hpair_avg p.1 p.2 hp_lt) (by positivity)
      _ = (Real.pi ^ 2 / 4) * (1 / (H : ℝ) + W.eps B N) := by
          rw [div_div_eq_mul_div]; ring
  have hpairs_card : (Pairs.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    -- 2 * Pairs.card ≤ N^2 because Pairs and its swapped image are disjoint subsets of Fin N × Fin N
    let PairsSwap := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)
    have hswap_card : PairsSwap.card = Pairs.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    have hdisj : Disjoint Pairs PairsSwap :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
    have h2 : 2 * Pairs.card ≤ N ^ 2 := by
      calc 2 * Pairs.card = Pairs.card + PairsSwap.card := by omega
        _ = (Pairs ∪ PairsSwap).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    have h2R : 2 * (Pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast h2
    linarith
  have hcard_tot : (((Finset.Icc 2 B).filter (fun b => ¬ Function.Injective (fun n : Fin N => baseDigit α b n.1))).card : ℝ) ≤
      (Small.card : ℝ) + ∑ p ∈ Pairs, ((Coll p).card : ℝ) := by
    have h1 : ((Finset.Icc 2 B).filter (fun b => ¬ Function.Injective (fun n : Fin N => baseDigit α b n.1))).card ≤
        Small.card + (Pairs.biUnion Coll).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Pairs.biUnion Coll).card ≤ ∑ p ∈ Pairs, (Coll p).card := Finset.card_biUnion_le
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  calc (((Finset.Icc 2 B).filter (fun b => ¬ Function.Injective (fun n : Fin N => baseDigit α b n.1))).card : ℝ) /
        ((B - 1 : ℕ) : ℝ)
      ≤ ((Small.card : ℝ) + ∑ p ∈ Pairs, ((Coll p).card : ℝ)) / ((B - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard_tot hBm1_pos.le
    _ = (Small.card : ℝ) / ((B - 1 : ℕ) : ℝ) + ∑ p ∈ Pairs, ((Coll p).card : ℝ) / ((B - 1 : ℕ) : ℝ) := by
        rw [add_div, Finset.sum_div]
    _ ≤ (2 * (H : ℝ)) / ((B - 1 : ℕ) : ℝ) +
          ∑ _p ∈ Pairs, (Real.pi ^ 2 / 4) * (1 / (H : ℝ) + W.eps B N) :=
        add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hsmall_card) hBm1_pos.le)
          (Finset.sum_le_sum hcoll_bound)
    _ = 2 * (H : ℝ) / ((B - 1 : ℕ) : ℝ) +
          (Pairs.card : ℝ) * ((Real.pi ^ 2 / 4) * (1 / (H : ℝ) + W.eps B N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (H : ℝ) / ((B - 1 : ℕ) : ℝ) +
          ((N : ℝ) ^ 2 / 2) * ((Real.pi ^ 2 / 4) * (1 / (H : ℝ) + W.eps B N)) := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right hpairs_card (by have := (W.eps_pos B N).le; positivity)
    _ = 2 * (H : ℝ) / ((B - 1 : ℕ) : ℝ) +
          (Real.pi ^ 2 / 8) * ((N : ℝ) ^ 2) * (1 / (H : ℝ) + W.eps B N) := by ring

/-- Superpolynomial decay of bases with non-distinct initial `N` digits under `N² log(2N) = o(log B)`
(Paper 2, Theorem 7). -/
theorem pairwise_distinct_digits_superpoly {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (A : ℕ) :
    ∀ᶠ t in Filter.atTop,
      (((Finset.Icc 2 (B t)).filter (fun b => ¬ Function.Injective (fun n : Fin (N t) => baseDigit α b n.1))).card : ℝ) /
        ((B t - 1 : ℕ) : ℝ) ≤ 1 / ((N t : ℝ) ^ A) := by
  have hwin1 : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < 1 := by
    have h0 := (Metric.tendsto_atTop.mp hwin) 1 zero_lt_one
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have hwin_H : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < W.η / ((2 * A + 8 : ℕ) : ℝ) := by
    have h0 := (Metric.tendsto_atTop.mp hwin) (W.η / ((2 * A + 8 : ℕ) : ℝ)) (by have := W.hη_pos; positivity)
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have heps : ∀ᶠ t in Filter.atTop, (N t : ℝ) ^ ((A + 4 : ℕ) : ℝ) * W.eps (B t) (N t) < 1 := by
    have h0 := (Metric.tendsto_atTop.mp (eps_mul_pow_tendsto_zero W N B hN_inf hB_inf hwin ((A + 4 : ℕ) : ℝ))) 1 zero_lt_one
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  filter_upwards [hB_inf.eventually_ge_atTop (max (W.B₀ : ℝ) 4),
    hN_inf.eventually_ge_atTop 16, hwin1, hwin_H, heps] with t hBt hNt hwt1 hwtH heps_t
  have hB0 : W.B₀ ≤ B t := by exact_mod_cast (le_trans (le_max_left _ _) hBt)
  have hB4 : (4 : ℝ) ≤ (B t : ℝ) := le_trans (le_max_right _ _) hBt
  have hN1 : 1 ≤ N t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N t : ℝ))
  have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (B t : ℝ) := by linarith
  have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith)
  have hNlog : (N t : ℝ) ≤ Real.log (B t : ℝ) := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < Real.log (B t : ℝ) := by
      have := (div_lt_iff₀ hlogB).mp hwt1; linarith
    have hlog4 : (1 : ℝ) ≤ Real.log (2 * (N t : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    nlinarith
  set H : ℕ := (N t) ^ (A + 4)
  have hH1 : 1 ≤ H := one_le_pow₀ hN1
  have hlog_H : ((2 * A + 8 : ℕ) : ℝ) * Real.log (N t : ℝ) ≤ W.η * Real.log (B t : ℝ) := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < (W.η / ((2 * A + 8 : ℕ) : ℝ)) * Real.log (B t : ℝ) :=
      (div_lt_iff₀ hlogB).mp hwtH
    have hposA : (0 : ℝ) < ((2 * A + 8 : ℕ) : ℝ) := by positivity
    have h2 : ((2 * A + 8 : ℕ) : ℝ) * ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) < W.η * Real.log (B t : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hposA
      have hrew : ((2 * A + 8 : ℕ) : ℝ) * (W.η / ((2 * A + 8 : ℕ) : ℝ) * Real.log (B t : ℝ)) =
          W.η * Real.log (B t : ℝ) := by field_simp [hposA.ne']
      linarith
    have hlogN_le : Real.log (N t : ℝ) ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log hNpos (by linarith)
    have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
    have hNsq1 : (1 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
    have h3 : Real.log (N t : ℝ) ≤ (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) := by
      calc Real.log (N t : ℝ) ≤ 1 * Real.log (2 * (N t : ℝ)) := by linarith
        _ ≤ (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) := mul_le_mul_of_nonneg_right hNsq1 (by linarith)
    nlinarith
  have hH_le_B : (H : ℝ) ≤ (B t : ℝ) ^ W.η := by
    rw [Real.rpow_def_of_pos hBpos]
    have hA4 : ((A + 4 : ℕ) : ℝ) ≤ ((2 * A + 8 : ℕ) : ℝ) := by push_cast; linarith
    have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
    calc (H : ℝ) = (N t : ℝ) ^ (A + 4 : ℕ) := by simp only [H]; push_cast; rfl
      _ = Real.exp (((A + 4 : ℕ) : ℝ) * Real.log (N t : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm]
      _ ≤ Real.exp (W.η * Real.log (B t : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (Real.log (B t : ℝ) * W.η) := by ring_nf
  have h2H_B : 2 * (H : ℝ) / ((B t - 1 : ℕ) : ℝ) ≤ 1 / (2 * (N t : ℝ) ^ A) := by
    -- H * N^A = N^{2A + 4} ≤ N^{2A + 8} ≤ B^η ≤ B, and B - 1 ≥ B / 2, and N^4 ≥ 16^4 > 8
    have hN2A8 : (N t : ℝ) ^ (2 * A + 8 : ℕ) ≤ (B t : ℝ) := by
      have h1 : Real.exp (((2 * A + 8 : ℕ) : ℝ) * Real.log (N t : ℝ)) ≤ Real.exp (Real.log (B t : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hη1 := W.hη_le
        nlinarith [hlogB]
      rw [Real.exp_log hBpos] at h1
      simpa [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm] using h1
    have hBm1_ge : (B t : ℝ) / 2 ≤ ((B t - 1 : ℕ) : ℝ) := by
      have hB2 : 2 ≤ B t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (B t : ℝ))
      have hNat : B t ≤ 2 * (B t - 1) := by omega
      have hR : (B t : ℝ) ≤ 2 * ((B t - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
      linarith
    have hBm1_pos : (0 : ℝ) < ((B t - 1 : ℕ) : ℝ) := by linarith
    rw [div_le_div_iff₀ hBm1_pos (by positivity)]
    have hpow_split : (N t : ℝ) ^ (2 * A + 8 : ℕ) = (H : ℝ) * (N t : ℝ) ^ A * (N t : ℝ) ^ 4 := by
      simp only [H]; push_cast
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hN2 : (16 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
    have hN4 : (8 : ℝ) ≤ (N t : ℝ) ^ 4 := by
      have : (N t : ℝ) ^ 4 = ((N t : ℝ) ^ 2) ^ 2 := by ring
      nlinarith
    have h8 : 8 * ((H : ℝ) * (N t : ℝ) ^ A) ≤ (B t : ℝ) := by nlinarith [hN2A8, hpow_split, hN4]
    linarith
  have heps_bd : W.eps (B t) (N t) ≤ 1 / (H : ℝ) := by
    have hHeq : (H : ℝ) = (N t : ℝ) ^ (A + 4 : ℕ) := by simp only [H]; push_cast; rfl
    rw [hHeq, le_div_iff₀ (pow_pos hNpos _), mul_comm]
    rw [Real.rpow_natCast] at heps_t
    exact heps_t.le
  have hpi_term : (Real.pi ^ 2 / 8) * ((N t : ℝ) ^ 2) * (1 / (H : ℝ) + W.eps (B t) (N t)) ≤
      1 / (2 * (N t : ℝ) ^ A) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpi2 : Real.pi ^ 2 / 8 ≤ 2 := by nlinarith [Real.pi_pos]
    have hHeq : (H : ℝ) = (N t : ℝ) ^ (A + 4 : ℕ) := by simp only [H]; push_cast; rfl
    calc (Real.pi ^ 2 / 8) * ((N t : ℝ) ^ 2) * (1 / (H : ℝ) + W.eps (B t) (N t))
        ≤ 2 * ((N t : ℝ) ^ 2) * (2 / (H : ℝ)) := by
          have h1 : 1 / (H : ℝ) + W.eps (B t) (N t) ≤ 2 / (H : ℝ) := by linarith [heps_bd, show 1 / (H : ℝ) + 1 / (H : ℝ) = 2 / (H : ℝ) by ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hpi2 (sq_nonneg _)) h1 (by have := (W.eps_pos (B t) (N t)).le; positivity) (by positivity)
      _ = 4 / ((N t : ℝ) ^ 2 * (N t : ℝ) ^ A) := by
          rw [hHeq, show A + 4 = A + 2 + 2 by omega, pow_add, pow_add]
          field_simp [hNpos.ne']; ring
      _ ≤ 1 / (2 * (N t : ℝ) ^ A) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hN2 : (8 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
          nlinarith [pow_pos hNpos A]
  have hbd := pairwise_distinct_digits_bound W hB0 hN1 hNlog hH1 hH_le_B
  have hhalf : 1 / (2 * (N t : ℝ) ^ A) + 1 / (2 * (N t : ℝ) ^ A) = 1 / ((N t : ℝ) ^ A) := by
    have hne : (N t : ℝ) ^ A ≠ 0 := pow_ne_zero A hNpos.ne'
    field_simp [hne]; ring
  linarith

/-- Overlapping length-`k` base-`b` digit word starting at index `n : Fin (N - k + 1)`. -/
noncomputable def digitWord (α : ℝ) (b N k : ℕ) (hb : 1 ≤ b) (n : Fin (N - k + 1)) : Fin k → Fin b :=
  fun j => ⟨baseDigit α b (n.1 + j.1), baseDigit_lt α hb _⟩

/-- Empirical length-`k` word law on `Fin k → Fin b` in the first `N` base-`b` digits of `α`. -/
noncomputable def empWordLaw (α : ℝ) (b N k : ℕ) (hb : 1 ≤ b) (w : Fin k → Fin b) : ℝ :=
  (((Finset.univ.filter (fun n : Fin (N - k + 1) => digitWord α b N k hb n = w)).card : ℝ) /
    ((N - k + 1 : ℕ) : ℝ))

/-- **Exact word-law total-variation distance (Paper 2, Theorem 7, eq. (14)):**
whenever the first `N` base-`b` digits of `α` are pairwise distinct, for every `1 ≤ k ≤ N`
with `m = N - k + 1`, all `m` overlapping length-`k` words are pairwise distinct and the
total-variation distance from uniform on `{0, …, b - 1}^k` is **exact**: `1 - m / b^k`. -/
theorem exact_word_law_tv_distance (α : ℝ) {b N k : ℕ} (hb : 2 ≤ b) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hdist : Function.Injective (fun n : Fin N => baseDigit α b n.1)) :
    let hb1 : 1 ≤ b := le_trans (by norm_num) hb
    Function.Injective (digitWord α b N k hb1) ∧
    (1 / 2 : ℝ) * ∑ w : Fin k → Fin b, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)| =
      1 - ((N - k + 1 : ℕ) : ℝ) / ((b : ℝ) ^ k) := by
  intro hb1
  set m := N - k + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hb_R : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hinj : Function.Injective (digitWord α b N k hb1) := by
    intro n₁ n₂ heq
    have h0 := congr_arg Fin.val (congr_fun heq ⟨0, hk1⟩)
    simp only [digitWord, add_zero] at h0
    have hlt1 : n₁.1 < N := by omega
    have hlt2 : n₂.1 < N := by omega
    have hfin := hdist (a₁ := ⟨n₁.1, hlt1⟩) (a₂ := ⟨n₂.1, hlt2⟩) h0
    have hval : n₁.1 = n₂.1 := congrArg (fun x : Fin N => x.1) hfin
    exact Fin.ext hval
  refine ⟨hinj, ?_⟩
  -- N ≤ b follows from injectivity of Fin N → Fin b
  have hN_le_b : N ≤ b := by
    have hinj_fin : Function.Injective (fun n : Fin N => (⟨baseDigit α b n.1, baseDigit_lt α hb1 n.1⟩ : Fin b)) := by
      intro n₁ n₂ h; exact hdist (congr_arg Fin.val h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj_fin
  have hm_le_bk : m ≤ b ^ k := by
    calc m ≤ N := by omega
      _ ≤ b := hN_le_b
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right hb1 hk1
  have hm_le_bk_R : (m : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast hm_le_bk
  -- Split Fin k → Fin b into occupied image Img (card m) and unoccupied complement (card b^k - m)
  let Img := Finset.univ.image (digitWord α b N k hb1)
  have hImg_card : Img.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hComp_card : (Finset.univ \ Img).card = b ^ k - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, hImg_card, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hsplit : ∑ w : Fin k → Fin b, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)| =
      (∑ w ∈ Img, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)|) +
      (∑ w ∈ Finset.univ \ Img, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)|) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
  have hon_Img : ∀ w ∈ Img, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)| =
      1 / (m : ℝ) - 1 / ((b : ℝ) ^ k) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨n₀, _, rfl⟩
    have hfilt : Finset.univ.filter (fun n : Fin m => digitWord α b N k hb1 n = digitWord α b N k hb1 n₀) = {n₀} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    unfold empWordLaw
    change |(((Finset.univ.filter (fun n : Fin m => digitWord α b N k hb1 n = digitWord α b N k hb1 n₀)).card : ℝ) / (m : ℝ)) - 1 / (b : ℝ) ^ k| = _
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
    have hge : 1 / ((b : ℝ) ^ k) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_R hm_le_bk_R
    exact abs_of_nonneg (by linarith)
  have hoff_Img : ∀ w ∈ Finset.univ \ Img, |empWordLaw α b N k hb1 w - 1 / ((b : ℝ) ^ k)| =
      1 / ((b : ℝ) ^ k) := by
    intro w hw
    have hnot : w ∉ Img := (Finset.mem_sdiff.mp hw).2
    have hfilt : Finset.univ.filter (fun n : Fin m => digitWord α b N k hb1 n = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ heq; exact hnot (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, heq⟩)
    unfold empWordLaw
    change |(((Finset.univ.filter (fun n : Fin m => digitWord α b N k hb1 n = w)).card : ℝ) / (m : ℝ)) - 1 / (b : ℝ) ^ k| = _
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)
  rw [hsplit, Finset.sum_congr rfl hon_Img, Finset.sum_congr rfl hoff_Img,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hImg_card, hComp_card]
  rw [Nat.cast_sub hm_le_bk, Nat.cast_pow]
  have hbk_ne : (b : ℝ) ^ k ≠ 0 := pow_ne_zero k hb_R.ne'
  field_simp [hm_R.ne', hbk_ne]
  ring

/-! ## Section 7: Simultaneous Coarse-Bin Word Concentration -/

/-- Rescaled coarse-bin digit `⌊a · d_{n+1}(α) / b⌋ ∈ {0, …, a - 1}`. -/
noncomputable def digitBin (α : ℝ) (a b n : ℕ) : ℕ :=
  (a * baseDigit α b n) / b

/-- Overlapping frequency of coarse-bin word `w : Fin k → Fin a` in the first `N` base-`b` digits. -/
noncomputable def binWordFreq (α : ℝ) (a b N k : ℕ) (w : Fin k → Fin a) : ℝ :=
  (((Finset.univ.filter (fun n : Fin (N - k + 1) =>
    ∀ j : Fin k, digitBin α a b (n.1 + j.1) = (w j).1)).card : ℝ) / ((N - k + 1 : ℕ) : ℝ))

/-- `k`-dimensional consecutive orbit `(b^{n+j} α)_{0 ≤ j < k}` for `0 ≤ n < N - k + 1`. -/
def orbitK (α : ℝ) (b N k : ℕ) : Fin (N - k + 1) → Fin k → ℝ :=
  fun n j => (b : ℝ) ^ (n.1 + j.1) * α

/-- Sandwiching the coarse-bin word frequency error by the `k`-D orbit box discrepancy plus `k / b`
(Paper 2, Theorem 7, line 368). -/
lemma binWordFreq_error_le_orbit_discrepancy (α : ℝ) {a b N k : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (_hk1 : 1 ≤ k) (_hkN : k ≤ N) (w : Fin k → Fin a) :
    |binWordFreq α a b N k w - (1 / (a : ℝ)) ^ k| ≤
      boxDiscrepancy (orbitK α b N k) + (k : ℝ) / (b : ℝ) := by
  set m := N - k + 1
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ b := by omega
  -- Upper box: [w_j / a, w_j / a + min 1 (1/a + 1/b))
  set aU : Fin k → ℝ := fun j => ((w j).1 : ℝ) / (a : ℝ)
  set LU : Fin k → ℝ := fun _ => min 1 (1 / (a : ℝ) + 1 / (b : ℝ))
  have hLU : ∀ j : Fin k, 0 ≤ LU j ∧ LU j ≤ 1 := fun _ =>
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hU_inc : ∀ n : Fin m, (∀ j : Fin k, digitBin α a b (n.1 + j.1) = (w j).1) →
      ∀ j : Fin k, inArc (orbitK α b N k n j) (aU j) (LU j) := by
    intro n hn j
    have hbin : a * baseDigit α b (n.1 + j.1) / b = (w j).1 := hn j
    have hlo_nat : (w j).1 * b ≤ a * baseDigit α b (n.1 + j.1) := by
      have := Nat.div_mul_le_self (a * baseDigit α b (n.1 + j.1)) b
      rw [hbin] at this; exact this
    have hhi_nat : a * baseDigit α b (n.1 + j.1) < ((w j).1 + 1) * b := by
      have := Nat.lt_div_mul_add (a := a * baseDigit α b (n.1 + j.1)) (by omega : 0 < b)
      rw [hbin] at this; linarith
    have hlo_R : ((w j).1 : ℝ) / (a : ℝ) ≤ (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hapos hbpos]
      have : (((w j).1 * b : ℕ) : ℝ) ≤ ((a * baseDigit α b (n.1 + j.1) : ℕ) : ℝ) := by exact_mod_cast hlo_nat
      push_cast at this; linarith
    have hhi_R : (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) < (((w j).1 : ℝ) + 1) / (a : ℝ) := by
      rw [div_lt_div_iff₀ hbpos hapos]
      have : ((a * baseDigit α b (n.1 + j.1) : ℕ) : ℝ) < ((((w j).1 + 1) * b : ℕ) : ℝ) := by exact_mod_cast hhi_nat
      push_cast at this; linarith
    have hd := baseDigit_approx α hb1 (n.1 + j.1)
    have horb : orbitK α b N k n j = (b : ℝ) ^ (n.1 + j.1) * α := rfl
    rw [← horb] at hd
    have hfr_lo : aU j ≤ Int.fract (orbitK α b N k n j) := by
      exact hlo_R.trans hd.1
    have hfr_hi : Int.fract (orbitK α b N k n j) < aU j + (1 / (a : ℝ) + 1 / (b : ℝ)) := by
      have h1 : (((baseDigit α b (n.1 + j.1) : ℝ) + 1) / (b : ℝ)) =
          (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
      have h2 : (((w j).1 : ℝ) + 1) / (a : ℝ) = aU j + 1 / (a : ℝ) := by simp only [aU]; ring
      linarith [hd.2]
    unfold inArc
    by_cases hcap : 1 ≤ 1 / (a : ℝ) + 1 / (b : ℝ)
    · simp only [LU, min_eq_left hcap]; exact Int.fract_lt_one _
    · push Not at hcap
      simp only [LU, min_eq_right hcap.le]
      set r := Int.fract (orbitK α b N k n j)
      have hfr_eq : Int.fract (orbitK α b N k n j - aU j) = Int.fract (r - aU j) := by
        have h : orbitK α b N k n j - aU j = (r - aU j) + ((⌊orbitK α b N k n j⌋ : ℤ) : ℝ) := by
          simp only [r, Int.fract]; ring
        rw [h, Int.fract_add_intCast]
      rw [hfr_eq, Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one (orbitK α b N k n j), show 0 ≤ aU j by positivity]⟩]
      linarith
  have hvolU : (∏ j : Fin k, LU j) - (1 / (a : ℝ)) ^ k ≤ (k : ℝ) / (b : ℝ) := by
    have h1 : (1 / (a : ℝ)) ^ k = ∏ _j : Fin k, (1 / (a : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    have h1a_le : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one hapos]; exact_mod_cast (by omega : 1 ≤ a)
    calc (∏ j : Fin k, LU j) - (∏ _j : Fin k, (1 / (a : ℝ)))
        ≤ ∑ j : Fin k, (LU j - 1 / (a : ℝ)) :=
          prod_sub_prod_le_sum (fun _ => by positivity)
            (fun _ => le_min h1a_le (by linarith [show 0 ≤ 1 / (b : ℝ) by positivity])) (fun j => (hLU j).2)
      _ ≤ ∑ _j : Fin k, (1 / (b : ℝ)) :=
          Finset.sum_le_sum (fun _ _ => by linarith [min_le_right (1 : ℝ) (1 / (a : ℝ) + 1 / (b : ℝ))])
      _ = (k : ℝ) / (b : ℝ) := by simp; ring
  have hupper : binWordFreq α a b N k w - (1 / (a : ℝ)) ^ k ≤
      boxDiscrepancy (orbitK α b N k) + (k : ℝ) / (b : ℝ) := by
    have hcard_le : (Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, digitBin α a b (n.1 + j.1) = (w j).1)).card ≤
        (Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, inArc (orbitK α b N k n j) (aU j) (LU j))).card :=
      Finset.card_le_card (fun n hn => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_inc n (Finset.mem_filter.mp hn).2⟩)
    have hdiv_le : binWordFreq α a b N k w ≤
        (((Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, inArc (orbitK α b N k n j) (aU j) (LU j))).card : ℝ) / (m : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hmpos.le
    have herr := (abs_le.mp (abs_boxSignedErr_le_boxDiscrepancy hm1 (orbitK α b N k) aU LU hLU)).2
    unfold boxSignedErr at herr
    linarith
  -- Lower box: [w_j / a + 1/b, w_j / a + 1/b + max 0 (1/a - 1/b))
  set aL : Fin k → ℝ := fun j => ((w j).1 : ℝ) / (a : ℝ) + 1 / (b : ℝ)
  set LL : Fin k → ℝ := fun _ => max 0 (1 / (a : ℝ) - 1 / (b : ℝ))
  have hLL : ∀ j : Fin k, 0 ≤ LL j ∧ LL j ≤ 1 := fun _ =>
    ⟨le_max_left _ _, max_le zero_le_one (by have : 1 / (a : ℝ) ≤ 1 := (div_le_one hapos).mpr (by exact_mod_cast (by omega : 1 ≤ a)); linarith [show 0 ≤ 1 / (b : ℝ) by positivity])⟩
  have hL_inc : ∀ n : Fin m, (∀ j : Fin k, inArc (orbitK α b N k n j) (aL j) (LL j)) →
      ∀ j : Fin k, digitBin α a b (n.1 + j.1) = (w j).1 := by
    intro n hn j
    have hnj := hn j
    by_cases hneg : 1 / (a : ℝ) - 1 / (b : ℝ) ≤ 0
    · exfalso
      simp only [LL, max_eq_left hneg, inArc] at hnj
      linarith [Int.fract_nonneg (orbitK α b N k n j - aL j)]
    · push Not at hneg
      simp only [LL, max_eq_right hneg.le] at hnj
      have haL0 : 0 ≤ aL j := by positivity
      have haL1 : aL j + (1 / (a : ℝ) - 1 / (b : ℝ)) ≤ 1 := by
        have hrew : aL j + (1 / (a : ℝ) - 1 / (b : ℝ)) = (((w j).1 : ℝ) + 1) / (a : ℝ) := by
          simp only [aL]; ring
        rw [hrew, div_le_one hapos]
        have hlt : (w j).1 + 1 ≤ a := (w j).2
        exact_mod_cast hlt
      have hico := (inArc_iff_Ico (x := orbitK α b N k n j) haL0 (by linarith) haL1).mp
        (by simpa only [add_sub_cancel_left] using hnj)
      have hd := baseDigit_approx α hb1 (n.1 + j.1)
      have horb : orbitK α b N k n j = (b : ℝ) ^ (n.1 + j.1) * α := rfl
      rw [← horb] at hd
      have h1 : (((w j).1 : ℝ) / (a : ℝ)) < ((baseDigit α b (n.1 + j.1) : ℝ) + 1) / (b : ℝ) := by
        linarith [hico.1, hd.2, show aL j = ((w j).1 : ℝ) / (a : ℝ) + 1 / (b : ℝ) from rfl,
          show (0 : ℝ) < 1 / (b : ℝ) by positivity]
      have hlo_d : ((w j).1 : ℝ) / (a : ℝ) ≤ (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) := by
        have h2 : (((baseDigit α b (n.1 + j.1) : ℝ) + 1) / (b : ℝ)) =
            (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
        linarith [hico.1, hd.2, show aL j = ((w j).1 : ℝ) / (a : ℝ) + 1 / (b : ℝ) from rfl]
      have hhi_d : (baseDigit α b (n.1 + j.1) : ℝ) / (b : ℝ) < (((w j).1 : ℝ) + 1) / (a : ℝ) := by
        have hrew : aL j + (1 / (a : ℝ) - 1 / (b : ℝ)) = (((w j).1 : ℝ) + 1) / (a : ℝ) := by
          simp only [aL]; ring
        linarith [hico.2, hd.1]
      have hlo_nat : (w j).1 * b ≤ a * baseDigit α b (n.1 + j.1) := by
        have h := (div_le_div_iff₀ hapos hbpos).mp hlo_d
        have hR : (((w j).1 * b : ℕ) : ℝ) ≤ ((a * baseDigit α b (n.1 + j.1) : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      have hhi_nat : a * baseDigit α b (n.1 + j.1) < ((w j).1 + 1) * b := by
        have h := (div_lt_div_iff₀ hbpos hapos).mp hhi_d
        have hR : ((a * baseDigit α b (n.1 + j.1) : ℕ) : ℝ) < ((((w j).1 + 1) * b : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      unfold digitBin
      have hge : (w j).1 ≤ a * baseDigit α b (n.1 + j.1) / b :=
        (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hlo_nat
      have hlt : a * baseDigit α b (n.1 + j.1) / b < (w j).1 + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hhi_nat
      omega
  have hvolL : (1 / (a : ℝ)) ^ k - (∏ j : Fin k, LL j) ≤ (k : ℝ) / (b : ℝ) := by
    have h1 : (1 / (a : ℝ)) ^ k = ∏ _j : Fin k, (1 / (a : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    have h1a_le : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one hapos]; exact_mod_cast (by omega : 1 ≤ a)
    calc (∏ _j : Fin k, (1 / (a : ℝ))) - (∏ j : Fin k, LL j)
        ≤ ∑ j : Fin k, (1 / (a : ℝ) - LL j) :=
          prod_sub_prod_le_sum (fun j => (hLL j).1)
            (fun _ => max_le (by positivity) (by linarith [show 0 ≤ 1 / (b : ℝ) by positivity])) (fun _ => h1a_le)
      _ ≤ ∑ _j : Fin k, (1 / (b : ℝ)) :=
          Finset.sum_le_sum (fun _ _ => by linarith [le_max_right (0 : ℝ) (1 / (a : ℝ) - 1 / (b : ℝ))])
      _ = (k : ℝ) / (b : ℝ) := by simp; ring
  have hlower : (1 / (a : ℝ)) ^ k - binWordFreq α a b N k w ≤
      boxDiscrepancy (orbitK α b N k) + (k : ℝ) / (b : ℝ) := by
    have hcard_le : (Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, inArc (orbitK α b N k n j) (aL j) (LL j))).card ≤
        (Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, digitBin α a b (n.1 + j.1) = (w j).1)).card :=
      Finset.card_le_card (fun n hn => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_inc n (Finset.mem_filter.mp hn).2⟩)
    have hdiv_le : (((Finset.univ.filter (fun n : Fin m => ∀ j : Fin k, inArc (orbitK α b N k n j) (aL j) (LL j))).card : ℝ) / (m : ℝ)) ≤
        binWordFreq α a b N k w :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hmpos.le
    have herr := (abs_le.mp (abs_boxSignedErr_le_boxDiscrepancy hm1 (orbitK α b N k) aL LL hLL)).1
    unfold boxSignedErr at herr
    linarith
  rw [abs_le]
  exact ⟨by linarith, hupper⟩

/-- **Expected `k`-dimensional consecutive orbit discrepancy bound** (Paper 2, Theorem 7, line 364). -/
theorem expected_k_dim_orbit_discrepancy {α : ℝ} (W : UniformPolyWeylBound α)
    {B N k H : ℕ} (hB : W.B₀ ≤ B) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hNlog : (N : ℝ) ≤ Real.log (B : ℝ))
    (hH1 : 1 ≤ H) (h2H : 2 * (H : ℝ) ≤ (B : ℝ) ^ W.η) :
    baseAvg B (fun b => boxDiscrepancy (orbitK α b N k)) ≤
      5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
        (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ k *
          Real.sqrt (1 / ((N - k + 1 : ℕ) : ℝ) + W.eps B N) := by
  have hB2 : 2 ≤ B := le_trans W.hB₀ hB
  have hN1 : 1 ≤ N := le_trans hk1 hkN
  have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  set m := N - k + 1
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  -- Second moment of each nonzero frequency h ∈ [-H, H]^k \ {0}
  have hfreq_sq : ∀ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
      baseAvg B (fun b => ‖weylAvgKD (orbitK α b N k) h‖ ^ 2) ≤ 1 / (m : ℝ) + W.eps B N := by
    intro h hh
    rw [Finset.mem_erase, Fintype.mem_piFinset] at hh
    set Q : Polynomial ℤ := ∑ j : Fin k, Polynomial.C (h j) * Polynomial.X ^ (j : ℕ)
    have hQcoeff : ∀ r : ℕ, Q.coeff r = if hr : r < k then h ⟨r, hr⟩ else 0 := by
      intro r
      simp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      by_cases hr : r < k
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp [Polynomial.lcoeff_apply]
        · intro j _ hne
          have : r ≠ (j : ℕ) := fun heq => hne (Fin.ext heq.symm)
          simp [Polynomial.lcoeff_apply, this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hr, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro j _
        have : r ≠ (j : ℕ) := fun heq => hr (heq ▸ j.2)
        simp [Polynomial.lcoeff_apply, this]
    have hQne : Q ≠ 0 := by
      intro hQ0
      apply hh.1
      ext j
      have hc := hQcoeff j.1
      rw [hQ0, Polynomial.coeff_zero] at hc
      simp only [j.2, ↓reduceDIte] at hc
      exact hc.symm
    have hQdeg : Q.natDegree ≤ k - 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro r hr
      have hnot : ¬ (r < k) := by omega
      rw [hQcoeff r]
      simp only [hnot, ↓reduceDIte]
    have hQabs : ∀ r : ℕ, |(Q.coeff r : ℝ)| ≤ (H : ℝ) := by
      intro r
      rw [hQcoeff r]
      split_ifs with hr
      · have hjH := Finset.mem_Icc.mp (hh.2 ⟨r, hr⟩)
        rw [abs_le]; exact ⟨by exact_mod_cast hjH.1, by exact_mod_cast hjH.2⟩
      · simp
    have hQeval : ∀ b : ℕ, ((Q.eval (b : ℤ) : ℤ) : ℝ) = ∑ j : Fin k, (h j : ℝ) * (b : ℝ) ^ (j : ℕ) := by
      intro b
      have he : Q.eval (b : ℤ) = ∑ j : Fin k, h j * (b : ℤ) ^ (j : ℕ) := by
        simp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum]
        apply Finset.sum_congr rfl; intro j _; simp [Polynomial.coe_evalRingHom]
      rw [he]; push_cast; rfl
    have hsq_b : ∀ b : ℕ, ((‖weylAvgKD (orbitK α b N k) h‖ ^ 2 : ℝ) : ℂ) =
        (((1 / ((m : ℝ) ^ 2) : ℝ) : ℂ)) *
          ∑ n : Fin m, ∑ n' : Fin m,
            eC (α * (((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ)) : ℤ) : ℝ)) := by
      intro b
      unfold weylAvgKD orbitK
      rw [norm_mul, mul_pow, Complex.ofReal_mul]
      have hnormm : ((‖(((1 / (m : ℝ) : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) = (((1 / ((m : ℝ) ^ 2) : ℝ) : ℂ)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ))]
        congr 1; ring
      rw [hnormm, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro n _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n' _
      rw [← eC_sub]; congr 1
      have heval : ((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ) : ℤ) : ℝ) =
          (((b : ℝ) ^ (n : ℕ) - (b : ℝ) ^ (n' : ℕ)) * ∑ j : Fin k, (h j : ℝ) * (b : ℝ) ^ (j : ℕ)) := by
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow,
            Polynomial.eval_X]
        push_cast
        rw [hQeval b]
      rw [heval, mul_comm α, sub_mul, sub_mul, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring)
    have havgC : ((baseAvg B (fun b => ‖weylAvgKD (orbitK α b N k) h‖ ^ 2) : ℝ) : ℂ) =
        (((1 / ((m : ℝ) ^ 2) : ℝ) : ℂ)) *
          ∑ n : Fin m, ∑ n' : Fin m,
            (∑ b ∈ Finset.Icc 2 B,
              eC (α * (((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ)) : ℤ) : ℝ))) /
                (((B - 1 : ℕ) : ℝ) : ℂ) := by
      unfold baseAvg
      rw [Complex.ofReal_div, Complex.ofReal_sum]
      simp_rw [hsq_b]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : (∑ n : Fin m, ∑ b ∈ Finset.Icc 2 B, ∑ n' : Fin m,
          eC (α * (((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ)) : ℤ) : ℝ))) =
          ∑ n : Fin m, ∑ n' : Fin m, ∑ b ∈ Finset.Icc 2 B,
            eC (α * (((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ)) : ℤ) : ℝ)) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap, mul_div_assoc, Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro n _; rw [Finset.sum_div]
    have hterm : ∀ n n' : Fin m,
        ‖(∑ b ∈ Finset.Icc 2 B,
          eC (α * (((((Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)) * Q).eval (b : ℤ)) : ℤ) : ℝ))) /
            (((B - 1 : ℕ) : ℝ) : ℂ)‖ ≤ if n = n' then 1 else W.eps B N := by
      intro n n'
      by_cases hnn : n = n'
      · subst hnn
        simp only [↓reduceIte, sub_self, zero_mul, Polynomial.eval_zero, Int.cast_zero, mul_zero,
          eC_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have hcard : B + 1 - 2 = B - 1 := by omega
        have hne : ((B - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : B - 1 ≠ 0)
        rw [hcard, Complex.ofReal_natCast, div_self hne, norm_one]
      · simp only [hnn, ↓reduceIte]
        set Dp : Polynomial ℤ := Polynomial.X ^ (n : ℕ) - Polynomial.X ^ (n' : ℕ)
        set P : Polynomial ℤ := Dp * Q
        have hne_val : (n : ℕ) ≠ (n' : ℕ) := fun heq => hnn (Fin.ext heq)
        have hDp_coeff : ∀ r : ℕ, Dp.coeff r = (if r = (n : ℕ) then 1 else 0) - (if r = (n' : ℕ) then 1 else 0) := by
          intro r; simp [Dp]
        have hDp_deg : Dp.natDegree = max (n : ℕ) (n' : ℕ) := by
          apply le_antisymm
          · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
            intro r hr; rw [hDp_coeff r]; simp [show r ≠ (n : ℕ) by omega, show r ≠ (n' : ℕ) by omega]
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [hDp_coeff (max (n : ℕ) (n' : ℕ))]
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [max_eq_right hlt.le]; simp [hne_val.symm]
            · rw [max_eq_left hgt.le]; simp [hne_val]
        have hDp_ne : Dp ≠ 0 := by
          intro h0; have : Dp.natDegree = 0 := h0 ▸ Polynomial.natDegree_zero; omega
        have hdeg_eq : P.natDegree = Dp.natDegree + Q.natDegree :=
          Polynomial.natDegree_mul hDp_ne hQne
        have hdeg1 : 1 ≤ P.natDegree := by rw [hdeg_eq, hDp_deg]; omega
        have hdegN : P.natDegree ≤ N := by
          have hn1 : (n : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt n.2
          have hn2 : (n' : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt n'.2
          rw [hdeg_eq, hDp_deg]; omega
        have hPheight : ∀ r ∈ Finset.Icc 1 P.natDegree, |(P.coeff r : ℝ)| ≤ (B : ℝ) ^ W.η := by
          intro r _
          have hPcoeff : P.coeff r =
              (if (n : ℕ) ≤ r then Q.coeff (r - (n : ℕ)) else 0) -
              (if (n' : ℕ) ≤ r then Q.coeff (r - (n' : ℕ)) else 0) := by
            simp only [P, Dp, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
          rw [hPcoeff]
          push_cast
          have h1 : |(if (n : ℕ) ≤ r then (Q.coeff (r - (n : ℕ)) : ℝ) else 0)| ≤ (H : ℝ) := by
            split_ifs
            · exact hQabs _
            · simp
          have h2 : |(if (n' : ℕ) ≤ r then (Q.coeff (r - (n' : ℕ)) : ℝ) else 0)| ≤ (H : ℝ) := by
            split_ifs
            · exact hQabs _
            · simp
          calc |(if (n : ℕ) ≤ r then (Q.coeff (r - (n : ℕ)) : ℝ) else 0) -
                (if (n' : ℕ) ≤ r then (Q.coeff (r - (n' : ℕ)) : ℝ) else 0)|
              ≤ |(if (n : ℕ) ≤ r then (Q.coeff (r - (n : ℕ)) : ℝ) else 0)| +
                |(if (n' : ℕ) ≤ r then (Q.coeff (r - (n' : ℕ)) : ℝ) else 0)| := abs_sub _ _
            _ ≤ (H : ℝ) + (H : ℝ) := add_le_add h1 h2
            _ = 2 * (H : ℝ) := by ring
            _ ≤ (B : ℝ) ^ W.η := h2H
        have hW := W.bound_bases hB hN1 hNlog P hdeg1 hdegN hPheight
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBm1_pos]
        exact hW
    have hnorm_avg : baseAvg B (fun b => ‖weylAvgKD (orbitK α b N k) h‖ ^ 2) =
        ‖((baseAvg B (fun b => ‖weylAvgKD (orbitK α b N k) h‖ ^ 2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (baseAvg_nonneg (fun _ _ => sq_nonneg _))]
    rw [hnorm_avg, havgC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ) ^ 2)]
    calc (1 / (m : ℝ) ^ 2) * ‖∑ n : Fin m, ∑ n' : Fin m, _‖
        ≤ (1 / (m : ℝ) ^ 2) * ∑ n : Fin m, ∑ n' : Fin m, (if n = n' then (1 : ℝ) else W.eps B N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => norm_sum_le _ _))).trans
            (Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun n' _ => hterm n n')))
      _ ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) + (m : ℝ) ^ 2 * W.eps B N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsplit : ∑ n : Fin m, ∑ n' : Fin m, (if n = n' then (1 : ℝ) else W.eps B N) ≤
              ∑ n : Fin m, ((1 : ℝ) + ∑ _n' : Fin m, W.eps B N) := by
            apply Finset.sum_le_sum; intro n _
            calc ∑ n' : Fin m, (if n = n' then (1 : ℝ) else W.eps B N)
                ≤ ∑ n' : Fin m, ((if n = n' then (1 : ℝ) else 0) + W.eps B N) := by
                  apply Finset.sum_le_sum; intro n' _
                  by_cases hnn : n = n'
                  · simp only [hnn, ↓reduceIte]; linarith [(W.eps_pos B N).le]
                  · simp only [hnn, ↓reduceIte, zero_add, le_rfl]
              _ = 1 + ∑ _n' : Fin m, W.eps B N := by rw [Finset.sum_add_distrib]; simp
          refine hsplit.trans ?_
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith
      _ = 1 / (m : ℝ) + W.eps B N := by field_simp [hmpos.ne']
  -- Average erdos_turan_koksma_hyp over b ∈ Icc 2 B
  calc baseAvg B (fun b => boxDiscrepancy (orbitK α b N k))
      ≤ baseAvg B (fun b => 5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
          (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
            ‖weylAvgKD (orbitK α b N k) h‖ / hypWeight h) :=
        baseAvg_mono (fun b _ => erdos_turan_koksma_hyp hm1 hk1 H hH1 (orbitK α b N k))
    _ = 5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
          (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
            baseAvg B (fun b => ‖weylAvgKD (orbitK α b N k) h‖) / hypWeight h := by
        rw [baseAvg_add, baseAvg_const hB2, baseAvg_const_mul, baseAvg_finset_sum]
        congr 2; apply Finset.sum_congr rfl; intro h _
        simp_rw [div_eq_mul_inv, mul_comm _ (hypWeight h)⁻¹]
        rw [baseAvg_const_mul]
    _ ≤ 5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
          (6 / 5 : ℝ) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
            Real.sqrt (1 / (m : ℝ) + W.eps B N) / hypWeight h := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro h hh
        apply div_le_div_of_nonneg_right _ (hypWeight_pos h).le
        exact (baseAvg_le_sqrt_sq hB2 (fun _ _ => norm_nonneg _)).trans (Real.sqrt_le_sqrt (hfreq_sq h hh))
    _ = 5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
          (6 / 5 : ℝ) * ((∑ h ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).erase 0,
            1 / hypWeight h) * Real.sqrt (1 / (m : ℝ) + W.eps B N)) := by
        congr 2; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h _; ring
    _ ≤ 5 * ((k : ℝ) ^ 2) / ((H : ℝ) + 1) +
          (6 / 5 : ℝ) * (3 + 2 * Real.log (H : ℝ)) ^ k * Real.sqrt (1 / (m : ℝ) + W.eps B N) := by
        have hs := sum_inv_hypWeight_le (k := k) H hH1
        have hfac : 0 ≤ Real.sqrt (1 / (m : ℝ) + W.eps B N) := Real.sqrt_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hs hfac
        nlinarith

/-- Helper for `simultaneous_coarse_bin_normality`: eventually both the averaged aggregated
`k`-D discrepancy `E_b[∑_{k=1}^{K_t} a^k D^{(k)}]` is `≤ 10 N_t^{-η_gap/4}` and the discretization
error `K_t a^{K_t} / N_t² ≤ δ / 2`. -/
private lemma coarse_bin_aggErr_bound {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    {a : ℕ} (ha : 2 ≤ a) {η_gap : ℝ} (hη0 : 0 < η_gap) (hηhalf : η_gap < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let K : ℕ → ℕ := fun t =>
      Nat.floor ((1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)))
    let aggErr : ℕ → ℕ → ℝ := fun t b =>
      ∑ k ∈ Finset.Icc 1 (K t), (a : ℝ) ^ k * boxDiscrepancy (orbitK α b (N t) k)
    ∀ᶠ t in Filter.atTop,
      baseAvg (B t) (aggErr t) ≤ 10 * (N t : ℝ) ^ (-(η_gap / 4)) ∧
      (K t : ℝ) * (a : ℝ) ^ (K t) / ((N t : ℝ) ^ 2) ≤ δ / 2 := by
  intro K aggErr
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hloglog_inf : Filter.Tendsto (fun t => Real.log (Real.log ((N t : ℝ) + 3)))
      Filter.atTop Filter.atTop := by
    have hadd : Filter.Tendsto (fun t => (N t : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 3 hN_inf
    exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hadd)
  have hwin1 : ∀ᶠ t in Filter.atTop,
      ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < min 1 (W.η / 2) := by
    have h0 := (Metric.tendsto_atTop.mp hwin) (min 1 (W.η / 2)) (lt_min zero_lt_one (by linarith [W.hη_pos]))
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have heps1 : ∀ᶠ t in Filter.atTop, (N t : ℝ) ^ (1 : ℝ) * W.eps (B t) (N t) < 1 := by
    have h0 := (Metric.tendsto_atTop.mp (eps_mul_pow_tendsto_zero W N B hN_inf hB_inf hwin 1)) 1 zero_lt_one
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  have hlogN_pow : Filter.Tendsto (fun t => Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4)))
      Filter.atTop (nhds 0) := by
    -- log x ≤ (12 / η_gap) * x^(η_gap / 12) => (log x)^3 * x^(-η_gap/4) ≤ C * x^(-η_gap/8)? Even simpler:
    -- log x ≤ (24 / η_gap) * x^(η_gap / 24) => (log x)^3 * x^(-η_gap/4) ≤ C * x^(-η_gap/8) → 0
    set β := η_gap / 24
    have hβ0 : 0 < β := by positivity
    have hlim := ((tendsto_rpow_neg_atTop (by linarith : 0 < η_gap / 8)).comp hN_inf).const_mul (β⁻¹ ^ 3)
    simp only [Function.comp_def, mul_zero] at hlim
    apply squeeze_zero' (by filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt; have := Real.log_nonneg hNt; positivity) _ hlim
    filter_upwards [hN_inf.eventually_ge_atTop 1] with t hNt
    have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
    have hlog_le : Real.log (N t : ℝ) ≤ β⁻¹ * (N t : ℝ) ^ β := by
      have h1 : β * Real.log (N t : ℝ) ≤ (N t : ℝ) ^ β := by
        rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N t : ℝ))]
        linarith [Real.add_one_le_exp (β * Real.log (N t : ℝ))]
      rw [inv_mul_eq_div, le_div_iff₀ hβ0]; linarith
    calc Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4))
        ≤ (β⁻¹ * (N t : ℝ) ^ β) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hNt) hlog_le 3) (by positivity)
      _ = β⁻¹ ^ 3 * ((N t : ℝ) ^ (3 * β) * (N t : ℝ) ^ (-(η_gap / 4))) := by
          rw [mul_pow, ← Real.rpow_natCast ((N t : ℝ) ^ β) 3, ← Real.rpow_mul hNpos.le]
          push_cast; ring_nf
      _ = β⁻¹ ^ 3 * (N t : ℝ) ^ (-(η_gap / 8)) := by
          rw [← Real.rpow_add hNpos]; congr 2; simp only [β]; ring
  have hlogN_small : ∀ᶠ t in Filter.atTop,
      Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4)) < min 1 (δ / 2) := by
    have h0 := (Metric.tendsto_atTop.mp hlogN_pow) (min 1 (δ / 2)) (lt_min zero_lt_one (by linarith))
    rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
  filter_upwards [hB_inf.eventually_ge_atTop (max (W.B₀ : ℝ) 4),
    hN_inf.eventually_ge_atTop 100,
    hloglog_inf.eventually_ge_atTop (max 2 (Real.log (5 * (a : ℝ)) / η_gap)),
    hwin1, heps1, hlogN_small] with t hBt hNt hll hwt heps_t hlog3
  have hB0 : W.B₀ ≤ B t := by exact_mod_cast (le_trans (le_max_left _ _) hBt)
  have hN1 : 1 ≤ N t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N t : ℝ))
  have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (B t : ℝ) := by linarith [le_max_right (W.B₀ : ℝ) 4]
  have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith [le_max_right (W.B₀ : ℝ) 4])
  have hlogN_pos : 0 < Real.log (N t : ℝ) := Real.log_pos (by linarith)
  have hll_pos : 2 ≤ Real.log (Real.log ((N t : ℝ) + 3)) := le_trans (le_max_left _ _) hll
  have hNlog : (N t : ℝ) ≤ Real.log (B t : ℝ) := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < Real.log (B t : ℝ) := by
      have := (div_lt_iff₀ hlogB).mp (lt_of_lt_of_le hwt (min_le_left _ _)); linarith
    have hlog4 : (1 : ℝ) ≤ Real.log (2 * (N t : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    nlinarith
  have h2N_B : 2 * (N t : ℝ) ≤ (B t : ℝ) ^ W.η := by
    have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < (W.η / 2) * Real.log (B t : ℝ) :=
      (div_lt_iff₀ hlogB).mp (lt_of_lt_of_le hwt (min_le_right _ _))
    have hlog2N : Real.log (2 * (N t : ℝ)) ≤ W.η * Real.log (B t : ℝ) := by
      have hNsq : (2 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
      have hlog2N_nn : 0 ≤ Real.log (2 * (N t : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith
    rw [Real.rpow_def_of_pos hBpos]
    calc 2 * (N t : ℝ) = Real.exp (Real.log (2 * (N t : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (W.η * Real.log (B t : ℝ)) := Real.exp_le_exp.mpr hlog2N
      _ = Real.exp (Real.log (B t : ℝ) * W.η) := by ring_nf
  -- K t ≤ log (N t) ≤ N t / 2
  have hK_le_frac : (K t : ℝ) ≤ (1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)) :=
    Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogN_pos.le) (by linarith))
  have hK_le_logN : (K t : ℝ) ≤ Real.log (N t : ℝ) := by
    calc (K t : ℝ) ≤ (1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)) := hK_le_frac
      _ ≤ (1 / 2) * Real.log (N t : ℝ) / 2 := by
          apply div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hll_pos
      _ ≤ Real.log (N t : ℝ) := by linarith
  have hK_le_halfN : (K t : ℝ) ≤ (N t : ℝ) / 2 := by
    have hlog_le : Real.log (N t : ℝ) ≤ (N t : ℝ) / 2 := by
      -- log x = 2 log (√x) ≤ 2 √x ≤ x / 2 for x ≥ 100
      have hsq : (10 : ℝ) ≤ Real.sqrt (N t : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have h1 : Real.log (Real.sqrt (N t : ℝ)) ≤ Real.sqrt (N t : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)
      have h2 : Real.log (N t : ℝ) = 2 * Real.log (Real.sqrt (N t : ℝ)) := by
        rw [Real.log_sqrt hNpos.le]; ring
      have h3 : Real.sqrt (N t : ℝ) * Real.sqrt (N t : ℝ) = (N t : ℝ) := Real.mul_self_sqrt hNpos.le
      nlinarith only [hsq, h1, h2, h3]
    linarith
  -- Key exponential bound: for any k ≤ K t, (a * (3 + 2 log N t))^k ≤ (N t)^(1/2 - η_gap / 2)
  have hpow_key : ∀ k : ℕ, k ≤ K t →
      ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ))) ^ k ≤ (N t : ℝ) ^ (1 / 2 - η_gap / 2) := by
    intro k hk
    have hbase_le : (a : ℝ) * (3 + 2 * Real.log (N t : ℝ)) ≤ 5 * (a : ℝ) * Real.log ((N t : ℝ) + 3) := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (N t : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (N t : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hlog_mono : Real.log (N t : ℝ) ≤ Real.log ((N t : ℝ) + 3) :=
        Real.log_le_log hNpos (by linarith)
      nlinarith
    have hlog_base : Real.log ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ))) ≤
        (1 + η_gap) * Real.log (Real.log ((N t : ℝ) + 3)) := by
      have hlog_pos_n3 : 0 < Real.log ((N t : ℝ) + 3) := Real.log_pos (by linarith)
      calc Real.log ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ)))
          ≤ Real.log (5 * (a : ℝ) * Real.log ((N t : ℝ) + 3)) :=
            Real.log_le_log (by positivity) hbase_le
        _ = Real.log (5 * (a : ℝ)) + Real.log (Real.log ((N t : ℝ) + 3)) :=
            Real.log_mul (by positivity) hlog_pos_n3.ne'
        _ ≤ η_gap * Real.log (Real.log ((N t : ℝ) + 3)) + Real.log (Real.log ((N t : ℝ) + 3)) := by
            have hge := le_trans (le_max_right 2 _) hll
            have hmul := (div_le_iff₀ hη0).mp hge
            linarith
        _ = (1 + η_gap) * Real.log (Real.log ((N t : ℝ) + 3)) := by ring
    have harg_le : (k : ℝ) * Real.log ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ))) ≤
        (1 / 2 - η_gap / 2) * Real.log (N t : ℝ) := by
      have hkR : (k : ℝ) ≤ (1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)) :=
        le_trans (by exact_mod_cast hk) hK_le_frac
      have hll_ne : Real.log (Real.log ((N t : ℝ) + 3)) ≠ 0 := by linarith
      calc (k : ℝ) * Real.log ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ)))
          ≤ ((1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3))) *
              ((1 + η_gap) * Real.log (Real.log ((N t : ℝ) + 3))) :=
            mul_le_mul hkR hlog_base (Real.log_nonneg (by
              have h1 : (1 : ℝ) ≤ 3 + 2 * Real.log (N t : ℝ) := by linarith
              have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
              nlinarith)) (by positivity)
        _ = ((1 / 2 - η_gap) * (1 + η_gap)) * Real.log (N t : ℝ) := by field_simp [hll_ne]
        _ ≤ (1 / 2 - η_gap / 2) * Real.log (N t : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hlogN_pos.le
            nlinarith only [sq_nonneg η_gap, hη0, hηhalf]
    have hbase_pos : 0 < (a : ℝ) * (3 + 2 * Real.log (N t : ℝ)) := by positivity
    calc ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ))) ^ k
        = Real.exp ((k : ℝ) * Real.log ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ)))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      _ ≤ Real.exp ((1 / 2 - η_gap / 2) * Real.log (N t : ℝ)) := Real.exp_le_exp.mpr harg_le
      _ = (N t : ℝ) ^ (1 / 2 - η_gap / 2) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
  -- Bound part 2: K t * a^(K t) / (N t)^2 ≤ δ / 2
  have hpart2 : (K t : ℝ) * (a : ℝ) ^ (K t) / ((N t : ℝ) ^ 2) ≤ δ / 2 := by
    have haK : (a : ℝ) ^ (K t) ≤ (N t : ℝ) ^ (1 / 2 - η_gap / 2) := by
      have h1 : (a : ℝ) ^ (K t) ≤ ((a : ℝ) * (3 + 2 * Real.log (N t : ℝ))) ^ (K t) :=
        pow_le_pow_left₀ hapos.le (by nlinarith only [hapos, hlogN_pos]) (K t)
      exact h1.trans (hpow_key (K t) le_rfl)
    have hhalf_le : (N t : ℝ) ^ (1 / 2 - η_gap / 2) ≤ (N t : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at hhalf_le
    have hK_le_N : (K t : ℝ) ≤ Real.log (N t : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ Real.log (N t : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (N t : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith only [hNt, Real.exp_one_lt_d9])
      have hsq : Real.log (N t : ℝ) ≤ Real.log (N t : ℝ) ^ 2 := by nlinarith only [h1]
      have hcu : Real.log (N t : ℝ) ^ 2 ≤ Real.log (N t : ℝ) ^ 3 := by
        have hpow3 : Real.log (N t : ℝ) ^ 3 = Real.log (N t : ℝ) ^ 2 * Real.log (N t : ℝ) := by ring
        nlinarith only [h1, hsq, hpow3]
      exact hK_le_logN.trans (hsq.trans hcu)
    have hN1_le : (N t : ℝ) ^ (-(η_gap / 4)) ≥ 1 / (N t : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (K t : ℝ) * (a : ℝ) ^ (K t) / ((N t : ℝ) ^ 2)
        ≤ Real.log (N t : ℝ) ^ 3 * (N t : ℝ) / ((N t : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hK_le_N (haK.trans hhalf_le) (by positivity) (by positivity)
      _ = Real.log (N t : ℝ) ^ 3 * (1 / (N t : ℝ)) := by field_simp [hNpos.ne']
      _ ≤ Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4)) :=
          mul_le_mul_of_nonneg_left hN1_le (by positivity)
      _ ≤ δ / 2 := (lt_of_lt_of_le hlog3 (min_le_right _ _)).le
  -- Bound part 1: baseAvg (B t) (aggErr t) ≤ 10 * (N t)^(-η_gap / 4)
  have hpart1 : baseAvg (B t) (aggErr t) ≤ 10 * (N t : ℝ) ^ (-(η_gap / 4)) := by
    simp only [aggErr]
    rw [baseAvg_finset_sum]
    have hterm_k : ∀ k ∈ Finset.Icc 1 (K t),
        baseAvg (B t) (fun b => (a : ℝ) ^ k * boxDiscrepancy (orbitK α b (N t) k)) ≤
          10 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkK_R : (k : ℝ) ≤ (K t : ℝ) := by exact_mod_cast hk.2
      have hkN : k ≤ N t := by
        have h2 : (k : ℝ) ≤ (N t : ℝ) := by linarith only [hkK_R, hK_le_halfN, hNpos]
        exact_mod_cast h2
      rw [baseAvg_const_mul]
      have hek := expected_k_dim_orbit_discrepancy W hB0 hk.1 hkN hNlog hN1 h2N_B
      -- m = N t - k + 1 ≥ N t / 2, and W.eps (B t) (N t) ≤ 1 / N t, so √(1/m + ε) ≤ 2 / √(N t)
      have hm_ge : (N t : ℝ) / 2 ≤ ((N t - k + 1 : ℕ) : ℝ) := by
        have hkR : (k : ℝ) ≤ (N t : ℝ) / 2 := le_trans hkK_R hK_le_halfN
        rw [Nat.cast_add, Nat.cast_sub hkN, Nat.cast_one]; linarith only [hkR]
      have heps_bd : W.eps (B t) (N t) ≤ 1 / (N t : ℝ) := by
        rw [Real.rpow_one] at heps_t
        rw [le_div_iff₀ hNpos, mul_comm]; exact heps_t.le
      have hsqrt_bd : Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t)) ≤
          2 * (N t : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1m : 1 / ((N t - k + 1 : ℕ) : ℝ) ≤ 2 / (N t : ℝ) := by
          rw [div_le_div_iff₀ (by linarith only [hm_ge, hNpos]) hNpos]; linarith only [hm_ge]
        have hsum4 : 2 / (N t : ℝ) + 1 / (N t : ℝ) ≤ 4 / (N t : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
        calc Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t))
            ≤ Real.sqrt (4 / (N t : ℝ)) := Real.sqrt_le_sqrt (by linarith only [h1m, heps_bd, hsum4])
          _ = 2 * (N t : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num,
                  Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le, div_eq_mul_inv]
      have ha_le : (a : ℝ) ^ k ≤ (N t : ℝ) ^ (1 / 2 - η_gap / 2) :=
        (pow_le_pow_left₀ hapos.le (by nlinarith only [hapos, hlogN_pos]) k).trans (hpow_key k hk.2)
      have haH_le : (a : ℝ) ^ k * (3 + 2 * Real.log (N t : ℝ)) ^ k ≤ (N t : ℝ) ^ (1 / 2 - η_gap / 2) := by
        rw [← mul_pow]; exact hpow_key k hk.2
      have ht1 : (a : ℝ) ^ k * (5 * ((k : ℝ) ^ 2) / ((N t : ℝ) + 1)) ≤
          5 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by
        have hk2 : (k : ℝ) ^ 2 ≤ Real.log (N t : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (le_trans hkK_R hK_le_logN) 2
        have hN1_le : 1 / ((N t : ℝ) + 1) ≤ (N t : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h1 : (N t : ℝ) ^ (1 / 2 : ℝ) ≤ (N t : ℝ) + 1 := by
            have hsq : (N t : ℝ) ^ (1 / 2 : ℝ) ≤ (N t : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hNt]) (by norm_num)
            rw [Real.rpow_one] at hsq; linarith only [hsq]
          rw [Real.rpow_neg hNpos.le, one_div]
          exact inv_anti₀ (by positivity) h1
        calc (a : ℝ) ^ k * (5 * ((k : ℝ) ^ 2) / ((N t : ℝ) + 1))
            = 5 * (k : ℝ) ^ 2 * ((a : ℝ) ^ k * (1 / ((N t : ℝ) + 1))) := by ring
          _ ≤ 5 * Real.log (N t : ℝ) ^ 2 * ((N t : ℝ) ^ (1 / 2 - η_gap / 2) * (N t : ℝ) ^ (-(1 / 2 : ℝ))) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by norm_num))
                (mul_le_mul ha_le hN1_le (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = 5 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      have ht2 : (a : ℝ) ^ k * ((6 / 5 : ℝ) * (3 + 2 * Real.log (N t : ℝ)) ^ k *
          Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t))) ≤
          5 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by
        have hlog1 : (1 : ℝ) ≤ Real.log (N t : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ Real.log (N t : ℝ) := by
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log (N t : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith only [hNt, Real.exp_one_lt_d9])
          nlinarith only [h1]
        calc (a : ℝ) ^ k * ((6 / 5 : ℝ) * (3 + 2 * Real.log (N t : ℝ)) ^ k *
                Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t)))
            = (6 / 5 : ℝ) * (((a : ℝ) ^ k * (3 + 2 * Real.log (N t : ℝ)) ^ k) *
                Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t))) := by ring
          _ ≤ (6 / 5 : ℝ) * ((N t : ℝ) ^ (1 / 2 - η_gap / 2) * (2 * (N t : ℝ) ^ (-(1 / 2 : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul haH_le hsqrt_bd (Real.sqrt_nonneg _) (by positivity)
          _ = (12 / 5 : ℝ) * (N t : ℝ) ^ (-(η_gap / 2)) := by
              have hmul_rpow : (N t : ℝ) ^ (1 / 2 - η_gap / 2) * (N t : ℝ) ^ (-(1 / 2 : ℝ)) =
                  (N t : ℝ) ^ (-(η_gap / 2)) := by
                rw [← Real.rpow_add hNpos]; congr 1; ring
              calc (6 / 5 : ℝ) * ((N t : ℝ) ^ (1 / 2 - η_gap / 2) * (2 * (N t : ℝ) ^ (-(1 / 2 : ℝ))))
                  = (12 / 5 : ℝ) * ((N t : ℝ) ^ (1 / 2 - η_gap / 2) * (N t : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
                _ = (12 / 5 : ℝ) * (N t : ℝ) ^ (-(η_gap / 2)) := by rw [hmul_rpow]
          _ ≤ 5 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith only [hlog1]
      calc (a : ℝ) ^ k * baseAvg (B t) (fun b => boxDiscrepancy (orbitK α b (N t) k))
          ≤ (a : ℝ) ^ k * (5 * ((k : ℝ) ^ 2) / ((N t : ℝ) + 1) +
              (6 / 5 : ℝ) * (3 + 2 * Real.log (N t : ℝ)) ^ k *
                Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t))) :=
            mul_le_mul_of_nonneg_left hek (by positivity)
        _ = (a : ℝ) ^ k * (5 * ((k : ℝ) ^ 2) / ((N t : ℝ) + 1)) +
              (a : ℝ) ^ k * ((6 / 5 : ℝ) * (3 + 2 * Real.log (N t : ℝ)) ^ k *
                Real.sqrt (1 / ((N t - k + 1 : ℕ) : ℝ) + W.eps (B t) (N t))) := mul_add _ _ _
        _ ≤ 10 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2)) := by linarith only [ht1, ht2]
    calc ∑ k ∈ Finset.Icc 1 (K t),
          baseAvg (B t) (fun b => (a : ℝ) ^ k * boxDiscrepancy (orbitK α b (N t) k))
        ≤ ∑ _k ∈ Finset.Icc 1 (K t), (10 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2))) :=
          Finset.sum_le_sum hterm_k
      _ = (K t : ℝ) * (10 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ Real.log (N t : ℝ) * (10 * Real.log (N t : ℝ) ^ 2 * (N t : ℝ) ^ (-(η_gap / 2))) :=
          mul_le_mul_of_nonneg_right hK_le_logN (by positivity)
      _ = 10 * (Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4))) * (N t : ℝ) ^ (-(η_gap / 4)) := by
          have hadd : (N t : ℝ) ^ (-(η_gap / 2)) = (N t : ℝ) ^ (-(η_gap / 4)) * (N t : ℝ) ^ (-(η_gap / 4)) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
          rw [hadd]; ring
      _ ≤ 10 * 1 * (N t : ℝ) ^ (-(η_gap / 4)) := by
          have h1 : Real.log (N t : ℝ) ^ 3 * (N t : ℝ) ^ (-(η_gap / 4)) ≤ 1 :=
            (lt_of_lt_of_le hlog3 (min_le_left _ _)).le
          nlinarith only [h1, Real.rpow_nonneg hNpos.le (-(η_gap / 4))]
      _ = 10 * (N t : ℝ) ^ (-(η_gap / 4)) := by ring
  exact ⟨hpart1, hpart2⟩

/-- **Simultaneous coarse-bin word concentration** (Paper 2, Theorem 7, part 2):
for any fixed bin count `a ≥ 2`, any `0 < η_gap < 1 / 2`, any relative tolerance `δ > 0`, and
sequences `N, B → ∞` with `N² log(2N) = o(log B)`, putting
`K_t = ⌊(1/2 - η_gap) log N_t / log log(N_t + 3)⌋`, the fraction of bases `b ∈ {2, …, B_t}` for
which some length `1 ≤ k ≤ K_t` and some bin word `w : Fin k → Fin a` has relative frequency error
`|binWordFreq / a^{-k} - 1| > δ` tends to `0`. -/
theorem simultaneous_coarse_bin_normality {α : ℝ} (W : UniformPolyWeylBound α)
    (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    {a : ℕ} (ha : 2 ≤ a) {η_gap : ℝ} (hη0 : 0 < η_gap) (hηhalf : η_gap < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let K : ℕ → ℕ := fun t =>
      Nat.floor ((1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)))
    Filter.Tendsto (fun t =>
      (((Finset.Icc 2 (B t)).filter (fun b =>
        ∃ k ∈ Finset.Icc 1 (K t), ∃ w : Fin k → Fin a,
          δ < |binWordFreq α a b (N t) k w / ((1 / (a : ℝ)) ^ k) - 1|)).card : ℝ) /
        ((B t - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  intro K
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  let aggErr : ℕ → ℕ → ℝ := fun t b =>
    ∑ k ∈ Finset.Icc 1 (K t), (a : ℝ) ^ k * boxDiscrepancy (orbitK α b (N t) k)
  have hloglog_inf : Filter.Tendsto (fun t => Real.log (Real.log ((N t : ℝ) + 3)))
      Filter.atTop Filter.atTop := by
    have hadd : Filter.Tendsto (fun t => (N t : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 3 hN_inf
    exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hadd)
  have hmaj_lim : Filter.Tendsto (fun t => 10 * (N t : ℝ) ^ (-(η_gap / 4))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < η_gap / 4)).comp hN_inf
    simpa [Function.comp_def] using h1.const_mul 10
  have hN2_B_lim : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2) / ((B t - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hwin_s : ∀ᶠ t in Filter.atTop,
        ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ) < 1 / 4 := by
      have h0 := (Metric.tendsto_atTop.mp hwin) (1 / 4) (by norm_num)
      rw [Filter.eventually_atTop]; rcases h0 with ⟨T, hT⟩
      exact ⟨T, fun t ht => lt_of_le_of_lt (le_abs_self _) (by have := hT t ht; rw [Real.dist_eq, sub_zero] at this; exact this)⟩
    have hinv2 : Filter.Tendsto (fun t => 2 * ((N t : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun t => (N t : ℝ) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hN_inf
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul 2
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _ hinv2
    filter_upwards [hB_inf.eventually_ge_atTop 4, hN_inf.eventually_ge_atTop 4, hwin_s] with t hBt hNt hwt
    have hBpos : (0 : ℝ) < (B t : ℝ) := by linarith
    have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
    have hlogB : 0 < Real.log (B t : ℝ) := Real.log_pos (by linarith)
    have h4logN : 4 * Real.log (N t : ℝ) ≤ Real.log (B t : ℝ) := by
      have h1 : (N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ)) < (1 / 4) * Real.log (B t : ℝ) :=
        (div_lt_iff₀ hlogB).mp hwt
      have hlogN : Real.log (N t : ℝ) ≤ Real.log (2 * (N t : ℝ)) := Real.log_le_log hNpos (by linarith)
      have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
      have hNsq1 : (1 : ℝ) ≤ (N t : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hN4_B : (N t : ℝ) ^ 4 ≤ (B t : ℝ) := by
      have h := Real.exp_le_exp.mpr h4logN
      rw [Real.exp_log hBpos] at h
      simpa [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm] using h
    have hBm1_ge : (B t : ℝ) / 2 ≤ ((B t - 1 : ℕ) : ℝ) := by
      have hB2 : 2 ≤ B t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (B t : ℝ))
      have hNat : B t ≤ 2 * (B t - 1) := by omega
      have hR : (B t : ℝ) ≤ 2 * ((B t - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
      linarith
    have hBm1_pos : (0 : ℝ) < ((B t - 1 : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hBm1_pos]
    have hrew : 2 * ((N t : ℝ) ^ 2)⁻¹ * ((B t - 1 : ℕ) : ℝ) = (2 * ((B t - 1 : ℕ) : ℝ)) / ((N t : ℝ) ^ 2) := by
      ring
    rw [hrew, le_div_iff₀ (pow_pos hNpos 2)]
    nlinarith [hN4_B, hBm1_ge, show (N t : ℝ) ^ 2 * (N t : ℝ) ^ 2 = (N t : ℝ) ^ 4 by ring]
  have hagg_bound : ∀ᶠ t in Filter.atTop,
      baseAvg (B t) (aggErr t) ≤ 10 * (N t : ℝ) ^ (-(η_gap / 4)) ∧
      (K t : ℝ) * (a : ℝ) ^ (K t) / ((N t : ℝ) ^ 2) ≤ δ / 2 :=
    coarse_bin_aggErr_bound W N B hN_inf hB_inf hwin ha hη0 hηhalf hδ
  -- Step 2: Combine Markov on aggErr (threshold δ/2) + small bases b < (N t)^2
  have hupper_lim : Filter.Tendsto (fun t =>
      ((N t : ℝ) ^ 2) / ((B t - 1 : ℕ) : ℝ) + (10 * (N t : ℝ) ^ (-(η_gap / 4))) / (δ / 2))
      Filter.atTop (nhds 0) := by
    simpa using hN2_B_lim.add (hmaj_lim.div_const (δ / 2))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _ hupper_lim
  filter_upwards [hB_inf.eventually_ge_atTop 4, hN_inf.eventually_ge_atTop 4,
    hloglog_inf.eventually_ge_atTop 1, hagg_bound] with t hBt hNt hll1 ⟨hagg, hpart2⟩
  have hB2 : 2 ≤ B t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (B t : ℝ))
  have hBm1_pos : (0 : ℝ) < ((B t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B t - 1)
  have hK_le_N : K t ≤ N t := by
    have hNpos : (0 : ℝ) < (N t : ℝ) := by linarith
    have hlogN_nn : 0 ≤ Real.log (N t : ℝ) := Real.log_nonneg (by linarith)
    have hlogN_le : Real.log (N t : ℝ) ≤ (N t : ℝ) := by linarith [Real.log_le_sub_one_of_pos hNpos]
    have h1 : (K t : ℝ) ≤ (1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogN_nn) (by linarith))
    have h2 : (K t : ℝ) ≤ (N t : ℝ) := by
      calc (K t : ℝ)
          ≤ (1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)) := h1
        _ ≤ Real.log (N t : ℝ) / 1 :=
            div_le_div₀ hlogN_nn (by nlinarith only [hη0, hηhalf, hlogN_nn]) zero_lt_one hll1
        _ = Real.log (N t : ℝ) := div_one _
        _ ≤ (N t : ℝ) := hlogN_le
    exact_mod_cast h2
  -- Split bad bases into b < (N t)^2 and aggErr t b ≥ δ / 2
  let Bad := (Finset.Icc 2 (B t)).filter (fun b =>
    ∃ k ∈ Finset.Icc 1 (K t), ∃ w : Fin k → Fin a,
      δ < |binWordFreq α a b (N t) k w / ((1 / (a : ℝ)) ^ k) - 1|)
  let SmallB := (Finset.Icc 2 (B t)).filter (fun b => b < (N t) ^ 2)
  let LargeErr := (Finset.Icc 2 (B t)).filter (fun b => δ / 2 ≤ aggErr t b)
  have hsub : Bad ⊆ SmallB ∪ LargeErr := by
    intro b hb
    have hb' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hb
    rw [Finset.mem_union]
    by_cases hlt : b < (N t) ^ 2
    · left; exact Finset.mem_filter.mpr ⟨hb'.1, hlt⟩
    · right
      push Not at hlt
      refine Finset.mem_filter.mpr ⟨hb'.1, ?_⟩
      rcases hb'.2 with ⟨k, hk, w, hw⟩
      have hk_mem := Finset.mem_Icc.mp hk
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb'.1).1
      have hdis := binWordFreq_error_le_orbit_discrepancy α ha hb2 hk_mem.1 (hk_mem.2.trans hK_le_N) w
      have hrel : |binWordFreq α a b (N t) k w / ((1 / (a : ℝ)) ^ k) - 1| =
          (a : ℝ) ^ k * |binWordFreq α a b (N t) k w - (1 / (a : ℝ)) ^ k| := by
        have hne : (a : ℝ) ^ k ≠ 0 := pow_ne_zero k hapos.ne'
        have hrew : binWordFreq α a b (N t) k w / ((1 / (a : ℝ)) ^ k) - 1 =
            (a : ℝ) ^ k * (binWordFreq α a b (N t) k w - (1 / (a : ℝ)) ^ k) := by
          rw [one_div_pow]; field_simp [hne]
        rw [hrew, abs_mul, abs_of_pos (pow_pos hapos k)]
      rw [hrel] at hw
      have hkb : (a : ℝ) ^ k * ((k : ℝ) / (b : ℝ)) ≤ δ / 2 := by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        have h1 : (a : ℝ) ^ k * (k : ℝ) ≤ (K t : ℝ) * (a : ℝ) ^ (K t) := by
          rw [mul_comm]
          exact mul_le_mul (by exact_mod_cast hk_mem.2) (pow_le_pow_right₀ ha1 hk_mem.2) (by positivity) (by positivity)
        have h2 : (a : ℝ) ^ k * ((k : ℝ) / (b : ℝ)) = ((a : ℝ) ^ k * (k : ℝ)) / (b : ℝ) := by ring
        rw [h2]
        have hbN2 : ((N t : ℝ) ^ 2) ≤ (b : ℝ) := by exact_mod_cast hlt
        calc ((a : ℝ) ^ k * (k : ℝ)) / (b : ℝ)
            ≤ ((K t : ℝ) * (a : ℝ) ^ (K t)) / ((N t : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) h1 (by positivity) hbN2
          _ ≤ δ / 2 := hpart2
      have hsingle : (a : ℝ) ^ k * boxDiscrepancy (orbitK α b (N t) k) ≤ aggErr t b :=
        Finset.single_le_sum (f := fun r => (a : ℝ) ^ r * boxDiscrepancy (orbitK α b (N t) r))
          (fun r _ => mul_nonneg (by positivity) (boxDiscrepancy_nonneg _)) hk
      have hmul_dis := mul_le_mul_of_nonneg_left hdis (pow_nonneg hapos.le k)
      linarith
  have hsmall_card : SmallB.card ≤ (N t) ^ 2 := by
    have hss : SmallB ⊆ Finset.range ((N t) ^ 2) := fun b hb => Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    exact (Finset.card_le_card hss).trans (by rw [Finset.card_range])
  have hmark := base_markov hB2 (by linarith : 0 < δ / 2) (f := aggErr t)
    (fun b _ => Finset.sum_nonneg (fun r _ => mul_nonneg (by positivity) (boxDiscrepancy_nonneg _)))
  have hcard_le : (Bad.card : ℝ) ≤ (SmallB.card : ℝ) + (LargeErr.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (Bad.card : ℝ) / ((B t - 1 : ℕ) : ℝ)
      ≤ ((SmallB.card : ℝ) + (LargeErr.card : ℝ)) / ((B t - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hBm1_pos.le
    _ = (SmallB.card : ℝ) / ((B t - 1 : ℕ) : ℝ) + (LargeErr.card : ℝ) / ((B t - 1 : ℕ) : ℝ) := add_div _ _ _
    _ ≤ ((N t : ℝ) ^ 2) / ((B t - 1 : ℕ) : ℝ) + baseAvg (B t) (aggErr t) / (δ / 2) :=
        add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hsmall_card) hBm1_pos.le) hmark
    _ ≤ ((N t : ℝ) ^ 2) / ((B t - 1 : ℕ) : ℝ) + (10 * (N t : ℝ) ^ (-(η_gap / 4))) / (δ / 2) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hagg (by linarith))

/-! ## Section 8: Unconditional Instantiation via Uniform VMVT (Paper 2, Theorems 5–7) -/

/-- Instantiate `UniformPolyWeylBound α` unconditionally from any finite irrationality type
`FiniteIrrationalityType α τ`, via `uniform_poly_weyl_bound` (Paper 2, Theorem 5). -/
noncomputable def UniformPolyWeylBound.of_finiteIrrationalityType {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) : UniformPolyWeylBound α :=
  let h := uniform_poly_weyl_bound htype
  have hceil_pos : (0 : ℝ) < (Nat.ceil τ : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (by linarith [htype.1]))
  have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil τ : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith [htype.1])))
  { C := Classical.choose h
    c := Classical.choose (Classical.choose_spec h)
    η := 1 / (32 * (Nat.ceil τ : ℝ))
    B₀ := 2
    hC := (Classical.choose_spec (Classical.choose_spec h)).1
    hc := (Classical.choose_spec (Classical.choose_spec h)).2.1
    hη_pos := by positivity
    hη_le := by rw [div_le_one (by positivity)]; linarith
    hB₀ := le_rfl
    bound := fun B hB P hd1 hdlog hh => by
      have hbd := (Classical.choose_spec (Classical.choose_spec h)).2.2 B hB P hd1 hdlog hh
      rwa [one_div, inv_mul_eq_div] at hbd }

/-- Instantiate `UniformPolyWeylBound α` with explicit saving `c = 2^{-30}` and height exponent
`η = 1 / 10000` for any `α` of irrationality type `≤ 711 / 100` (applicable to `π` via
Zeilberger–Zudilin's `μ(π) ≤ 7.103205… < 7.11`). -/
noncomputable def UniformPolyWeylBound.of_zeilberger_zudilin {α : ℝ}
    (htype : FiniteIrrationalityType α (711 / 100)) : UniformPolyWeylBound α :=
  let h := uniform_poly_weyl_bound_zeilberger_zudilin htype
  { C := Classical.choose h
    c := 1 / (2 : ℝ) ^ 30
    η := 1 / 10000
    B₀ := 2
    hC := (Classical.choose_spec h).1
    hc := by norm_num
    hη_pos := by norm_num
    hη_le := by norm_num
    hB₀ := le_rfl
    bound := fun B hB P hd1 hdlog hh => by
      have hbd := (Classical.choose_spec h).2 B hB P hd1 hdlog hh
      rwa [one_div, inv_mul_eq_div] at hbd }

/-- **Unconditional Paper 2 Theorem 6 (eq. (11)):** for every `α` of finite irrationality type,
simultaneous base-ensemble discrepancy converges to `0` in `L¹` and in probability whenever
`N_t → ∞`, `B_t → ∞`, and `N_t = o(√(log B_t))`. -/
theorem discrepancy_in_probability_of_finite_type {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2) / Real.log (B t : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => baseAvg (B t) (fun b => baseDiscrepancy α b (N t)))
      Filter.atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun t =>
        (((Finset.Icc 2 (B t)).filter (fun b => ε ≤ baseDiscrepancy α b (N t))).card : ℝ) /
          ((B t - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  discrepancy_in_probability_sqrt_log
    (UniformPolyWeylBound.of_finiteIrrationalityType htype) N B hN_inf hB_inf hwin

/-- **Unconditional Paper 2 Theorem 6 (eq. (13a)):** for every `α` of finite irrationality type
and every nonzero frequency `h ≠ 0`, every mixed complex Gaussian moment of `√N · W_h(b; α)`
converges to `δ_{u,v} u!` under `N² log(2N) = o(log B)`. -/
theorem clt_moments_of_finite_type {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (h : ℤ) (hh0 : h ≠ 0) (u v : ℕ) :
    Filter.Tendsto (fun t =>
      baseAvgC (B t) (fun b =>
        ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ u) *
        starRingEnd ℂ ((((Real.sqrt (N t : ℝ) : ℝ) : ℂ) * baseWeyl α b (N t) h) ^ v)))
      Filter.atTop (nhds (if u = v then ((Nat.factorial u : ℂ)) else 0)) :=
  clt_moments_tendsto_gaussian
    (UniformPolyWeylBound.of_finiteIrrationalityType htype) N B hN_inf hB_inf hwin h hh0 u v

/-- **Unconditional Paper 2 Theorem 6 (eq. (13b)):** for every `α` of finite irrationality type,
the sharp `O(N^{-1/2})` expected discrepancy bound `E_b[D_N(b; α)] ≤ 100 / √N` holds eventually
whenever `N² log(2N) = o(log B)`. -/
theorem sharp_expected_discrepancy_of_finite_type {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ t in Filter.atTop,
      baseAvg (B t) (fun b => baseDiscrepancy α b (N t)) ≤ 100 / Real.sqrt (N t : ℝ) :=
  sharp_expected_discrepancy
    (UniformPolyWeylBound.of_finiteIrrationalityType htype) N B hN_inf hB_inf hwin

/-- **Unconditional Paper 2 Theorem 7 (part 1, eq. (14)):** for every `α` of finite irrationality
type and every `A : ℕ`, the fraction of bases `b ∈ {2, …, B_t}` with a duplicate among the first
`N_t` base-`b` digits is eventually `≤ N_t^{-A}` under `N² log(2N) = o(log B)` (and on every
such duplicate-free base, `exact_word_law_tv_distance` gives exact TV distance `1 - (N - k + 1)/b^k`). -/
theorem pairwise_distinct_digits_of_finite_type {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    (A : ℕ) :
    ∀ᶠ t in Filter.atTop,
      (((Finset.Icc 2 (B t)).filter (fun b => ¬ Function.Injective (fun n : Fin (N t) => baseDigit α b n.1))).card : ℝ) /
        ((B t - 1 : ℕ) : ℝ) ≤ 1 / ((N t : ℝ) ^ A) :=
  pairwise_distinct_digits_superpoly
    (UniformPolyWeylBound.of_finiteIrrationalityType htype) N B hN_inf hB_inf hwin A

/-- **Unconditional Paper 2 Theorem 7 (part 2):** for every `α` of finite irrationality type,
fixed coarse bin count `a ≥ 2`, `0 < η_gap < 1 / 2`, and tolerance `δ > 0`, simultaneous
coarse-bin word concentration holds for all word lengths `1 ≤ k ≤ ⌊(1/2 - η_gap) log N / log log(N + 3)⌋`
for `1 - o(1)` of bases `b ∈ {2, …, B_t}` under `N² log(2N) = o(log B)`. -/
theorem simultaneous_coarse_bin_normality_of_finite_type {α τ : ℝ}
    (htype : FiniteIrrationalityType α τ) (N B : ℕ → ℕ)
    (hN_inf : Filter.Tendsto (fun t => (N t : ℝ)) Filter.atTop Filter.atTop)
    (hB_inf : Filter.Tendsto (fun t => (B t : ℝ)) Filter.atTop Filter.atTop)
    (hwin : Filter.Tendsto (fun t => ((N t : ℝ) ^ 2 * Real.log (2 * (N t : ℝ))) / Real.log (B t : ℝ))
      Filter.atTop (nhds 0))
    {a : ℕ} (ha : 2 ≤ a) {η_gap : ℝ} (hη0 : 0 < η_gap) (hηhalf : η_gap < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let K : ℕ → ℕ := fun t =>
      Nat.floor ((1 / 2 - η_gap) * Real.log (N t : ℝ) / Real.log (Real.log ((N t : ℝ) + 3)))
    Filter.Tendsto (fun t =>
      (((Finset.Icc 2 (B t)).filter (fun b =>
        ∃ k ∈ Finset.Icc 1 (K t), ∃ w : Fin k → Fin a,
          δ < |binWordFreq α a b (N t) k w / ((1 / (a : ℝ)) ^ k) - 1|)).card : ℝ) /
        ((B t - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  simultaneous_coarse_bin_normality
    (UniformPolyWeylBound.of_finiteIrrationalityType htype) N B hN_inf hB_inf hwin ha hη0 hηhalf hδ

end UniformVinogradov
