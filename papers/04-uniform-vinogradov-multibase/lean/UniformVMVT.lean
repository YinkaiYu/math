import ChebyshevPrimes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace UniformVinogradov

/-!
# Uniform-in-Degree Vinogradov Mean Value Theorem and Polynomial Weyl Sum Bound

This module provides the complete, self-contained, zero-`sorry` Lean 4 formalization of the
uniform-in-degree Vinogradov Mean Value Theorem and the uniform polynomial Weyl sum bound of
Paper 2 (R2 Theorem 5, equations (4)–(10)):

1. **Additive characters and geometric sums** (`eC`, `norm_eC`, `eC_nat_mul`,
   `norm_one_sub_eC_ge`, `geom_sum_eC_le`, `geom_sum_eC_le_min`, `geomBound`):
   the bound `|∑_{n<N} e(nθ)| ≤ min(N, 1/(2‖θ‖))`.
2. **Vinogradov mean value counts & finite-group Parseval** (`vinogradovJ`, `vinogradovJ_le`,
   `vinogradovJ_ge`, `weighted_sum_pow_le`, `norm_sum_pow_le`, `sum_eC_vec_div_eq`,
   `shifted_powSum_card_le_box`, `shifted_powSum_card_le_interval`).
3. **Simultaneous multi-coefficient saving** (`multi_coordinate_saving`,
   `high_taylor_simultaneous_saving`, `saving_exponent_zeilberger_zudilin`).
4. **Newton identities & mod-`p^m` congruence lifting** (`elemSym`, `newton_identity`,
   `mod_prime_pow_perm_unique`, `congruence_lift_card_le`).
5. **Uniform-in-degree Vinogradov Mean Value Theorem** (`degenerate_tuples_card_le`,
   `nondeg_to_separated_pairs_le`, `vandermonde_prime_avoidance`,
   `vinogradov_congruencing_prime_bound`, `jNorm_congruencing_step`, `uniform_vmvt`):
   for every `R ≥ 1`, `d ≥ 2`, `M ≥ 1`, with `s = (R + 12) d²` and `D = d(d+1)/2`,
   `J_{s,d}(M) ≤ (2d)^{(2R² + 22R + 13) d³} · M^{2s - D + d² e^{-R}}`.
6. **Bilinear double-sum inequality & coordinate Weyl sum bound** (`bilinear_double_sum_bound`,
   `coord_weyl_sum_bound`).
7. **End-to-end uniform polynomial Weyl sum bound** (`weyl_shift_average_le`,
   `uniform_poly_weyl_bound_explicit`, `uniform_poly_weyl_bound`,
   `uniform_poly_weyl_bound_zeilberger_zudilin`):
   for every `α` of finite irrationality type `τ` (and specifically for Zeilberger–Zudilin's
   `τ = 711/100` with explicit saving constant `c = 2^{-30}` and height `≤ B^{1/10000}`),
   `B^{-1} |∑_{t=1}^B e(α P(t))| ≤ C · exp(-c · log B / d²)` uniformly for all `B ≥ 2` and
   all `P ∈ ℤ[X]` with `1 ≤ deg P ≤ log B`.
-/

/-! ## Section 1: Additive Characters and Geometric Sums -/

/-- The additive character `e(θ) = exp(2πiθ)`. -/
noncomputable def eC (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

theorem norm_eC (θ : ℝ) : ‖eC θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem eC_nat_mul (n : ℕ) (θ : ℝ) : eC ((n : ℝ) * θ) = eC θ ^ n := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `|sin(π θ)| ≥ 2 ‖θ‖` (Jordan's inequality after reduction to the nearest integer). -/
theorem abs_sin_pi_mul_ge (θ : ℝ) : 2 * distInt θ ≤ |Real.sin (Real.pi * θ)| := by
  obtain ⟨k, hk⟩ := distInt_eq_abs_sub_exists θ
  set u : ℝ := θ - (k : ℝ)
  have hu_half : |u| ≤ 1 / 2 := by rw [← hk]; exact distInt_le_half θ
  have hsin : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * u)| := by
    have h1 : Real.pi * θ = Real.pi * u + (k : ℝ) * Real.pi := by
      simp only [u]; ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rw [hsin, hk]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjordan : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 → 2 * w ≤ Real.sin (Real.pi * w) := by
    intro w hw0 hw1
    have h0 : 0 ≤ Real.pi * w := mul_nonneg hpi.le hw0
    have h1 : Real.pi * w ≤ Real.pi / 2 := by nlinarith
    have hj := Real.mul_le_sin h0 h1
    have heq : 2 / Real.pi * (Real.pi * w) = 2 * w := by field_simp
    linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu_half ⊢
    have h := hjordan u hu0 hu_half
    exact h.trans (le_abs_self _)
  · rw [abs_of_neg hu0] at hu_half ⊢
    have h := hjordan (-u) (by linarith) hu_half
    have hneg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
      rw [show Real.pi * u = -(Real.pi * (-u)) by ring, Real.sin_neg]
    rw [hneg, abs_neg]
    exact h.trans (le_abs_self _)

/-- `|1 - e(θ)| = 2 |sin(πθ)| ≥ 4 ‖θ‖`. -/
theorem norm_one_sub_eC_ge (θ : ℝ) : 4 * distInt θ ≤ ‖1 - eC θ‖ := by
  have hsq : ‖1 - eC θ‖ ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - eC θ).re = 1 - Real.cos (2 * Real.pi * θ) := by
      rw [Complex.sub_re, Complex.one_re, eC, Complex.exp_ofReal_mul_I_re]
    have him : (1 - eC θ).im = -Real.sin (2 * Real.pi * θ) := by
      rw [Complex.sub_im, Complex.one_im, eC, Complex.exp_ofReal_mul_I_im, zero_sub]
    rw [hre, him]
    have h2 : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have hpy := Real.sin_sq_add_cos_sq (Real.pi * θ)
    nlinarith [hpy]
  have hlow := abs_sin_pi_mul_ge θ
  have hd0 := distInt_nonneg θ
  have hn0 : 0 ≤ ‖1 - eC θ‖ := norm_nonneg _
  have hsq_ge : (4 * distInt θ) ^ 2 ≤ ‖1 - eC θ‖ ^ 2 := by
    rw [hsq]
    have habs_sq : |Real.sin (Real.pi * θ)| ^ 2 = Real.sin (Real.pi * θ) ^ 2 := sq_abs _
    have h2 : (2 * distInt θ) ^ 2 ≤ |Real.sin (Real.pi * θ)| ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlow 2
    nlinarith [h2, habs_sq]
  nlinarith [hsq_ge]

/-- Trivial bound `|∑_{n<N} e(nθ)| ≤ N`. -/
theorem geom_sum_eC_le_card (θ : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, eC ((n : ℝ) * θ)‖ ≤ (N : ℝ) := by
  calc ‖∑ n ∈ Finset.range N, eC ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ Finset.range N, ‖eC ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp [norm_eC]
    _ = (N : ℝ) := by simp

/-- **Geometric sum bound** `|∑_{n<N} e(nθ)| ≤ 1/(2‖θ‖)` whenever `θ ∉ ℤ`. -/
theorem geom_sum_eC_le (θ : ℝ) (N : ℕ) (hθ : 0 < distInt θ) :
    ‖∑ n ∈ Finset.range N, eC ((n : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  have hlow := norm_one_sub_eC_ge θ
  have hpos : 0 < ‖1 - eC θ‖ := by linarith
  have hne : eC θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hsum : ∑ n ∈ Finset.range N, eC ((n : ℝ) * θ) = (eC θ ^ N - 1) / (eC θ - 1) := by
    simp_rw [eC_nat_mul]
    exact geom_sum_eq hne N
  rw [hsum, norm_div]
  have hnum : ‖eC θ ^ N - 1‖ ≤ 2 := by
    calc ‖eC θ ^ N - 1‖ ≤ ‖eC θ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC, one_pow, norm_one]; norm_num
  have hden : ‖eC θ - 1‖ = ‖1 - eC θ‖ := norm_sub_rev _ _
  rw [hden, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [hnum, hlow, norm_nonneg (eC θ ^ N - 1)]

/-- Combined geometric sum bound `|∑_{n<N} e(nθ)| ≤ min(N, 1/(2‖θ‖))`. -/
theorem geom_sum_eC_le_min (θ : ℝ) (N : ℕ) (hθ : 0 < distInt θ) :
    ‖∑ n ∈ Finset.range N, eC ((n : ℝ) * θ)‖ ≤ min (N : ℝ) (1 / (2 * distInt θ)) :=
  le_min (geom_sum_eC_le_card θ N) (geom_sum_eC_le θ N hθ)

/-! ## Section 2: Vinogradov Mean Value Counts -/

/-- `J_{s,d}(M)`: number of pairs of `s`-tuples `(x, y) ∈ [1, M]^s × [1, M]^s` with
`∑ x_i^j = ∑ y_i^j` for every `1 ≤ j ≤ d`. -/
def vinogradovJ (s d M : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M) ×ˢ
      Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M)).filter
    (fun xy => ∀ j ∈ Finset.Icc 1 d, ∑ i, (xy.1 i) ^ j = ∑ i, (xy.2 i) ^ j)).card

theorem card_box (s M : ℕ) :
    (Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M)).card = M ^ s := by
  rw [Fintype.card_piFinset]
  simp

/-- Trivial upper bound `J_{s,d}(M) ≤ M^{2s}`. -/
theorem vinogradovJ_le (s d M : ℕ) : vinogradovJ s d M ≤ M ^ (2 * s) := by
  unfold vinogradovJ
  calc _ ≤ (Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M)).card := Finset.card_filter_le _ _
    _ = M ^ s * M ^ s := by rw [Finset.card_product, card_box]
    _ = M ^ (2 * s) := by rw [← pow_add, two_mul]

/-- Diagonal lower bound `M^s ≤ J_{s,d}(M)`. -/
theorem vinogradovJ_ge (s d M : ℕ) : M ^ s ≤ vinogradovJ s d M := by
  unfold vinogradovJ
  rw [← card_box s M]
  apply Finset.card_le_card_of_injOn (fun x => (x, x))
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, fun _ _ => rfl⟩
  · intro x _ y _ h
    exact (Prod.mk.inj h).1

/-! ## Section 3: Simultaneous Multi-Coefficient Saving -/

/-- If at least `d / K` coordinates each save a factor `M^{-x}`, their product saves
`M^{-x d / K}`. -/
theorem multi_coordinate_saving {ι : Type*} (S : Finset ι) (f : ι → ℝ) {K d : ℕ} {M x : ℝ}
    (hM : 1 ≤ M) (hx : 0 ≤ x) (hK : 0 < K)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf : ∀ i ∈ S, f i ≤ M ^ (-x))
    (hcard : d ≤ K * S.card) :
    ∏ i ∈ S, f i ≤ M ^ (-(x * d / K)) := by
  have hM0 : 0 ≤ M := by linarith
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  calc ∏ i ∈ S, f i ≤ ∏ _i ∈ S, M ^ (-x) := Finset.prod_le_prod₀ hf0 hf
    _ = (M ^ (-x)) ^ S.card := Finset.prod_const _
    _ = M ^ (-x * (S.card : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]
    _ ≤ M ^ (-(x * d / K)) := by
        apply Real.rpow_le_rpow_of_exponent_le hM
        have hcR : (d : ℝ) ≤ (K : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard
        have h1 : x * (d : ℝ) / K ≤ x * (S.card : ℝ) := by
          rw [div_le_iff₀ hKR]
          nlinarith
        linarith

/-- **Simultaneous multi-coefficient saving for finite-type irrationals (Paper 2, eq. (8)
combined over all high indices).** For any `α` of finite irrationality type `τ`, once `B` is
large, every `P ∈ ℤ[X]` of degree `2 ≤ d ≤ log B` and height `≤ B^{1/(32⌈τ⌉)}`, and every good
shift `t`, there are coprime Dirichlet approximations `(a_j, q_j)` to `α G_j(t)` at every high
index `j` whose denominators save simultaneously
`∏_j 1/q_j ≤ M^{-d² / (2 ⌈τ⌉ K_τ)}` with `M = ⌊B^{1/4}⌋`. -/
theorem high_taylor_simultaneous_saving {α τ : ℝ} (htype : FiniteIrrationalityType α τ) :
    ∃ B₀ : ℕ, 16 ≤ B₀ ∧ ∀ (B : ℕ), B₀ ≤ B →
      let M := Nat.floor ((B : ℝ) ^ (1 / 4 : ℝ))
      ∀ (P : Polynomial ℤ), 2 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
        (∀ i ∈ Finset.Icc 1 P.natDegree,
          |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil τ : ℝ)))) →
        ∀ (t : ℕ), t ∈ Finset.Icc 1 B → t ∉ badTaylorShifts P B →
          ∃ (q : ℕ → ℕ) (a : ℕ → ℤ),
            (∀ j ∈ highIndices P.natDegree (highBandParam τ),
              1 ≤ q j ∧ q j ≤ M ^ j ∧ Nat.Coprime (a j).natAbs (q j) ∧
              |(q j : ℝ) * (α * (((taylorCoeff P j).eval (t : ℤ) : ℤ) : ℝ)) - (a j : ℝ)| ≤
                1 / ((M : ℝ) ^ j)) ∧
            ∏ j ∈ highIndices P.natDegree (highBandParam τ), (1 / (q j : ℝ)) ≤
              (M : ℝ) ^ (-(((P.natDegree : ℝ) / (2 * (Nat.ceil τ : ℝ))) *
                (P.natDegree : ℝ) / (highBandParam τ : ℝ))) := by
  obtain ⟨B₀, hB₀16, hB₀⟩ := high_taylor_dirichlet_lower htype
  refine ⟨B₀, hB₀16, fun B hB => ?_⟩
  intro M P hd2 hdlog hheight t ht hgood
  have hall := hB₀ B hB P hd2 hdlog hheight t ht hgood
  choose! q a hq using hall
  refine ⟨q, a, fun j hj => ⟨(hq j hj).1, (hq j hj).2.1, (hq j hj).2.2.1, (hq j hj).2.2.2.1⟩, ?_⟩
  -- M ≥ 1: B ≥ 16 gives B^{1/4} ≥ 2
  have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_trans hB₀16 hB)
  have hB14 : (2 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) hB16 (by norm_num)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have : 1 ≤ M := Nat.le_floor (by linarith)
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hT2 : (2 : ℝ) ≤ (Nat.ceil τ : ℝ) := htype.1.trans (Nat.le_ceil τ)
  have hx : (0 : ℝ) ≤ (P.natDegree : ℝ) / (2 * (Nat.ceil τ : ℝ)) := by positivity
  have hK1 : 1 ≤ highBandParam τ := le_trans (by norm_num) (le_max_left 1024 _)
  apply multi_coordinate_saving _ _ hM1 hx (by omega)
  · intro j _
    positivity
  · intro j hj
    have hlow := (hq j hj).2.2.2.2
    have hqpos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast (hq j hj).1
    have hpowpos : (0 : ℝ) < (M : ℝ) ^ ((P.natDegree : ℝ) / (2 * (Nat.ceil τ : ℝ))) :=
      Real.rpow_pos_of_pos hMpos _
    rw [Real.rpow_neg hMpos.le, ← one_div]
    exact one_div_le_one_div_of_le hpowpos hlow
  · exact highIndices_card_lower (by omega) hK1

/-- **Zeilberger–Zudilin specialization for `π`-type constants.** If `α` has irrationality type
`7.11` (as `π` does by Zeilberger–Zudilin), then `⌈7.11⌉ = 8`, `K_τ = 1024`, and the simultaneous
saving exponent is exactly `d² / 16384`. -/
theorem saving_exponent_zeilberger_zudilin (d : ℝ) :
    (d / (2 * (Nat.ceil (711 / 100 : ℝ) : ℝ))) * d /
      (highBandParam (711 / 100 : ℝ) : ℝ) = d ^ 2 / 16384 := by
  have hceil : Nat.ceil (711 / 100 : ℝ) = 8 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [highBandParam_eq_1024 (by norm_num), hceil]
  push_cast
  ring

/-! ## Section 4: Power-Mean Inequality, Finite-Group Orthogonality, and Power-Sum Shifts -/

private theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eC_sub (x y : ℝ) : eC (x - y) = eC x * starRingEnd ℂ (eC y) := by
  unfold eC
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have harg : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private theorem eC_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ s, f i) = ∏ i ∈ s, eC (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eC]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, eC_add, ih]

/-- Bernoulli's inequality for nonnegative reals: `1 + k (t - 1) ≤ t^k`. -/
theorem bernoulli_pow_ge (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 + (k : ℝ) * (t - 1) ≤ t ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : t * (1 + (k : ℝ) * (t - 1)) ≤ t * t ^ k :=
      mul_le_mul_of_nonneg_left ih ht
    rw [← pow_succ'] at hmul
    have hsq : 0 ≤ (k : ℝ) * (t - 1) ^ 2 := by positivity
    push_cast
    nlinarith

/-- Weighted discrete power-mean / Hölder inequality via Bernoulli's inequality:
`(∑ w_i f_i)^k ≤ (∑ w_i)^{k-1} (∑ w_i f_i^k)` for `k ≥ 1` and nonnegative `w_i, f_i`. -/
theorem weighted_sum_pow_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, w i * f i) ^ k ≤ (∑ i ∈ s, w i) ^ (k - 1) * ∑ i ∈ s, w i * (f i) ^ k := by
  set W := ∑ i ∈ s, w i
  set S := ∑ i ∈ s, w i * f i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  by_cases hS0 : S = 0
  · rw [hS0, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hW_nn _)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hf i hi) _))
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hW_pos : 0 < W := by
    by_contra hle
    have hW0 : W = 0 := le_antisymm (not_lt.mp hle) hW_nn
    have hall0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0
    have hS0' : S = 0 := Finset.sum_eq_zero fun i hi => by rw [hall0 i hi, zero_mul]
    exact hS0 hS0'
  set A := S / W
  have hA_pos : 0 < A := div_pos hS_pos hW_pos
  have hstep : ∀ i ∈ s, w i * (1 + (k : ℝ) * (f i / A - 1)) ≤ w i * (f i / A) ^ k :=
    fun i hi => mul_le_mul_of_nonneg_left (bernoulli_pow_ge k (div_nonneg (hf i hi) hA_pos.le)) (hw i hi)
  have hsum := Finset.sum_le_sum hstep
  have hlhs : ∑ i ∈ s, w i * (1 + (k : ℝ) * (f i / A - 1)) = W := by
    have hexp : ∀ i ∈ s, w i * (1 + (k : ℝ) * (f i / A - 1)) =
        w i + (k : ℝ) * ((w i * f i) / A - w i) := fun i _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div]
    have hSA : S / A = W := by dsimp [A]; field_simp [hS_pos.ne', hW_pos.ne']
    change W + (k : ℝ) * (S / A - W) = W
    rw [hSA, sub_self, mul_zero, add_zero]
  have hrhs : ∑ i ∈ s, w i * (f i / A) ^ k = (∑ i ∈ s, w i * (f i) ^ k) / A ^ k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; rw [div_pow, mul_div_assoc]
  rw [hlhs, hrhs, le_div_iff₀ (pow_pos hA_pos k)] at hsum
  have hAk : W * A ^ k = S ^ k / W ^ (k - 1) := by
    dsimp [A]
    rw [div_pow, mul_div_assoc']
    have hWk : W ^ k = W * W ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hWk]
    field_simp [hW_pos.ne']
  rw [hAk, div_le_iff₀ (pow_pos hW_pos (k - 1))] at hsum
  linarith

/-- Unweighted complex power-mean inequality: `‖∑ f_i‖^k ≤ |s|^{k-1} ∑ ‖f_i‖^k`. -/
theorem norm_sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ i ∈ s, f i‖ ^ k ≤ (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, ‖f i‖ ^ k := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ k ≤ (∑ i ∈ s, ‖f i‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) k
  have h2 := weighted_sum_pow_le s (fun _ => (1 : ℝ)) (fun i => ‖f i‖) hk
    (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact h1.trans h2

/-- 1D finite-group orthogonality on `Fin Q`. -/
theorem sum_eC_div_eq {Q : ℕ} (hQ : 1 ≤ Q) (m : ℤ) :
    ∑ a : Fin Q, eC ((((a.val : ℤ) * m : ℤ) : ℝ) / (Q : ℝ)) =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set ζ : ℂ := eC ((m : ℝ) / (Q : ℝ))
  have hζ_pow : ∀ a : ℕ, eC ((((a : ℤ) * m : ℤ) : ℝ) / (Q : ℝ)) = ζ ^ a := by
    intro a
    rw [← eC_nat_mul]
    congr 1; push_cast; ring
  have hsum_eq : ∑ a : Fin Q, eC ((((a.val : ℤ) * m : ℤ) : ℝ) / (Q : ℝ)) =
      ∑ a ∈ Finset.range Q, ζ ^ a := by
    rw [Fin.sum_univ_eq_sum_range (fun a => eC ((((a : ℤ) * m : ℤ) : ℝ) / (Q : ℝ))) Q]
    exact Finset.sum_congr rfl fun a _ => hζ_pow a
  rw [hsum_eq]
  by_cases hdvd : (Q : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hdiv : (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ) = (k : ℝ) := by
        push_cast; field_simp [hQ_pos.ne']
      rw [hdiv, eC_int]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      unfold eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have h2 : (2 * ↑Real.pi * ((m : ℝ) / (Q : ℝ) : ℂ)) * Complex.I =
          ((k : ℂ) * (2 * ↑Real.pi)) * Complex.I := by
        push_cast at hk ⊢; linear_combination hk
      have h3 := mul_right_cancel₀ Complex.I_ne_zero h2
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
      have h4 : (m : ℂ) / (Q : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        push_cast at h3 ⊢; linear_combination h3
      have h5 : (m : ℂ) = (k : ℂ) * (Q : ℂ) := (div_eq_iff hQC).mp h4
      have h6 : m = k * (Q : ℤ) := by exact_mod_cast h5
      exact hdvd ⟨k, by linarith⟩
    have hζQ : ζ ^ Q = 1 := by
      rw [← hζ_pow Q]
      have hdiv : (((Q : ℤ) * m : ℤ) : ℝ) / (Q : ℝ) = (m : ℝ) := by
        push_cast; field_simp [hQ_pos.ne']
      rw [hdiv, eC_int]
    have hgeom := geom_sum_mul ζ Q
    rw [hζQ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- `d`-dimensional finite-group orthogonality on `Fin d → Fin Q`. -/
theorem sum_eC_vec_div_eq {d Q : ℕ} (hQ : 1 ≤ Q) (h : Fin d → ℤ) :
    ∑ a : Fin d → Fin Q, eC (((∑ j : Fin d, ((a j).val : ℤ) * h j : ℤ) : ℝ) / (Q : ℝ)) =
      if ∀ j : Fin d, (Q : ℤ) ∣ h j then (Q : ℂ) ^ d else 0 := by
  have hfact : ∀ a : Fin d → Fin Q,
      eC (((∑ j : Fin d, ((a j).val : ℤ) * h j : ℤ) : ℝ) / (Q : ℝ)) =
      ∏ j : Fin d, eC (((((a j).val : ℤ) * h j : ℤ) : ℝ) / (Q : ℝ)) := by
    intro a
    rw [← eC_sum]
    congr 1; push_cast; rw [Finset.sum_div]
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun j (a : Fin Q) => eC ((((a.val : ℤ) * h j : ℤ) : ℝ) / (Q : ℝ)))]
  simp_rw [sum_eC_div_eq hQ]
  by_cases hall : ∀ j : Fin d, (Q : ℤ) ∣ h j
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Integer interval `[1, M] ∩ ℤ`. -/
def intBox (M : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (M : ℤ)

/-- First `d` power sums `(∑ x_i^1, …, ∑ x_i^d)` of an integer `s`-tuple `x : Fin s → ℤ`. -/
def powSumVec (d : ℕ) {s : ℕ} (x : Fin s → ℤ) (j : Fin d) : ℤ :=
  ∑ i : Fin s, (x i) ^ (j.val + 1)

/-- Finite-group exponential sum over a set `S` of integer `s`-tuples. -/
noncomputable def finExpSum (d Q : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) (a : Fin d → Fin Q) : ℂ :=
  ∑ x ∈ S, eC (((∑ j : Fin d, ((a j).val : ℤ) * powSumVec d x j : ℤ) : ℝ) / (Q : ℝ))

/-- Exact Parseval / orthogonality formula for equal power-sum counts over finite sets `S₁, S₂`. -/
theorem card_powSum_eq_via_expSum {d Q s : ℕ} (hQ : 1 ≤ Q)
    (S₁ S₂ : Finset (Fin s → ℤ))
    (hbound : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ j : Fin d, |powSumVec d x j - powSumVec d y j| < (Q : ℤ)) :
    (((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℝ) =
      (1 / (Q : ℝ) ^ d) *
        ∑ a : Fin d → Fin Q, (finExpSum d Q S₁ a * starRingEnd ℂ (finExpSum d Q S₂ a)).re := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) ^ d := by
    have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    positivity
  have hC : ∑ a : Fin d → Fin Q, finExpSum d Q S₁ a * starRingEnd ℂ (finExpSum d Q S₂ a) =
      (Q : ℂ) ^ d * (((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℂ) := by
    have hexp : ∀ a : Fin d → Fin Q,
        finExpSum d Q S₁ a * starRingEnd ℂ (finExpSum d Q S₂ a) =
        ∑ xy ∈ S₁ ×ˢ S₂,
          eC (((∑ j : Fin d, ((a j).val : ℤ) * (powSumVec d xy.1 j - powSumVec d xy.2 j) : ℤ) : ℝ) /
            (Q : ℝ)) := by
      intro a
      unfold finExpSum
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro xy _
      rw [← eC_sub]
      congr 1; push_cast
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ xy ∈ S₁ ×ˢ S₂,
        ∑ a : Fin d → Fin Q,
          eC (((∑ j : Fin d, ((a j).val : ℤ) * (powSumVec d xy.1 j - powSumVec d xy.2 j) : ℤ) : ℝ) /
            (Q : ℝ)) =
        if powSumVec d xy.1 = powSumVec d xy.2 then (Q : ℂ) ^ d else 0 := by
      intro xy hxy
      rw [sum_eC_vec_div_eq hQ]
      have hx := (Finset.mem_product.mp hxy).1
      have hy := (Finset.mem_product.mp hxy).2
      have hiff : (∀ j : Fin d, (Q : ℤ) ∣ (powSumVec d xy.1 j - powSumVec d xy.2 j)) ↔
          powSumVec d xy.1 = powSumVec d xy.2 := by
        constructor
        · intro hdvd
          funext j
          have hb := hbound xy.1 hx xy.2 hy j
          rcases hdvd j with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            have h1 : 1 ≤ |k| := Int.one_le_abs hne
            have hQ0 : (0 : ℤ) ≤ (Q : ℤ) := by omega
            have h2 : (Q : ℤ) ≤ |(Q : ℤ) * k| := by
              rw [abs_mul, abs_of_nonneg hQ0]; nlinarith
            rw [← hk] at h2; omega
          rw [hk0, mul_zero] at hk; omega
        · intro heq j; rw [heq, sub_self]; exact dvd_zero _
      simp only [hiff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hrhs : ((Q : ℂ) ^ d *
      (((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℂ)).re =
      (Q : ℝ) ^ d * (((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℝ) := by
    rw [show (Q : ℂ) ^ d = (((Q : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl,
      show ((((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℂ)) =
        (((((S₁ ×ˢ S₂).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card : ℝ) : ℂ)) by
          push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hre
  rw [hre]
  field_simp [hQ_pos.ne']

/-- Exact equivalence between `vinogradovJ` (over `ℕ`) and the `ℤ`-valued power-sum count. -/
theorem vinogradovJ_eq_int (s d M : ℕ) :
    vinogradovJ s d M =
      ((Fintype.piFinset (fun _ : Fin s => intBox M) ×ˢ
          Fintype.piFinset (fun _ : Fin s => intBox M)).filter
        (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card := by
  unfold vinogradovJ
  refine Finset.card_bij
    (fun xy _ => (fun i => (xy.1 i : ℤ), fun i => (xy.2 i : ℤ))) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      intBox] at hxy ⊢
    refine ⟨⟨fun i => by have := hxy.1.1 i; omega, fun i => by have := hxy.1.2 i; omega⟩, ?_⟩
    funext j
    unfold powSumVec
    have hj := hxy.2 (j.val + 1) ⟨by omega, by omega⟩
    dsimp only
    exact_mod_cast hj
  · intro xy₁ _ xy₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext i
    · exact Nat.cast_injective (congrFun h1 i)
    · exact Nat.cast_injective (congrFun h2 i)
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      intBox] at hxy
    refine ⟨(fun i => (xy.1 i).toNat, fun i => (xy.2 i).toNat), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨⟨fun i => by have := hxy.1.1 i; omega, fun i => by have := hxy.1.2 i; omega⟩, ?_⟩
      intro j ⟨hj1, hjd⟩
      have hj := congrFun hxy.2 ⟨j - 1, by omega⟩
      unfold powSumVec at hj
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub] at hj
      have hcast : ∀ f : Fin s → ℤ, (∀ i, 1 ≤ f i) →
          ((∑ i : Fin s, (f i).toNat ^ j : ℕ) : ℤ) = ∑ i : Fin s, (f i) ^ j := by
        intro f hf
        push_cast
        apply Finset.sum_congr rfl; intro i _
        rw [Int.toNat_of_nonneg (by have := hf i; omega)]
      have hZ : ((∑ i : Fin s, (xy.1 i).toNat ^ j : ℕ) : ℤ) =
          ((∑ i : Fin s, (xy.2 i).toNat ^ j : ℕ) : ℤ) := by
        rw [hcast xy.1 (fun i => (hxy.1.1 i).1), hcast xy.2 (fun i => (hxy.1.2 i).1), hj]
      exact_mod_cast hZ
    · ext i
      · exact Int.toNat_of_nonneg (by have := (hxy.1.1 i).1; omega)
      · exact Int.toNat_of_nonneg (by have := (hxy.1.2 i).1; omega)

/-- Shift invariance of power-sum equality: for any `u : ℤ`, equal first `d` power sums of two
`s`-tuples imply equal first `d` power sums after shifting every coordinate by `-u`. -/
theorem powSumVec_shift_eq {d s : ℕ} {x y : Fin s → ℤ} (h : powSumVec d x = powSumVec d y)
    (u : ℤ) :
    powSumVec d (fun i => x i - u) = powSumVec d (fun i => y i - u) := by
  funext j
  unfold powSumVec
  have hexp : ∀ z : Fin s → ℤ,
      ∑ i : Fin s, (z i - u) ^ (j.val + 1) =
      ∑ r ∈ Finset.range (j.val + 2),
        (Nat.choose (j.val + 1) r : ℤ) * (-u) ^ (j.val + 1 - r) * ∑ i : Fin s, (z i) ^ r := by
    intro z
    have h1 : ∀ i : Fin s, (z i - u) ^ (j.val + 1) =
        ∑ r ∈ Finset.range (j.val + 2),
          (Nat.choose (j.val + 1) r : ℤ) * (-u) ^ (j.val + 1 - r) * (z i) ^ r := by
      intro i
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl; intro r _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
  rw [hexp x, hexp y]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_le : r ≤ j.val + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  cases r with
  | zero => simp
  | succ r' =>
    have hmatch := congrFun h ⟨r', by omega⟩
    unfold powSumVec at hmatch
    rw [hmatch]

/-- Shifted-difference bound on ANY finite set `A : Finset ℤ` via `2ab ≤ a² + b²` in `ℕ`:
the number of `(x, y) ∈ A^m × A^m` with `powSumVec d x - powSumVec d y = h` is at most the
homogeneous count `powSumVec d x = powSumVec d y`. -/
theorem shifted_powSum_card_le_box (d m : ℕ) (A : Finset ℤ) (h : Fin d → ℤ) :
    ((Fintype.piFinset (fun _ : Fin m => A) ×ˢ Fintype.piFinset (fun _ : Fin m => A)).filter
      (fun xy => ∀ j : Fin d, powSumVec d xy.1 j - powSumVec d xy.2 j = h j)).card ≤
    ((Fintype.piFinset (fun _ : Fin m => A) ×ˢ Fintype.piFinset (fun _ : Fin m => A)).filter
      (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card := by
  classical
  set B := Fintype.piFinset (fun _ : Fin m => A)
  set V := B.image (powSumVec d)
  let rep : (Fin d → ℤ) → ℕ := fun v => (B.filter (fun x => powSumVec d x = v)).card
  have hhom : ((B ×ˢ B).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)).card =
      ∑ v ∈ V, rep v * rep v := by
    have hfib : (B ×ˢ B).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2) =
        V.biUnion (fun v => (B.filter (fun x => powSumVec d x = v)) ×ˢ
          (B.filter (fun y => powSumVec d y = v))) := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, V, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, heq⟩
        exact ⟨powSumVec d xy.1, ⟨xy.1, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, heq.symm⟩⟩
      · rintro ⟨v, _, ⟨hx, h1⟩, ⟨hy, h2⟩⟩
        exact ⟨⟨hx, hy⟩, h1.trans h2.symm⟩
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _; rw [Finset.card_product]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hsh : ((B ×ˢ B).filter
      (fun xy => ∀ j : Fin d, powSumVec d xy.1 j - powSumVec d xy.2 j = h j)).card =
      ∑ v ∈ V, rep (fun j => v j + h j) * rep v := by
    have hfib : (B ×ˢ B).filter
        (fun xy => ∀ j : Fin d, powSumVec d xy.1 j - powSumVec d xy.2 j = h j) =
        V.biUnion (fun v => (B.filter (fun x => powSumVec d x = fun j => v j + h j)) ×ˢ
          (B.filter (fun y => powSumVec d y = v))) := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, V, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hdiff⟩
        refine ⟨powSumVec d xy.2, ⟨xy.2, hy, rfl⟩, ⟨hx, ?_⟩, ⟨hy, rfl⟩⟩
        funext j; have := hdiff j; omega
      · rintro ⟨v, _, ⟨hx, h1⟩, ⟨hy, h2⟩⟩
        refine ⟨⟨hx, hy⟩, fun j => ?_⟩
        have e1 := congrFun h1 j
        have e2 := congrFun h2 j
        omega
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _; rw [Finset.card_product]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  have h2ab : 2 * ∑ v ∈ V, rep (fun j => v j + h j) * rep v ≤
      ∑ v ∈ V, rep (fun j => v j + h j) * rep (fun j => v j + h j) + ∑ v ∈ V, rep v * rep v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    set a := rep (fun j => v j + h j)
    set b := rep v
    rcases le_total a b with hab | hba
    · have : (b - a) * (b - a) ≥ 0 := Nat.zero_le _
      have hsq : a * a + b * b = 2 * (a * b) + (b - a) * (b - a) := by
        zify [hab]; ring
      omega
    · have hsq : a * a + b * b = 2 * (a * b) + (a - b) * (a - b) := by
        zify [hba]; ring
      omega
  have hshift_sum : ∑ v ∈ V, rep (fun j => v j + h j) * rep (fun j => v j + h j) ≤
      ∑ v ∈ V, rep v * rep v := by
    have hinj : Function.Injective (fun v : Fin d → ℤ => fun j => v j + h j) := by
      intro v₁ v₂ heq; funext j; have hji := congrFun heq j; dsimp only at hji; omega
    rw [← Finset.sum_image (f := fun w => rep w * rep w) (fun _ _ _ _ heq => hinj heq)]
    set V' := V.image (fun v => fun j => v j + h j)
    have hsplit : ∑ w ∈ V', rep w * rep w = ∑ w ∈ V' ∩ V, rep w * rep w := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro w hw hnot
      have hw_notV : w ∉ V := fun hv => hnot (Finset.mem_inter.mpr ⟨hw, hv⟩)
      have hrep0 : rep w = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx heq
        exact hw_notV (Finset.mem_image.mpr ⟨x, hx, heq⟩)
      simp [hrep0]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  rw [hsh, hhom]
  omega

/-- Shifted-difference bound on any contiguous integer interval `[a, a + M - 1]` of length `M`
bounded directly by `vinogradovJ m d M`. -/
theorem shifted_powSum_card_le_interval (d m M : ℕ) (a : ℤ) (h : Fin d → ℤ) :
    ((Fintype.piFinset (fun _ : Fin m => Finset.Icc a (a + (M : ℤ) - 1)) ×ˢ
        Fintype.piFinset (fun _ : Fin m => Finset.Icc a (a + (M : ℤ) - 1))).filter
      (fun xy => ∀ j : Fin d, powSumVec d xy.1 j - powSumVec d xy.2 j = h j)).card ≤
      vinogradovJ m d M := by
  have h1 := shifted_powSum_card_le_box d m (Finset.Icc a (a + (M : ℤ) - 1)) h
  refine h1.trans (le_of_eq ?_)
  rw [vinogradovJ_eq_int]
  refine Finset.card_bij
    (fun xy _ => (fun i => xy.1 i - (a - 1), fun i => xy.2 i - (a - 1))) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      intBox] at hxy ⊢
    exact ⟨⟨fun i => by have := hxy.1.1 i; omega, fun i => by have := hxy.1.2 i; omega⟩,
      powSumVec_shift_eq hxy.2 (a - 1)⟩
  · intro xy₁ _ xy₂ _ heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    ext i
    · have h1 := congrFun hfst i; dsimp only at h1; omega
    · have h2 := congrFun hsnd i; dsimp only at h2; omega
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      intBox] at hxy
    refine ⟨(fun i => xy.1 i + (a - 1), fun i => xy.2 i + (a - 1)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨⟨fun i => by have := hxy.1.1 i; omega, fun i => by have := hxy.1.2 i; omega⟩, ?_⟩
      have hsh := powSumVec_shift_eq hxy.2 (-(a - 1))
      convert hsh using 2 <;> (funext i; ring)
    · ext i <;> ring

/-! ## Section 5: Newton's Identities and Mod-`p^m` Permutation Uniqueness -/

/-- `k`-th elementary symmetric polynomial of `x` over a finite index set `S`. -/
def elemSym {ι R : Type*} [CommRing R] (S : Finset ι) (x : ι → R) (k : ℕ) : R :=
  ∑ T ∈ S.powersetCard k, ∏ i ∈ T, x i

theorem elemSym_zero {ι R : Type*} [CommRing R] (S : Finset ι) (x : ι → R) :
    elemSym S x 0 = 1 := by
  simp [elemSym]

theorem elemSym_empty_succ {ι R : Type*} [CommRing R] (x : ι → R) (k : ℕ) :
    elemSym (∅ : Finset ι) x (k + 1) = 0 := by
  unfold elemSym
  rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

theorem elemSym_insert_succ {ι R : Type*} [DecidableEq ι] [CommRing R]
    {a : ι} {S : Finset ι} (ha : a ∉ S) (x : ι → R) (k : ℕ) :
    elemSym (insert a S) x (k + 1) = elemSym S x (k + 1) + x a * elemSym S x k := by
  unfold elemSym
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have h2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (fun U => U.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))

/-- **Newton's identities** over an arbitrary commutative ring `R`:
`k · e_k(x) = ∑_{j=1}^k (-1)^{j-1} e_{k-j}(x) p_j(x)` for all `k ≥ 1`. -/
theorem newton_identity {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (x : ι → R) :
    ∀ k : ℕ, 1 ≤ k →
      (k : R) * elemSym S x k =
        ∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ (j - 1) * elemSym S x (k - j) * (∑ i ∈ S, (x i) ^ j) := by
  induction S using Finset.induction with
  | empty =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' => simp [elemSym_empty_succ]
  | insert a S ha ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [elemSym_insert_succ ha]
      -- Expand each summand on `insert a S`
      have hterm : ∀ j ∈ Finset.Icc 1 (k' + 1),
          (-1 : R) ^ (j - 1) * elemSym (insert a S) x (k' + 1 - j) *
            (∑ i ∈ insert a S, (x i) ^ j) =
          (-1 : R) ^ (j - 1) * elemSym S x (k' + 1 - j) * (∑ i ∈ S, (x i) ^ j) +
          x a * (if j ≤ k' then (-1 : R) ^ (j - 1) * elemSym S x (k' - j) * (∑ i ∈ S, (x i) ^ j) else 0) +
          (-1 : R) ^ (j - 1) * elemSym S x (k' + 1 - j) * (x a) ^ j +
          (if j ≤ k' then (-1 : R) ^ (j - 1) * elemSym S x (k' - j) * (x a) ^ (j + 1) else 0) := by
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hjk := (Finset.mem_Icc.mp hj).2
        rw [Finset.sum_insert ha]
        by_cases hle : j ≤ k'
        · have hsub : k' + 1 - j = (k' - j) + 1 := by omega
          rw [hsub, elemSym_insert_succ ha, ← hsub]
          simp only [hle, ↓reduceIte, pow_succ]
          ring
        · have hjeq : j = k' + 1 := by omega
          subst hjeq
          simp only [Nat.sub_self, elemSym_zero, hle, ↓reduceIte]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      -- First sum is `(k'+1) * elemSym S x (k'+1)` by IH
      have hsum1 : ∑ j ∈ Finset.Icc 1 (k' + 1),
          (-1 : R) ^ (j - 1) * elemSym S x (k' + 1 - j) * (∑ i ∈ S, (x i) ^ j) =
          ((k' + 1 : ℕ) : R) * elemSym S x (k' + 1) := (ih (k' + 1) (by omega)).symm
      -- Second sum is `k' * elemSym S x k'` by IH
      have hsum2 : ∑ j ∈ Finset.Icc 1 (k' + 1),
          (if j ≤ k' then (-1 : R) ^ (j - 1) * elemSym S x (k' - j) * (∑ i ∈ S, (x i) ^ j) else 0) =
          (k' : R) * elemSym S x k' := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 (k' + 1)).filter (· ≤ k') = Finset.Icc 1 k' := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt]
        cases k' with
        | zero => simp
        | succ k'' => exact (ih (k'' + 1) (by omega)).symm
      -- Third + fourth sums telescope cleanly to `x a * elemSym S x k'`!
      have htelescope :
          (∑ j ∈ Finset.Icc 1 (k' + 1), (-1 : R) ^ (j - 1) * elemSym S x (k' + 1 - j) * (x a) ^ j) +
          (∑ j ∈ Finset.Icc 1 (k' + 1),
            if j ≤ k' then (-1 : R) ^ (j - 1) * elemSym S x (k' - j) * (x a) ^ (j + 1) else 0) =
          x a * elemSym S x k' := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 (k' + 1)).filter (· ≤ k') = Finset.Icc 1 k' := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt]
        -- Split off `j = 1` from the first sum
        have hsplit1 : Finset.Icc 1 (k' + 1) = insert 1 (Finset.Icc 2 (k' + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp)]
        -- Reindex `j ∈ Icc 2 (k' + 1)` as `m + 1` with `m ∈ Icc 1 k'`
        have hshift : ∑ j ∈ Finset.Icc 2 (k' + 1),
            (-1 : R) ^ (j - 1) * elemSym S x (k' + 1 - j) * (x a) ^ j =
            -(∑ m ∈ Finset.Icc 1 k', (-1 : R) ^ (m - 1) * elemSym S x (k' - m) * (x a) ^ (m + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            have h1 : (-1 : R) ^ (j - 1) = -((-1 : R) ^ (j - 1 - 1)) := by
              conv_lhs => rw [show j - 1 = (j - 1 - 1) + 1 by omega]
              rw [pow_succ]; ring
            have h2 : k' + 1 - j = k' - (j - 1) := by omega
            have h3 : (x a) ^ j = (x a) ^ (j - 1 + 1) := by
              congr 1; omega
            rw [h1, h2, h3]; ring
        rw [hshift]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel, pow_one]
        ring
      rw [hsum1, hsum2, add_assoc ((((k' + 1 : ℕ) : R) * elemSym S x (k' + 1)) + x a * ((k' : R) * elemSym S x k')),
        htelescope]
      push_cast; ring

/-- Expansion of `∏_{i ∈ S} (X - x_i)` in terms of `elemSym S x k`. -/
theorem prod_sub_eq_sum_elemSym {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (x : ι → R) :
    ∏ i ∈ S, (Polynomial.X - Polynomial.C (x i)) =
      ∑ k ∈ Finset.range (S.card + 1),
        Polynomial.C ((-1 : R) ^ k * elemSym S x k) * Polynomial.X ^ (S.card - k) := by
  induction S using Finset.induction with
  | empty => simp [elemSym_zero]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, sub_mul, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    set n := S.card
    -- Split RHS at `k = 0` and `k = n + 1`
    have hrhs_split :
        ∑ k ∈ Finset.range (n + 1 + 1),
          Polynomial.C ((-1 : R) ^ k * elemSym (insert a S) x k) * Polynomial.X ^ (n + 1 - k) =
        Polynomial.X ^ (n + 1) +
        (∑ k ∈ Finset.range n,
          Polynomial.C ((-1 : R) ^ (k + 1) * elemSym (insert a S) x (k + 1)) * Polynomial.X ^ (n - k)) +
        Polynomial.C ((-1 : R) ^ (n + 1) * elemSym (insert a S) x (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, elemSym_zero, mul_one, map_one, one_mul, Nat.sub_zero, Nat.sub_self,
        Nat.succ_sub_succ_eq_sub]
      ring
    -- Split LHS similarly: `X * ∑_{k=0}^n ... - C(x a) * ∑_{k=0}^n ...`
    have hX : ∑ k ∈ Finset.range (n + 1),
        Polynomial.X * (Polynomial.C ((-1 : R) ^ k * elemSym S x k) * Polynomial.X ^ (n - k)) =
        Polynomial.X ^ (n + 1) +
        ∑ k ∈ Finset.range n,
          Polynomial.C ((-1 : R) ^ (k + 1) * elemSym S x (k + 1)) * Polynomial.X ^ (n - k) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, elemSym_zero, mul_one, map_one, one_mul, Nat.sub_zero, add_comm]
      congr 1
      · rw [pow_succ']
      · apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n - (k + 1) + 1 = n - k := by omega
        calc Polynomial.X * (Polynomial.C ((-1 : R) ^ (k + 1) * elemSym S x (k + 1)) * Polynomial.X ^ (n - (k + 1)))
            = Polynomial.C ((-1 : R) ^ (k + 1) * elemSym S x (k + 1)) *
                (Polynomial.X ^ (n - (k + 1)) * Polynomial.X) := by ring
          _ = Polynomial.C ((-1 : R) ^ (k + 1) * elemSym S x (k + 1)) * Polynomial.X ^ (n - k) := by
              rw [← pow_succ, hexp]
    have hC : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (x a) * (Polynomial.C ((-1 : R) ^ k * elemSym S x k) * Polynomial.X ^ (n - k)) =
        (∑ k ∈ Finset.range n,
          Polynomial.C (x a * ((-1 : R) ^ k * elemSym S x k)) * Polynomial.X ^ (n - k)) +
        Polynomial.C (x a * ((-1 : R) ^ n * elemSym S x n)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, ← mul_assoc, ← map_mul]
    rw [Finset.sum_sub_distrib, hX, hC, hrhs_split]
    have hmid :
        (∑ k ∈ Finset.range n,
          Polynomial.C ((-1 : R) ^ (k + 1) * elemSym S x (k + 1)) * Polynomial.X ^ (n - k)) -
        (∑ k ∈ Finset.range n,
          Polynomial.C (x a * ((-1 : R) ^ k * elemSym S x k)) * Polynomial.X ^ (n - k)) =
        ∑ k ∈ Finset.range n,
          Polynomial.C ((-1 : R) ^ (k + 1) * elemSym (insert a S) x (k + 1)) * Polynomial.X ^ (n - k) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [elemSym_insert_succ ha, ← sub_mul, ← map_sub]
      congr 2; rw [pow_succ]; ring
    have hlast : -Polynomial.C (x a * ((-1 : R) ^ n * elemSym S x n)) =
        Polynomial.C ((-1 : R) ^ (n + 1) * elemSym (insert a S) x (n + 1)) := by
      rw [elemSym_insert_succ ha]
      have h0 : elemSym S x (n + 1) = 0 := by
        unfold elemSym
        rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
      rw [h0, zero_add, ← map_neg]
      congr 1; rw [pow_succ]; ring
    linear_combination hmid + hlast

/-- Prime divisibility of a finite integer product. -/
private theorem prime_dvd_finset_prod_int {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℤ) :
    (p : ℤ) ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, (p : ℤ) ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hd
    have h1 : p ∣ 1 := by exact_mod_cast hd
    exact hp.not_dvd_one h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul,
      ← Int.natCast_dvd, ← Int.natCast_dvd, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- **Mod-`p^m` Permutation Uniqueness (Newton + Polynomial Evaluation):**
If `p` is prime with `d < p`, `m ≥ 1`, and two integer `d`-tuples `x, y` are each pairwise distinct
modulo `p` and have congruent power sums `∑ x_i^j ≡ ∑ y_i^j (mod p^m)` for `1 ≤ j ≤ d`, then
`y` is a permutation of `x` modulo `p^m`. -/
theorem mod_prime_pow_perm_unique {p d m : ℕ} (hp : p.Prime) (hdp : d < p) (hm : 1 ≤ m)
    {x y : Fin d → ℤ}
    (hx_dist : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (x i₁ - x i₂)))
    (hy_dist : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (y i₁ - y i₂)))
    (hcong : ∀ j : Fin d, ((p ^ m : ℕ) : ℤ) ∣ (powSumVec d x j - powSumVec d y j)) :
    ∃ σ : Equiv.Perm (Fin d), ∀ r : Fin d, ((p ^ m : ℕ) : ℤ) ∣ (y r - x (σ r)) := by
  -- Step 1: Work in `R = ZMod (p^m)` where `1, ..., d` are all units
  let R := ZMod (p ^ m)
  let xR : Fin d → R := fun i => (x i : R)
  let yR : Fin d → R := fun i => (y i : R)
  have hpow_eq : ∀ j : ℕ, 1 ≤ j → j ≤ d → ∑ i : Fin d, (xR i) ^ j = ∑ i : Fin d, (yR i) ^ j := by
    intro j hj1 hjd
    have hdvd := hcong ⟨j - 1, by omega⟩
    unfold powSumVec at hdvd
    rw [show j - 1 + 1 = j by omega] at hdvd
    have h0 : ((∑ i : Fin d, (x i) ^ j - ∑ i : Fin d, (y i) ^ j : ℤ) : R) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  -- Step 2: By Newton's identities and units `1..d`, `elemSym univ xR k = elemSym univ yR k` for all `k ≤ d`
  have helem_eq : ∀ k : ℕ, k ≤ d → elemSym Finset.univ xR k = elemSym Finset.univ yR k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkd
      cases k with
      | zero => rw [elemSym_zero, elemSym_zero]
      | succ k' =>
        have hnx := newton_identity (Finset.univ : Finset (Fin d)) xR (k' + 1) (by omega)
        have hny := newton_identity (Finset.univ : Finset (Fin d)) yR (k' + 1) (by omega)
        have hsum_eq :
            ∑ j ∈ Finset.Icc 1 (k' + 1),
              (-1 : R) ^ (j - 1) * elemSym Finset.univ xR (k' + 1 - j) * (∑ i : Fin d, (xR i) ^ j) =
            ∑ j ∈ Finset.Icc 1 (k' + 1),
              (-1 : R) ^ (j - 1) * elemSym Finset.univ yR (k' + 1 - j) * (∑ i : Fin d, (yR i) ^ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hjk := (Finset.mem_Icc.mp hj).2
          rw [ih (k' + 1 - j) (by omega) (by omega), hpow_eq j hj1 (by omega)]
        have hmul_eq : (((k' + 1 : ℕ) : R)) * elemSym Finset.univ xR (k' + 1) =
            (((k' + 1 : ℕ) : R)) * elemSym Finset.univ yR (k' + 1) := by
          rw [hnx, hny, hsum_eq]
        have hcop : Nat.Coprime (k' + 1) (p ^ m) :=
          (hp.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega).symm.pow_right m
        have hunit : IsUnit (((k' + 1 : ℕ) : R)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
        exact hunit.mul_left_cancel hmul_eq
  -- Step 3: Polynomial equality `∏ (X - xR i) = ∏ (X - yR i)` in `R[X]`
  have hpoly_eq : ∏ i : Fin d, (Polynomial.X - Polynomial.C (xR i)) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (yR i)) := by
    rw [prod_sub_eq_sum_elemSym, prod_sub_eq_sum_elemSym]
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k ≤ d := by
      simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hk; omega
    rw [helem_eq k hkd]
  -- Step 4: Evaluate at `yR r` to get `p^m ∣ ∏ i, (y r - x i)`, then isolate the unique root mod `p`
  have hex_root : ∀ r : Fin d, ∃ i₀ : Fin d, ((p ^ m : ℕ) : ℤ) ∣ (y r - x i₀) := by
    intro r
    have hev := congrArg (Polynomial.eval (yR r)) hpoly_eq
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    have hrhs0 : ∏ i : Fin d, (yR r - yR i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
    rw [hrhs0] at hev
    have hprod_dvd : ((p ^ m : ℕ) : ℤ) ∣ ∏ i : Fin d, (y r - x i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact hev
    have hp_dvd_prod : (p : ℤ) ∣ ∏ i : Fin d, (y r - x i) := by
      have hp_pm : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
      exact hp_pm.trans hprod_dvd
    obtain ⟨i₀, _, hi₀⟩ := (prime_dvd_finset_prod_int hp Finset.univ (fun i => y r - x i)).mp hp_dvd_prod
    refine ⟨i₀, ?_⟩
    have hrest_ndvd : ¬ ((p : ℤ) ∣ ∏ i ∈ Finset.univ.erase i₀, (y r - x i)) := by
      rw [prime_dvd_finset_prod_int hp]
      rintro ⟨i, hi, hdi⟩
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hdiff : (p : ℤ) ∣ (x i₀ - x i) := by
        have : x i₀ - x i = (y r - x i) - (y r - x i₀) := by ring
        rw [this]; exact dvd_sub hdi hi₀
      exact hx_dist i₀ i hne.symm hdiff
    have hsplit : ∏ i : Fin d, (y r - x i) =
        (y r - x i₀) * ∏ i ∈ Finset.univ.erase i₀, (y r - x i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => y r - x i) (Finset.mem_univ i₀)).symm
    rw [hsplit] at hprod_dvd
    -- Use `Nat.Coprime (p^m) (∏_{i ≠ i₀} (y r - x i)).natAbs`
    rw [Int.natCast_dvd] at hprod_dvd ⊢
    rw [Int.natAbs_mul] at hprod_dvd
    have hcop : Nat.Coprime (p ^ m) (∏ i ∈ Finset.univ.erase i₀, (y r - x i)).natAbs := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left m
      rwa [← Int.natCast_dvd]
    exact hcop.dvd_of_dvd_mul_right hprod_dvd
  choose σ hσ using hex_root
  have hσ_inj : Function.Injective σ := by
    intro r₁ r₂ heq
    by_contra hne
    have hp_pm : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
    have h1 : (p : ℤ) ∣ (y r₁ - x (σ r₁)) := hp_pm.trans (hσ r₁)
    have h2 : (p : ℤ) ∣ (y r₂ - x (σ r₁)) := hp_pm.trans (heq ▸ hσ r₂)
    have hdiff : (p : ℤ) ∣ (y r₁ - y r₂) := by
      have : y r₁ - y r₂ = (y r₁ - x (σ r₁)) - (y r₂ - x (σ r₁)) := by ring
      rw [this]; exact dvd_sub h1 h2
    exact hy_dist r₁ r₂ hne hdiff
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hσ⟩

/-- **Vinogradov Congruence-Lifting Bound:**
For prime `p > d`, `X < p^d`, any shift `u : ℤ`, and any target residues `c : Fin d → ℤ`, the
number of tuples `w ∈ [1, X]^d` with pairwise distinct entries mod `p` satisfying
`∑ (w_i - u)^j ≡ c_j (mod p^j)` for `1 ≤ j ≤ d` is at most `d! · p^{d(d-1)/2}`. -/
theorem congruence_lift_card_le {p d X : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (hX : X < p ^ d) (u : ℤ) (c : Fin d → ℤ) :
    ((Fintype.piFinset (fun _ : Fin d => intBox X)).filter (fun w =>
      (∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (w i₁ - w i₂))) ∧
      ∀ j : Fin d, ((p ^ (j.val + 1) : ℕ) : ℤ) ∣
        (powSumVec d (fun i => w i - u) j - c j))).card ≤
      d.factorial * p ^ (d * (d - 1) / 2) := by
  classical
  set S := (Fintype.piFinset (fun _ : Fin d => intBox X)).filter (fun w =>
    (∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (w i₁ - w i₂))) ∧
    ∀ j : Fin d, ((p ^ (j.val + 1) : ℕ) : ℤ) ∣
      (powSumVec d (fun i => w i - u) j - c j))
  -- Map each `w ∈ S` to its lift vector `t(w) : (j : Fin d) → Fin (p ^ (d - 1 - j.val))`
  -- where `(powSumVec d (w - u) j - c j) / p^{j+1} mod p^{d - 1 - j}`
  let liftVec : (Fin d → ℤ) → ((j : Fin d) → Fin (p ^ (d - 1 - j.val))) :=
    fun w j =>
      ⟨((((powSumVec d (fun i => w i - u) j - c j) / ((p ^ (j.val + 1) : ℕ) : ℤ)) %
          ((p ^ (d - 1 - j.val) : ℕ) : ℤ)).toNat), by
        have hpos : (0 : ℤ) < ((p ^ (d - 1 - j.val) : ℕ) : ℤ) := by
          exact_mod_cast pow_pos hp.pos _
        have hnn := Int.emod_nonneg
          ((powSumVec d (fun i => w i - u) j - c j) / ((p ^ (j.val + 1) : ℕ) : ℤ)) hpos.ne'
        have hlt := Int.emod_lt_of_pos
          ((powSumVec d (fun i => w i - u) j - c j) / ((p ^ (j.val + 1) : ℕ) : ℤ)) hpos
        omega⟩
  -- Every fiber `{w ∈ S : liftVec w = t}` has cardinality `≤ d!` by `mod_prime_pow_perm_unique`
  have hfiber : ∀ t : (j : Fin d) → Fin (p ^ (d - 1 - j.val)),
      (S.filter (fun w => liftVec w = t)).card ≤ d.factorial := by
    intro t
    by_cases hemp : (S.filter (fun w => liftVec w = t)).Nonempty
    · rcases hemp with ⟨w₀, hw₀⟩
      have hw₀S := (Finset.mem_filter.mp hw₀).1
      have hw₀t := (Finset.mem_filter.mp hw₀).2
      have hw₀_dist := (Finset.mem_filter.mp hw₀S).2.1
      have hw₀_box := (Finset.mem_filter.mp hw₀S).1
      -- Show every `w` in the fiber equals `w₀ ∘ σ` for some `σ : Equiv.Perm (Fin d)`
      have hsub : S.filter (fun w => liftVec w = t) ⊆
          Finset.univ.image (fun σ : Equiv.Perm (Fin d) => fun i => w₀ (σ i)) := by
        intro w hw
        have hwS := (Finset.mem_filter.mp hw).1
        have hwt := (Finset.mem_filter.mp hw).2
        have hw_dist := (Finset.mem_filter.mp hwS).2.1
        have hw_box := (Finset.mem_filter.mp hwS).1
        have hw_cong := (Finset.mem_filter.mp hwS).2.2
        have hw₀_cong := (Finset.mem_filter.mp hw₀S).2.2
        have hcong_pd : ∀ j : Fin d, ((p ^ d : ℕ) : ℤ) ∣
            (powSumVec d (fun i => w₀ i - u) j - powSumVec d (fun i => w i - u) j) := by
          intro j
          have hlift_eq := congrArg Fin.val (congrFun (hw₀t.trans hwt.symm) j)
          set m_j : ℤ := ((p ^ (j.val + 1) : ℕ) : ℤ)
          set m_r : ℤ := ((p ^ (d - 1 - j.val) : ℕ) : ℤ)
          have hpos : (0 : ℤ) < m_r := by dsimp [m_r]; exact_mod_cast pow_pos hp.pos _
          set q₀ := (powSumVec d (fun i => w₀ i - u) j - c j) / m_j
          set q₁ := (powSumVec d (fun i => w i - u) j - c j) / m_j
          have hlift_eq' : (q₀ % m_r).toNat = (q₁ % m_r).toNat := by
            simpa only [liftVec, q₀, q₁, m_j, m_r] using hlift_eq
          have hnn0 := Int.emod_nonneg q₀ hpos.ne'
          have hnn1 := Int.emod_nonneg q₁ hpos.ne'
          have hmod_eq : q₀ % m_r = q₁ % m_r := by
            have := congrArg (Nat.cast (R := ℤ)) hlift_eq'
            rwa [Int.toNat_of_nonneg hnn0, Int.toNat_of_nonneg hnn1] at this
          have hq_dvd : m_r ∣ (q₀ - q₁) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
          have hm0 : m_j * q₀ = powSumVec d (fun i => w₀ i - u) j - c j :=
            Int.mul_ediv_cancel' (hw₀_cong j)
          have hm1 : m_j * q₁ = powSumVec d (fun i => w i - u) j - c j :=
            Int.mul_ediv_cancel' (hw_cong j)
          have hdiff : powSumVec d (fun i => w₀ i - u) j - powSumVec d (fun i => w i - u) j =
              m_j * (q₀ - q₁) := by
            linear_combination hm1 - hm0
          rw [hdiff]
          have hpow : ((p ^ d : ℕ) : ℤ) = m_j * m_r := by
            dsimp [m_j, m_r]
            have : (j.val + 1) + (d - 1 - j.val) = d := by omega
            exact_mod_cast (by rw [← pow_add, this])
          rw [hpow]
          exact mul_dvd_mul_left m_j hq_dvd
        have hdist_sh : ∀ z : Fin d → ℤ,
            (∀ i₁ i₂, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (z i₁ - z i₂))) →
            ∀ i₁ i₂, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ ((z i₁ - u) - (z i₂ - u))) := by
          intro z hz i₁ i₂ hne hdvd
          apply hz i₁ i₂ hne
          simpa [sub_sub_sub_cancel_right] using hdvd
        obtain ⟨σ, hσ⟩ := mod_prime_pow_perm_unique hp hdp hd
          (hdist_sh w₀ hw₀_dist) (hdist_sh w hw_dist) hcong_pd
        refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, ?_⟩
        funext i
        have hdvd_i : ((p ^ d : ℕ) : ℤ) ∣ (w i - w₀ (σ i)) := by
          have := hσ i
          simpa [sub_sub_sub_cancel_right] using this
        have hwi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw_box) i)
        have hw₀i := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw₀_box) (σ i))
        have hlt : |w i - w₀ (σ i)| < ((p ^ d : ℕ) : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rcases hdvd_i with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hne
          have h1 : 1 ≤ |k| := Int.one_le_abs hne
          have hpd0 : (0 : ℤ) ≤ ((p ^ d : ℕ) : ℤ) := by positivity
          have h2 : ((p ^ d : ℕ) : ℤ) ≤ |((p ^ d : ℕ) : ℤ) * k| := by
            rw [abs_mul, abs_of_nonneg hpd0]; nlinarith
          rw [← hk] at h2; omega
        rw [hk0, mul_zero] at hk; omega
      calc (S.filter (fun w => liftVec w = t)).card
          ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin d) => fun i => w₀ (σ i))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin d))).card := Finset.card_image_le
        _ = d.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum fiber bounds over all lift vectors `t`
  have hpart : S.card = ∑ t : (j : Fin d) → Fin (p ^ (d - 1 - j.val)),
      (S.filter (fun w => liftVec w = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_t : Fintype.card ((j : Fin d) → Fin (p ^ (d - 1 - j.val))) = p ^ (d * (d - 1) / 2) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_eq : ∑ j : Fin d, (d - 1 - j.val) = ∑ k ∈ Finset.range d, k := by
      rw [Fin.sum_univ_eq_sum_range (fun j => d - 1 - j) d]
      refine Finset.sum_bij (fun j _ => d - 1 - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk; refine ⟨d - 1 - k, ?_, by simp only [Finset.mem_range] at hk; omega⟩
        simp only [Finset.mem_range] at hk ⊢; omega
    rw [hsum_eq, Finset.sum_range_id]
  calc S.card
      = ∑ t : (j : Fin d) → Fin (p ^ (d - 1 - j.val)), (S.filter (fun w => liftVec w = t)).card := hpart
    _ ≤ ∑ _t : (j : Fin d) → Fin (p ^ (d - 1 - j.val)), d.factorial :=
          Finset.sum_le_sum fun t _ => hfiber t
    _ = Fintype.card ((j : Fin d) → Fin (p ^ (d - 1 - j.val))) * d.factorial := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = d.factorial * p ^ (d * (d - 1) / 2) := by rw [hcard_t, mul_comm]

/-! ## Section 6: Uniform-in-Degree Vinogradov Mean Value Theorem (Congruencing Iteration) -/

/-- Degenerate tuples `x ∈ [1, X]^l` with `< d` distinct values number at most `d^l * X^(d - 1)`. -/
theorem degenerate_tuples_card_le {d l X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) :
    ((Fintype.piFinset (fun _ : Fin l => intBox X)).filter
      (fun x => (Finset.univ.image x).card < d)).card ≤ d ^ l * X ^ (d - 1) := by
  classical
  set B := Fintype.piFinset (fun _ : Fin l => intBox X)
  set Dset := B.filter (fun x => (Finset.univ.image x).card < d)
  by_cases hd1 : d = 1
  · subst hd1
    cases l with
    | zero =>
      have hle : Dset.card ≤ B.card := Finset.card_filter_le B _
      have hB : B.card = 1 := by simp [B]
      simp only [pow_zero, Nat.sub_self, one_mul]
      omega
    | succ l' =>
      have hemp : Dset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        have hmem : x 0 ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ 0)
        have hpos : 0 < (Finset.univ.image x).card := Finset.card_pos.mpr ⟨x 0, hmem⟩
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · have hd2 : 2 ≤ d := by omega
    set G := Fintype.piFinset (fun _ : Fin (d - 1) => intBox X)
    set F := (Finset.univ : Finset (Fin l → Fin (d - 1)))
    have hsub : Dset ⊆ (G ×ˢ F).image (fun gf => fun i => gf.1 (gf.2 i)) := by
      intro x hx
      have hxB := (Finset.mem_filter.mp hx).1
      have hxlt := (Finset.mem_filter.mp hx).2
      set I := Finset.univ.image x
      have hI_le : I.card ≤ d - 1 := by omega
      let e : I ≃ Fin I.card := I.equivFin
      let g : Fin (d - 1) → ℤ := fun k =>
        if hk : k.val < I.card then (e.symm ⟨k.val, hk⟩).val else 1
      let f : Fin l → Fin (d - 1) := fun i =>
        ⟨(e ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩).val,
          by have := (e ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩).isLt; omega⟩
      refine Finset.mem_image.mpr ⟨(g, f), Finset.mem_product.mpr ⟨?_, Finset.mem_univ f⟩, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro k
        dsimp [g]
        split_ifs with hk
        · have hmemI := (e.symm ⟨k.val, hk⟩).property
          rcases Finset.mem_image.mp hmemI with ⟨i, _, hi⟩
          rw [← hi]
          exact (Fintype.mem_piFinset.mp hxB) i
        · simp only [intBox, Finset.mem_Icc]; omega
      · funext i
        dsimp [g, f]
        have hlt : (e ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩).val < I.card :=
          (e ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩).isLt
        simp [hlt]
    have hGcard : G.card = X ^ (d - 1) := by
      rw [Fintype.card_piFinset]
      simp only [intBox, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have hFcard : F.card = (d - 1) ^ l := by
      simp [F]
    calc Dset.card
        ≤ ((G ×ˢ F).image (fun gf => fun i => gf.1 (gf.2 i))).card := Finset.card_le_card hsub
      _ ≤ (G ×ˢ F).card := Finset.card_image_le
      _ = X ^ (d - 1) * (d - 1) ^ l := by rw [Finset.card_product, hGcard, hFcard]
      _ ≤ X ^ (d - 1) * d ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) l)
      _ = d ^ l * X ^ (d - 1) := mul_comm _ _

/-- Any tuple `x : Fin l → ℤ` with at least `d` distinct values admits an injection `ι : Fin d → Fin l`
making `x ∘ ι` injective. -/
private theorem exists_inj_comp_inj {d l : ℕ} {x : Fin l → ℤ}
    (hcard : d ≤ (Finset.univ.image x).card) :
    ∃ ι : Fin d → Fin l, Function.Injective ι ∧ Function.Injective (x ∘ ι) := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin d ≃ T := (T.equivFinOfCardEq hTcard).symm
  have hex : ∀ k : Fin d, ∃ i : Fin l, x i = (e k).val := fun k => by
    have hm := hTsub (e k).property
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose ι hι using hex
  have hcomp_inj : Function.Injective (x ∘ ι) := by
    intro k₁ k₂ heq
    dsimp [Function.comp_def] at heq
    rw [hι k₁, hι k₂] at heq
    exact e.injective (Subtype.ext heq)
  exact ⟨ι, fun k₁ k₂ heq => hcomp_inj (congrArg x heq), hcomp_inj⟩

/-- Extending an injection `ι : Fin d → Fin l` (`d ≤ l`) to a bijection `Fin d ⊕ Fin (l - d) ≃ Fin l`. -/
private noncomputable def splitEquivOfInj {d l : ℕ} (ι : Fin d → Fin l)
    (hι : Function.Injective ι) : Fin d ⊕ Fin (l - d) ≃ Fin l := by
  classical
  set img := Finset.univ.image ι
  set rest := (Finset.univ : Finset (Fin l)) \ img
  have himg_card : img.card = d := by
    rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hrest_card : rest.card = l - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
  let eR : Fin (l - d) ≃ rest := (rest.equivFinOfCardEq hrest_card).symm
  refine Equiv.ofBijective (fun s => Sum.elim ι (fun k => (eR k).val) s) ?_
  have hinj : Function.Injective (fun s => Sum.elim ι (fun k => (eR k).val) s) := by
    rintro (a₁ | b₁) (a₂ | b₂) heq
    · exact congrArg Sum.inl (hι heq)
    · exfalso
      dsimp only [Sum.elim] at heq
      have hmem : (eR b₂).val ∈ rest := (eR b₂).property
      have hnot : (eR b₂).val ∉ img := (Finset.mem_sdiff.mp hmem).2
      exact hnot (heq ▸ Finset.mem_image_of_mem ι (Finset.mem_univ a₁))
    · exfalso
      dsimp only [Sum.elim] at heq
      have hmem : (eR b₁).val ∈ rest := (eR b₁).property
      have hnot : (eR b₁).val ∉ img := (Finset.mem_sdiff.mp hmem).2
      exact hnot (heq.symm ▸ Finset.mem_image_of_mem ι (Finset.mem_univ a₂))
    · exact congrArg Sum.inr (eR.injective (Subtype.ext heq))
  have hle : d ≤ l := by
    have := Finset.card_le_univ img
    rw [himg_card, Fintype.card_fin] at this; exact this
  have hcard_eq : Fintype.card (Fin d ⊕ Fin (l - d)) = Fintype.card (Fin l) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩

/-- Non-degenerate pairs `(x, y)` in `vinogradovJ l d X` inject (at cost `≤ l^(2d)`) into pairs
with `d` distinct leading coordinates on each side. -/
theorem nondeg_to_separated_pairs_le {d l X : ℕ} (_hdl : d ≤ l) :
    let B := Fintype.piFinset (fun _ : Fin l => intBox X)
    let W := (Fintype.piFinset (fun _ : Fin d => intBox X)).filter Function.Injective
    let B2 := Fintype.piFinset (fun _ : Fin (l - d) => intBox X)
    ((B ×ˢ B).filter (fun xy =>
        powSumVec d xy.1 = powSumVec d xy.2 ∧
        d ≤ (Finset.univ.image xy.1).card ∧ d ≤ (Finset.univ.image xy.2).card)).card ≤
      l ^ (2 * d) *
        (((W ×ˢ B2) ×ˢ (W ×ˢ B2)).filter (fun q =>
          ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card := by
  classical
  intro B W B2
  set NonDeg := (B ×ˢ B).filter (fun xy =>
    powSumVec d xy.1 = powSumVec d xy.2 ∧
    d ≤ (Finset.univ.image xy.1).card ∧ d ≤ (Finset.univ.image xy.2).card)
  set Sep := ((W ×ˢ B2) ×ˢ (W ×ˢ B2)).filter (fun q =>
    ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
      powSumVec d q.2.1 j + powSumVec d q.2.2 j)
  let piece : (Fin d → Fin l) × (Fin d → Fin l) → Finset ((Fin l → ℤ) × (Fin l → ℤ)) :=
    fun ik => NonDeg.filter (fun xy =>
      Function.Injective ik.1 ∧ Function.Injective ik.2 ∧
      Function.Injective (xy.1 ∘ ik.1) ∧ Function.Injective (xy.2 ∘ ik.2))
  have hcover : NonDeg ⊆ Finset.univ.biUnion piece := by
    intro xy hxy
    have hnd := (Finset.mem_filter.mp hxy).2
    obtain ⟨ι, hι, hιx⟩ := exists_inj_comp_inj hnd.2.1
    obtain ⟨κ, hκ, hκy⟩ := exists_inj_comp_inj hnd.2.2
    exact Finset.mem_biUnion.mpr ⟨(ι, κ), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hxy, hι, hκ, hιx, hκy⟩⟩
  have hpiece_le : ∀ ik : (Fin d → Fin l) × (Fin d → Fin l), (piece ik).card ≤ Sep.card := by
    intro ik
    by_cases hinj : Function.Injective ik.1 ∧ Function.Injective ik.2
    · let e1 := splitEquivOfInj ik.1 hinj.1
      let e2 := splitEquivOfInj ik.2 hinj.2
      let φ : (Fin l → ℤ) × (Fin l → ℤ) →
          ((Fin d → ℤ) × (Fin (l - d) → ℤ)) × ((Fin d → ℤ) × (Fin (l - d) → ℤ)) :=
        fun xy => ((fun a => xy.1 (e1 (Sum.inl a)), fun b => xy.1 (e1 (Sum.inr b))),
                   (fun a => xy.2 (e2 (Sum.inl a)), fun b => xy.2 (e2 (Sum.inr b))))
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro xy hxy
        rw [Finset.mem_coe] at hxy ⊢
        have hnd := (Finset.mem_filter.mp hxy).1
        have hcond := (Finset.mem_filter.mp hxy).2
        have hxyB := (Finset.mem_filter.mp hnd).1
        have hpow := (Finset.mem_filter.mp hnd).2.1
        have hxB := (Finset.mem_product.mp hxyB).1
        have hyB := (Finset.mem_product.mp hxyB).2
        have he1_inl : ∀ a : Fin d, e1 (Sum.inl a) = ik.1 a := fun _ => rfl
        have he2_inl : ∀ a : Fin d, e2 (Sum.inl a) = ik.2 a := fun _ => rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
            (Fintype.mem_piFinset.mp hxB) _, by
              dsimp [φ]; intro a₁ a₂ h; exact hcond.2.2.1 (by simpa [he1_inl] using h)⟩
        · exact Fintype.mem_piFinset.mpr fun b => (Fintype.mem_piFinset.mp hxB) _
        · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
            (Fintype.mem_piFinset.mp hyB) _, by
              dsimp [φ]; intro a₁ a₂ h; exact hcond.2.2.2 (by simpa [he2_inl] using h)⟩
        · exact Fintype.mem_piFinset.mpr fun b => (Fintype.mem_piFinset.mp hyB) _
        · intro j
          have hsplit : ∀ (z : Fin l → ℤ) (e : Fin d ⊕ Fin (l - d) ≃ Fin l),
              powSumVec d (fun a => z (e (Sum.inl a))) j +
              powSumVec d (fun b => z (e (Sum.inr b))) j = powSumVec d z j := by
            intro z e
            unfold powSumVec
            dsimp only
            rw [← Fintype.sum_sum_type (fun s => (z (e s)) ^ (j.val + 1)),
              Fintype.sum_equiv e (fun s => (z (e s)) ^ (j.val + 1)) (fun i => (z i) ^ (j.val + 1))]
            intro _; rfl
          rw [hsplit xy.1 e1, hsplit xy.2 e2, hpow]
      · intro xy₁ _ xy₂ _ heq
        have h11 := congrArg (fun q => q.1.1) heq
        have h12 := congrArg (fun q => q.1.2) heq
        have h21 := congrArg (fun q => q.2.1) heq
        have h22 := congrArg (fun q => q.2.2) heq
        ext i
        · have hpre := e1.apply_symm_apply i
          rw [← hpre]
          cases h : e1.symm i with
          | inl a => exact congrFun h11 a
          | inr b => exact congrFun h12 b
        · have hpre := e2.apply_symm_apply i
          rw [← hpre]
          cases h : e2.symm i with
          | inl a => exact congrFun h21 a
          | inr b => exact congrFun h22 b
    · have hemp : piece ik = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro xy hxy
        have hc := (Finset.mem_filter.mp hxy).2
        exact hinj ⟨hc.1, hc.2.1⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hcard_ik : (Finset.univ : Finset ((Fin d → Fin l) × (Fin d → Fin l))).card = l ^ (2 * d) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_add, two_mul]
  calc NonDeg.card
      ≤ (Finset.univ.biUnion piece).card := Finset.card_le_card hcover
    _ ≤ ∑ ik ∈ (Finset.univ : Finset ((Fin d → Fin l) × (Fin d → Fin l))), (piece ik).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ik ∈ (Finset.univ : Finset ((Fin d → Fin l) × (Fin d → Fin l))), Sep.card :=
          Finset.sum_le_sum fun ik _ => hpiece_le ik
    _ = l ^ (2 * d) * Sep.card := by rw [Finset.sum_const, hcard_ik, smul_eq_mul]

/-- **Vandermonde Prime-Avoidance Lemma:**
Given `d^3` primes `p ∈ P₀` each exceeding `X^(1/d)`, for any two injective tuples `x, y ∈ [1, X]^d`,
at least one prime `p ∈ P₀` preserves pairwise distinctness of BOTH `x` and `y` modulo `p`. -/
theorem vandermonde_prime_avoidance {d X : ℕ} (hd : 2 ≤ d) (hX : 1 ≤ X)
    {P₀ : Finset ℕ} (hP₀_card : P₀.card = d ^ 3)
    (hP₀ : ∀ p ∈ P₀, p.Prime ∧ (X : ℝ) ^ (1 / (d : ℝ)) < (p : ℝ))
    {x y : Fin d → ℤ}
    (hxB : x ∈ Fintype.piFinset (fun _ : Fin d => intBox X)) (hx_inj : Function.Injective x)
    (hyB : y ∈ Fintype.piFinset (fun _ : Fin d => intBox X)) (hy_inj : Function.Injective y) :
    ∃ p ∈ P₀,
      (∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (x i₁ - x i₂))) ∧
      (∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (y i₁ - y i₂))) := by
  classical
  set Pairs := (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => ij.1 < ij.2)
  set Vx : ℕ := ∏ ij ∈ Pairs, (x ij.2 - x ij.1).natAbs
  set Vy : ℕ := ∏ ij ∈ Pairs, (y ij.2 - y ij.1).natAbs
  set V : ℕ := Vx * Vy
  have hVx_pos : 0 < Vx := Finset.prod_pos fun ij hij => by
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    have hne : x ij.2 ≠ x ij.1 := fun h => hlt.ne (hx_inj h.symm)
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hVy_pos : 0 < Vy := Finset.prod_pos fun ij hij => by
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    have hne : y ij.2 ≠ y ij.1 := fun h => hlt.ne (hy_inj h.symm)
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hV_pos : 0 < V := Nat.mul_pos hVx_pos hVy_pos
  have hPairs_card : 2 * Pairs.card ≤ d * d := by
    set PairsGt := (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => ij.2 < ij.1)
    have hdisj : Disjoint Pairs PairsGt := by
      rw [Finset.disjoint_left]; intro ij h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm (by assumption) (by assumption)
    have heq : Pairs.card = PairsGt.card := by
      refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
      · intro ij hij; simp only [Pairs, PairsGt, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij
      · intro ij₁ _ ij₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ij hij; refine ⟨(ij.2, ij.1), ?_, rfl⟩
        simp only [Pairs, PairsGt, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij
    have hunion : (Pairs ∪ PairsGt).card ≤ d * d := by
      calc (Pairs ∪ PairsGt).card ≤ (Finset.univ : Finset (Fin d × Fin d)).card :=
            Finset.card_le_univ _
        _ = d * d := by simp [Fintype.card_prod]
    rw [Finset.card_union_of_disjoint hdisj, ← heq] at hunion
    omega
  have hVx_le : Vx ≤ X ^ Pairs.card := by
    calc Vx ≤ ∏ _ij ∈ Pairs, X := Finset.prod_le_prod fun ij _ => by
          have h1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hxB) ij.1)
          have h2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hxB) ij.2)
          omega
      _ = X ^ Pairs.card := Finset.prod_const _
  have hVy_le : Vy ≤ X ^ Pairs.card := by
    calc Vy ≤ ∏ _ij ∈ Pairs, X := Finset.prod_le_prod fun ij _ => by
          have h1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hyB) ij.1)
          have h2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hyB) ij.2)
          omega
      _ = X ^ Pairs.card := Finset.prod_const _
  have hV_le : V ≤ X ^ (d * d) := by
    calc V = Vx * Vy := rfl
      _ ≤ X ^ Pairs.card * X ^ Pairs.card := Nat.mul_le_mul hVx_le hVy_le
      _ = X ^ (2 * Pairs.card) := by rw [← pow_add, two_mul]
      _ ≤ X ^ (d * d) := Nat.pow_le_pow_right hX hPairs_card
  -- Not every `p ∈ P₀` can divide `V`
  have hex_p : ∃ p ∈ P₀, ¬ (p ∣ V) := by
    by_contra hall
    push Not at hall
    -- Product of distinct primes in `P₀` divides `V`
    have hprod_dvd : (∏ p ∈ P₀, p) ∣ V := by
      suffices hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ V) → (∏ p ∈ s, p) ∣ V from
        hgen P₀ fun p hp => ⟨(hP₀ p hp).1, hall p hp⟩
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha' := hs a (Finset.mem_insert_self a s)
        have hs' := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha'.1 (hs p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun h => ha (h ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 hs'
    have hprod_le : ∏ p ∈ P₀, p ≤ V := Nat.le_of_dvd hV_pos hprod_dvd
    have hprod_gt : (X : ℝ) ^ (d * d) < ((∏ p ∈ P₀, p : ℕ) : ℝ) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hP₀_ne : P₀.Nonempty := Finset.card_pos.mp (by rw [hP₀_card]; positivity)
      have hstrict : ∏ _p ∈ P₀, (X : ℝ) ^ (1 / (d : ℝ)) < ∏ p ∈ P₀, (p : ℝ) := by
        -- Elementary induction for strict product inequality of positive reals
        suffices hgen : ∀ s : Finset ℕ, s.Nonempty →
            (∀ p ∈ s, (X : ℝ) ^ (1 / (d : ℝ)) < (p : ℝ)) →
            ∏ _p ∈ s, (X : ℝ) ^ (1 / (d : ℝ)) < ∏ p ∈ s, (p : ℝ) from
          hgen P₀ hP₀_ne fun p hp => (hP₀ p hp).2
        intro s
        induction s using Finset.induction with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert a s ha ih =>
          intro _ hs
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_lt := hs a (Finset.mem_insert_self a s)
          have hbase_pos : 0 < (X : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hX_pos _
          by_cases hse : s.Nonempty
          · have hs_lt := ih hse fun p hp => hs p (Finset.mem_insert_of_mem hp)
            have hs_pos : 0 < ∏ _p ∈ s, (X : ℝ) ^ (1 / (d : ℝ)) :=
              Finset.prod_pos fun _ _ => hbase_pos
            exact mul_lt_mul'' ha_lt hs_lt hbase_pos.le hs_pos.le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
            simpa using ha_lt
      have hlhs : ∏ _p ∈ P₀, (X : ℝ) ^ (1 / (d : ℝ)) = (X : ℝ) ^ (d * d) := by
        rw [Finset.prod_const, hP₀_card, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
          ← Real.rpow_natCast]
        congr 1
        push_cast; field_simp [hd_pos.ne']
      rw [← hlhs]
      simpa only [Nat.cast_prod] using hstrict
    have hV_leR : (V : ℝ) ≤ (X : ℝ) ^ (d * d) := by exact_mod_cast hV_le
    have hprod_leR : ((∏ p ∈ P₀, p : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast hprod_le
    linarith
  obtain ⟨p, hp_mem, hp_ndvd⟩ := hex_p
  refine ⟨p, hp_mem, ?_, ?_⟩
  · intro i₁ i₂ hne hdvd
    apply hp_ndvd
    have hdvd_nat : p ∣ (x i₂ - x i₁).natAbs := by
      have : (p : ℤ) ∣ (x i₂ - x i₁) := by
        rw [show x i₂ - x i₁ = -(x i₁ - x i₂) by ring]; exact dvd_neg.mpr hdvd
      exact Int.natCast_dvd.mp this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (i₁, i₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact dvd_mul_of_dvd_left
        (hdvd_nat.trans (Finset.dvd_prod_of_mem (fun ij : Fin d × Fin d => (x ij.2 - x ij.1).natAbs) hmem)) Vy
    · have hmem : (i₂, i₁) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hdvd_nat' : p ∣ (x i₁ - x i₂).natAbs := Int.natCast_dvd.mp hdvd
      exact dvd_mul_of_dvd_left
        (hdvd_nat'.trans (Finset.dvd_prod_of_mem (fun ij : Fin d × Fin d => (x ij.2 - x ij.1).natAbs) hmem)) Vy
  · intro i₁ i₂ hne hdvd
    apply hp_ndvd
    have hdvd_nat : p ∣ (y i₂ - y i₁).natAbs := by
      have : (p : ℤ) ∣ (y i₂ - y i₁) := by
        rw [show y i₂ - y i₁ = -(y i₁ - y i₂) by ring]; exact dvd_neg.mpr hdvd
      exact Int.natCast_dvd.mp this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (i₁, i₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact dvd_mul_of_dvd_right
        (hdvd_nat.trans (Finset.dvd_prod_of_mem (fun ij : Fin d × Fin d => (y ij.2 - y ij.1).natAbs) hmem)) Vx
    · have hmem : (i₂, i₁) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hdvd_nat' : p ∣ (y i₁ - y i₂).natAbs := Int.natCast_dvd.mp hdvd
      exact dvd_mul_of_dvd_right
        (hdvd_nat'.trans (Finset.dvd_prod_of_mem (fun ij : Fin d × Fin d => (y ij.2 - y ij.1).natAbs) hmem)) Vx

/-- Split Parseval identity for `(W ×ˢ A^m) ×ˢ (W ×ˢ A^m)` with fixed leading `d`-tuple set `W`
and single-variable set `A ⊆ [1, X]`. -/
private theorem card_split_powSum_eq_via_expSum {d m Q : ℕ} (hQ : 1 ≤ Q)
    (W : Finset (Fin d → ℤ)) (A : Finset ℤ)
    (hbound : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z₁ ∈ Fintype.piFinset (fun _ : Fin m => A),
      ∀ z₂ ∈ Fintype.piFinset (fun _ : Fin m => A), ∀ j : Fin d,
        |(powSumVec d w₁ j + powSumVec d z₁ j) - (powSumVec d w₂ j + powSumVec d z₂ j)| < (Q : ℤ)) :
    let Bm := Fintype.piFinset (fun _ : Fin m => A)
    let gW : (Fin d → Fin Q) → ℂ := finExpSum d Q W
    let fA : (Fin d → Fin Q) → ℂ := fun a =>
      ∑ z ∈ A, eC (((∑ j : Fin d, ((a j).val : ℤ) * z ^ (j.val + 1) : ℤ) : ℝ) / (Q : ℝ))
    ((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) =
      (1 / (Q : ℝ) ^ d) * ∑ a : Fin d → Fin Q, ‖gW a‖ ^ 2 * ‖fA a‖ ^ (2 * m) := by
  intro Bm gW fA
  have hQ_pos : (0 : ℝ) < (Q : ℝ) ^ d := by
    have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    positivity
  -- Product expansion: `finExpSum d Q Bm a = (fA a)^m`
  have hf_pow : ∀ a : Fin d → Fin Q, finExpSum d Q Bm a = (fA a) ^ m := by
    intro a
    unfold finExpSum
    let g : ℤ → ℂ := fun t => eC (((∑ j : Fin d, ((a j).val : ℤ) * t ^ (j.val + 1) : ℤ) : ℝ) / (Q : ℝ))
    have hterm : ∀ z : Fin m → ℤ,
        eC (((∑ j : Fin d, ((a j).val : ℤ) * powSumVec d z j : ℤ) : ℝ) / (Q : ℝ)) =
        ∏ i : Fin m, g (z i) := by
      intro z
      dsimp only [g]
      rw [← eC_sum]
      congr 1
      rw [← Finset.sum_div]
      congr 1
      rw [← Int.cast_sum]
      congr 1
      unfold powSumVec
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    have hsum_eq : ∑ z ∈ Bm, ∏ i : Fin m, g (z i) = ∑ x : Fin m → A, ∏ i : Fin m, g (x i).val := by
      symm
      refine Finset.sum_bij (fun (x : Fin m → A) _ => fun i => (x i).val) ?_ ?_ ?_ ?_
      · intro x _; exact Fintype.mem_piFinset.mpr fun i => (x i).property
      · intro x₁ _ x₂ _ h; funext i; exact Subtype.ext (congrFun h i)
      · intro z hz
        refine ⟨fun i => ⟨z i, (Fintype.mem_piFinset.mp hz) i⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin m) (x : A) => g x.val)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort A g]
  -- Now sum over `a : Fin d → Fin Q`
  have hC : ∑ a : Fin d → Fin Q,
        (gW a * (fA a) ^ m) * starRingEnd ℂ (gW a * (fA a) ^ m) =
      (Q : ℂ) ^ d *
        ((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
          ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℂ) := by
    have hprod_sum : ∀ a : Fin d → Fin Q,
        gW a * (fA a) ^ m =
        ∑ p ∈ W ×ˢ Bm, eC (((∑ j : Fin d, ((a j).val : ℤ) *
          (powSumVec d p.1 j + powSumVec d p.2 j) : ℤ) : ℝ) / (Q : ℝ)) := by
      intro a
      rw [← hf_pow a]
      unfold gW finExpSum
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [← eC_add]
      congr 1; push_cast; rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    have hexp : ∀ a : Fin d → Fin Q,
        (gW a * (fA a) ^ m) * starRingEnd ℂ (gW a * (fA a) ^ m) =
        ∑ q ∈ (W ×ˢ Bm) ×ˢ (W ×ˢ Bm),
          eC (((∑ j : Fin d, ((a j).val : ℤ) *
            ((powSumVec d q.1.1 j + powSumVec d q.1.2 j) -
             (powSumVec d q.2.1 j + powSumVec d q.2.2 j)) : ℤ) : ℝ) / (Q : ℝ)) := by
      intro a
      rw [hprod_sum a, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro q _
      rw [← eC_sub]
      congr 1; push_cast; rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ q ∈ (W ×ˢ Bm) ×ˢ (W ×ˢ Bm),
        ∑ a : Fin d → Fin Q,
          eC (((∑ j : Fin d, ((a j).val : ℤ) *
            ((powSumVec d q.1.1 j + powSumVec d q.1.2 j) -
             (powSumVec d q.2.1 j + powSumVec d q.2.2 j)) : ℤ) : ℝ) / (Q : ℝ)) =
        if ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j then (Q : ℂ) ^ d else 0 := by
      intro q hq
      rw [sum_eC_vec_div_eq hQ]
      have hq1 := Finset.mem_product.mp (Finset.mem_product.mp hq).1
      have hq2 := Finset.mem_product.mp (Finset.mem_product.mp hq).2
      have hiff : (∀ j : Fin d, (Q : ℤ) ∣ ((powSumVec d q.1.1 j + powSumVec d q.1.2 j) -
            (powSumVec d q.2.1 j + powSumVec d q.2.2 j))) ↔
          (∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j) := by
        constructor
        · intro hdvd j
          have hb := hbound q.1.1 hq1.1 q.2.1 hq2.1 q.1.2 hq1.2 q.2.2 hq2.2 j
          rcases hdvd j with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            have h1 : 1 ≤ |k| := Int.one_le_abs hne
            have hQ0 : (0 : ℤ) ≤ (Q : ℤ) := by omega
            have h2 : (Q : ℤ) ≤ |(Q : ℤ) * k| := by rw [abs_mul, abs_of_nonneg hQ0]; nlinarith
            rw [← hk] at h2; omega
          rw [hk0, mul_zero] at hk; omega
        · intro heq j; rw [heq j, sub_self]; exact dvd_zero _
      simp only [hiff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hlhs_re : ∀ a : Fin d → Fin Q,
      ((gW a * (fA a) ^ m) * starRingEnd ℂ (gW a * (fA a) ^ m)).re =
      ‖gW a‖ ^ 2 * ‖fA a‖ ^ (2 * m) := by
    intro a
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, norm_mul, norm_pow, mul_pow,
      ← pow_mul, mul_comm m 2]
  simp_rw [hlhs_re] at hre
  have hrhs_re : ((Q : ℂ) ^ d *
      ((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℂ)).re =
      (Q : ℝ) ^ d *
      ((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) := by
    rw [show (Q : ℂ) ^ d = (((Q : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl,
      show (((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
          ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℂ)) =
        ((((((W ×ˢ Bm) ×ˢ (W ×ˢ Bm)).filter (fun q =>
          ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs_re] at hre
  rw [hre]
  field_simp [hQ_pos.ne']

/-- **Single-Prime Congruencing Bound:**
For prime `p > d`, `X < p^d`, `d + 1 ≤ l`, the number of solutions with leading `d`-tuples distinct
modulo `p` satisfies `I_p ≤ p^{2(l-d)} · X^d · d! · p^{d(d-1)/2} · J_{l-d, d}(⌈X/p⌉)`. -/
theorem vinogradov_congruencing_prime_bound {d l X p : ℕ}
    (hd : 2 ≤ d) (hdl : d + 1 ≤ l) (hX : 1 ≤ X) (hp : p.Prime) (hdp : d < p) (hXp : X < p ^ d) :
    let Wp := (Fintype.piFinset (fun _ : Fin d => intBox X)).filter
      (fun w => ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (w i₁ - w i₂)))
    let B2 := Fintype.piFinset (fun _ : Fin (l - d) => intBox X)
    let X' := (X - 1) / p + 1
    ((((Wp ×ˢ B2) ×ˢ (Wp ×ˢ B2)).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) ≤
      (p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
        (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d X' : ℝ) := by
  classical
  intro Wp B2 X'
  set m := l - d
  have hm1 : 1 ≤ m := by omega
  set Q := l * X ^ d + 1
  have hQ1 : 1 ≤ Q := by omega
  have hbound : ∀ (A : Finset ℤ), A ⊆ intBox X →
      ∀ w₁ ∈ Wp, ∀ w₂ ∈ Wp, ∀ z₁ ∈ Fintype.piFinset (fun _ : Fin m => A),
      ∀ z₂ ∈ Fintype.piFinset (fun _ : Fin m => A), ∀ j : Fin d,
        |(powSumVec d w₁ j + powSumVec d z₁ j) - (powSumVec d w₂ j + powSumVec d z₂ j)| < (Q : ℤ) := by
    intro A hA w₁ hw₁ w₂ hw₂ z₁ hz₁ z₂ hz₂ j
    have hpow_bd : ∀ {k : ℕ} (v : Fin k → ℤ), (∀ i, v i ∈ intBox X) →
        0 ≤ powSumVec d v j ∧ powSumVec d v j ≤ (k : ℤ) * (X : ℤ) ^ d := by
      intro k v hv
      unfold powSumVec
      constructor
      · exact Finset.sum_nonneg fun i _ => pow_nonneg (by have := (Finset.mem_Icc.mp (hv i)).1; omega) _
      · calc ∑ i : Fin k, (v i) ^ (j.val + 1)
            ≤ ∑ _i : Fin k, (X : ℤ) ^ d := Finset.sum_le_sum fun i _ => by
              have hvi := Finset.mem_Icc.mp (hv i)
              have h1 : (v i) ^ (j.val + 1) ≤ (X : ℤ) ^ (j.val + 1) :=
                pow_le_pow_left₀ (by omega) hvi.2 _
              have h2 : (X : ℤ) ^ (j.val + 1) ≤ (X : ℤ) ^ d :=
                pow_le_pow_right₀ (by exact_mod_cast hX) (by omega)
              exact h1.trans h2
          _ = (k : ℤ) * (X : ℤ) ^ d := by simp
    have hw₁' := hpow_bd w₁ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw₁).1)
    have hw₂' := hpow_bd w₂ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw₂).1)
    have hz₁' := hpow_bd z₁ fun i => hA ((Fintype.mem_piFinset.mp hz₁) i)
    have hz₂' := hpow_bd z₂ fun i => hA ((Fintype.mem_piFinset.mp hz₂) i)
    have hdm : (d : ℤ) + (m : ℤ) = (l : ℤ) := by exact_mod_cast (show d + m = l by omega)
    have hQeq : (Q : ℤ) = (l : ℤ) * (X : ℤ) ^ d + 1 := by simp [Q]
    rw [abs_lt]; constructor <;> nlinarith
  -- Step 1: Parseval + residue-class Hölder reduction
  have hP1 := card_split_powSum_eq_via_expSum hQ1 Wp (intBox X) (hbound (intBox X) subset_rfl)
  rw [hP1]
  let Cu : ℤ → Finset ℤ := fun u => (intBox X).filter (fun z => (p : ℤ) ∣ (z - u))
  let fA : Finset ℤ → (Fin d → Fin Q) → ℂ := fun A a =>
    ∑ z ∈ A, eC (((∑ j : Fin d, ((a j).val : ℤ) * z ^ (j.val + 1) : ℤ) : ℝ) / (Q : ℝ))
  have hpart_box : ∀ a : Fin d → Fin Q,
      fA (intBox X) a = ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ), fA (Cu u) a := by
    intro a
    dsimp [fA]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Cu, Finset.mem_filter]
      constructor
      · intro hz
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        refine ⟨(z - 1) % (p : ℤ) + 1, ?_, hz, ?_⟩
        · have h1 := Int.emod_nonneg (z - 1) hp_pos.ne'
          have h2 := Int.emod_lt_of_pos (z - 1) hp_pos
          omega
        · have hdiv := Int.emod_add_mul_ediv (z - 1) (p : ℤ)
          refine ⟨(z - 1) / (p : ℤ), by linarith⟩
      · rintro ⟨_, _, hz, _⟩; exact hz
    · intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      have hd1 := (Finset.mem_filter.mp h1).2
      have hd2 := (Finset.mem_filter.mp h2).2
      have hdiff : (p : ℤ) ∣ (u₂ - u₁) := by
        have : u₂ - u₁ = (z - u₁) - (z - u₂) := by ring
        rw [this]; exact dvd_sub hd1 hd2
      have hu1' := Finset.mem_Icc.mp hu₁
      have hu2' := Finset.mem_Icc.mp hu₂
      rcases hdiff with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hkn
        have h1' : 1 ≤ |k| := Int.one_le_abs hkn
        have hp0 : (0 : ℤ) ≤ (p : ℤ) := by omega
        have h2' : (p : ℤ) ≤ |(p : ℤ) * k| := by rw [abs_mul, abs_of_nonneg hp0]; nlinarith
        rw [← hk] at h2'
        have hlt : |u₂ - u₁| < (p : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hk0, mul_zero] at hk
      exact hne (by omega)
  have hholder : ∀ a : Fin d → Fin Q,
      ‖fA (intBox X) a‖ ^ (2 * m) ≤
        (p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ), ‖fA (Cu u) a‖ ^ (2 * m) := by
    intro a
    rw [hpart_box a]
    have h := norm_sum_pow_le (Finset.Icc (1 : ℤ) (p : ℤ)) (fun u => fA (Cu u) a) (by omega : 1 ≤ 2 * m)
    have hcard : ((Finset.Icc (1 : ℤ) (p : ℤ)).card : ℝ) = (p : ℝ) := by
      rw [Int.card_Icc]; exact_mod_cast (by omega : ((p : ℤ) + 1 - 1).toNat = p)
    rwa [hcard] at h
  have hQ_pos : (0 : ℝ) < (Q : ℝ) ^ d := by
    have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    positivity
  have hstep1 :
      (1 / (Q : ℝ) ^ d) * ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 * ‖fA (intBox X) a‖ ^ (2 * m) ≤
      (p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
        ((((Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u)) ×ˢ
           (Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u))).filter (fun q =>
          ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
            powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) := by
    calc (1 / (Q : ℝ) ^ d) *
          ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 * ‖fA (intBox X) a‖ ^ (2 * m)
        ≤ (1 / (Q : ℝ) ^ d) *
          ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 *
            ((p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ), ‖fA (Cu u) a‖ ^ (2 * m)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (hholder a) (sq_nonneg _)) (by positivity)
      _ = (p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
            ((1 / (Q : ℝ) ^ d) *
              ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 * ‖fA (Cu u) a‖ ^ (2 * m)) := by
              have hswap : ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 *
                  ((p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ), ‖fA (Cu u) a‖ ^ (2 * m)) =
                  (p : ℝ) ^ (2 * m - 1) * ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
                    ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 * ‖fA (Cu u) a‖ ^ (2 * m) := by
                simp_rw [← mul_assoc, mul_comm (‖finExpSum d Q Wp _‖ ^ 2) ((p : ℝ) ^ (2 * m - 1)),
                  mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
                rw [Finset.sum_comm]
              rw [hswap, ← Finset.mul_sum]; ring
      _ = _ := by
              congr 1; apply Finset.sum_congr rfl; intro u _
              exact (card_split_powSum_eq_via_expSum hQ1 Wp (Cu u)
                (hbound (Cu u) (Finset.filter_subset _ _))).symm
  -- Step 2: For each fixed `u ∈ [1, p]`, bound the single-class count via `congruence_lift_card_le`
  -- and `shifted_powSum_card_le_interval`
  have hsingle_u : ∀ u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
      (((Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u)) ×ˢ
        (Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u))).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card ≤
      X ^ d * (d.factorial * p ^ (d * (d - 1) / 2)) * vinogradovJ m d X' := by
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    set Bu := Fintype.piFinset (fun _ : Fin m => Cu u)
    set Su := ((Wp ×ˢ Bu) ×ˢ (Wp ×ˢ Bu)).filter (fun q =>
      ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
        powSumVec d q.2.1 j + powSumVec d q.2.2 j)
    -- Partition `Su` by `(y₁, x₁) ∈ Wp ×ˢ Wp`
    let goodX1 : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun y₁ =>
      Wp.filter (fun x₁ => ∀ j : Fin d,
        ((p ^ (j.val + 1) : ℕ) : ℤ) ∣
          (powSumVec d (fun i => x₁ i - u) j - powSumVec d (fun i => y₁ i - u) j))
    have hshift_eq : ∀ q ∈ Su, ∀ j : Fin d,
        powSumVec d (fun i => q.1.1 i - u) j + powSumVec d (fun i => q.1.2 i - u) j =
        powSumVec d (fun i => q.2.1 i - u) j + powSumVec d (fun i => q.2.2 i - u) j := by
      intro q hq j
      have hpow := (Finset.mem_filter.mp hq).2
      -- Apply `powSumVec_shift_eq` via `Fin.append` (or directly via `add_pow`!)
      have hexp : ∀ (w : Fin d → ℤ) (z : Fin m → ℤ),
          powSumVec d (fun i => w i - u) j + powSumVec d (fun i => z i - u) j =
          ∑ r ∈ Finset.range (j.val + 2),
            (Nat.choose (j.val + 1) r : ℤ) * (-u) ^ (j.val + 1 - r) *
              (∑ i : Fin d, (w i) ^ r + ∑ i : Fin m, (z i) ^ r) := by
        intro w z
        have h1 : ∀ {k : ℕ} (v : Fin k → ℤ),
            powSumVec d (fun i => v i - u) j =
            ∑ r ∈ Finset.range (j.val + 2),
              (Nat.choose (j.val + 1) r : ℤ) * (-u) ^ (j.val + 1 - r) * ∑ i : Fin k, (v i) ^ r := by
          intro k v
          unfold powSumVec
          have hi : ∀ i : Fin k, (v i - u) ^ (j.val + 1) =
              ∑ r ∈ Finset.range (j.val + 2),
                (Nat.choose (j.val + 1) r : ℤ) * (-u) ^ (j.val + 1 - r) * (v i) ^ r := by
            intro i; rw [sub_eq_add_neg, add_pow]
            apply Finset.sum_congr rfl; intro r _; ring
          simp_rw [hi]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
        rw [h1 w, h1 z, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hexp q.1.1 q.1.2, hexp q.2.1 q.2.2]
      apply Finset.sum_congr rfl
      intro r hr
      have hr_le : r ≤ j.val + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      cases r with
      | zero => simp
      | succ r' =>
        have hm' := hpow ⟨r', by omega⟩
        unfold powSumVec at hm'
        rw [hm']
    have hcover_Su : Su ⊆ Wp.biUnion (fun y₁ => (goodX1 y₁).biUnion (fun x₁ =>
        Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁))) := by
      intro q hq
      have hqP := (Finset.mem_filter.mp hq).1
      have hx₁ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).1).1
      have hx₂ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).1).2
      have hy₁ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).2).1
      have hy₂ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).2).2
      refine Finset.mem_biUnion.mpr ⟨q.2.1, hy₁, Finset.mem_biUnion.mpr ⟨q.1.1, ?_,
        Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩⟩⟩
      refine Finset.mem_filter.mpr ⟨hx₁, fun j => ?_⟩
      have hsh := hshift_eq q hq j
      have hdvd_z : ∀ z ∈ Bu, ((p ^ (j.val + 1) : ℕ) : ℤ) ∣ powSumVec d (fun i => z i - u) j := by
        intro z hz
        unfold powSumVec
        refine Finset.dvd_sum fun i _ => ?_
        have hzi := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hz) i)).2
        rw [Nat.cast_pow]
        exact pow_dvd_pow_of_dvd hzi (j.val + 1)
      have hdiff_eq : powSumVec d (fun i => q.1.1 i - u) j - powSumVec d (fun i => q.2.1 i - u) j =
          powSumVec d (fun i => q.2.2 i - u) j - powSumVec d (fun i => q.1.2 i - u) j := by omega
      rw [hdiff_eq]
      exact dvd_sub (hdvd_z q.2.2 hy₂) (hdvd_z q.1.2 hx₂)
    have hfiber_le : ∀ y₁ ∈ Wp, ∀ x₁ ∈ goodX1 y₁,
        (Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁)).card ≤ vinogradovJ m d X' := by
      intro y₁ _ x₁ _
      let hvec : Fin d → ℤ := fun j =>
        (powSumVec d (fun i => y₁ i - u) j - powSumVec d (fun i => x₁ i - u) j) /
          ((p ^ (j.val + 1) : ℕ) : ℤ)
      set I0 := Finset.Icc (0 : ℤ) (0 + (X' : ℤ) - 1)
      set Target := (Fintype.piFinset (fun _ : Fin m => I0) ×ˢ
          Fintype.piFinset (fun _ : Fin m => I0)).filter
        (fun wz => ∀ j : Fin d, powSumVec d wz.1 j - powSumVec d wz.2 j = hvec j)
      have hcard_inj : (Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁)).card ≤ Target.card := by
        let φ : ((Fin d → ℤ) × (Fin m → ℤ)) × ((Fin d → ℤ) × (Fin m → ℤ)) →
            (Fin m → ℤ) × (Fin m → ℤ) :=
          fun q => (fun i => (q.1.2 i - u) / (p : ℤ), fun i => (q.2.2 i - u) / (p : ℤ))
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro q hq
          rw [Finset.mem_coe] at hq ⊢
          have hqS := (Finset.mem_filter.mp hq).1
          have hqeq := (Finset.mem_filter.mp hq).2
          have hqP := (Finset.mem_filter.mp hqS).1
          have hx₂ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).1).2
          have hy₂ := (Finset.mem_product.mp (Finset.mem_product.mp hqP).2).2
          have hmemI0 : ∀ z ∈ Bu, ∀ i : Fin m, (z i - u) / (p : ℤ) ∈ I0 := by
            intro z hz i
            have hzi := Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hz) i)
            have hbox := Finset.mem_Icc.mp hzi.1
            have hdvd := hzi.2
            have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            have hmul := Int.mul_ediv_cancel' hdvd
            set qz := (z i - u) / (p : ℤ)
            have hqz0 : 0 ≤ qz := by
              by_contra hlt
              have hle : qz ≤ -1 := by omega
              have : (p : ℤ) * qz ≤ -(p : ℤ) := by nlinarith
              omega
            have hqz_hi : qz ≤ ((X - 1) / p : ℕ) := by
              have h1 : (p : ℤ) * qz ≤ (X : ℤ) - 1 := by omega
              have h2 : p * qz.toNat ≤ X - 1 := by
                have h3 : ((p * qz.toNat : ℕ) : ℤ) ≤ ((X - 1 : ℕ) : ℤ) := by
                  push_cast; rw [Int.toNat_of_nonneg hqz0]; omega
                exact_mod_cast h3
              have h4 : qz.toNat ≤ (X - 1) / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
              have h5 : ((qz.toNat : ℕ) : ℤ) ≤ (((X - 1) / p : ℕ) : ℤ) := by exact_mod_cast h4
              rwa [Int.toNat_of_nonneg hqz0] at h5
            simp only [I0, Finset.mem_Icc, X']; push_cast; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mpr (hmemI0 q.1.2 hx₂),
             Fintype.mem_piFinset.mpr (hmemI0 q.2.2 hy₂)⟩, fun j => ?_⟩
          have hsh := hshift_eq q hqS j
          rw [hqeq.1, hqeq.2] at hsh
          have hfact_p : ∀ z ∈ Bu,
              powSumVec d (fun i => z i - u) j =
              ((p ^ (j.val + 1) : ℕ) : ℤ) * powSumVec d (fun i => (z i - u) / (p : ℤ)) j := by
            intro z hz
            unfold powSumVec
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            have hdvd := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hz) i)).2
            rw [Nat.cast_pow, ← mul_pow, Int.mul_ediv_cancel' hdvd]
          rw [hfact_p q.1.2 hx₂, hfact_p q.2.2 hy₂] at hsh
          have hpj_ne : ((p ^ (j.val + 1) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast (pow_pos hp.pos _).ne'
          have hmul_eq : ((p ^ (j.val + 1) : ℕ) : ℤ) *
              (powSumVec d (fun i => (q.1.2 i - u) / (p : ℤ)) j -
               powSumVec d (fun i => (q.2.2 i - u) / (p : ℤ)) j) =
              powSumVec d (fun i => y₁ i - u) j - powSumVec d (fun i => x₁ i - u) j := by
            linarith
          dsimp only [φ, hvec]
          rw [← hmul_eq, Nat.cast_pow, Int.mul_ediv_cancel_left _ (by exact_mod_cast (pow_pos hp.pos _).ne')]
        · intro q₁ hq₁ q₂ hq₂ heq
          rw [Finset.mem_coe] at hq₁ hq₂
          have h1S := (Finset.mem_filter.mp hq₁).1
          have h1eq := (Finset.mem_filter.mp hq₁).2
          have h2S := (Finset.mem_filter.mp hq₂).1
          have h2eq := (Finset.mem_filter.mp hq₂).2
          have h1P := (Finset.mem_filter.mp h1S).1
          have h2P := (Finset.mem_filter.mp h2S).1
          have h1x₂ := (Finset.mem_product.mp (Finset.mem_product.mp h1P).1).2
          have h1y₂ := (Finset.mem_product.mp (Finset.mem_product.mp h1P).2).2
          have h2x₂ := (Finset.mem_product.mp (Finset.mem_product.mp h2P).1).2
          have h2y₂ := (Finset.mem_product.mp (Finset.mem_product.mp h2P).2).2
          have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          have hrecover : ∀ (a b : ℤ), (p : ℤ) ∣ (a - u) → (p : ℤ) ∣ (b - u) →
              (a - u) / (p : ℤ) = (b - u) / (p : ℤ) → a = b := by
            intro a b ha hb hdiv
            have h1 := Int.mul_ediv_cancel' ha
            have h2 := Int.mul_ediv_cancel' hb
            rw [hdiv] at h1; omega
          ext i
          · exact congrFun (h1eq.2.trans h2eq.2.symm) i
          · exact hrecover _ _
              (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h1x₂) i)).2
              (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h2x₂) i)).2
              (congrFun hfst i)
          · exact congrFun (h1eq.1.trans h2eq.1.symm) i
          · exact hrecover _ _
              (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h1y₂) i)).2
              (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp h2y₂) i)).2
              (congrFun hsnd i)
      exact hcard_inj.trans (shifted_powSum_card_le_interval d m X' 0 hvec)
    have hgoodX1_le : ∀ y₁ : Fin d → ℤ, (goodX1 y₁).card ≤ d.factorial * p ^ (d * (d - 1) / 2) := by
      intro y₁
      have hfilt_eq : goodX1 y₁ = (Fintype.piFinset (fun _ : Fin d => intBox X)).filter (fun w =>
          (∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (w i₁ - w i₂))) ∧
          ∀ j : Fin d, ((p ^ (j.val + 1) : ℕ) : ℤ) ∣
            (powSumVec d (fun i => w i - u) j - powSumVec d (fun i => y₁ i - u) j)) := by
        ext w; simp [goodX1, Wp, and_assoc]
      rw [hfilt_eq]
      exact congruence_lift_card_le hp (by omega) hdp hXp u (powSumVec d (fun i => y₁ i - u))
    have hWp_le : Wp.card ≤ X ^ d := by
      calc Wp.card ≤ (Fintype.piFinset (fun _ : Fin d => intBox X)).card := Finset.card_filter_le _ _
        _ = X ^ d := by
          rw [Fintype.card_piFinset]
          simp only [intBox, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
    calc Su.card
        ≤ (Wp.biUnion (fun y₁ => (goodX1 y₁).biUnion (fun x₁ =>
            Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁)))).card := Finset.card_le_card hcover_Su
      _ ≤ ∑ y₁ ∈ Wp, ((goodX1 y₁).biUnion (fun x₁ =>
            Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁))).card := Finset.card_biUnion_le
      _ ≤ ∑ y₁ ∈ Wp, ∑ x₁ ∈ goodX1 y₁, (Su.filter (fun q => q.2.1 = y₁ ∧ q.1.1 = x₁)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ y₁ ∈ Wp, ∑ _x₁ ∈ goodX1 y₁, vinogradovJ m d X' :=
            Finset.sum_le_sum fun y₁ hy₁ => Finset.sum_le_sum fun x₁ hx₁ => hfiber_le y₁ hy₁ x₁ hx₁
      _ = ∑ y₁ ∈ Wp, (goodX1 y₁).card * vinogradovJ m d X' := by
            apply Finset.sum_congr rfl; intro y₁ _; rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _y₁ ∈ Wp, (d.factorial * p ^ (d * (d - 1) / 2)) * vinogradovJ m d X' :=
            Finset.sum_le_sum fun y₁ _ => Nat.mul_le_mul_right _ (hgoodX1_le y₁)
      _ = Wp.card * ((d.factorial * p ^ (d * (d - 1) / 2)) * vinogradovJ m d X') := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ X ^ d * ((d.factorial * p ^ (d * (d - 1) / 2)) * vinogradovJ m d X') :=
            Nat.mul_le_mul_right _ hWp_le
      _ = X ^ d * (d.factorial * p ^ (d * (d - 1) / 2)) * vinogradovJ m d X' := by ring
  -- Combine Step 1 and Step 2
  have hsum_u : ∑ u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
      ((((Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u)) ×ˢ
         (Wp ×ˢ Fintype.piFinset (fun _ : Fin m => Cu u))).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)).card : ℝ) ≤
      (p : ℝ) * ((X : ℝ) ^ d * ((d.factorial : ℝ) * (p : ℝ) ^ (d * (d - 1) / 2)) *
        (vinogradovJ m d X' : ℝ)) := by
    calc _ ≤ ∑ _u ∈ Finset.Icc (1 : ℤ) (p : ℤ),
          ((X : ℝ) ^ d * ((d.factorial : ℝ) * (p : ℝ) ^ (d * (d - 1) / 2)) *
            (vinogradovJ m d X' : ℝ)) := Finset.sum_le_sum fun u hu => by exact_mod_cast hsingle_u u hu
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          have : (((p : ℤ) + 1 - 1).toNat : ℝ) = (p : ℝ) := by exact_mod_cast (by omega : ((p : ℤ) + 1 - 1).toNat = p)
          rw [this]
  calc (1 / (Q : ℝ) ^ d) *
        ∑ a : Fin d → Fin Q, ‖finExpSum d Q Wp a‖ ^ 2 * ‖fA (intBox X) a‖ ^ (2 * m)
      ≤ (p : ℝ) ^ (2 * m - 1) * ((p : ℝ) *
          ((X : ℝ) ^ d * ((d.factorial : ℝ) * (p : ℝ) ^ (d * (d - 1) / 2)) *
            (vinogradovJ m d X' : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hsum_u (by positivity))
    _ = (p : ℝ) ^ (2 * m) * (X : ℝ) ^ d * (d.factorial : ℝ) *
          (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ m d X' : ℝ) := by
        have hpm : (p : ℝ) ^ (2 * m - 1) * (p : ℝ) = (p : ℝ) ^ (2 * m) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        linear_combination
          ((X : ℝ) ^ d * (d.factorial : ℝ) * (p : ℝ) ^ (d * (d - 1) / 2) *
            (vinogradovJ m d X' : ℝ)) * hpm

/-- Normalized Vinogradov mean value `jNorm d l X = J_{l,d}(X) / X^{2l - D}`, where
`D = d(d+1)/2`. -/
noncomputable def jNorm (d l X : ℕ) : ℝ :=
  (vinogradovJ l d X : ℝ) / (X : ℝ) ^ (2 * l - d * (d + 1) / 2)

theorem jNorm_nonneg (d l X : ℕ) : 0 ≤ jNorm d l X := by
  unfold jNorm; positivity

theorem jNorm_le_pow {d l X : ℕ} (hX : 1 ≤ X) (hl : d * (d + 1) / 2 ≤ 2 * l) :
    jNorm d l X ≤ (X : ℝ) ^ (d * (d + 1) / 2) := by
  unfold jNorm
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  rw [div_le_iff₀ (pow_pos hXpos _), ← pow_add, Nat.add_sub_of_le hl]
  exact_mod_cast vinogradovJ_le l d X

/-- Combinatorial prefactor bound for one congruencing step. -/
private theorem jNorm_comb_factor_le {R d l : ℕ} (hR : 1 ≤ R) (hd : 2 ≤ d)
    (hl_hi : l ≤ (R + 12) * d ^ 2) :
    (l : ℝ) ^ (2 * d) * ((d ^ 3 : ℕ) : ℝ) * (d.factorial : ℝ) *
      (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) := by
  have h2d_ge4 : (4 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * d by omega)
  have hR12 : R + 12 ≤ 4 ^ (R + 2) := by
    clear * - hR
    induction R, hR using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have : 4 ^ (k + 1 + 2) = 4 * 4 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
      omega
  have hl_bd : (l : ℝ) ^ (2 * d) ≤ ((2 * d : ℕ) : ℝ) ^ ((R + 4) * d ^ 2) := by
    have hN : l ^ (2 * d) ≤ (2 * d) ^ ((R + 4) * d ^ 2) := by
      calc l ^ (2 * d) ≤ ((R + 12) * d ^ 2) ^ (2 * d) := Nat.pow_le_pow_left hl_hi _
        _ = (R + 12) ^ (2 * d) * (d ^ 2) ^ (2 * d) := mul_pow _ _ _
        _ ≤ (4 ^ (R + 2)) ^ (2 * d) * (2 * d) ^ (4 * d) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_left hR12 _) ?_
            rw [← pow_mul, show 2 * (2 * d) = 4 * d by ring]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * d) ^ ((R + 2) * (2 * d)) * (2 * d) ^ (4 * d) := by
            rw [← pow_mul]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 4 ≤ 2 * d) _)
        _ = (2 * d) ^ ((R + 4) * (2 * d)) := by rw [← pow_add]; congr 1; ring
        _ ≤ (2 * d) ^ ((R + 4) * d ^ 2) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by nlinarith))
    exact_mod_cast hN
  have hd3_fac : ((d ^ 3 : ℕ) : ℝ) * (d.factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d ^ 2) := by
    have hfac : d.factorial ≤ d ^ d := Nat.factorial_le_pow d
    have hN : d ^ 3 * d.factorial ≤ (2 * d) ^ (2 * d ^ 2) := by
      calc d ^ 3 * d.factorial ≤ d ^ 3 * d ^ d := Nat.mul_le_mul_left _ hfac
        _ = d ^ (3 + d) := (pow_add d 3 d).symm
        _ ≤ (2 * d) ^ (3 + d) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * d) ^ (2 * d ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact_mod_cast hN
  have h2l : (2 : ℝ) ^ (2 * l) ≤ ((2 * d : ℕ) : ℝ) ^ ((R + 12) * d ^ 2) := by
    have hN : 2 ^ (2 * l) ≤ (2 * d) ^ ((R + 12) * d ^ 2) := by
      calc 2 ^ (2 * l) = 4 ^ l := by rw [pow_mul]; norm_num
        _ ≤ (2 * d) ^ l := Nat.pow_le_pow_left (by omega) l
        _ ≤ (2 * d) ^ ((R + 12) * d ^ 2) := Nat.pow_le_pow_right (by omega) hl_hi
    exact_mod_cast hN
  have h16 : (16 : ℝ) ^ (d ^ 2) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d ^ 2) := by
    have hN : 16 ^ (d ^ 2) ≤ (2 * d) ^ (2 * d ^ 2) := by
      calc 16 ^ (d ^ 2) = 4 ^ (2 * d ^ 2) := by rw [pow_mul]; norm_num
        _ ≤ (2 * d) ^ (2 * d ^ 2) := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hN
  calc (l : ℝ) ^ (2 * d) * ((d ^ 3 : ℕ) : ℝ) * (d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2)
      = (l : ℝ) ^ (2 * d) * (((d ^ 3 : ℕ) : ℝ) * (d.factorial : ℝ)) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) := by ring
    _ ≤ ((2 * d : ℕ) : ℝ) ^ ((R + 4) * d ^ 2) * ((2 * d : ℕ) : ℝ) ^ (2 * d ^ 2) *
          ((2 * d : ℕ) : ℝ) ^ ((R + 12) * d ^ 2) * ((2 * d : ℕ) : ℝ) ^ (2 * d ^ 2) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hl_bd hd3_fac (by positivity) (by positivity))
          h2l (by positivity) (by positivity)) h16 (by positivity) (by positivity)
    _ = ((2 * d : ℕ) : ℝ) ^ ((2 * R + 20) * d ^ 2) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right (d ^ 2) (by omega))

/-- **Single Normalized Congruencing Step (R2 eq. (6)):**
For `R ≥ 1`, `d ≥ 2`, `12 d^2 ≤ l ≤ (R + 12) d^2`, and `X ≥ 1`:
either `X` is below the Chebyshev prime threshold (giving `jNorm d l X ≤ (2d)^(12 d^3)`), or there
exists `1 ≤ X' ≤ X^{1 - 1/d}` with `jNorm d l X ≤ (2d)^{(2R + 21) d^2} · (1 + jNorm d (l - d) X')`. -/
theorem jNorm_congruencing_step {R d l X : ℕ} (hR : 1 ≤ R) (hd : 2 ≤ d)
    (hl_lo : 12 * d ^ 2 ≤ l) (hl_hi : l ≤ (R + 12) * d ^ 2) (hX : 1 ≤ X) :
    jNorm d l X ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) ∨
      ∃ X' : ℕ, 1 ≤ X' ∧ (X' : ℝ) ≤ (X : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
        jNorm d l X ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) * (1 + jNorm d (l - d) X') := by
  set D := d * (d + 1) / 2
  have h2D : 2 * D = d * (d + 1) := by
    dsimp [D]
    have heven : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' heven
  have hD_le_d2 : D ≤ d ^ 2 := by nlinarith
  have hd_le_d2 : d ≤ d ^ 2 := by nlinarith
  have hd_lt_l : d + 1 ≤ l := by nlinarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h2d_ge4 : (4 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * d by omega)
  by_cases hsmall : (X : ℝ) ^ (1 / (d : ℝ)) < ((max 4096 (d ^ 6) : ℕ) : ℝ)
  · left
    have hmax_le : ((max 4096 (d ^ 6) : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ 12 := by
      have hN : max 4096 (d ^ 6) ≤ (2 * d) ^ 12 := by
        rw [max_le_iff]
        constructor
        · calc 4096 = 2 ^ 12 := by decide
            _ ≤ (2 * d) ^ 12 := Nat.pow_le_pow_left (by omega) 12
        · calc d ^ 6 ≤ d ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
            _ ≤ (2 * d) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      exact_mod_cast hN
    have hX_le : (X : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d) := by
      have h1 : (X : ℝ) ^ (1 / (d : ℝ)) ≤ ((2 * d : ℕ) : ℝ) ^ 12 := hsmall.le.trans hmax_le
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hXpos.le _) h1 d
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one, ← pow_mul] at h2
      exact h2
    calc jNorm d l X ≤ (X : ℝ) ^ D := jNorm_le_pow hX (by change D ≤ 2 * l; nlinarith)
      _ ≤ (((2 * d : ℕ) : ℝ) ^ (12 * d)) ^ D := pow_le_pow_left₀ hXpos.le hX_le D
      _ = ((2 * d : ℕ) : ℝ) ^ (12 * d * D) := by rw [← pow_mul]
      _ ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) := by
          have hdD : d * D ≤ d ^ 3 := by nlinarith
          have h12 : 12 * d * D ≤ 12 * d ^ 3 := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left 12 hdD
          exact pow_le_pow_right₀ (by linarith) h12
  · right
    push Not at hsmall
    set Y : ℕ := 2 * (Nat.floor ((X : ℝ) ^ (1 / (d : ℝ))) + 1)
    have hX1d_ge_4096 : (4096 : ℝ) ≤ (X : ℝ) ^ (1 / (d : ℝ)) :=
      (by exact_mod_cast le_max_left 4096 (d ^ 6) : (4096 : ℝ) ≤ _).trans hsmall
    have hY_ge : max 4096 (d ^ 6) ≤ Y := by
      have h1 : ((max 4096 (d ^ 6) : ℕ) : ℝ) < ((Nat.floor ((X : ℝ) ^ (1 / (d : ℝ))) + 1 : ℕ) : ℝ) := by
        calc ((max 4096 (d ^ 6) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / (d : ℝ)) := hsmall
          _ < (Nat.floor ((X : ℝ) ^ (1 / (d : ℝ))) : ℝ) + 1 := Nat.lt_floor_add_one _
          _ = ((Nat.floor ((X : ℝ) ^ (1 / (d : ℝ))) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have h2 : max 4096 (d ^ 6) ≤ Nat.floor ((X : ℝ) ^ (1 / (d : ℝ))) + 1 := by
        exact_mod_cast h1.le
      omega
    have hY_gt_2X1d : 2 * (X : ℝ) ^ (1 / (d : ℝ)) < (Y : ℝ) := by
      dsimp [Y]; push_cast; linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (d : ℝ)))]
    have hY_le_4X1d : (Y : ℝ) ≤ 4 * (X : ℝ) ^ (1 / (d : ℝ)) := by
      dsimp [Y]; push_cast
      have hfl := Nat.floor_le (Real.rpow_nonneg hXpos.le (1 / (d : ℝ)))
      linarith
    -- Pick a subset `P₀` of exactly `d^3` primes in `(Y, 4*Y]` via Chebyshev!
    have hcheb := chebyshev_enough_primes hY_ge
    obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq hcheb
    have hP₀_props : ∀ p ∈ P₀, p.Prime ∧ d < p ∧ X < p ^ d ∧
        2 * (X : ℝ) ^ (1 / (d : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ 16 * (X : ℝ) ^ (1 / (d : ℝ)) := by
      intro p hp
      have hm := Finset.mem_filter.mp (hP₀_sub hp)
      have hIoc := Finset.mem_Ioc.mp hm.1
      have hp_prime := hm.2
      have hdp : d < p := by
        have hd6 : d ^ 6 ≤ Y := (le_max_right 4096 (d ^ 6)).trans hY_ge
        have : d < d ^ 6 := by
          calc d = d ^ 1 := (pow_one d).symm
            _ < d ^ 6 := Nat.pow_lt_pow_right (by omega) (by decide)
        omega
      have hp_gt : 2 * (X : ℝ) ^ (1 / (d : ℝ)) < (p : ℝ) :=
        hY_gt_2X1d.trans (by exact_mod_cast hIoc.1)
      have hXp : X < p ^ d := by
        have h1 : (X : ℝ) ^ (1 / (d : ℝ)) < (p : ℝ) := by
          have : 0 < (X : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hXpos _
          linarith
        have h2 := pow_lt_pow_left₀ h1 (Real.rpow_nonneg hXpos.le _) (by omega : d ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one] at h2
        exact_mod_cast h2
      have hp_le : (p : ℝ) ≤ 16 * (X : ℝ) ^ (1 / (d : ℝ)) := by
        have h1 : (p : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hIoc.2
        linarith
      exact ⟨hp_prime, hdp, hXp, hp_gt, hp_le⟩
    -- Decompose `vinogradovJ l d X` into degenerate + non-degenerate, then sum over `p ∈ P₀`
    have hJ_decomp : (vinogradovJ l d X : ℝ) ≤
        2 * (d : ℝ) ^ l * (X : ℝ) ^ (l + d - 1) +
        (l : ℝ) ^ (2 * d) * ∑ p ∈ P₀,
          ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
            (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d ((X - 1) / p + 1) : ℝ)) := by
      classical
      rw [vinogradovJ_eq_int]
      set B := Fintype.piFinset (fun _ : Fin l => intBox X)
      set All := (B ×ˢ B).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)
      set Deg := (B ×ˢ B).filter (fun xy =>
        (Finset.univ.image xy.1).card < d ∨ (Finset.univ.image xy.2).card < d)
      set NonDeg := (B ×ˢ B).filter (fun xy =>
        powSumVec d xy.1 = powSumVec d xy.2 ∧
        d ≤ (Finset.univ.image xy.1).card ∧ d ≤ (Finset.univ.image xy.2).card)
      have hsplit : All ⊆ Deg ∪ NonDeg := by
        intro xy hxy
        have h1 := Finset.mem_filter.mp hxy
        by_cases h1c : (Finset.univ.image xy.1).card < d
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.1, Or.inl h1c⟩)
        · by_cases h2c : (Finset.univ.image xy.2).card < d
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.1, Or.inr h2c⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1.1, h1.2, by omega, by omega⟩)
      have hDeg_le : Deg.card ≤ 2 * d ^ l * X ^ (l + d - 1) := by
        set D1 := B.filter (fun x => (Finset.univ.image x).card < d)
        have hsub : Deg ⊆ (D1 ×ˢ B) ∪ (B ×ˢ D1) := by
          intro xy hxy
          have h := Finset.mem_filter.mp hxy
          rcases h.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h.1).1, h1⟩, (Finset.mem_product.mp h.1).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨(Finset.mem_product.mp h.1).1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h.1).2, h2⟩⟩)
        have hBcard : B.card = X ^ l := by
          rw [Fintype.card_piFinset]
          simp only [intBox, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
        have hD1 := degenerate_tuples_card_le (l := l) (by omega : 1 ≤ d) hX
        calc Deg.card ≤ ((D1 ×ˢ B) ∪ (B ×ˢ D1)).card := Finset.card_le_card hsub
          _ ≤ (D1 ×ˢ B).card + (B ×ˢ D1).card := Finset.card_union_le _ _
          _ = 2 * (D1.card * X ^ l) := by rw [Finset.card_product, Finset.card_product, hBcard]; ring
          _ ≤ 2 * (d ^ l * X ^ (d - 1) * X ^ l) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hD1)
          _ = 2 * d ^ l * X ^ (l + d - 1) := by
              rw [mul_assoc, ← pow_add, show d - 1 + l = l + d - 1 by omega]; ring
      have hNonDeg_sep := nondeg_to_separated_pairs_le (X := X) (by omega : d ≤ l)
      set W := (Fintype.piFinset (fun _ : Fin d => intBox X)).filter Function.Injective
      set B2 := Fintype.piFinset (fun _ : Fin (l - d) => intBox X)
      set Sep := ((W ×ˢ B2) ×ˢ (W ×ˢ B2)).filter (fun q =>
        ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
          powSumVec d q.2.1 j + powSumVec d q.2.2 j)
      let SepP : ℕ → Finset (((Fin d → ℤ) × (Fin (l - d) → ℤ)) × ((Fin d → ℤ) × (Fin (l - d) → ℤ))) :=
        fun p =>
          let Wp := (Fintype.piFinset (fun _ : Fin d => intBox X)).filter
            (fun w => ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → ¬ ((p : ℤ) ∣ (w i₁ - w i₂)))
          ((Wp ×ˢ B2) ×ˢ (Wp ×ˢ B2)).filter (fun q =>
            ∀ j : Fin d, powSumVec d q.1.1 j + powSumVec d q.1.2 j =
              powSumVec d q.2.1 j + powSumVec d q.2.2 j)
      have hSep_cover : Sep ⊆ P₀.biUnion SepP := by
        intro q hq
        have hqP := (Finset.mem_filter.mp hq).1
        have hqeq := (Finset.mem_filter.mp hq).2
        have h1 := Finset.mem_product.mp (Finset.mem_product.mp hqP).1
        have h2 := Finset.mem_product.mp (Finset.mem_product.mp hqP).2
        have hxW := Finset.mem_filter.mp h1.1
        have hyW := Finset.mem_filter.mp h2.1
        obtain ⟨p, hp_mem, hxp, hyp⟩ := vandermonde_prime_avoidance hd hX hP₀_card
          (fun p hp => ⟨(hP₀_props p hp).1, by
            have := (hP₀_props p hp).2.2.2.1
            have : 0 < (X : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hXpos _
            linarith⟩) hxW.1 hxW.2 hyW.1 hyW.2
        refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxW.1, hxp⟩, h1.2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hyW.1, hyp⟩, h2.2⟩⟩, hqeq⟩⟩
      have hSep_le : (Sep.card : ℝ) ≤ ∑ p ∈ P₀,
          ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
            (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d ((X - 1) / p + 1) : ℝ)) := by
        calc (Sep.card : ℝ) ≤ ((P₀.biUnion SepP).card : ℝ) := by exact_mod_cast Finset.card_le_card hSep_cover
          _ ≤ (∑ p ∈ P₀, (SepP p).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
          _ = ∑ p ∈ P₀, ((SepP p).card : ℝ) := by push_cast; rfl
          _ ≤ _ := Finset.sum_le_sum fun p hp => by
              have hpr := hP₀_props p hp
              exact vinogradov_congruencing_prime_bound hd hd_lt_l hX hpr.1 hpr.2.1 hpr.2.2.1
      have hAll_le : (All.card : ℝ) ≤ (Deg.card : ℝ) + (NonDeg.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have hDeg_R : (Deg.card : ℝ) ≤ 2 * (d : ℝ) ^ l * (X : ℝ) ^ (l + d - 1) := by exact_mod_cast hDeg_le
      have hND_R : (NonDeg.card : ℝ) ≤ (l : ℝ) ^ (2 * d) * (Sep.card : ℝ) := by exact_mod_cast hNonDeg_sep
      nlinarith [mul_le_mul_of_nonneg_left hSep_le (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ (2 * d))]
    -- Pick `p* ∈ P₀` maximizing `jNorm d (l - d) ((X - 1) / p + 1)`
    have hP₀_ne : P₀.Nonempty := Finset.card_pos.mp (by rw [hP₀_card]; positivity)
    obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
      Finset.exists_max_image P₀ (fun p => jNorm d (l - d) ((X - 1) / p + 1)) hP₀_ne
    set X' := (X - 1) / pStar + 1
    refine ⟨X', Nat.succ_pos _, ?_, ?_⟩
    · -- Show `X' ≤ X^(1 - 1/d)`
      have hp_gt : 2 * (X : ℝ) ^ (1 / (d : ℝ)) < (pStar : ℝ) := (hP₀_props pStar hpStar_mem).2.2.2.1
      have hp_pos : (0 : ℝ) < (pStar : ℝ) := by exact_mod_cast (hP₀_props pStar hpStar_mem).1.pos
      have hdiv_le : (((X - 1) / pStar : ℕ) : ℝ) ≤ (X : ℝ) / (pStar : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : ((X - 1) / pStar) * pStar ≤ X - 1 := Nat.div_mul_le_self (X - 1) pStar
        exact_mod_cast h1.trans (Nat.sub_le X 1)
      have hhalf : (X : ℝ) / (pStar : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [div_le_iff₀ hp_pos]
        have hpow : (X : ℝ) ^ (1 - 1 / (d : ℝ)) * (X : ℝ) ^ (1 / (d : ℝ)) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; simp
        have hnn : 0 ≤ (X : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg hXpos.le _
        nlinarith
      have hX1m : (2 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        have hexp : 1 / (d : ℝ) ≤ 1 - 1 / (d : ℝ) := by
          have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2R
          linarith
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have hge := Real.rpow_le_rpow_of_exponent_le hX1 hexp
        linarith
      dsimp [X']; push_cast; linarith
    · -- Normalize `hJ_decomp` by dividing by `X^(2l - D)`
      have hden_pos : (0 : ℝ) < (X : ℝ) ^ (2 * l - D) := pow_pos hXpos _
      -- Bound each prime summand normalized by `X^(2l - D)`
      have hterm_norm : ∀ p ∈ P₀,
          ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
            (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d ((X - 1) / p + 1) : ℝ)) /
            (X : ℝ) ^ (2 * l - D) ≤
          (d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) * jNorm d (l - d) X' := by
        intro p hp
        have hpr := hP₀_props p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.1.pos
        set Xp := (X - 1) / p + 1
        have hXp_pos : (0 : ℝ) < (Xp : ℝ) := by exact_mod_cast Nat.succ_pos ((X - 1) / p)
        -- `Xp ≤ 2 * X / p` because `p ≤ 16 * X^(1/d) ≤ X`
        have hp_le_X : (p : ℝ) ≤ (X : ℝ) := by
          have h1 : (4096 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have hexp : 1 / (d : ℝ) ≤ 1 - 1 / (d : ℝ) := by
              have := one_div_le_one_div_of_le (by norm_num) hd2R; linarith
            exact hX1d_ge_4096.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hexp)
          have hpow : (X : ℝ) ^ (1 - 1 / (d : ℝ)) * (X : ℝ) ^ (1 / (d : ℝ)) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; simp
          nlinarith [hpr.2.2.2.2]
        have hXp_le : (Xp : ℝ) ≤ 2 * (X : ℝ) / (p : ℝ) := by
          have hdiv_le : (((X - 1) / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            exact_mod_cast (Nat.div_mul_le_self (X - 1) p).trans (Nat.sub_le X 1)
          have h1 : (1 : ℝ) ≤ (X : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_X
          dsimp [Xp]; push_cast; rw [mul_div_assoc]; linarith
        set E := 2 * (l - d) - D
        have hE_eq : 2 * l - D = E + 2 * d := by
          have : D + 2 * d ≤ 2 * l := by nlinarith
          dsimp [E]; omega
        have hJ_eq : (vinogradovJ (l - d) d Xp : ℝ) = (Xp : ℝ) ^ E * jNorm d (l - d) Xp := by
          unfold jNorm
          exact (mul_div_cancel₀ _ (pow_pos hXp_pos E).ne').symm
        have hXp_pow : (Xp : ℝ) ^ E ≤ (2 : ℝ) ^ E * (X : ℝ) ^ E / (p : ℝ) ^ E := by
          calc (Xp : ℝ) ^ E ≤ (2 * (X : ℝ) / (p : ℝ)) ^ E := pow_le_pow_left₀ hXp_pos.le hXp_le E
            _ = (2 : ℝ) ^ E * (X : ℝ) ^ E / (p : ℝ) ^ E := by rw [div_pow, mul_pow]
        have h2D' : d * (d - 1) / 2 + D = d ^ 2 := by
          have hev : 2 ∣ d * (d - 1) := by
            rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (2 * k - 1), by zify [show 1 ≤ 2 * k by omega, show 1 ≤ k + k by omega]; ring⟩
            · exact ⟨(2 * k + 1) * k, by zify [show 1 ≤ 2 * k + 1 by omega]; ring⟩
          have h1 : 2 * (d * (d - 1) / 2) = d * (d - 1) := Nat.mul_div_cancel' hev
          have h2 : d * (d - 1) + d * (d + 1) = 2 * d ^ 2 := by
            zify [show 1 ≤ d by omega]; ring
          omega
        have hp_exp : 2 * (l - d) + d * (d - 1) / 2 = E + d ^ 2 := by
          dsimp [E]; omega
        have hp_ratio : (p : ℝ) ^ (d ^ 2) / (X : ℝ) ^ d ≤ (16 : ℝ) ^ (d ^ 2) := by
          rw [div_le_iff₀ (pow_pos hXpos d)]
          have h1 : (p : ℝ) ^ d ≤ (16 : ℝ) ^ d * (X : ℝ) := by
            have h := pow_le_pow_left₀ hp_pos.le hpr.2.2.2.2 d
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le,
              one_div_mul_cancel hd_pos.ne', Real.rpow_one] at h
            exact h
          have h2 := pow_le_pow_left₀ (pow_nonneg hp_pos.le d) h1 d
          rw [← pow_mul, mul_pow, ← pow_mul, ← sq] at h2
          exact h2
        have halg :
            ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
              (p : ℝ) ^ (d * (d - 1) / 2) * ((2 : ℝ) ^ E * (X : ℝ) ^ E / (p : ℝ) ^ E)) /
              (X : ℝ) ^ (2 * l - D) =
            (d.factorial : ℝ) * (2 : ℝ) ^ E * ((p : ℝ) ^ (d ^ 2) / (X : ℝ) ^ d) := by
          have hp_comb : (p : ℝ) ^ (2 * (l - d)) * (p : ℝ) ^ (d * (d - 1) / 2) =
              (p : ℝ) ^ E * (p : ℝ) ^ (d ^ 2) := by
            rw [← pow_add, ← pow_add, hp_exp]
          have hX_comb : (X : ℝ) ^ (2 * l - D) = (X : ℝ) ^ E * (X : ℝ) ^ d * (X : ℝ) ^ d := by
            rw [hE_eq, pow_add, show 2 * d = d + d by ring, pow_add, mul_assoc]
          have hnum : (p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
              (p : ℝ) ^ (d * (d - 1) / 2) =
              (p : ℝ) ^ E * (p : ℝ) ^ (d ^ 2) * (X : ℝ) ^ d * (d.factorial : ℝ) := by
            linear_combination ((X : ℝ) ^ d * (d.factorial : ℝ)) * hp_comb
          rw [hX_comb, hnum]
          have hpE_ne : (p : ℝ) ^ E ≠ 0 := (pow_pos hp_pos E).ne'
          have hXE_ne : (X : ℝ) ^ E ≠ 0 := (pow_pos hXpos E).ne'
          have hXd_ne : (X : ℝ) ^ d ≠ 0 := (pow_pos hXpos d).ne'
          field_simp [hpE_ne, hXE_ne, hXd_ne]
        have h2E : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * l) :=
          pow_le_pow_right₀ (by norm_num) (by dsimp [E]; omega)
        have hjmax : jNorm d (l - d) Xp ≤ jNorm d (l - d) X' := hpStar_max p hp
        calc ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
              (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d Xp : ℝ)) / (X : ℝ) ^ (2 * l - D)
            = (((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
                (p : ℝ) ^ (d * (d - 1) / 2) * (Xp : ℝ) ^ E) / (X : ℝ) ^ (2 * l - D)) *
                jNorm d (l - d) Xp := by rw [hJ_eq]; ring
          _ ≤ (((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
                (p : ℝ) ^ (d * (d - 1) / 2) * ((2 : ℝ) ^ E * (X : ℝ) ^ E / (p : ℝ) ^ E)) /
                (X : ℝ) ^ (2 * l - D)) * jNorm d (l - d) X' := by
              refine mul_le_mul ?_ hjmax (jNorm_nonneg _ _ _) (by positivity)
              refine div_le_div_of_nonneg_right ?_ hden_pos.le
              exact mul_le_mul_of_nonneg_left hXp_pow (by positivity)
          _ = (d.factorial : ℝ) * (2 : ℝ) ^ E * ((p : ℝ) ^ (d ^ 2) / (X : ℝ) ^ d) *
                jNorm d (l - d) X' := by rw [halg]
          _ ≤ (d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) * jNorm d (l - d) X' := by
              refine mul_le_mul_of_nonneg_right ?_ (jNorm_nonneg _ _ _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h2E (by positivity)) hp_ratio
                (by positivity) (by positivity)
      -- Bound normalized degenerate term `≤ (2d)^((2R + 21) d^2)`
      have hdeg_norm : (2 * (d : ℝ) ^ l * (X : ℝ) ^ (l + d - 1)) / (X : ℝ) ^ (2 * l - D) ≤
          ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) := by
        have hX_le1 : (X : ℝ) ^ (l + d - 1) / (X : ℝ) ^ (2 * l - D) ≤ 1 := by
          rw [div_le_one hden_pos]
          have hexp : l + d - 1 ≤ 2 * l - D := by
            have : l + d + D ≤ 2 * l + 1 := by nlinarith
            omega
          exact pow_le_pow_right₀ (by exact_mod_cast hX) hexp
        have h2dl : 2 * (d : ℝ) ^ l ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) := by
          have h1 : (2 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) := by
            calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
              _ ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) :=
                (pow_le_pow_left₀ (by norm_num) h2d_ge4 1).trans
                  (pow_le_pow_right₀ (by linarith) (one_le_pow₀ (by omega : 1 ≤ d)))
          have h2 : (d : ℝ) ^ l ≤ ((2 * d : ℕ) : ℝ) ^ ((R + 12) * d ^ 2) := by
            calc (d : ℝ) ^ l ≤ ((2 * d : ℕ) : ℝ) ^ l :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : d ≤ 2 * d)) l
              _ ≤ ((2 * d : ℕ) : ℝ) ^ ((R + 12) * d ^ 2) :=
                  pow_le_pow_right₀ (by linarith) hl_hi
          calc 2 * (d : ℝ) ^ l ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) * ((2 * d : ℕ) : ℝ) ^ ((R + 12) * d ^ 2) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = ((2 * d : ℕ) : ℝ) ^ ((R + 13) * d ^ 2) := by rw [← pow_add]; congr 1; ring
            _ ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) :=
                pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right (d ^ 2) (by omega))
        calc (2 * (d : ℝ) ^ l * (X : ℝ) ^ (l + d - 1)) / (X : ℝ) ^ (2 * l - D)
            = (2 * (d : ℝ) ^ l) * ((X : ℝ) ^ (l + d - 1) / (X : ℝ) ^ (2 * l - D)) := by ring
          _ ≤ (2 * (d : ℝ) ^ l) * 1 := mul_le_mul_of_nonneg_left hX_le1 (by positivity)
          _ = 2 * (d : ℝ) ^ l := mul_one _
          _ ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) := h2dl
      -- Bound combinatorial non-degenerate factor `≤ (2d)^((2R + 21) d^2)`
      have hcomb_le := jNorm_comb_factor_le hR hd hl_hi
      -- Assemble final step bound
      change (vinogradovJ l d X : ℝ) / (X : ℝ) ^ (2 * l - D) ≤
        ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) * (1 + jNorm d (l - d) X')
      have hdiv := div_le_div_of_nonneg_right hJ_decomp hden_pos.le
      rw [add_div, mul_div_assoc ((l : ℝ) ^ (2 * d)), Finset.sum_div] at hdiv
      have hsum_le : ∑ p ∈ P₀,
          ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
            (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d ((X - 1) / p + 1) : ℝ)) /
            (X : ℝ) ^ (2 * l - D) ≤
          ((d ^ 3 : ℕ) : ℝ) * ((d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) *
            jNorm d (l - d) X') := by
        calc _ ≤ ∑ _p ∈ P₀, ((d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) *
              jNorm d (l - d) X') := Finset.sum_le_sum hterm_norm
          _ = _ := by rw [Finset.sum_const, hP₀_card, nsmul_eq_mul]
      have hnd_bound : (l : ℝ) ^ (2 * d) * (∑ p ∈ P₀,
          ((p : ℝ) ^ (2 * (l - d)) * (X : ℝ) ^ d * (d.factorial : ℝ) *
            (p : ℝ) ^ (d * (d - 1) / 2) * (vinogradovJ (l - d) d ((X - 1) / p + 1) : ℝ)) /
            (X : ℝ) ^ (2 * l - D)) ≤
          ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) * jNorm d (l - d) X' := by
        calc _ ≤ (l : ℝ) ^ (2 * d) * (((d ^ 3 : ℕ) : ℝ) *
              ((d.factorial : ℝ) * (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2) * jNorm d (l - d) X')) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((l : ℝ) ^ (2 * d) * ((d ^ 3 : ℕ) : ℝ) * (d.factorial : ℝ) *
                (2 : ℝ) ^ (2 * l) * (16 : ℝ) ^ (d ^ 2)) * jNorm d (l - d) X' := by ring
          _ ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) * jNorm d (l - d) X' :=
                mul_le_mul_of_nonneg_right hcomb_le (jNorm_nonneg _ _ _)
      linarith [hdiv, hdeg_norm, hnd_bound]

/-- **Full Uniform-in-Degree Vinogradov Mean Value Theorem (R2 eq. (5), all `R ≥ 1`, `d ≥ 2`, `M ≥ 1`):**
With `s = (R + 12) d^2` and `D = d(d+1)/2`,
`J_{s, d}(M) ≤ (2d)^{(2 R^2 + 22 R + 13) d^3} · M^{2 s - D + d^2 e^{-R}}`. -/
theorem uniform_vmvt {R d M : ℕ} (hR : 1 ≤ R) (hd : 2 ≤ d) (hM : 1 ≤ M) :
    let s := (R + 12) * d ^ 2
    let D := d * (d + 1) / 2
    (vinogradovJ s d M : ℝ) ≤
      ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3) *
        (M : ℝ) ^ (((2 * s - D : ℕ) : ℝ) + (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
  intro s D
  set A : ℝ := ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2)
  have h2d_ge4 : (4 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * d by omega)
  have hA_ge1 : (1 : ℝ) ≤ A := one_le_pow₀ (by linarith)
  have h2A_ge1 : (1 : ℝ) ≤ 2 * A := by linarith
  -- Induction on iteration count `k ≤ R * d`
  have hiter : ∀ k : ℕ, k ≤ R * d → ∀ l X : ℕ,
      12 * d ^ 2 + k * d ≤ l → l ≤ (R + 12) * d ^ 2 → 1 ≤ X →
      jNorm d l X ≤ (2 * A) ^ k *
        (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) + (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro _ l X hl_lo _ hX
      have hD_le : D ≤ 2 * l := by
        have : D ≤ d ^ 2 := by
          dsimp [D]; exact Nat.div_le_of_le_mul (by nlinarith)
        nlinarith
      have h1 := jNorm_le_pow hX hD_le
      simp only [pow_zero, one_mul, mul_one, Real.rpow_natCast]
      have hpos : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) := by positivity
      linarith
    | succ k ih =>
      intro hk l X hl_lo hl_hi hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hstep := jNorm_congruencing_step hR hd (by nlinarith : 12 * d ^ 2 ≤ l) hl_hi hX
      rcases hstep with hsmall | ⟨X', hX'1, hX'le, hrec⟩
      · have h1 : (1 : ℝ) ≤ (2 * A) ^ (k + 1) := one_le_pow₀ h2A_ge1
        have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1)) :=
          Real.rpow_nonneg hXpos.le _
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ)) (12 * d ^ 3)]
      · have hk1 : (k + 1) * d = k * d + d := Nat.succ_mul k d
        have hih := ih (by omega) (l - d) X' (by omega) (by omega) hX'1
        have h1m_nn : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
          have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have := one_div_le_one_div_of_le (by norm_num) hd2R
          linarith
        have hX'pow : (X' : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ k) ≤
            (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hX'le (by positivity : 0 ≤ (D : ℝ) * (1 - 1 / (d : ℝ)) ^ k)
          rw [← Real.rpow_mul hXpos.le] at h1
          simpa [pow_succ', mul_assoc, mul_left_comm] using h1
        have hbig_ge1 : (1 : ℝ) ≤ (2 * A) ^ k * (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) +
            (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1))) := by
          have h1 : (1 : ℝ) ≤ (2 * A) ^ k := one_le_pow₀ h2A_ge1
          have h2 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) := one_le_pow₀ (by linarith)
          have h3 : (0 : ℝ) ≤ (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1)) :=
            Real.rpow_nonneg hXpos.le _
          nlinarith
        have hj_le : jNorm d (l - d) X' ≤ (2 * A) ^ k * (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) +
            (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1))) :=
          hih.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX'pow) (by positivity))
        calc jNorm d l X ≤ A * (1 + jNorm d (l - d) X') := hrec
          _ ≤ A * (2 * ((2 * A) ^ k * (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) +
                (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1))))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * A) ^ (k + 1) * (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) +
                (X : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (k + 1))) := by
              rw [pow_succ']; ring
  have hfinal := hiter (R * d) le_rfl s M (by dsimp [s]; nlinarith) le_rfl hM
  -- Bound `(1 - 1/d)^(R*d) ≤ exp(-R)` and `D ≤ d^2`
  have hexp_decay : (1 - 1 / (d : ℝ)) ^ (R * d) ≤ Real.exp (-(R : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have h1m : 0 ≤ 1 - 1 / (d : ℝ) := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have := one_div_le_one_div_of_le (by norm_num) hd2R; linarith
    have h1 : 1 - 1 / (d : ℝ) ≤ Real.exp (-(1 / (d : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (d : ℝ)))
      linarith
    calc (1 - 1 / (d : ℝ)) ^ (R * d) ≤ (Real.exp (-(1 / (d : ℝ)))) ^ (R * d) :=
          pow_le_pow_left₀ h1m h1 _
      _ = Real.exp (((R * d : ℕ) : ℝ) * -(1 / (d : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(R : ℝ)) := by
          congr 1; push_cast; field_simp [hd_pos.ne']
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hD_le_d2 : (D : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : D ≤ d ^ 2 := by dsimp [D]; exact Nat.div_le_of_le_mul (by nlinarith)
    exact_mod_cast this
  have hMpow : (M : ℝ) ^ ((D : ℝ) * (1 - 1 / (d : ℝ)) ^ (R * d)) ≤
      (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hM1
    exact mul_le_mul hD_le_d2 hexp_decay (pow_nonneg (by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have := one_div_le_one_div_of_le (by norm_num) hd2R; linarith) _) (by positivity)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) :=
    Real.one_le_rpow hM1 (by positivity)
  have h2A_le : 2 * A ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R + 22) * d ^ 2) := by
    have h2 : (2 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) := by
      calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
        _ ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) :=
          (pow_le_pow_left₀ (by norm_num) h2d_ge4 1).trans
            (pow_le_pow_right₀ (by linarith) (by nlinarith))
    calc 2 * A ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 2) * ((2 * d : ℕ) : ℝ) ^ ((2 * R + 21) * d ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((2 * d : ℕ) : ℝ) ^ ((2 * R + 22) * d ^ 2) := by rw [← pow_add]; congr 1; ring
  have h2Apow : (2 * A) ^ (R * d) ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R) * d ^ 3) := by
    calc (2 * A) ^ (R * d) ≤ (((2 * d : ℕ) : ℝ) ^ ((2 * R + 22) * d ^ 2)) ^ (R * d) :=
          pow_le_pow_left₀ (by positivity) h2A_le _
      _ = ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R) * d ^ 3) := by rw [← pow_mul]; congr 1; ring
  have hsum_le : ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) + (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) ≤
      ((2 * d : ℕ) : ℝ) ^ (13 * d ^ 3) * (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
    have h2_le : (2 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 3) := by
      calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
        _ ≤ ((2 * d : ℕ) : ℝ) ^ (d ^ 3) :=
          (pow_le_pow_left₀ (by norm_num) h2d_ge4 1).trans
            (pow_le_pow_right₀ (by linarith) (one_le_pow₀ (by omega : 1 ≤ d)))
    have h12_ge1 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) := one_le_pow₀ (by linarith)
    calc ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) + (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ)))
        ≤ 2 * ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) * (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
          nlinarith
      _ ≤ (((2 * d : ℕ) : ℝ) ^ (d ^ 3) * ((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3)) *
            (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = ((2 * d : ℕ) : ℝ) ^ (13 * d ^ 3) * (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
          rw [← pow_add]; congr 2; ring
  have hj_bound : jNorm d s M ≤
      ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3) *
        (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
    calc jNorm d s M ≤ (2 * A) ^ (R * d) * (((2 * d : ℕ) : ℝ) ^ (12 * d ^ 3) +
            (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ)))) :=
          hfinal.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMpow) (by positivity))
      _ ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R) * d ^ 3) *
            (((2 * d : ℕ) : ℝ) ^ (13 * d ^ 3) * (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ)))) :=
          mul_le_mul h2Apow hsum_le (by positivity) (by positivity)
      _ = ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3) *
            (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
          rw [← mul_assoc, ← pow_add]; congr 2; ring
  -- Unfold `jNorm` to recover `vinogradovJ s d M`
  unfold jNorm at hj_bound
  rw [div_le_iff₀ (pow_pos hMpos _)] at hj_bound
  calc (vinogradovJ s d M : ℝ)
      ≤ ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3) *
          (M : ℝ) ^ ((d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) * (M : ℝ) ^ (2 * s - D) := hj_bound
    _ = ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3) *
          (M : ℝ) ^ (((2 * s - D : ℕ) : ℝ) + (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
        rw [mul_assoc, mul_comm ((M : ℝ) ^ _), ← Real.rpow_natCast (M : ℝ) (2 * s - D),
          ← Real.rpow_add hMpos]

/-! ## Section 7: Bilinear Double-Sum Inequality and Coordinate Weyl Sum Bound -/

/-- Exact geometric-sum upper bound `min(N, 1/(2‖θ‖))` handling the `‖θ‖ = 0` case cleanly
(avoiding Lean's `1 / 0 = 0` convention). -/
noncomputable def geomBound (N : ℕ) (θ : ℝ) : ℝ :=
  if distInt θ = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt θ))

theorem geomBound_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ geomBound N θ := by
  unfold geomBound
  split_ifs with h0
  · positivity
  · have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm h0)
    exact le_min (Nat.cast_nonneg N) (by positivity)

theorem geomBound_le_card (N : ℕ) (θ : ℝ) : geomBound N θ ≤ (N : ℝ) := by
  unfold geomBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

theorem geomBound_le_inv (N : ℕ) {θ : ℝ} (hθ : 0 < distInt θ) :
    geomBound N θ ≤ 1 / (2 * distInt θ) := by
  unfold geomBound
  simp only [hθ.ne', ↓reduceIte]
  exact min_le_right _ _

theorem norm_geom_sum_eC_le_geomBound (θ : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, eC ((n : ℝ) * θ)‖ ≤ geomBound N θ := by
  unfold geomBound
  split_ifs with h0
  · exact geom_sum_eC_le_card θ N
  · have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm h0)
    exact geom_sum_eC_le_min θ N hpos

/-- **Bilinear Double-Sum Inequality (R2 eq. (9)):**
For any `d ≥ 1`, `s ≥ 1`, `M ≥ 1`, and phase vector `β : Fin d → ℝ`, writing `Y j = s * M^(j+1)`,
`‖∑_{u=1}^M ∑_{v=1}^M e(∑_j β_j (u v)^{j+1})‖^{2 s^2}` is bounded by
`M^{4 s^2 - 4 s} · J_{s, d}(M)^2 · ∏_{j : Fin d} ∑_{y = -Y_j}^{Y_j} geomBound (Y_j + 1) (β_j y)`. -/
theorem bilinear_double_sum_bound {d s M : ℕ} (_hd : 1 ≤ d) (hs : 1 ≤ s) (_hM : 1 ≤ M)
    (β : Fin d → ℝ) :
    let Y : Fin d → ℕ := fun j => s * M ^ (j.val + 1)
    ‖∑ u ∈ intBox M, ∑ v ∈ intBox M,
        eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))‖ ^ (2 * s ^ 2) ≤
      (M : ℝ) ^ (4 * s ^ 2 - 4 * s) * (vinogradovJ s d M : ℝ) ^ 2 *
        ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
          geomBound (Y j + 1) (β j * (y : ℝ)) := by
  classical
  intro Y
  set Bm := Fintype.piFinset (fun _ : Fin s => intBox M)
  set Bplus := Fintype.piFinset (fun j : Fin d => Finset.Icc (0 : ℤ) (Y j : ℤ))
  set Bsym := Fintype.piFinset (fun j : Fin d => Finset.Icc (-(Y j : ℤ)) (Y j : ℤ))
  have hcard_box : (intBox M).card = M := by
    simp only [intBox, Int.card_Icc]; omega
  have hcard_Bm : Bm.card = M ^ s := by
    rw [Fintype.card_piFinset]
    simp only [hcard_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_mem_Bplus : ∀ v ∈ Bm, powSumVec d v ∈ Bplus := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    unfold powSumVec
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        pow_nonneg (by have := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) i)).1; omega) _
    · calc ∑ i : Fin s, (v i) ^ (j.val + 1)
          ≤ ∑ _i : Fin s, (M : ℤ) ^ (j.val + 1) := Finset.sum_le_sum fun i _ => by
              have hvi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) i)
              exact pow_le_pow_left₀ (by omega) hvi.2 _
        _ = (Y j : ℤ) := by
              simp [Y]
  -- Multiplicity `r x = #{v ∈ Bm : powSumVec d v = x}`
  let r : (Fin d → ℤ) → ℕ := fun x => (Bm.filter (fun v => powSumVec d v = x)).card
  have hsum_r : ∑ x ∈ Bplus, r x = M ^ s := by
    have hdisj : Set.PairwiseDisjoint (Bplus : Set (Fin d → ℤ))
        (fun x => Bm.filter (fun v => powSumVec d v = x)) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcov : Bplus.biUnion (fun x => Bm.filter (fun v => powSumVec d v = x)) = Bm := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv; exact ⟨powSumVec d v, hpow_mem_Bplus v hv, hv, rfl⟩
    rw [← hcard_Bm, ← hcov, Finset.card_biUnion hdisj]
  have hsum_r_sq : ∑ x ∈ Bplus, (r x) ^ 2 = vinogradovJ s d M := by
    rw [vinogradovJ_eq_int]
    set Sdiag := (Bm ×ˢ Bm).filter (fun xy => powSumVec d xy.1 = powSumVec d xy.2)
    let fib : (Fin d → ℤ) → Finset ((Fin s → ℤ) × (Fin s → ℤ)) := fun x =>
      (Bm.filter (fun v => powSumVec d v = x)) ×ˢ (Bm.filter (fun v => powSumVec d v = x))
    have hdisj : Set.PairwiseDisjoint (Bplus : Set (Fin d → ℤ)) fib := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun, fib]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      have h1a := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have h2a := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      exact hne (h1a.symm.trans h2a)
    have hcov : Bplus.biUnion fib = Sdiag := by
      ext xy
      simp only [Finset.mem_biUnion, fib, Finset.mem_product, Finset.mem_filter, Sdiag]
      constructor
      · rintro ⟨x, _, ⟨h1, e1⟩, ⟨h2, e2⟩⟩
        exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨powSumVec d xy.1, hpow_mem_Bplus xy.1 h1, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
    rw [← hcov, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro x _
    simp only [fib, r, Finset.card_product, sq]
  -- Define inner `v`-sum and its `s`-th power `Z u`
  let innerV : ℤ → ℂ := fun u =>
    ∑ v ∈ intBox M, eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))
  let Z : ℤ → ℂ := fun u =>
    ∑ x ∈ Bplus, (r x : ℂ) * eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (x j : ℝ))
  have hinnerV_pow : ∀ u : ℤ, (innerV u) ^ s = Z u := by
    intro u
    let g : ℤ → ℂ := fun v => eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))
    have hpow_eq : (innerV u) ^ s = ∑ v ∈ Bm, ∏ i : Fin s, g (v i) := by
      have hsum_eq : ∑ v ∈ Bm, ∏ i : Fin s, g (v i) =
          ∑ x : Fin s → intBox M, ∏ i : Fin s, g (x i).val := by
        symm
        refine Finset.sum_bij (fun (x : Fin s → intBox M) _ => fun i => (x i).val) ?_ ?_ ?_ ?_
        · intro x _; exact Fintype.mem_piFinset.mpr fun i => (x i).property
        · intro x₁ _ x₂ _ h; funext i; exact Subtype.ext (congrFun h i)
        · intro v hv
          exact ⟨fun i => ⟨v i, (Fintype.mem_piFinset.mp hv) i⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin s) (x : intBox M) => g x.val),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort (intBox M) g]
    have hprod_eC : ∀ v : Fin s → ℤ,
        ∏ i : Fin s, g (v i) =
        eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (powSumVec d v j : ℝ)) := by
      intro v
      dsimp only [g]
      rw [← eC_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold powSumVec
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow]; ring
    rw [hpow_eq, Finset.sum_congr rfl fun v _ => hprod_eC v]
    have hdisj : Set.PairwiseDisjoint (Bplus : Set (Fin d → ℤ))
        (fun x => Bm.filter (fun v => powSumVec d v = x)) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcov : Bplus.biUnion (fun x => Bm.filter (fun v => powSumVec d v = x)) = Bm := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv; exact ⟨powSumVec d v, hpow_mem_Bplus v hv, hv, rfl⟩
    rw [← hcov, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro x _
    have hcongr : ∑ v ∈ Bm.filter (fun v => powSumVec d v = x),
        eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (powSumVec d v j : ℝ)) =
        ∑ _v ∈ Bm.filter (fun v => powSumVec d v = x),
          eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (x j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  -- Step 1: Hölder on `u ∈ intBox M` (power `s`), then extract unit phases `c u`
  let c : ℤ → ℂ := fun u => if Z u = 0 then 1 else starRingEnd ℂ (Z u) / ((‖Z u‖ : ℝ) : ℂ)
  have hc_norm : ∀ u : ℤ, ‖c u‖ = 1 := by
    intro u
    dsimp only [c]
    split_ifs with h0
    · exact norm_one
    · have hpos : 0 < ‖Z u‖ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self hpos.ne']
  have hc_mul : ∀ u : ℤ, c u * Z u = ((‖Z u‖ : ℝ) : ℂ) := by
    intro u
    dsimp only [c]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < ‖Z u‖ := norm_pos_iff.mpr h0
      have hne : ((‖Z u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (Z u)), Complex.mul_conj,
        ← Complex.sq_norm]
      have hsq : ((‖Z u‖ ^ 2 : ℝ) : ℂ) = ((‖Z u‖ : ℝ) : ℂ) * ((‖Z u‖ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, mul_div_cancel_right₀ _ hne]
  let Uc : (Fin d → ℤ) → ℂ := fun x =>
    ∑ u ∈ intBox M, c u * eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (x j : ℝ))
  have hstep1 : ‖∑ u ∈ intBox M, innerV u‖ ^ s ≤
      (M : ℝ) ^ (s - 1) * ∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖ := by
    have h1 := norm_sum_pow_le (intBox M) innerV hs
    rw [hcard_box] at h1
    have h2 : ∑ u ∈ intBox M, ‖innerV u‖ ^ s = ∑ u ∈ intBox M, ‖Z u‖ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← norm_pow, hinnerV_pow u]
    have h3 : ∑ u ∈ intBox M, ‖Z u‖ ≤ ∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖ := by
      have hCeq : ((∑ u ∈ intBox M, ‖Z u‖ : ℝ) : ℂ) =
          ∑ x ∈ Bplus, (r x : ℂ) * Uc x := by
        push_cast
        simp_rw [← hc_mul]
        dsimp only [Z, Uc]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro u _
        ring
      have hnn : 0 ≤ ∑ u ∈ intBox M, ‖Z u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ∑ u ∈ intBox M, ‖Z u‖
          = ‖((∑ u ∈ intBox M, ‖Z u‖ : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ x ∈ Bplus, (r x : ℂ) * Uc x‖ := by rw [hCeq]
        _ ≤ ∑ x ∈ Bplus, ‖(r x : ℂ) * Uc x‖ := norm_sum_le _ _
        _ = ∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖ := by
              apply Finset.sum_congr rfl
              intro x _
              rw [norm_mul, Complex.norm_natCast]
    calc ‖∑ u ∈ intBox M, innerV u‖ ^ s
        ≤ (M : ℝ) ^ (s - 1) * ∑ u ∈ intBox M, ‖innerV u‖ ^ s := h1
      _ = (M : ℝ) ^ (s - 1) * ∑ u ∈ intBox M, ‖Z u‖ := by rw [h2]
      _ ≤ (M : ℝ) ^ (s - 1) * ∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖ :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
  -- Step 2: Weighted power-mean (power `s`) + Cauchy–Schwarz on `x ∈ Bplus`
  have hstep2 : (∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖) ^ (2 * s) ≤
      (M : ℝ) ^ (2 * s * (s - 1)) * (vinogradovJ s d M : ℝ) *
        ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) := by
    have hw := weighted_sum_pow_le Bplus (fun x => (r x : ℝ)) (fun x => ‖Uc x‖) hs
      (fun x _ => Nat.cast_nonneg _) (fun x _ => norm_nonneg _)
    have hsum_rR : ∑ x ∈ Bplus, (r x : ℝ) = (M : ℝ) ^ s := by exact_mod_cast hsum_r
    rw [hsum_rR] at hw
    have hsq := pow_le_pow_left₀
      (pow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) s) hw 2
    rw [← pow_mul, mul_comm s 2, mul_pow, ← pow_mul] at hsq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Bplus (fun x => (r x : ℝ)) (fun x => ‖Uc x‖ ^ s)
    have hsum_r_sqR : ∑ x ∈ Bplus, (r x : ℝ) ^ 2 = (vinogradovJ s d M : ℝ) := by
      exact_mod_cast hsum_r_sq
    have hsum_U_sq : ∑ x ∈ Bplus, (‖Uc x‖ ^ s) ^ 2 = ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← pow_mul, mul_comm s 2]
    rw [hsum_r_sqR, hsum_U_sq] at hcs
    calc (∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖) ^ (2 * s)
        ≤ ((M : ℝ) ^ s) ^ ((s - 1) * 2) * (∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖ ^ s) ^ 2 := hsq
      _ ≤ ((M : ℝ) ^ s) ^ ((s - 1) * 2) *
            ((vinogradovJ s d M : ℝ) * ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (M : ℝ) ^ (2 * s * (s - 1)) * (vinogradovJ s d M : ℝ) *
            ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) := by
            rw [← pow_mul, show s * ((s - 1) * 2) = 2 * s * (s - 1) by ring, ← mul_assoc]
  -- Step 3: Expand `∑_{x ∈ Bplus} ‖Uc x‖^{2s}` and apply `shifted_powSum_card_le_box` + `geomBound`
  have hstep3 : ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) ≤
      (vinogradovJ s d M : ℝ) *
        ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
          geomBound (Y j + 1) (β j * (y : ℝ)) := by
    -- Expand `(Uc x)^s` over `Bm`
    have hUc_pow : ∀ x : Fin d → ℤ,
        (Uc x) ^ s = ∑ uvec ∈ Bm,
          (∏ i : Fin s, c (uvec i)) *
            eC (∑ j : Fin d, β j * (powSumVec d uvec j : ℝ) * (x j : ℝ)) := by
      intro x
      let g : ℤ → ℂ := fun u => c u * eC (∑ j : Fin d, β j * (u : ℝ) ^ (j.val + 1) * (x j : ℝ))
      have hpow_eq : (Uc x) ^ s = ∑ uvec ∈ Bm, ∏ i : Fin s, g (uvec i) := by
        have hsum_eq : ∑ uvec ∈ Bm, ∏ i : Fin s, g (uvec i) =
            ∑ w : Fin s → intBox M, ∏ i : Fin s, g (w i).val := by
          symm
          refine Finset.sum_bij (fun (w : Fin s → intBox M) _ => fun i => (w i).val) ?_ ?_ ?_ ?_
          · intro w _; exact Fintype.mem_piFinset.mpr fun i => (w i).property
          · intro w₁ _ w₂ _ h; funext i; exact Subtype.ext (congrFun h i)
          · intro uvec huvec
            exact ⟨fun i => ⟨uvec i, (Fintype.mem_piFinset.mp huvec) i⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin s) (w : intBox M) => g w.val),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort (intBox M) g]
      rw [hpow_eq]
      apply Finset.sum_congr rfl
      intro uvec _
      dsimp only [g]
      rw [Finset.prod_mul_distrib, ← eC_sum]
      congr 2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold powSumVec
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    -- Weighted difference counts `nuTilde z` for `z ∈ Bsym`
    let diffVec : ((Fin s → ℤ) × (Fin s → ℤ)) → (Fin d → ℤ) :=
      fun uv j => powSumVec d uv.1 j - powSumVec d uv.2 j
    have hdiff_mem : ∀ uv ∈ Bm ×ˢ Bm, diffVec uv ∈ Bsym := by
      intro uv huv
      have h1 := hpow_mem_Bplus uv.1 (Finset.mem_product.mp huv).1
      have h2 := hpow_mem_Bplus uv.2 (Finset.mem_product.mp huv).2
      rw [Fintype.mem_piFinset]
      intro j
      have hm1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp h1) j)
      have hm2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp h2) j)
      rw [Finset.mem_Icc]; dsimp only [diffVec]; omega
    let nuTilde : (Fin d → ℤ) → ℂ := fun z =>
      ∑ uv ∈ (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z),
        (∏ i : Fin s, c (uv.1 i)) * starRingEnd ℂ (∏ i : Fin s, c (uv.2 i))
    have hnu_bound : ∀ z : Fin d → ℤ, ‖nuTilde z‖ ≤ (vinogradovJ s d M : ℝ) := by
      intro z
      calc ‖nuTilde z‖
          ≤ ∑ uv ∈ (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z),
              ‖(∏ i : Fin s, c (uv.1 i)) * starRingEnd ℂ (∏ i : Fin s, c (uv.2 i))‖ :=
            norm_sum_le _ _
        _ = ∑ _uv ∈ (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro uv _
            rw [norm_mul, Complex.norm_conj, norm_prod, norm_prod]
            simp [hc_norm]
        _ = (((Bm ×ˢ Bm).filter (fun uv => diffVec uv = z)).card : ℝ) := by simp
        _ ≤ (vinogradovJ s d M : ℝ) := by
            have hfilt : (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z) =
                (Bm ×ˢ Bm).filter (fun uv => ∀ j : Fin d, powSumVec d uv.1 j - powSumVec d uv.2 j = z j) := by
              ext uv; simp [diffVec, funext_iff]
            rw [hfilt]
            have hcard_le := shifted_powSum_card_le_box d s (intBox M) z
            rw [← vinogradovJ_eq_int] at hcard_le
            exact_mod_cast hcard_le
    -- Rewrite `∑_{x ∈ Bplus} ‖Uc x‖^{2s}` as complex sum over `z ∈ Bsym`
    have hC_sum : ((∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ z ∈ Bsym, nuTilde z *
          ∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ)) := by
      have hterm : ∀ x : Fin d → ℤ,
          ((‖Uc x‖ ^ (2 * s) : ℝ) : ℂ) =
          ∑ z ∈ Bsym, nuTilde z * eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ)) := by
        intro x
        have h1 : ((‖Uc x‖ ^ (2 * s) : ℝ) : ℂ) =
            (Uc x) ^ s * starRingEnd ℂ ((Uc x) ^ s) := by
          rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, ← pow_mul, mul_comm s 2]
        rw [h1, hUc_pow x, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
        have hdisj : Set.PairwiseDisjoint (Bsym : Set (Fin d → ℤ))
            (fun z => (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z)) := by
          intro z₁ _ z₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro uv h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcov : Bsym.biUnion (fun z => (Bm ×ˢ Bm).filter (fun uv => diffVec uv = z)) = Bm ×ˢ Bm := by
          ext uv
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, huv, _⟩; exact huv
          · intro huv; exact ⟨diffVec uv, hdiff_mem uv huv, huv, rfl⟩
        rw [← hcov, Finset.sum_biUnion hdisj]
        apply Finset.sum_congr rfl
        intro z _
        dsimp only [nuTilde]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro uv huv
        have heq : diffVec uv = z := (Finset.mem_filter.mp huv).2
        rw [map_mul]
        have heC_eq : eC (∑ j : Fin d, β j * (powSumVec d uv.1 j : ℝ) * (x j : ℝ)) *
            starRingEnd ℂ (eC (∑ j : Fin d, β j * (powSumVec d uv.2 j : ℝ) * (x j : ℝ))) =
            eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ)) := by
          rw [← eC_sub]
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hj : (z j : ℝ) = (powSumVec d uv.1 j : ℝ) - (powSumVec d uv.2 j : ℝ) := by
            have := congrFun heq j
            dsimp only [diffVec] at this
            rw [← this]; push_cast; rfl
          rw [hj]; ring
        linear_combination
          ((∏ i : Fin s, c (uv.1 i)) * starRingEnd ℂ (∏ i : Fin s, c (uv.2 i))) * heC_eq
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum]
    -- Factor each inner `x ∈ Bplus` sum across `j : Fin d` and bound by `geomBound`
    have hinner_x : ∀ z : Fin d → ℤ,
        ‖∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ))‖ ≤
        ∏ j : Fin d, geomBound (Y j + 1) (β j * (z j : ℝ)) := by
      intro z
      have hfact : ∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ)) =
          ∏ j : Fin d, ∑ n ∈ Finset.range (Y j + 1), eC ((n : ℝ) * (β j * (z j : ℝ))) := by
        have hterm : ∀ x : Fin d → ℤ,
            eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ)) =
            ∏ j : Fin d, eC ((x j : ℝ) * (β j * (z j : ℝ))) := by
          intro x
          rw [← eC_sum]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
        rw [Finset.sum_congr rfl fun x _ => hterm x]
        have hbij : ∑ x ∈ Bplus, ∏ j : Fin d, eC ((x j : ℝ) * (β j * (z j : ℝ))) =
            ∑ w : (j : Fin d) → Fin (Y j + 1),
              ∏ j : Fin d, eC (((w j).val : ℝ) * (β j * (z j : ℝ))) := by
          symm
          refine Finset.sum_bij (fun (w : (j : Fin d) → Fin (Y j + 1)) _ =>
            fun j => ((w j).val : ℤ)) ?_ ?_ ?_ ?_
          · intro w _
            rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
            have := (w j).isLt; omega
          · intro w₁ _ w₂ _ h
            funext j; apply Fin.ext
            have := congrFun h j; omega
          · intro x hx
            refine ⟨fun j => ⟨(x j).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
            · have hm := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) j); omega
            · funext j
              have hm := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) j)
              exact Int.toNat_of_nonneg hm.1
          · intro w _; apply Finset.prod_congr rfl; intro j _; simp
        rw [hbij, ← Fintype.prod_sum (fun (j : Fin d) (n : Fin (Y j + 1)) =>
          eC ((n.val : ℝ) * (β j * (z j : ℝ))))]
        apply Finset.prod_congr rfl
        intro j _
        exact Fin.sum_univ_eq_sum_range (fun n : ℕ => eC ((n : ℝ) * (β j * (z j : ℝ)))) (Y j + 1)
      rw [hfact, norm_prod]
      exact real_prod_le_prod Finset.univ (fun j _ => norm_nonneg _)
        (fun j _ => norm_geom_sum_eC_le_geomBound (β j * (z j : ℝ)) (Y j + 1))
    -- Factor outer `z ∈ Bsym` sum across `j : Fin d`
    have houter_z : ∑ z ∈ Bsym, ∏ j : Fin d, geomBound (Y j + 1) (β j * (z j : ℝ)) =
        ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
          geomBound (Y j + 1) (β j * (y : ℝ)) := by
      have hbij : ∑ z ∈ Bsym, ∏ j : Fin d, geomBound (Y j + 1) (β j * (z j : ℝ)) =
          ∑ w : (j : Fin d) → Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
            ∏ j : Fin d, geomBound (Y j + 1) (β j * ((w j).val : ℝ)) := by
        symm
        refine Finset.sum_bij (fun (w : (j : Fin d) → Finset.Icc (-(Y j : ℤ)) (Y j : ℤ)) _ =>
          fun j => (w j).val) ?_ ?_ ?_ ?_
        · intro w _; exact Fintype.mem_piFinset.mpr fun j => (w j).property
        · intro w₁ _ w₂ _ h; funext j; exact Subtype.ext (congrFun h j)
        · intro z hz
          exact ⟨fun j => ⟨z j, (Fintype.mem_piFinset.mp hz) j⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, ← Fintype.prod_sum (fun (j : Fin d) (y : Finset.Icc (-(Y j : ℤ)) (Y j : ℤ)) =>
        geomBound (Y j + 1) (β j * (y.val : ℝ)))]
      apply Finset.prod_congr rfl
      intro j _
      exact Finset.sum_coe_sort (Finset.Icc (-(Y j : ℤ)) (Y j : ℤ))
        (fun y => geomBound (Y j + 1) (β j * (y : ℝ)))
    have hnn_lhs : 0 ≤ ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s)
        = ‖((∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn_lhs]
      _ = ‖∑ z ∈ Bsym, nuTilde z *
            ∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ))‖ := by rw [hC_sum]
      _ ≤ ∑ z ∈ Bsym, ‖nuTilde z‖ *
            ‖∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ))‖ := by
            calc _ ≤ ∑ z ∈ Bsym, ‖nuTilde z *
                  ∑ x ∈ Bplus, eC (∑ j : Fin d, β j * (z j : ℝ) * (x j : ℝ))‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun z _ => norm_mul _ _
      _ ≤ ∑ z ∈ Bsym, (vinogradovJ s d M : ℝ) *
            ∏ j : Fin d, geomBound (Y j + 1) (β j * (z j : ℝ)) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul (hnu_bound z) (hinner_x z)
              (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (vinogradovJ s d M : ℝ) *
            ∑ z ∈ Bsym, ∏ j : Fin d, geomBound (Y j + 1) (β j * (z j : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = (vinogradovJ s d M : ℝ) *
            ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
              geomBound (Y j + 1) (β j * (y : ℝ)) := by rw [houter_z]
  -- Combine Steps 1, 2, 3
  have h1_pow := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) s) hstep1 (2 * s)
  rw [← pow_mul, show s * (2 * s) = 2 * s ^ 2 by ring, mul_pow, ← pow_mul] at h1_pow
  have hexp_M : (s - 1) * (2 * s) + 2 * s * (s - 1) = 4 * s ^ 2 - 4 * s := by
    zify [hs, show 4 * s ≤ 4 * s ^ 2 by nlinarith]; ring
  calc ‖∑ u ∈ intBox M, innerV u‖ ^ (2 * s ^ 2)
      ≤ (M : ℝ) ^ ((s - 1) * (2 * s)) * (∑ x ∈ Bplus, (r x : ℝ) * ‖Uc x‖) ^ (2 * s) := h1_pow
    _ ≤ (M : ℝ) ^ ((s - 1) * (2 * s)) *
          ((M : ℝ) ^ (2 * s * (s - 1)) * (vinogradovJ s d M : ℝ) *
            ∑ x ∈ Bplus, ‖Uc x‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (M : ℝ) ^ ((s - 1) * (2 * s)) *
          ((M : ℝ) ^ (2 * s * (s - 1)) * (vinogradovJ s d M : ℝ) *
            ((vinogradovJ s d M : ℝ) *
              ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
                geomBound (Y j + 1) (β j * (y : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity))
            (by positivity)
    _ = (M : ℝ) ^ (4 * s ^ 2 - 4 * s) * (vinogradovJ s d M : ℝ) ^ 2 *
          ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
            geomBound (Y j + 1) (β j * (y : ℝ)) := by
          have hMpow : (M : ℝ) ^ ((s - 1) * (2 * s)) * (M : ℝ) ^ (2 * s * (s - 1)) =
              (M : ℝ) ^ (4 * s ^ 2 - 4 * s) := by
            rw [← pow_add, hexp_M]
          linear_combination
            ((vinogradovJ s d M : ℝ) ^ 2 *
              ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
                geomBound (Y j + 1) (β j * (y : ℝ))) * hMpow

/-- Elementary harmonic-sum bound `∑_{k=1}^n 1/k ≤ 1 + log n` for every `n ≥ 1`. -/
private theorem harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

/-- **Coordinate Weyl Sum Bound (R2 eq. (10)):**
Given `1 ≤ q ≤ Y`, coprime `a : ℤ` and `q : ℕ`, and `|q θ - a| ≤ 1 / q`,
`∑_{y = -Y}^Y geomBound (Y + 1) (θ y) ≤ Y^2 * (30 / q + 3 * (1 + log q) / Y)`. -/
theorem coord_weyl_sum_bound {Y q : ℕ} {a : ℤ} {θ : ℝ}
    (hY : 1 ≤ Y) (hq : 1 ≤ q) (hqY : q ≤ Y)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (q : ℝ)) :
    ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), geomBound (Y + 1) (θ * (y : ℝ)) ≤
      (Y : ℝ) ^ 2 * (30 / (q : ℝ) + 3 * (1 + Real.log (q : ℝ)) / (Y : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  -- Bound a single block `{x₀ + r : 0 ≤ r < q}` by `5 * (Y + 1) + q * (1 + log q)`
  have hblock : ∀ x₀ : ℤ,
      ∑ r ∈ Finset.range q, geomBound (Y + 1) (θ * ((x₀ + (r : ℤ) : ℤ) : ℝ)) ≤
        5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro x₀
    by_cases hq5 : q ≤ 5
    · calc ∑ r ∈ Finset.range q, geomBound (Y + 1) (θ * ((x₀ + (r : ℤ) : ℤ) : ℝ))
          ≤ ∑ _r ∈ Finset.range q, ((Y + 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun _ _ => geomBound_le_card _ _
        _ = (q : ℝ) * ((Y : ℝ) + 1) := by simp; ring
        _ ≤ 5 * ((Y : ℝ) + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq5) (by positivity)
        _ ≤ 5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
              have : 0 ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by positivity
              linarith
    · push Not at hq5
      -- `q ≥ 6`: write `θ = a / q + δ` with `|δ| ≤ 1 / q^2`, and `θ * x₀ = b / q + η` with `0 ≤ η < 1 / q`
      set δ : ℝ := θ - (a : ℝ) / (q : ℝ)
      have hδ_le : |δ| ≤ 1 / (q : ℝ) ^ 2 := by
        have h1 : (q : ℝ) * δ = (q : ℝ) * θ - (a : ℝ) := by dsimp [δ]; field_simp [hq_pos.ne']
        have h2 : (q : ℝ) * |δ| ≤ 1 / (q : ℝ) := by
          calc (q : ℝ) * |δ| = |(q : ℝ) * δ| := by rw [abs_mul, abs_of_pos hq_pos]
            _ = |(q : ℝ) * θ - (a : ℝ)| := by rw [h1]
            _ ≤ 1 / (q : ℝ) := happrox
        rw [le_div_iff₀ (pow_pos hq_pos 2)]
        have := (le_div_iff₀ hq_pos).mp h2
        nlinarith
      set b : ℤ := ⌊(q : ℝ) * (θ * (x₀ : ℝ))⌋
      set η : ℝ := θ * (x₀ : ℝ) - (b : ℝ) / (q : ℝ)
      have hη_lo : 0 ≤ η := by
        dsimp [η, b]
        rw [sub_nonneg, div_le_iff₀ hq_pos, mul_comm]
        exact Int.floor_le _
      have hη_hi : η < 1 / (q : ℝ) := by
        dsimp [η, b]
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hq_pos, mul_comm]
        linarith [Int.lt_floor_add_one ((q : ℝ) * (θ * (x₀ : ℝ)))]
      -- Bijection `r ↦ t r := ((b + a * r) % q) ∈ Fin q`
      have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      let tMap : Fin q → Fin q := fun r =>
        ⟨((b + a * (r.val : ℤ)) % (q : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (b + a * (r.val : ℤ)) hqZ_pos.ne'
          have h2 := Int.emod_lt_of_pos (b + a * (r.val : ℤ)) hqZ_pos
          omega⟩
      have htMap_inj : Function.Injective tMap := by
        intro r₁ r₂ heq
        have hmod : (b + a * (r₁.val : ℤ)) % (q : ℤ) = (b + a * (r₂.val : ℤ)) % (q : ℤ) := by
          have hval : ((b + a * (r₁.val : ℤ)) % (q : ℤ)).toNat =
              ((b + a * (r₂.val : ℤ)) % (q : ℤ)).toNat := congrArg Fin.val heq
          have h1 := Int.emod_nonneg (b + a * (r₁.val : ℤ)) hqZ_pos.ne'
          have h2 := Int.emod_nonneg (b + a * (r₂.val : ℤ)) hqZ_pos.ne'
          omega
        have hdvd_Z : (q : ℤ) ∣ a * ((r₁.val : ℤ) - (r₂.val : ℤ)) := by
          have hd1 := Int.emod_add_mul_ediv (b + a * (r₁.val : ℤ)) (q : ℤ)
          have hd2 := Int.emod_add_mul_ediv (b + a * (r₂.val : ℤ)) (q : ℤ)
          refine ⟨(b + a * (r₁.val : ℤ)) / (q : ℤ) - (b + a * (r₂.val : ℤ)) / (q : ℤ), ?_⟩
          linarith
        have hdvd_N : q ∣ a.natAbs * ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs := by
          have := Int.natCast_dvd.mp hdvd_Z
          rwa [Int.natAbs_mul] at this
        have hq_dvd_diff : q ∣ ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs :=
          hcop.symm.dvd_of_dvd_mul_left hdvd_N
        have hlt : ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs < q := by
          have := r₁.isLt; have := r₂.isLt; omega
        have hzero : ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hq_dvd_diff hlt
        exact Fin.ext (by omega)
      have htMap_bij : Function.Bijective tMap :=
        (Fintype.bijective_iff_injective_and_card tMap).mpr ⟨htMap_inj, rfl⟩
      -- For every `r : Fin q`, bound `geomBound (Y + 1) (θ * (x₀ + r))` in terms of `t := tMap r`
      let fT : Fin q → ℝ := fun t =>
        if t.val ≤ 2 ∨ q - 2 ≤ t.val then ((Y : ℝ) + 1)
        else (q : ℝ) / (2 * ((min t.val (q - t.val) - 2 : ℕ) : ℝ))
      have hterm_le : ∀ r : Fin q,
          geomBound (Y + 1) (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ)) ≤ fT (tMap r) := by
        intro r
        dsimp only [fT]
        split_ifs with hbad
        · exact_mod_cast geomBound_le_card (Y + 1) _
        · push Not at hbad
          set t := (tMap r).val
          have ht_lo : 3 ≤ t := by omega
          have ht_hi : t ≤ q - 3 := by omega
          set k := min t (q - t)
          have hk3 : 3 ≤ k := by dsimp [k]; omega
          -- Exact decomposition `θ * (x₀ + r) = m + t / q + (η + δ * r)`
          set mZ : ℤ := (b + a * (r.val : ℤ)) / (q : ℤ)
          have hmod_eq : (t : ℤ) = (b + a * (r.val : ℤ)) % (q : ℤ) := by
            dsimp [t, tMap]
            exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ_pos.ne')
          have hdiv_eq : (t : ℤ) + (q : ℤ) * mZ = b + a * (r.val : ℤ) := by
            rw [hmod_eq]; exact Int.emod_add_mul_ediv _ _
          have hθ_eq : θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ) =
              ((mZ : ℝ) + (t : ℝ) / (q : ℝ)) + (η + δ * (r.val : ℝ)) := by
            have hdivR : (t : ℝ) + (q : ℝ) * (mZ : ℝ) = (b : ℝ) + (a : ℝ) * (r.val : ℝ) := by
              exact_mod_cast hdiv_eq
            dsimp [η, δ]
            push_cast
            field_simp [hq_pos.ne']
            linarith
          have hdist_tq : distInt ((mZ : ℝ) + (t : ℝ) / (q : ℝ)) = (k : ℝ) / (q : ℝ) := by
            rw [add_comm, distInt_add_int]
            have ht0 : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
            have ht1 : (t : ℝ) / (q : ℝ) < 1 := by
              rw [div_lt_one hq_pos]; exact_mod_cast (tMap r).isLt
            unfold distInt
            rw [Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
            have h1sub : 1 - (t : ℝ) / (q : ℝ) = ((q - t : ℕ) : ℝ) / (q : ℝ) := by
              rw [Nat.cast_sub (le_of_lt (tMap r).isLt)]; field_simp [hq_pos.ne']; rfl
            rw [h1sub, min_div_div_right hq_pos.le]
            congr 1; dsimp [k]; exact_mod_cast (rfl : min t (q - t) = min t (q - t))
          have herr_le : |η + δ * (r.val : ℝ)| ≤ 2 / (q : ℝ) := by
            have hr_lt : (r.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt r.isLt)
            have hδr : |δ * (r.val : ℝ)| ≤ 1 / (q : ℝ) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.val : ℝ))]
              calc |δ| * (r.val : ℝ) ≤ (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
                    mul_le_mul hδ_le hr_lt (Nat.cast_nonneg _) (by positivity)
                _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
            calc |η + δ * (r.val : ℝ)| ≤ |η| + |δ * (r.val : ℝ)| := abs_add_le _ _
              _ = η + |δ * (r.val : ℝ)| := by rw [abs_of_nonneg hη_lo]
              _ ≤ 1 / (q : ℝ) + 1 / (q : ℝ) := by linarith
              _ = 2 / (q : ℝ) := by ring
          have hdist_ge : ((k - 2 : ℕ) : ℝ) / (q : ℝ) ≤
              distInt (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ)) := by
            rw [hθ_eq, show ((mZ : ℝ) + (t : ℝ) / (q : ℝ)) + (η + δ * (r.val : ℝ)) =
                ((mZ : ℝ) + (t : ℝ) / (q : ℝ)) - (-(η + δ * (r.val : ℝ))) by ring]
            have hsub := distInt_sub_ge ((mZ : ℝ) + (t : ℝ) / (q : ℝ)) (-(η + δ * (r.val : ℝ)))
            rw [hdist_tq, distInt_neg] at hsub
            have hle_abs := distInt_le_abs (η + δ * (r.val : ℝ))
            have hcast : ((k - 2 : ℕ) : ℝ) / (q : ℝ) = (k : ℝ) / (q : ℝ) - 2 / (q : ℝ) := by
              rw [Nat.cast_sub (by omega : 2 ≤ k), sub_div]; norm_num
            linarith
          have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
          have hdist_pos : 0 < distInt (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ)) :=
            lt_of_lt_of_le (div_pos hk2_pos hq_pos) hdist_ge
          calc geomBound (Y + 1) (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ))
              ≤ 1 / (2 * distInt (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ))) :=
                geomBound_le_inv (Y + 1) hdist_pos
            _ ≤ 1 / (2 * (((k - 2 : ℕ) : ℝ) / (q : ℝ))) :=
                one_div_le_one_div_of_le (by positivity) (by linarith)
            _ = (q : ℝ) / (2 * ((k - 2 : ℕ) : ℝ)) := by field_simp [hq_pos.ne', hk2_pos.ne']
      -- Reindex sum over `Fin q` via `tMap`, split into bad, lower-good, upper-good
      have hsum_reindex : ∑ r ∈ Finset.range q, geomBound (Y + 1) (θ * ((x₀ + (r : ℤ) : ℤ) : ℝ)) ≤
          ∑ t : Fin q, fT t := by
        rw [← Fin.sum_univ_eq_sum_range]
        calc ∑ r : Fin q, geomBound (Y + 1) (θ * ((x₀ + (r.val : ℤ) : ℤ) : ℝ))
            ≤ ∑ r : Fin q, fT (tMap r) := Finset.sum_le_sum fun r _ => hterm_le r
          _ = ∑ t : Fin q, fT t :=
                Fintype.sum_bijective tMap htMap_bij (fun r => fT (tMap r)) fT (fun _ => rfl)
      set Bad : Finset (Fin q) := Finset.univ.filter (fun t : Fin q => t.val ≤ 2 ∨ q - 2 ≤ t.val)
      set GoodLo : Finset (Fin q) := Finset.univ.filter (fun t : Fin q => 3 ≤ t.val ∧ t.val ≤ q / 2)
      set GoodHi : Finset (Fin q) := Finset.univ.filter (fun t : Fin q => q / 2 < t.val ∧ t.val ≤ q - 3)
      have hpart : (Finset.univ : Finset (Fin q)) ⊆ Bad ∪ (GoodLo ∪ GoodHi) := by
        intro t _
        simp only [Finset.mem_union, Bad, GoodLo, GoodHi, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hfT_nn : ∀ t : Fin q, 0 ≤ fT t := by
        intro t; dsimp only [fT]; split_ifs <;> positivity
      have hBad_card : Bad.card ≤ 5 := by
        have hsub : Bad.image Fin.val ⊆ {0, 1, 2, q - 2, q - 1} := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
          have hcond := (Finset.mem_filter.mp ht).2
          have hlt := t.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [← Finset.card_image_of_injective Bad Fin.val_injective]
        have hfive : ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 5 := by
          calc ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card
              ≤ ({1, 2, q - 2, q - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ (({2, q - 2, q - 1} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ ((({q - 2, q - 1} : Finset ℕ).card + 1) + 1) + 1 := by
                have := Finset.card_insert_le 2 ({q - 2, q - 1} : Finset ℕ); omega
            _ ≤ (((({q - 1} : Finset ℕ).card + 1) + 1) + 1) + 1 := by
                have := Finset.card_insert_le (q - 2) ({q - 1} : Finset ℕ); omega
            _ = 5 := by simp
        exact (Finset.card_le_card hsub).trans hfive
      have hBad_sum : ∑ t ∈ Bad, fT t ≤ 5 * ((Y : ℝ) + 1) := by
        calc ∑ t ∈ Bad, fT t ≤ ∑ _t ∈ Bad, ((Y : ℝ) + 1) := Finset.sum_le_sum fun t ht => by
              dsimp only [fT]; simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]; exact le_rfl
          _ = (Bad.card : ℝ) * ((Y : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 5 * ((Y : ℝ) + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) (by positivity)
      have hGoodLo_sum : ∑ t ∈ GoodLo, fT t ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) := by
        have hmap : ∑ t ∈ GoodLo, fT t =
            ∑ m ∈ GoodLo.image (fun t : Fin q => t.val - 2), (q : ℝ) / (2 * (m : ℝ)) := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro t ht
            have hcond := (Finset.mem_filter.mp ht).2
            have hnb : ¬ (t.val ≤ 2 ∨ q - 2 ≤ t.val) := by omega
            dsimp only [fT]; simp only [hnb, ↓reduceIte]
            have hmin : min t.val (q - t.val) = t.val := min_eq_left (by omega)
            rw [hmin]
          · intro t₁ ht₁ t₂ ht₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            exact Fin.ext (by omega)
        have hsub : GoodLo.image (fun t : Fin q => t.val - 2) ⊆ Finset.Icc 1 q := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
          have h1 := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_Icc]; omega
        calc ∑ t ∈ GoodLo, fT t
            = ∑ m ∈ GoodLo.image (fun t : Fin q => t.val - 2), (q : ℝ) / (2 * (m : ℝ)) := hmap
          _ ≤ ∑ m ∈ Finset.Icc 1 q, (q : ℝ) / (2 * (m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ((q : ℝ) / 2) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hq) (by positivity)
      have hGoodHi_sum : ∑ t ∈ GoodHi, fT t ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) := by
        have hmap : ∑ t ∈ GoodHi, fT t =
            ∑ m ∈ GoodHi.image (fun t : Fin q => q - t.val - 2), (q : ℝ) / (2 * (m : ℝ)) := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro t ht
            have hcond := (Finset.mem_filter.mp ht).2
            have hnb : ¬ (t.val ≤ 2 ∨ q - 2 ≤ t.val) := by omega
            dsimp only [fT]; simp only [hnb, ↓reduceIte]
            have hmin : min t.val (q - t.val) = q - t.val := min_eq_right (by omega)
            rw [hmin]
          · intro t₁ ht₁ t₂ ht₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            exact Fin.ext (by omega)
        have hsub : GoodHi.image (fun t : Fin q => q - t.val - 2) ⊆ Finset.Icc 1 q := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
          have h1 := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_Icc]; omega
        calc ∑ t ∈ GoodHi, fT t
            = ∑ m ∈ GoodHi.image (fun t : Fin q => q - t.val - 2), (q : ℝ) / (2 * (m : ℝ)) := hmap
          _ ≤ ∑ m ∈ Finset.Icc 1 q, (q : ℝ) / (2 * (m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ((q : ℝ) / 2) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hq) (by positivity)
      have hdisj_lh : Disjoint GoodLo GoodHi := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hdisj_bg : Disjoint Bad (GoodLo ∪ GoodHi) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have hb := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h2 | h2
        · have := (Finset.mem_filter.mp h2).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have htot : ∑ t : Fin q, fT t ≤ ∑ t ∈ Bad, fT t + (∑ t ∈ GoodLo, fT t + ∑ t ∈ GoodHi, fT t) := by
        calc ∑ t : Fin q, fT t
            ≤ ∑ t ∈ Bad ∪ (GoodLo ∪ GoodHi), fT t :=
              Finset.sum_le_sum_of_subset_of_nonneg hpart fun t _ _ => hfT_nn t
          _ = ∑ t ∈ Bad, fT t + (∑ t ∈ GoodLo, fT t + ∑ t ∈ GoodHi, fT t) := by
              rw [Finset.sum_union hdisj_bg, Finset.sum_union hdisj_lh]
      linarith
  -- Cover `Icc (-Y) Y` by `K = (2 * Y) / q + 1` disjoint blocks of length `q`
  set K := (2 * Y) / q + 1
  let block : ℕ → Finset ℤ := fun m =>
    (Finset.range q).image (fun r : ℕ => (-(Y : ℤ)) + (m : ℤ) * (q : ℤ) + (r : ℤ))
  have hcover : Finset.Icc (-(Y : ℤ)) (Y : ℤ) ⊆ (Finset.range K).biUnion block := by
    intro y hy
    have hy' := Finset.mem_Icc.mp hy
    set n : ℕ := (y + (Y : ℤ)).toNat
    have hn_eq : (n : ℤ) = y + (Y : ℤ) := Int.toNat_of_nonneg (by omega)
    have hn_le : n ≤ 2 * Y := by omega
    have hm_lt : n / q < K := by
      have : n / q ≤ (2 * Y) / q := Nat.div_le_div_right hn_le
      dsimp [K]; omega
    have hr_lt : n % q < q := Nat.mod_lt n (by omega)
    refine Finset.mem_biUnion.mpr ⟨n / q, Finset.mem_range.mpr hm_lt,
      Finset.mem_image.mpr ⟨n % q, Finset.mem_range.mpr hr_lt, ?_⟩⟩
    have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
    have hdivZ : (q : ℤ) * ((n / q : ℕ) : ℤ) + ((n % q : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
    linarith
  have hblock_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) block := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun, block]
    rw [Finset.disjoint_left]
    intro y h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
    have hr1' : r₁ < q := Finset.mem_range.mp hr₁
    have hr2' : r₂ < q := Finset.mem_range.mp hr₂
    have heqN : m₁ * q + r₁ = m₂ * q + r₂ := by omega
    have hdiv1 : (m₁ * q + r₁) / q = m₁ := by
      rw [mul_comm m₁ q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hr1', add_zero]
    have hdiv2 : (m₂ * q + r₂) / q = m₂ := by
      rw [mul_comm m₂ q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hr2', add_zero]
    exact hne (by rw [← hdiv1, ← hdiv2, heqN])
  have hsum_cover : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), geomBound (Y + 1) (θ * (y : ℝ)) ≤
      (K : ℝ) * (5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    calc ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), geomBound (Y + 1) (θ * (y : ℝ))
        ≤ ∑ y ∈ (Finset.range K).biUnion block, geomBound (Y + 1) (θ * (y : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => geomBound_nonneg _ _
      _ = ∑ m ∈ Finset.range K, ∑ y ∈ block m, geomBound (Y + 1) (θ * (y : ℝ)) :=
          Finset.sum_biUnion hblock_disj
      _ = ∑ m ∈ Finset.range K,
            ∑ r ∈ Finset.range q, geomBound (Y + 1) (θ * (((-(Y : ℤ) + (m : ℤ) * (q : ℤ)) + (r : ℤ) : ℤ) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro m _
          dsimp only [block]
          rw [Finset.sum_image]
          intro r₁ _ r₂ _ h; dsimp only at h; omega
      _ ≤ ∑ _m ∈ Finset.range K, (5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
          Finset.sum_le_sum fun m _ => hblock (-(Y : ℤ) + (m : ℤ) * (q : ℤ))
      _ = (K : ℝ) * (5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_le : (K : ℝ) ≤ 3 * (Y : ℝ) / (q : ℝ) := by
    have hdiv : (((2 * Y) / q : ℕ) : ℝ) ≤ 2 * (Y : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * Y) q
    have h1 : (1 : ℝ) ≤ (Y : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqY)
    dsimp [K]; push_cast
    have : 2 * (Y : ℝ) / (q : ℝ) + (Y : ℝ) / (q : ℝ) = 3 * (Y : ℝ) / (q : ℝ) := by ring
    linarith
  have hY1 : (Y : ℝ) + 1 ≤ 2 * (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith
  calc ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), geomBound (Y + 1) (θ * (y : ℝ))
      ≤ (K : ℝ) * (5 * ((Y : ℝ) + 1) + (q : ℝ) * (1 + Real.log (q : ℝ))) := hsum_cover
    _ ≤ (3 * (Y : ℝ) / (q : ℝ)) * (10 * (Y : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul hK_le (by linarith) (by positivity) (by positivity)
    _ = (Y : ℝ) ^ 2 * (30 / (q : ℝ) + 3 * (1 + Real.log (q : ℝ)) / (Y : ℝ)) := by
        field_simp [hq_pos.ne', hY_pos.ne']; ring

/-! ## Section 8: End-to-End Uniform Polynomial Weyl Sum Bound (R2 Theorem 5, eq. (4)) -/

/-- **Bilinear translation-averaging inequality:**
for any bounded function `f : ℤ → ℂ` with `‖f z‖ ≤ 1`,
`‖∑_{t=1}^B f(t)‖ ≤ M^{-2} ∑_{t=1}^B ‖∑_{u=1}^M ∑_{v=1}^M f(t + uv)‖ + 2 M²`. -/
theorem weyl_shift_average_le {B M : ℕ} (_hB : 1 ≤ B) (hM : 1 ≤ M)
    (f : ℤ → ℂ) (hf : ∀ z : ℤ, ‖f z‖ ≤ 1) :
    ‖∑ t ∈ Finset.Icc 1 B, f (t : ℤ)‖ ≤
      (1 / ((M : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 B,
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, f ((t : ℤ) + u * v)‖ +
      2 * (M : ℝ) ^ 2 := by
  classical
  have hshift_err : ∀ h : ℕ,
      ‖(∑ t ∈ Finset.Icc 1 B, f (t : ℤ)) - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + (h : ℤ))‖ ≤
        2 * (h : ℝ) := by
    intro h
    set S1 := Finset.Icc 1 B
    set S2 := Finset.Icc (1 + h) (B + h)
    have hbij : ∑ t ∈ S1, f ((t : ℤ) + (h : ℤ)) = ∑ t ∈ S2, f (t : ℤ) := by
      refine Finset.sum_bij (fun t _ => t + h) ?_ ?_ ?_ ?_
      · intro t ht; simp only [S1, S2, Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ _ t₂ _ heq; omega
      · intro t ht
        simp only [S1, S2, Finset.mem_Icc] at ht ⊢
        exact ⟨t - h, ⟨by omega, by omega⟩, by omega⟩
      · intro t _; push_cast; rfl
    rw [hbij]
    have hsplit1 : ∑ t ∈ S1, f (t : ℤ) =
        ∑ t ∈ S1 ∩ S2, f (t : ℤ) + ∑ t ∈ S1 \ S2, f (t : ℤ) := by
      have hu : S1 ∩ S2 ∪ S1 \ S2 = S1 := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hu]
    have hsplit2 : ∑ t ∈ S2, f (t : ℤ) =
        ∑ t ∈ S1 ∩ S2, f (t : ℤ) + ∑ t ∈ S2 \ S1, f (t : ℤ) := by
      have hu : S1 ∩ S2 ∪ S2 \ S1 = S2 := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1), hu]
    have hsub1 : S1 \ S2 ⊆ Finset.Icc 1 h := by
      intro t ht
      simp only [Finset.mem_sdiff, S1, S2, Finset.mem_Icc] at ht ⊢
      omega
    have hsub2 : S2 \ S1 ⊆ Finset.Icc (B + 1) (B + h) := by
      intro t ht
      simp only [Finset.mem_sdiff, S1, S2, Finset.mem_Icc] at ht ⊢
      omega
    have hc1 : (S1 \ S2).card ≤ h := (Finset.card_le_card hsub1).trans (by simp)
    have hc2 : (S2 \ S1).card ≤ h := (Finset.card_le_card hsub2).trans (by simp [Nat.card_Icc])
    rw [hsplit1, hsplit2, add_sub_add_left_eq_sub]
    calc ‖∑ t ∈ S1 \ S2, f (t : ℤ) - ∑ t ∈ S2 \ S1, f (t : ℤ)‖
        ≤ ‖∑ t ∈ S1 \ S2, f (t : ℤ)‖ + ‖∑ t ∈ S2 \ S1, f (t : ℤ)‖ := norm_sub_le _ _
      _ ≤ (∑ _t ∈ S1 \ S2, (1 : ℝ)) + (∑ _t ∈ S2 \ S1, (1 : ℝ)) :=
          add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hf _))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hf _))
      _ = ((S1 \ S2).card : ℝ) + ((S2 \ S1).card : ℝ) := by simp
      _ ≤ (h : ℝ) + (h : ℝ) := add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)
      _ = 2 * (h : ℝ) := by ring
  have hcard_box : (intBox M).card = M := by simp only [intBox, Int.card_Icc]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hM_pos 2
  set S : ℂ := ∑ t ∈ Finset.Icc 1 B, f (t : ℤ)
  have hdecomp : (((M : ℝ) ^ 2 : ℝ) : ℂ) * S =
      (∑ t ∈ Finset.Icc 1 B, ∑ u ∈ intBox M, ∑ v ∈ intBox M, f ((t : ℤ) + u * v)) +
      (∑ u ∈ intBox M, ∑ v ∈ intBox M,
        (S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v))) := by
    have hconst : ∑ _u ∈ intBox M, ∑ _v ∈ intBox M, S = (((M : ℝ) ^ 2 : ℝ) : ℂ) * S := by
      simp [hcard_box, sq, mul_assoc]
    rw [← hconst]
    simp_rw [Finset.sum_sub_distrib]
    have hswap : ∑ t ∈ Finset.Icc 1 B, ∑ u ∈ intBox M, ∑ v ∈ intBox M, f ((t : ℤ) + u * v) =
        ∑ u ∈ intBox M, ∑ v ∈ intBox M, ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    rw [hswap]; ring
  have hmul_bound : (M : ℝ) ^ 2 * ‖S‖ ≤
      (∑ t ∈ Finset.Icc 1 B, ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, f ((t : ℤ) + u * v)‖) +
      (M : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2) := by
    have hnorm_lhs : ‖(((M : ℝ) ^ 2 : ℝ) : ℂ) * S‖ = (M : ℝ) ^ 2 * ‖S‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM2_pos.le]
    rw [← hnorm_lhs, hdecomp]
    have herr_sum : ‖∑ u ∈ intBox M, ∑ v ∈ intBox M,
        (S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v))‖ ≤ (M : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2) := by
      calc ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, (S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v))‖
          ≤ ∑ u ∈ intBox M, ∑ v ∈ intBox M, ‖S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _u ∈ intBox M, ∑ _v ∈ intBox M, (2 * (M : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            have hu' := Finset.mem_Icc.mp hu
            have hv' := Finset.mem_Icc.mp hv
            set h : ℕ := (u * v).toNat
            have hh_eq : (h : ℤ) = u * v := Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))
            have hh_le : h ≤ M ^ 2 := by
              have hZ : (h : ℤ) ≤ ((M ^ 2 : ℕ) : ℤ) := by
                rw [hh_eq]; push_cast; rw [sq]; exact mul_le_mul hu'.2 hv'.2 (by omega) (by omega)
              exact_mod_cast hZ
            calc ‖S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + u * v)‖
                = ‖S - ∑ t ∈ Finset.Icc 1 B, f ((t : ℤ) + (h : ℤ))‖ := by rw [hh_eq]
              _ ≤ 2 * (h : ℝ) := hshift_err h
              _ ≤ 2 * (M : ℝ) ^ 2 := by
                  have : (h : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hh_le
                  linarith
        _ = (M : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2) := by
            simp only [Finset.sum_const, hcard_box, nsmul_eq_mul]; ring
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) herr_sum)
  have hdiv := div_le_div_of_nonneg_right hmul_bound hM2_pos.le
  rw [mul_div_cancel_left₀ _ hM2_pos.ne', add_div, mul_div_cancel_left₀ _ hM2_pos.ne'] at hdiv
  simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv

private theorem one_add_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 2 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxpos)
  rw [Real.log_sqrt hxpos.le] at h
  linarith

private theorem log_sq_le_sixteen_rpow_half {B : ℝ} (hB : 1 ≤ B) :
    Real.log B ^ 2 ≤ 16 * B ^ (1 / 2 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hBpos (1 / 4 : ℝ))
  rw [Real.log_rpow hBpos] at h
  have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog_le : Real.log B ≤ 4 * B ^ (1 / 4 : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
  rw [mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hBpos.le] at hsq
  norm_num at hsq
  exact hsq

private theorem two_mul_le_two_pow {d : ℕ} (hd : 2 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

/-- Uniform `(2 s²)`-th root bound on the combined VMVT + coordinate-sum prefactor:
for every `R ≥ 1` and `d ≥ 2`, with `s = (R + 12) d²`, the root prefactor is `≤ 288`. -/
private theorem vmvt_prefactor_root_le {R d : ℕ} (_hR : 1 ≤ R) (hd : 2 ≤ d) :
    let s : ℕ := (R + 12) * d ^ 2
    ((((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3)) ^ 2 *
      (36 : ℝ) ^ d * (s : ℝ) ^ (2 * d)) ^ (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 288 := by
  intro s
  have hs_pos : 1 ≤ s := by dsimp [s]; nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have h2s2_pos : (0 : ℝ) < ((2 * s ^ 2 : ℕ) : ℝ) := by positivity
  have h2d_ge1 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  -- Piece 1: `((2d)^((2R^2 + 22R + 13) d^3))^2` raised to `1 / (2 s^2)` is `≤ 4`
  have hp1 : ((((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3)) ^ 2) ^
      (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 4 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hexp : (((2 * R ^ 2 + 22 * R + 13) * d ^ 3 * 2 : ℕ) : ℝ) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤
        2 / (d : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ h2s2_pos hd_pos]
      dsimp [s]; push_cast
      have hpoly : (2 * (R : ℝ) ^ 2 + 22 * (R : ℝ) + 13) ≤ 2 * ((R : ℝ) + 12) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      have hd4 : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
      nlinarith
    have h2d_le : ((2 * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast two_mul_le_two_pow hd
    calc ((2 * d : ℕ) : ℝ) ^ ((((2 * R ^ 2 + 22 * R + 13) * d ^ 3 * 2 : ℕ) : ℝ) *
            (1 / ((2 * s ^ 2 : ℕ) : ℝ)))
        ≤ ((2 * d : ℕ) : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le h2d_ge1 hexp
      _ ≤ ((2 : ℝ) ^ d) ^ (2 / (d : ℝ)) := Real.rpow_le_rpow (by linarith) h2d_le (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) * (2 / (d : ℝ))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 4 := by
          have : (d : ℝ) * (2 / (d : ℝ)) = (2 : ℝ) := by field_simp [hd_pos.ne']
          rw [this]; norm_num
  -- Piece 2: `(36^d)^(1 / (2 s^2)) ≤ 36`
  have hp2 : ((36 : ℝ) ^ d) ^ (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (d : ℝ) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one h2s2_pos]
      have hN : d ≤ 2 * s ^ 2 := by
        have hds : d ≤ s := by dsimp [s]; nlinarith
        nlinarith
      exact_mod_cast hN
    calc (36 : ℝ) ^ ((d : ℝ) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)))
        ≤ (36 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 36 := Real.rpow_one _
  -- Piece 3: `(s^(2 d))^(1 / (2 s^2)) ≤ 2`
  have hp3 : ((s : ℝ) ^ (2 * d)) ^ (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_posR.le]
    have hexp : ((2 * d : ℕ) : ℝ) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 1 / (s : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ h2s2_pos hs_posR]
      have hN : 2 * d * s ≤ 2 * s ^ 2 := by
        have hd_le_s : d ≤ s := by dsimp [s]; nlinarith
        nlinarith
      have hR' : ((2 * d * s : ℕ) : ℝ) ≤ ((2 * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hN
      push_cast at hR' ⊢; linarith
    have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (s : ℝ) ^ (((2 * d : ℕ) : ℝ) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)))
        ≤ (s : ℝ) ^ (1 / (s : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs_pos) hexp
      _ ≤ ((2 : ℝ) ^ s) ^ (1 / (s : ℝ)) := Real.rpow_le_rpow hs_posR.le hs_le (by positivity)
      _ = (2 : ℝ) ^ ((s : ℝ) * (1 / (s : ℝ))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by rw [mul_one_div_cancel hs_posR.ne', Real.rpow_one]
  -- Combine via `Real.mul_rpow`
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have h12 : ((((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3)) ^ 2) ^
      (1 / ((2 * s ^ 2 : ℕ) : ℝ)) * ((36 : ℝ) ^ d) ^ (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 4 * 36 :=
    mul_le_mul hp1 hp2 (by positivity) (by norm_num)
  calc _ ≤ (4 * 36) * 2 := mul_le_mul h12 hp3 (by positivity) (by norm_num)
    _ = 288 := by norm_num

/-- **Good-shift bilinear exponential sum bound:**
combines `bilinear_double_sum_bound`, `uniform_vmvt`, and `coord_weyl_sum_bound` across all high
indices `j ∈ highIndices d K`. -/
private theorem good_shift_bilinear_bound {d T K M : ℕ}
    (hd : 2 ≤ d) (hT : 2 ≤ T) (hK : 64 * T ≤ K) (hM : 2 ≤ M)
    (β : Fin d → ℝ)
    (hdir : ∀ j : Fin d, (j.val + 1) ∈ highIndices d K → ∃ (q' : ℕ) (a : ℤ),
      1 ≤ q' ∧ q' ≤ M ^ (j.val + 1) ∧ Nat.Coprime a.natAbs q' ∧
      |(q' : ℝ) * β j - (a : ℝ)| ≤ 1 / (M : ℝ) ^ (j.val + 1) ∧
      (M : ℝ) ^ ((d : ℝ) / (2 * (T : ℝ))) ≤ (q' : ℝ)) :
    let R := Nat.log 2 (8 * T * K) + 1
    (1 / ((M : ℝ) ^ 2)) *
      ‖∑ u ∈ intBox M, ∑ v ∈ intBox M,
        eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))‖ ≤
      288 * (M : ℝ) ^ (-1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) := by
  intro R
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  set s : ℕ := (R + 12) * d ^ 2
  set D : ℕ := d * (d + 1) / 2
  have hs1 : 1 ≤ s := by dsimp [s]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h2D : 2 * D = d * (d + 1) := by
    dsimp [D]
    have hev : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' hev
  have hD_le_d2 : D ≤ d ^ 2 := by nlinarith
  have hD_le_2s : D ≤ 2 * s := by dsimp [s]; nlinarith
  have h4s_le : 4 * s ≤ 4 * s ^ 2 := by nlinarith
  have hsum_idx : ∑ j : Fin d, (j.val + 1) = D := by
    have h1 : ∑ j : Fin d, (j.val + 1) = ∑ k ∈ Finset.range d, (k + 1) :=
      Fin.sum_univ_eq_sum_range (fun k => k + 1) d
    rw [h1, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    have h2 : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
      have hev : 2 ∣ d * (d - 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by zify [show 1 ≤ 2 * k by omega, show 1 ≤ k + k by omega]; ring⟩
        · exact ⟨(2 * k + 1) * k, by zify [show 1 ≤ 2 * k + 1 by omega]; ring⟩
      exact Nat.mul_div_cancel' hev
    have h3 : d * (d - 1) + 2 * d = d * (d + 1) := by zify [show 1 ≤ d by omega]; ring
    omega
  -- Apply `bilinear_double_sum_bound` and `uniform_vmvt`
  set W : ℂ := ∑ u ∈ intBox M, ∑ v ∈ intBox M,
    eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))
  let Y : Fin d → ℕ := fun j => s * M ^ (j.val + 1)
  have hbil := bilinear_double_sum_bound (by omega : 1 ≤ d) hs1 hM1 β
  have hvmvt := uniform_vmvt hR1 hd hM1
  -- Coordinate-wise upper bound on `∑_{y = -Y j}^{Y j} geomBound (Y j + 1) (β j * y)`
  let savingFac : Fin d → ℝ := fun j =>
    if (j.val + 1) ∈ highIndices d K then (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) else 1
  have hcoord : ∀ j : Fin d,
      ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), geomBound (Y j + 1) (β j * (y : ℝ)) ≤
        36 * (Y j : ℝ) ^ 2 * savingFac j := by
    intro j
    have hYj1 : 1 ≤ Y j := by dsimp [Y]; exact Nat.mul_pos hs1 (pow_pos (by omega) _)
    have hYj_pos : (0 : ℝ) < (Y j : ℝ) := by exact_mod_cast hYj1
    by_cases hjH : (j.val + 1) ∈ highIndices d K
    · dsimp only [savingFac]; simp only [hjH, ↓reduceIte]
      obtain ⟨q', a, hq'1, hq'le, hcop, happrox_M, hq'_lo⟩ := hdir j hjH
      have hq'leY : q' ≤ Y j := by
        calc q' ≤ M ^ (j.val + 1) := hq'le
          _ = 1 * M ^ (j.val + 1) := (one_mul _).symm
          _ ≤ s * M ^ (j.val + 1) := Nat.mul_le_mul_right _ hs1
      have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
      have happrox_q' : |(q' : ℝ) * β j - (a : ℝ)| ≤ 1 / (q' : ℝ) :=
        happrox_M.trans (one_div_le_one_div_of_le hq'pos (by exact_mod_cast hq'le))
      have hcw := coord_weyl_sum_bound hYj1 hq'1 hq'leY hcop happrox_q'
      have hterm1 : 30 / (q' : ℝ) ≤ 30 * (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) := by
        rw [Real.rpow_neg hMpos.le, div_eq_mul_inv]
        have : (q' : ℝ)⁻¹ ≤ ((M : ℝ) ^ ((d : ℝ) / (2 * (T : ℝ))))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hMpos _) hq'_lo
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      have hterm2 : 3 * (1 + Real.log (q' : ℝ)) / (Y j : ℝ) ≤
          6 * (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) := by
        have h1log : 1 + Real.log (q' : ℝ) ≤ 2 * Real.sqrt (q' : ℝ) :=
          one_add_log_le_two_sqrt (by exact_mod_cast hq'1)
        have hsqrt_le : Real.sqrt (q' : ℝ) ≤ Real.sqrt ((M : ℝ) ^ (j.val + 1)) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hq'le)
        have hMj_le_Yj : (M : ℝ) ^ (j.val + 1) ≤ (Y j : ℝ) := by
          have : M ^ (j.val + 1) ≤ Y j := by
            calc M ^ (j.val + 1) = 1 * M ^ (j.val + 1) := (one_mul _).symm
              _ ≤ s * M ^ (j.val + 1) := Nat.mul_le_mul_right _ hs1
          exact_mod_cast this
        have hMj_pos : (0 : ℝ) < (M : ℝ) ^ (j.val + 1) := pow_pos hMpos _
        have hratio : Real.sqrt ((M : ℝ) ^ (j.val + 1)) / (M : ℝ) ^ (j.val + 1) =
            (M : ℝ) ^ (-(((j.val + 1 : ℕ) : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M : ℝ) (j.val + 1),
            ← Real.rpow_mul hMpos.le, ← Real.rpow_sub hMpos]
          congr 1; ring
        have hj_half : (d : ℝ) / (2 * (T : ℝ)) ≤ ((j.val + 1 : ℕ) : ℝ) / 2 := by
          have hband := (Finset.mem_filter.mp hjH).2
          have hK2 : 2 ≤ K := by omega
          have h2j : d ≤ 2 * (j.val + 1) := by
            have hKm : (K - 1) * d = K * d - d := by rw [Nat.sub_mul, one_mul]
            have hKd : K * (d - (j.val + 1)) ≤ d := by
              have : j.val + 1 ≤ d := j.isLt
              rw [Nat.mul_sub]; omega
            have h2d : 2 * (d - (j.val + 1)) ≤ d := (Nat.mul_le_mul_right _ hK2).trans hKd
            omega
          have h2jR : (d : ℝ) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast h2j
          have hT2R : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
          calc (d : ℝ) / (2 * (T : ℝ)) ≤ (d : ℝ) / 4 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) (by linarith)
            _ ≤ ((j.val + 1 : ℕ) : ℝ) / 2 := by linarith
        have hpow_le : (M : ℝ) ^ (-(((j.val + 1 : ℕ) : ℝ) / 2)) ≤
            (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le hMge1 (by linarith)
        calc 3 * (1 + Real.log (q' : ℝ)) / (Y j : ℝ)
            ≤ 3 * (2 * Real.sqrt ((M : ℝ) ^ (j.val + 1))) / (M : ℝ) ^ (j.val + 1) := by
              have hnum : 3 * (1 + Real.log (q' : ℝ)) ≤ 3 * (2 * Real.sqrt ((M : ℝ) ^ (j.val + 1))) := by
                linarith
              exact (div_le_div_of_nonneg_right hnum hYj_pos.le).trans
                (div_le_div_of_nonneg_left (by positivity) hMj_pos hMj_le_Yj)
          _ = 6 * (Real.sqrt ((M : ℝ) ^ (j.val + 1)) / (M : ℝ) ^ (j.val + 1)) := by ring
          _ = 6 * (M : ℝ) ^ (-(((j.val + 1 : ℕ) : ℝ) / 2)) := by rw [hratio]
          _ ≤ 6 * (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) :=
                mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      calc ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), geomBound (Y j + 1) (β j * (y : ℝ))
          ≤ (Y j : ℝ) ^ 2 * (30 / (q' : ℝ) + 3 * (1 + Real.log (q' : ℝ)) / (Y j : ℝ)) := hcw
        _ ≤ (Y j : ℝ) ^ 2 * (36 * (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ))))) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = 36 * (Y j : ℝ) ^ 2 * (M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ)))) := by ring
    · dsimp only [savingFac]; simp only [hjH, ↓reduceIte, mul_one]
      have hcardIcc : ((Finset.Icc (-(Y j : ℤ)) (Y j : ℤ)).card : ℝ) = 2 * (Y j : ℝ) + 1 := by
        rw [Int.card_Icc]
        have : ((Y j : ℤ) + 1 - -(Y j : ℤ)).toNat = 2 * Y j + 1 := by omega
        rw [this]; push_cast; ring
      have hY1 : (1 : ℝ) ≤ (Y j : ℝ) := by exact_mod_cast hYj1
      calc ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), geomBound (Y j + 1) (β j * (y : ℝ))
          ≤ ∑ _y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), ((Y j + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun _ _ => geomBound_le_card _ _
        _ = (2 * (Y j : ℝ) + 1) * ((Y j : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]; push_cast; rfl
        _ ≤ 36 * (Y j : ℝ) ^ 2 := by nlinarith
  -- Multiply `hcoord` across `j : Fin d`
  have hprod_Y : ∏ j : Fin d, (Y j : ℝ) ^ 2 = (s : ℝ) ^ (2 * d) * (M : ℝ) ^ (2 * D) := by
    have hterm : ∀ j : Fin d, (Y j : ℝ) ^ 2 = (s : ℝ) ^ 2 * (M : ℝ) ^ (2 * (j.val + 1)) := by
      intro j; dsimp [Y]; push_cast; rw [mul_pow, ← pow_mul, mul_comm (j.val + 1) 2]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_idx]
  have hprod_sav : ∏ j : Fin d, savingFac j ≤ (M : ℝ) ^ (-((d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ)))) := by
    set Hfin := (Finset.univ : Finset (Fin d)).filter (fun j => (j.val + 1) ∈ highIndices d K)
    have hHcard : Hfin.card = (highIndices d K).card := by
      refine Finset.card_bij (fun j _ => j.val + 1) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro m hm
        have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp only; omega⟩
        have : m - 1 + 1 = m := by omega
        simpa [this] using hm
    have hprod_eq : ∏ j : Fin d, savingFac j =
        ((M : ℝ) ^ (-((d : ℝ) / (2 * (T : ℝ))))) ^ Hfin.card := by
      dsimp only [savingFac]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hprod_eq, hHcard, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hMge1
    have hcard_lo := highIndices_card_lower (by omega : 1 ≤ d) (by omega : 1 ≤ K)
    have hcard_loR : (d : ℝ) ≤ (K : ℝ) * ((highIndices d K).card : ℝ) := by exact_mod_cast hcard_lo
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have h1 : (d : ℝ) / (K : ℝ) ≤ ((highIndices d K).card : ℝ) :=
      (div_le_iff₀' hKpos).mpr hcard_loR
    have h2 : (d : ℝ) / (2 * (T : ℝ)) * ((d : ℝ) / (K : ℝ)) ≤
        (d : ℝ) / (2 * (T : ℝ)) * ((highIndices d K).card : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (d : ℝ) / (2 * (T : ℝ)) * ((d : ℝ) / (K : ℝ)) =
        (d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ)) := by ring
    linarith
  have hprod_all :
      ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), geomBound (Y j + 1) (β j * (y : ℝ)) ≤
        (36 : ℝ) ^ d * (s : ℝ) ^ (2 * d) * (M : ℝ) ^ (2 * D) *
          (M : ℝ) ^ (-((d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ)))) := by
    have hnn : ∀ j : Fin d, 0 ≤ ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
        geomBound (Y j + 1) (β j * (y : ℝ)) :=
      fun j => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _
    calc ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ), geomBound (Y j + 1) (β j * (y : ℝ))
        ≤ ∏ j : Fin d, (36 * (Y j : ℝ) ^ 2 * savingFac j) :=
          real_prod_le_prod Finset.univ (fun j _ => hnn j) (fun j _ => hcoord j)
      _ = (36 : ℝ) ^ d * (∏ j : Fin d, (Y j : ℝ) ^ 2) * (∏ j : Fin d, savingFac j) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (36 : ℝ) ^ d * (s : ℝ) ^ (2 * d) * (M : ℝ) ^ (2 * D) * (∏ j : Fin d, savingFac j) := by
          rw [hprod_Y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_sav (by positivity)
  -- Check `2 * exp (-R) ≤ 1 / (4 * T * K)`
  have hexpR : 2 * Real.exp (-(R : ℝ)) ≤ 1 / (4 * (T : ℝ) * (K : ℝ)) := by
    have hlt : 8 * T * K < 2 ^ R := by
      dsimp [R]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (8 * T * K)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2pow : (2 : ℝ) ^ R ≤ Real.exp (R : ℝ) := by
      calc (2 : ℝ) ^ R ≤ (Real.exp 1) ^ R := pow_le_pow_left₀ (by norm_num) h2e R
        _ = Real.exp ((R : ℝ) * 1) := (Real.exp_nat_mul 1 R).symm
        _ = Real.exp (R : ℝ) := by rw [mul_one]
    have h8le : 8 * (T : ℝ) * (K : ℝ) ≤ Real.exp (R : ℝ) :=
      (by exact_mod_cast hlt.le : 8 * (T : ℝ) * (K : ℝ) ≤ (2 : ℝ) ^ R).trans h2pow
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (T : ℝ) * (K : ℝ))]
    linarith
  -- Combine into `(‖W‖ / M^2)^(2 s^2) ≤ Pref * M^(-d^2 / (4 T K))`
  set Cvmvt : ℝ := ((2 * d : ℕ) : ℝ) ^ ((2 * R ^ 2 + 22 * R + 13) * d ^ 3)
  have hvmvt_sq : (vinogradovJ s d M : ℝ) ^ 2 ≤
      Cvmvt ^ 2 * (M : ℝ) ^ (2 * ((2 * s - D : ℕ) : ℝ) + 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hvmvt 2
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le] at hsq
    have hexp : (((2 * s - D : ℕ) : ℝ) + (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) * ((2 : ℕ) : ℝ) =
        2 * ((2 * s - D : ℕ) : ℝ) + 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ)) := by push_cast; ring
    rwa [hexp] at hsq
  have hM_combine :
      (M : ℝ) ^ (4 * s ^ 2 - 4 * s) *
        (M : ℝ) ^ (2 * ((2 * s - D : ℕ) : ℝ) + 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) *
        (M : ℝ) ^ (2 * D) * (M : ℝ) ^ (-((d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ)))) ≤
      ((M : ℝ) ^ 2) ^ (2 * s ^ 2) * (M : ℝ) ^ (-((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ)))) := by
    rw [← Real.rpow_natCast (M : ℝ) (4 * s ^ 2 - 4 * s), ← Real.rpow_natCast (M : ℝ) (2 * D),
      ← pow_mul, show 2 * (2 * s ^ 2) = 4 * s ^ 2 by ring,
      ← Real.rpow_natCast (M : ℝ) (4 * s ^ 2),
      ← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
    apply Real.rpow_le_rpow_of_exponent_le hMge1
    have hnat_eq : ((4 * s ^ 2 - 4 * s : ℕ) : ℝ) + 2 * ((2 * s - D : ℕ) : ℝ) + ((2 * D : ℕ) : ℝ) =
        ((4 * s ^ 2 : ℕ) : ℝ) := by
      have hN : (4 * s ^ 2 - 4 * s) + 2 * (2 * s - D) + 2 * D = 4 * s ^ 2 := by omega
      exact_mod_cast hN
    have hdiff : 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ)) ≤ (d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ)) := by
      calc 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))
          = (d : ℝ) ^ 2 * (2 * Real.exp (-(R : ℝ))) := by ring
        _ ≤ (d : ℝ) ^ 2 * (1 / (4 * (T : ℝ) * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hexpR (sq_nonneg _)
        _ = (d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ)) := by ring
    have hquarter : (d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ)) - (d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ)) =
        -((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ))) := by ring
    linarith
  set Pref : ℝ := Cvmvt ^ 2 * (36 : ℝ) ^ d * (s : ℝ) ^ (2 * d)
  have hW_pow : ‖W‖ ^ (2 * s ^ 2) ≤
      ((M : ℝ) ^ 2) ^ (2 * s ^ 2) * (Pref * (M : ℝ) ^ (-((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ))))) := by
    calc ‖W‖ ^ (2 * s ^ 2)
        ≤ (M : ℝ) ^ (4 * s ^ 2 - 4 * s) * (vinogradovJ s d M : ℝ) ^ 2 *
            ∏ j : Fin d, ∑ y ∈ Finset.Icc (-(Y j : ℤ)) (Y j : ℤ),
              geomBound (Y j + 1) (β j * (y : ℝ)) := hbil
      _ ≤ (M : ℝ) ^ (4 * s ^ 2 - 4 * s) *
            (Cvmvt ^ 2 * (M : ℝ) ^ (2 * ((2 * s - D : ℕ) : ℝ) + 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ)))) *
            ((36 : ℝ) ^ d * (s : ℝ) ^ (2 * d) * (M : ℝ) ^ (2 * D) *
              (M : ℝ) ^ (-((d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvmvt_sq (by positivity)) hprod_all
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _)
            (by positivity)
      _ = Pref * ((M : ℝ) ^ (4 * s ^ 2 - 4 * s) *
            (M : ℝ) ^ (2 * ((2 * s - D : ℕ) : ℝ) + 2 * (d : ℝ) ^ 2 * Real.exp (-(R : ℝ))) *
            (M : ℝ) ^ (2 * D) * (M : ℝ) ^ (-((d : ℝ) ^ 2 / (2 * (T : ℝ) * (K : ℝ))))) := by
          dsimp [Pref]; ring
      _ ≤ Pref * (((M : ℝ) ^ 2) ^ (2 * s ^ 2) *
            (M : ℝ) ^ (-((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ))))) :=
          mul_le_mul_of_nonneg_left hM_combine (by positivity)
      _ = _ := by ring
  -- Divide by `(M^2)^(2 s^2)` and take the `(2 s^2)`-th root
  have hnorm_pow : ((1 / (M : ℝ) ^ 2) * ‖W‖) ^ (2 * s ^ 2) ≤
      Pref * (M : ℝ) ^ (-((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ)))) := by
    rw [mul_pow, one_div_pow, one_div]
    have hM2p : (0 : ℝ) < ((M : ℝ) ^ 2) ^ (2 * s ^ 2) := by positivity
    rw [inv_mul_le_iff₀ hM2p]
    exact hW_pow
  have h2s2_pos : (0 : ℝ) < ((2 * s ^ 2 : ℕ) : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg (by positivity) _) hnorm_pow (by positivity : (0 : ℝ) ≤ 1 / ((2 * s ^ 2 : ℕ) : ℝ))
  rw [← Real.rpow_natCast ((1 / (M : ℝ) ^ 2) * ‖W‖), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel h2s2_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hMpos.le _),
    ← Real.rpow_mul hMpos.le] at hroot
  have hpref_le : Pref ^ (1 / ((2 * s ^ 2 : ℕ) : ℝ)) ≤ 288 := vmvt_prefactor_root_le hR1 hd
  have hexp_eq : -((d : ℝ) ^ 2 / (4 * (T : ℝ) * (K : ℝ))) * (1 / ((2 * s ^ 2 : ℕ) : ℝ)) =
      -1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2) := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    have hR12_ne : ((R + 12 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [s]; push_cast
    field_simp [hd_ne, hT_ne, hK_ne, hR12_ne]; ring
  rw [hexp_eq] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_right hpref_le (Real.rpow_nonneg hMpos.le _))

/-- Explicit uniform Weyl saving constant `c(τ) = 1 / (40 · ⌈τ⌉ · K_τ · (R_τ + 12)²)` where
`K_τ = highBandParam τ` and `R_τ = ⌊log₂(8 ⌈τ⌉ K_τ)⌋ + 1`. -/
noncomputable def weylSavingConst (τ : ℝ) : ℝ :=
  let T := Nat.ceil τ
  let K := highBandParam τ
  let R := Nat.log 2 (8 * T * K) + 1
  1 / (40 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2)

theorem weylSavingConst_pos {τ : ℝ} (hτ : 2 ≤ τ) : 0 < weylSavingConst τ := by
  unfold weylSavingConst
  have hT : 2 ≤ Nat.ceil τ := by exact_mod_cast hτ.trans (Nat.le_ceil τ)
  have hK : 1024 ≤ highBandParam τ := le_max_left _ _
  positivity

theorem weylSavingConst_le_half {τ : ℝ} (hτ : 2 ≤ τ) : weylSavingConst τ ≤ 1 / 2 := by
  unfold weylSavingConst
  have hT : (2 : ℝ) ≤ (Nat.ceil τ : ℝ) := hτ.trans (Nat.le_ceil τ)
  have hK : (1024 : ℝ) ≤ (highBandParam τ : ℝ) := by exact_mod_cast le_max_left 1024 (64 * Nat.ceil τ)
  have hR : (12 : ℝ) ≤ ((Nat.log 2 (8 * Nat.ceil τ * highBandParam τ) + 1 + 12 : ℕ) : ℝ) := by
    exact_mod_cast (show 12 ≤ Nat.log 2 (8 * Nat.ceil τ * highBandParam τ) + 1 + 12 by omega)
  apply one_div_le_one_div_of_le (by norm_num)
  have hTK : (2048 : ℝ) ≤ (Nat.ceil τ : ℝ) * (highBandParam τ : ℝ) := by nlinarith
  have hR2 : (144 : ℝ) ≤ ((Nat.log 2 (8 * Nat.ceil τ * highBandParam τ) + 1 + 12 : ℕ) : ℝ) ^ 2 := by
    nlinarith
  nlinarith

/-- For Zeilberger–Zudilin's `τ = 711/100`, the explicit saving constant exceeds `2^{-30}`. -/
theorem weylSavingConst_zeilberger_zudilin :
    1 / (2 : ℝ) ^ 30 ≤ weylSavingConst (711 / 100) := by
  unfold weylSavingConst
  dsimp only
  have hceil : Nat.ceil (711 / 100 : ℝ) = 8 := by
    rw [Nat.ceil_eq_iff (by norm_num : (8 : ℕ) ≠ 0)]
    norm_num
  have hK : highBandParam (711 / 100) = 1024 := highBandParam_eq_1024 (by norm_num)
  have hlog : Nat.log 2 (8 * 8 * 1024) = 16 := by
    rw [show 8 * 8 * 1024 = 2 ^ 16 by decide, Nat.log_pow (by decide : 1 < 2)]
  rw [hceil, hK, hlog]
  norm_num

/-- **Degree-1 Polynomial Weyl Sum Bound:**
for `P.natDegree = 1` and `|P₁| ≤ B^{1 / (32 ⌈τ⌉)}`, the normalized exponential sum is bounded
by `(1 / (2 κ)) * exp(-weylSavingConst τ * log B)` for EVERY `B ≥ 2`. -/
private theorem uniform_poly_weyl_bound_deg1 {α τ κ : ℝ} (hτ : 2 ≤ τ) (hκ : 0 < κ)
    (hdist : ∀ q : ℕ, 1 ≤ q → κ * (q : ℝ) ^ (-(τ - 1)) ≤ distInt ((q : ℝ) * α))
    {B : ℕ} (hB : 2 ≤ B) {P : Polynomial ℤ} (hd1 : P.natDegree = 1)
    (hheight : ∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil τ : ℝ)))) :
    (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ ≤
      (1 / (2 * κ)) * Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
  set T : ℕ := Nat.ceil τ
  have hT2 : 2 ≤ T := by exact_mod_cast hτ.trans (Nat.le_ceil τ)
  have hT_ge : τ ≤ (T : ℝ) := Nat.le_ceil τ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hPne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega
  set p0 : ℤ := P.coeff 0
  set p1 : ℤ := P.coeff 1
  have hp1_ne : p1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hPne
    rwa [Polynomial.leadingCoeff, hd1] at this
  have heval : ∀ t : ℤ, P.eval t = p0 + p1 * t := by
    intro t
    rw [Polynomial.eval_eq_sum_range, hd1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [p0, p1]
  -- Factor out `eC (α * (p0 + p1))` to reduce to `∑_{n < B} eC (n * (α * p1))`
  have hsum_norm : ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ =
      ‖∑ n ∈ Finset.range B, eC ((n : ℝ) * (α * (p1 : ℝ)))‖ := by
    have hrew : ∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ)) =
        eC (α * ((p0 + p1 : ℤ) : ℝ)) * ∑ n ∈ Finset.range B, eC ((n : ℝ) * (α * (p1 : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega
      · intro n hn
        simp only [Finset.mem_range] at hn
        exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        have ht1 := (Finset.mem_Icc.mp ht).1
        rw [heval, ← eC_add]
        congr 1
        have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          rw [Nat.cast_sub ht1]; norm_num
        rw [hcast]; push_cast; ring
    rw [hrew, norm_mul, norm_eC, one_mul]
  -- Lower bound `distInt (α * p1) ≥ κ * B^(-1/32)`
  have hp1_abs_pos : 1 ≤ p1.natAbs := Int.natAbs_pos.mpr hp1_ne
  have hp1_abs_le : (p1.natAbs : ℝ) ≤ (B : ℝ) ^ (1 / (32 * (T : ℝ))) := by
    rw [natAbs_cast_real p1]
    exact hheight 1 (by rw [hd1]; simp)
  have hdist_eq : distInt (α * (p1 : ℝ)) = distInt ((p1.natAbs : ℝ) * α) := by
    rw [natAbs_cast_real p1]
    rcases le_or_gt (0 : ℝ) (p1 : ℝ) with h | h
    · rw [abs_of_nonneg h, mul_comm]
    · rw [abs_of_neg h, ← distInt_neg]; congr 1; ring
  have hdist_ge : κ * (B : ℝ) ^ (-(1 / 32 : ℝ)) ≤ distInt (α * (p1 : ℝ)) := by
    rw [hdist_eq]
    have h1 := hdist p1.natAbs hp1_abs_pos
    have h2 : (p1.natAbs : ℝ) ^ (-(T : ℝ)) ≤ (p1.natAbs : ℝ) ^ (-(τ - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1_abs_pos) (by linarith)
    have h3 : (B : ℝ) ^ (-(1 / 32 : ℝ)) ≤ (p1.natAbs : ℝ) ^ (-(T : ℝ)) := by
      have h3' := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp1_abs_pos) hp1_abs_le (by linarith : -(T : ℝ) ≤ 0)
      rw [← Real.rpow_mul hBpos.le] at h3'
      have hexp : 1 / (32 * (T : ℝ)) * -(T : ℝ) = -(1 / 32 : ℝ) := by field_simp [hTpos.ne']
      rwa [hexp] at h3'
    calc κ * (B : ℝ) ^ (-(1 / 32 : ℝ)) ≤ κ * (p1.natAbs : ℝ) ^ (-(T : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hκ.le
      _ ≤ κ * (p1.natAbs : ℝ) ^ (-(τ - 1)) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ ≤ distInt ((p1.natAbs : ℝ) * α) := h1
  have hdist_pos : 0 < distInt (α * (p1 : ℝ)) :=
    lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos hBpos _)) hdist_ge
  have hgeom := geom_sum_eC_le (α * (p1 : ℝ)) B hdist_pos
  have hc_le : weylSavingConst τ ≤ 31 / 32 :=
    (weylSavingConst_le_half hτ).trans (by norm_num)
  have hBexp : (B : ℝ) ^ (-(31 / 32 : ℝ)) ≤
      Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
    rw [hd1, Nat.cast_one, one_pow, div_one, Real.rpow_def_of_pos hBpos]
    apply Real.exp_le_exp.mpr
    have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
    nlinarith
  rw [hsum_norm]
  calc (1 / (B : ℝ)) * ‖∑ n ∈ Finset.range B, eC ((n : ℝ) * (α * (p1 : ℝ)))‖
      ≤ (1 / (B : ℝ)) * (1 / (2 * distInt (α * (p1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (1 / (B : ℝ)) * (1 / (2 * (κ * (B : ℝ) ^ (-(1 / 32 : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity)
    _ = (1 / (2 * κ)) * (B : ℝ) ^ (-(31 / 32 : ℝ)) := by
        have hBpow : (B : ℝ) * (B : ℝ) ^ (-(1 / 32 : ℝ)) = (B : ℝ) ^ (31 / 32 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (B : ℝ)]
          rw [← Real.rpow_add hBpos]; norm_num
        rw [Real.rpow_neg hBpos.le (31 / 32 : ℝ), ← hBpow]
        have hne1 : (B : ℝ) ≠ 0 := hBpos.ne'
        have hne2 : (B : ℝ) ^ (-(1 / 32 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
        field_simp [hne1, hne2, hκ.ne']
    _ ≤ (1 / (2 * κ)) * Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hBexp (by positivity)

/-- **Uniform-in-Degree Polynomial Weyl Sum Bound (R2 Theorem 5, eq. (4), explicit saving constant):**
for every real `α` of finite irrationality type `τ ≥ 2`, there exists `C > 0` such that for ALL
`B ≥ 2` and ALL integer polynomials `P ∈ ℤ[X]` with `1 ≤ deg P ≤ log B` and nonconstant
coefficients `|P_i| ≤ B^{1 / (32 ⌈τ⌉)}`,
`B^{-1} ‖∑_{t=1}^B e(α P(t))‖ ≤ C · exp(-weylSavingConst τ · log B / (deg P)²)`. -/
theorem uniform_poly_weyl_bound_explicit {α τ : ℝ} (htype : FiniteIrrationalityType α τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 2 ≤ B →
      ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
        (∀ i ∈ Finset.Icc 1 P.natDegree,
          |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil τ : ℝ)))) →
        (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ ≤
          C * Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
  have hτ2 : 2 ≤ τ := htype.1
  obtain ⟨κ, hκ, hdist⟩ := htype.distInt_lower
  obtain ⟨B₀, _, hdir_all⟩ := high_taylor_dirichlet_lower htype
  set T : ℕ := Nat.ceil τ
  set K : ℕ := highBandParam τ
  set R : ℕ := Nat.log 2 (8 * T * K) + 1
  have hT2 : 2 ≤ T := by exact_mod_cast hτ2.trans (Nat.le_ceil τ)
  have hK_ge : 64 * T ≤ K := le_max_right _ _
  have hc_pos : 0 < weylSavingConst τ := weylSavingConst_pos hτ2
  have hc_half : weylSavingConst τ ≤ 1 / 2 := weylSavingConst_le_half hτ2
  set Bthr : ℕ := max B₀ (2 ^ 20)
  set C : ℝ := max (max (306 : ℝ) (1 / (2 * κ))) (Bthr : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 306)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun B hB P hd1 hd_log hheight => ?_⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  -- Case 1: `deg P = 1`
  by_cases hdeg1 : P.natDegree = 1
  · have h1 := uniform_poly_weyl_bound_deg1 hτ2 hκ hdist hB hdeg1 hheight
    have hC_ge : 1 / (2 * κ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le)
  -- Case 2: `B < Bthr` (trivial bound absorbed into `C ≥ Bthr`)
  by_cases hBsmall : B < Bthr
  · have htriv : (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ ≤ 1 := by
      have hcard : ((Finset.Icc 1 B).card : ℝ) = (B : ℝ) := by simp
      calc (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖
          ≤ (1 / (B : ℝ)) * ∑ _t ∈ Finset.Icc 1 B, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eC _).le)) (by positivity)
        _ = (1 / (B : ℝ)) * (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ = 1 := one_div_mul_cancel hBpos.ne'
    have hBthr_pos : (0 : ℝ) < (Bthr : ℝ) := by exact_mod_cast (show 0 < Bthr by omega)
    have hB_le : (B : ℝ) ≤ (Bthr : ℝ) := by exact_mod_cast hBsmall.le
    have hexp_ge : 1 / (Bthr : ℝ) ≤ Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
      have hd2_ge1 : (1 : ℝ) ≤ (P.natDegree : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd1
        nlinarith
      have hlog_le : Real.log (B : ℝ) ≤ Real.log (Bthr : ℝ) := Real.log_le_log hBpos hB_le
      have harg : -Real.log (Bthr : ℝ) ≤ -weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2) := by
        have h1 : weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2) ≤ Real.log (B : ℝ) := by
          calc weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)
              ≤ (weylSavingConst τ * Real.log (B : ℝ)) / 1 :=
                div_le_div_of_nonneg_left (mul_nonneg hc_pos.le hlogB_nn) (by norm_num) hd2_ge1
            _ = weylSavingConst τ * Real.log (B : ℝ) := div_one _
            _ ≤ (1 / 2) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hc_half hlogB_nn
            _ ≤ Real.log (B : ℝ) := by linarith
        rw [neg_mul, neg_div]
        linarith
      calc 1 / (Bthr : ℝ) = Real.exp (-Real.log (Bthr : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log hBthr_pos, one_div]
        _ ≤ Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr harg
    have hC_ge : (Bthr : ℝ) ≤ C := le_max_right _ _
    calc (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖
        ≤ 1 := htriv
      _ = (Bthr : ℝ) * (1 / (Bthr : ℝ)) := (mul_one_div_cancel hBthr_pos.ne').symm
      _ ≤ C * Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) :=
          mul_le_mul hC_ge hexp_ge (by positivity) hC_pos.le
  -- Case 3: `2 ≤ deg P ≤ log B` and `B ≥ Bthr ≥ max B₀ (2^20)`
  push Not at hBsmall
  have hd2 : 2 ≤ P.natDegree := by omega
  set d := P.natDegree
  have hPne : P ≠ 0 := by
    intro h0
    have hd0 : d = 0 := by dsimp [d]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hB_ge_B0 : B₀ ≤ B := le_trans (le_max_left _ _) hBsmall
  have hB_ge_220 : (2 ^ 20 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hBsmall
  set M : ℕ := Nat.floor ((B : ℝ) ^ (1 / 4 : ℝ))
  have hB14_ge : (32 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := by
    have h32 : (32 : ℝ) = ((2 ^ 20 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [show (2 ^ 20 : ℝ) = (32 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by positivity) hB_ge_220 (by norm_num)
  have hM32 : 32 ≤ M := Nat.le_floor hB14_ge
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_le_B14 : (M : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hBpos.le _)
  have hB_le_M5 : (B : ℝ) ≤ (M : ℝ) ^ 5 := by
    have h1 : (B : ℝ) = ((B : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
    have h2 : ((B : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((M : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hBpos.le _) (Nat.lt_floor_add_one _).le 4
    have hM32R : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM32
    have h3 : ((M : ℝ) + 1) ^ 4 ≤ (M : ℝ) ^ 5 := by nlinarith [sq_nonneg ((M : ℝ) - 32)]
    linarith
  have hlogM_ge : Real.log (B : ℝ) / 5 ≤ Real.log (M : ℝ) := by
    have h := Real.log_le_log hBpos hB_le_M5
    rw [Real.log_pow] at h; push_cast at h; linarith
  -- Apply translation averaging `weyl_shift_average_le`
  have havg := weyl_shift_average_le (by omega : 1 ≤ B) (by omega : 1 ≤ M)
    (fun z => eC (α * ((P.eval z : ℤ) : ℝ))) (fun _ => (norm_eC _).le)
  -- Bound each shift `t ∈ Icc 1 B`: good shifts via `good_shift_bilinear_bound`, bad shifts by `1`
  set E_save : ℝ := Real.exp (-weylSavingConst τ * Real.log (B : ℝ) / ((d : ℝ) ^ 2))
  have hgood_t : ∀ t ∈ Finset.Icc 1 B, t ∉ badTaylorShifts P B →
      (1 / ((M : ℝ) ^ 2)) *
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ ≤
        288 * E_save := by
    intro t ht_Icc ht_good
    let β : Fin d → ℝ := fun j => α * (((taylorCoeff P (j.val + 1)).eval (t : ℤ) : ℤ) : ℝ)
    -- Factor out the constant Taylor term `G_0(t)`
    have hfactor : ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ =
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M,
          eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1)))‖ := by
      have hrew : ∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ)) =
          eC (α * (((taylorCoeff P 0).eval (t : ℤ) : ℤ) : ℝ)) *
          ∑ u ∈ intBox M, ∑ v ∈ intBox M,
            eC (∑ j : Fin d, β j * (((u * v : ℤ) : ℝ) ^ (j.val + 1))) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _
        rw [← eC_add, taylor_shift_identity]
        congr 1
        have hsum_split : ∑ j ∈ Finset.range (d + 1),
            (taylorCoeff P j).eval (t : ℤ) * (u * v) ^ j =
            (taylorCoeff P 0).eval (t : ℤ) +
            ∑ j : Fin d, (taylorCoeff P (j.val + 1)).eval (t : ℤ) * (u * v) ^ (j.val + 1) := by
          rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm,
            Fin.sum_univ_eq_sum_range (fun k => (taylorCoeff P (k + 1)).eval (t : ℤ) * (u * v) ^ (k + 1)) d]
        rw [show P.natDegree = d from rfl, hsum_split]
        push_cast
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro j _; dsimp only [β]; ring
      rw [hrew, norm_mul, norm_eC, one_mul]
    rw [hfactor]
    have hdir_t : ∀ j : Fin d, (j.val + 1) ∈ highIndices d K → ∃ (q' : ℕ) (a : ℤ),
        1 ≤ q' ∧ q' ≤ M ^ (j.val + 1) ∧ Nat.Coprime a.natAbs q' ∧
        |(q' : ℝ) * β j - (a : ℝ)| ≤ 1 / (M : ℝ) ^ (j.val + 1) ∧
        (M : ℝ) ^ ((d : ℝ) / (2 * (T : ℝ))) ≤ (q' : ℝ) := by
      intro j hj
      obtain ⟨q', a, h1, h2, h3, h4, h5⟩ := hdir_all B hB_ge_B0 P hd2 hd_log hheight t ht_Icc ht_good (j.val + 1) hj
      exact ⟨q', a, h1, h2, h3, h4, h5⟩
    have hgb := good_shift_bilinear_bound hd2 hT2 hK_ge hM2 β hdir_t
    have hM_to_E : (M : ℝ) ^ (-1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) ≤
        E_save := by
      rw [Real.rpow_def_of_pos hMpos]
      dsimp only [E_save, weylSavingConst]
      apply Real.exp_le_exp.mpr
      have hcoef_pos : 0 ≤ 1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2) := by
        positivity
      have h1 : Real.log (B : ℝ) / 5 * (1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) ≤
          Real.log (M : ℝ) * (1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hlogM_ge hcoef_pos
      have heq1 : Real.log (B : ℝ) / 5 *
          (1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) =
          1 / (40 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2) * Real.log (B : ℝ) / ((d : ℝ) ^ 2) := by
        ring
      have heq2 : Real.log (M : ℝ) * (-1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2)) =
          -(Real.log (M : ℝ) * (1 / (8 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2))) := by
        ring
      have heq3 : -(1 / (40 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2)) * Real.log (B : ℝ) / ((d : ℝ) ^ 2) =
          -(1 / (40 * (T : ℝ) * (K : ℝ) * ((R + 12 : ℕ) : ℝ) ^ 2) * Real.log (B : ℝ) / ((d : ℝ) ^ 2)) := by
        ring
      dsimp only [T, K, R] at h1 heq1 heq2 heq3 ⊢
      linarith
    exact hgb.trans (mul_le_mul_of_nonneg_left hM_to_E (by norm_num))
  -- Split `∑_{t ∈ Icc 1 B}` into good and bad shifts
  have hbad_t : ∀ t : ℕ, (1 / ((M : ℝ) ^ 2)) *
      ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ ≤ 1 := by
    intro t
    have hcard_box : (intBox M).card = M := by simp only [intBox, Int.card_Icc]; omega
    calc (1 / ((M : ℝ) ^ 2)) *
          ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖
        ≤ (1 / ((M : ℝ) ^ 2)) * ∑ _u ∈ intBox M, ∑ _v ∈ intBox M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eC _).le))) (by positivity)
      _ = (1 / ((M : ℝ) ^ 2)) * (M : ℝ) ^ 2 := by
          simp only [Finset.sum_const, hcard_box, nsmul_eq_mul, mul_one]; ring
      _ = 1 := one_div_mul_cancel (pow_pos hMpos 2).ne'
  set Good := (Finset.Icc 1 B).filter (fun t => t ∉ badTaylorShifts P B)
  set Bad := (Finset.Icc 1 B).filter (fun t => t ∈ badTaylorShifts P B)
  have hsum_split :
      (1 / (B : ℝ)) * ((1 / ((M : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 B,
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖) ≤
      288 * E_save + ((d : ℝ) ^ 2) / (B : ℝ) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B) (fun t => t ∈ badTaylorShifts P B)]
    have hbad_sub : Bad ⊆ badTaylorShifts P B := fun t ht => (Finset.mem_filter.mp ht).2
    have hbad_card : (Bad.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans (badTaylorShifts_card_le hPne B)
    have hgood_card : (Good.card : ℝ) ≤ (B : ℝ) := by
      have : Good.card ≤ (Finset.Icc 1 B).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at this; exact_mod_cast (show Good.card ≤ B by omega)
    have hbad_sum : ∑ t ∈ Bad, (1 / ((M : ℝ) ^ 2)) *
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ ≤
        (d : ℝ) ^ 2 := by
      calc _ ≤ ∑ _t ∈ Bad, (1 : ℝ) := Finset.sum_le_sum fun t _ => hbad_t t
        _ = (Bad.card : ℝ) := by simp
        _ ≤ (d : ℝ) ^ 2 := hbad_card
    have hgood_sum : ∑ t ∈ Good, (1 / ((M : ℝ) ^ 2)) *
        ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ ≤
        (B : ℝ) * (288 * E_save) := by
      calc _ ≤ ∑ _t ∈ Good, (288 * E_save) := Finset.sum_le_sum fun t ht =>
              hgood_t t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
        _ = (Good.card : ℝ) * (288 * E_save) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * (288 * E_save) := mul_le_mul_of_nonneg_right hgood_card (by positivity)
    calc (1 / (B : ℝ)) *
          ((∑ t ∈ Bad, (1 / ((M : ℝ) ^ 2)) *
              ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖) +
           (∑ t ∈ Good, (1 / ((M : ℝ) ^ 2)) *
              ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖))
        ≤ (1 / (B : ℝ)) * ((d : ℝ) ^ 2 + (B : ℝ) * (288 * E_save)) :=
          mul_le_mul_of_nonneg_left (add_le_add hbad_sum hgood_sum) (by positivity)
      _ = 288 * E_save + ((d : ℝ) ^ 2) / (B : ℝ) := by field_simp [hBpos.ne']; ring
  -- Bound the two error terms `2 M² / B ≤ 2 E_save` and `d² / B ≤ 16 E_save`
  have hBhalf_le_E : (B : ℝ) ^ (-(1 / 2 : ℝ)) ≤ E_save := by
    rw [Real.rpow_def_of_pos hBpos]
    dsimp only [E_save]
    apply Real.exp_le_exp.mpr
    have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith
    have h1 : weylSavingConst τ * Real.log (B : ℝ) / ((d : ℝ) ^ 2) ≤ (1 / 2) * Real.log (B : ℝ) := by
      calc weylSavingConst τ * Real.log (B : ℝ) / ((d : ℝ) ^ 2)
          ≤ (weylSavingConst τ * Real.log (B : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hc_pos.le hlogB_nn) (by norm_num) hd2_ge1
        _ = weylSavingConst τ * Real.log (B : ℝ) := div_one _
        _ ≤ (1 / 2) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hc_half hlogB_nn
    rw [neg_mul, neg_div]
    linarith
  have herr_M : (2 * (M : ℝ) ^ 2) / (B : ℝ) ≤ 2 * E_save := by
    have hM2_le : (M : ℝ) ^ 2 ≤ (B : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ hMpos.le hM_le_B14 2
      rw [← Real.rpow_natCast ((B : ℝ) ^ _), ← Real.rpow_mul hBpos.le] at hsq
      norm_num at hsq; exact hsq
    have hdiv : (B : ℝ) ^ (1 / 2 : ℝ) / (B : ℝ) = (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (B : ℝ)]
      rw [← Real.rpow_sub hBpos]; norm_num
    calc (2 * (M : ℝ) ^ 2) / (B : ℝ) ≤ (2 * (B : ℝ) ^ (1 / 2 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hBpos.le
      _ = 2 * ((B : ℝ) ^ (1 / 2 : ℝ) / (B : ℝ)) := by ring
      _ = 2 * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hdiv]
      _ ≤ 2 * E_save := mul_le_mul_of_nonneg_left hBhalf_le_E (by norm_num)
  have herr_d : ((d : ℝ) ^ 2) / (B : ℝ) ≤ 16 * E_save := by
    have hd2_le : (d : ℝ) ^ 2 ≤ 16 * (B : ℝ) ^ (1 / 2 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_log 2).trans (log_sq_le_sixteen_rpow_half hB1)
    have hdiv : (B : ℝ) ^ (1 / 2 : ℝ) / (B : ℝ) = (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (B : ℝ)]
      rw [← Real.rpow_sub hBpos]; norm_num
    calc ((d : ℝ) ^ 2) / (B : ℝ) ≤ (16 * (B : ℝ) ^ (1 / 2 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right hd2_le hBpos.le
      _ = 16 * ((B : ℝ) ^ (1 / 2 : ℝ) / (B : ℝ)) := by ring
      _ = 16 * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hdiv]
      _ ≤ 16 * E_save := mul_le_mul_of_nonneg_left hBhalf_le_E (by norm_num)
  have hC_ge_306 : (306 : ℝ) ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  calc (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖
      ≤ (1 / (B : ℝ)) *
          ((1 / ((M : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 B,
            ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖ +
          2 * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (1 / (B : ℝ)) * ((1 / ((M : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 B,
            ‖∑ u ∈ intBox M, ∑ v ∈ intBox M, eC (α * ((P.eval ((t : ℤ) + u * v) : ℤ) : ℝ))‖) +
          (2 * (M : ℝ) ^ 2) / (B : ℝ) := by ring
    _ ≤ (288 * E_save + ((d : ℝ) ^ 2) / (B : ℝ)) + 2 * E_save := add_le_add hsum_split herr_M
    _ ≤ 306 * E_save := by linarith
    _ ≤ C * E_save := mul_le_mul_of_nonneg_right hC_ge_306 (Real.exp_pos _).le

/-- **Uniform-in-Degree Polynomial Weyl Sum Bound (existential constant form):**
interface matching `MultiBaseDiscrepancy.UniformPolyWeylBound`. -/
theorem uniform_poly_weyl_bound {α τ : ℝ} (htype : FiniteIrrationalityType α τ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B : ℕ), 2 ≤ B →
      ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
        (∀ i ∈ Finset.Icc 1 P.natDegree,
          |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil τ : ℝ)))) →
        (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ ≤
          C * Real.exp (-c * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := uniform_poly_weyl_bound_explicit htype
  exact ⟨C, weylSavingConst τ, hC, weylSavingConst_pos htype.1, hbd⟩

/-- **Zeilberger–Zudilin Specialization (`τ = 711 / 100`, explicit saving `c = 2^{-30}`):**
applies directly to `π` via Zeilberger–Zudilin's `μ(π) ≤ 7.103205... < 7.11`, giving
`B^{-1} ‖∑_{t=1}^B e(α P(t))‖ ≤ C · exp(-2^{-30} · log B / (deg P)²)` for all `B ≥ 2` and all
`P ∈ ℤ[X]` with `1 ≤ deg P ≤ log B` and nonconstant height `≤ B^{1/10000}`. -/
theorem uniform_poly_weyl_bound_zeilberger_zudilin {α : ℝ}
    (htype : FiniteIrrationalityType α (711 / 100)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 2 ≤ B →
      ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → (P.natDegree : ℝ) ≤ Real.log (B : ℝ) →
        (∀ i ∈ Finset.Icc 1 P.natDegree, |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / 10000 : ℝ)) →
        (1 / (B : ℝ)) * ‖∑ t ∈ Finset.Icc 1 B, eC (α * ((P.eval (t : ℤ) : ℤ) : ℝ))‖ ≤
          C * Real.exp (-(1 / (2 : ℝ) ^ 30) * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := uniform_poly_weyl_bound_explicit htype
  have hceil : Nat.ceil (711 / 100 : ℝ) = 8 := by
    rw [Nat.ceil_eq_iff (by norm_num : (8 : ℕ) ≠ 0)]
    norm_num
  have hcsave := weylSavingConst_zeilberger_zudilin
  refine ⟨C, hC, fun B hB P hd1 hd_log hheight => ?_⟩
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hheight' : ∀ i ∈ Finset.Icc 1 P.natDegree,
      |(P.coeff i : ℝ)| ≤ (B : ℝ) ^ (1 / (32 * (Nat.ceil (711 / 100 : ℝ) : ℝ))) := by
    intro i hi
    refine (hheight i hi).trans (Real.rpow_le_rpow_of_exponent_le hB1 ?_)
    rw [hceil]; norm_num
  have hmain := hbd B hB P hd1 hd_log hheight'
  have hexp_le : Real.exp (-weylSavingConst (711 / 100) * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) ≤
      Real.exp (-(1 / (2 : ℝ) ^ 30) * Real.log (B : ℝ) / ((P.natDegree : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
    have hd2_pos : (0 : ℝ) < (P.natDegree : ℝ) ^ 2 := by
      have : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast hd1
      positivity
    rw [div_le_div_iff_of_pos_right hd2_pos]
    nlinarith
  exact hmain.trans (mul_le_mul_of_nonneg_left hexp_le hC.le)

end UniformVinogradov
