import OAI.NumberTheory.PiExponent.Approximation.Arithmetic

open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.TaylorDenominator

/-- The uniform constant in the manuscript's Taylor denominator estimate. -/
noncomputable def logConstant : ℝ := 4 * Real.log 2

theorem logConstant_pos : 0 < logConstant := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- For orders at least 16 the explicit Chebyshev estimate suffices, since
`log n ≤ log 2 * √n`. The remaining orders are finite. -/
theorem log_lcmUpto_le (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ logConstant * n := by
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  by_cases hn : n < 16
  · have small : ∀ k : Fin 16, Nat.lcmUpto k ≤ 16 ^ (k : ℕ) := by decide
    have h := Real.log_le_log (show (0 : ℝ) < Nat.lcmUpto n by
      exact_mod_cast Nat.lcmUpto_pos n)
      (show (Nat.lcmUpto n : ℝ) ≤ (16 : ℝ) ^ n by exact_mod_cast small ⟨n, hn⟩)
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    dsimp [logConstant]
    push_cast at h
    linarith
  · let x : ℝ := n
    have hx : 16 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 16 ≤ n)
    have hs : 4 ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hhalf
    have htan := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (by linarith), hfour] at htan
    have hlog : Real.log x ≤ Real.log 2 * Real.sqrt x := by
      nlinarith only [htan, mul_nonneg (show 0 ≤ Real.log 2 - 1/2 by norm_num at hhalf ⊢; linarith)
        (sub_nonneg.mpr hs)]
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    change Chebyshev.psi x ≤ logConstant * x
    have h := Chebyshev.psi_le (show 1 ≤ x by linarith)
    rw [hfour] at h
    have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    have heq : Real.sqrt x * (Real.log 2 * Real.sqrt x) = Real.log 2 * x := by
      calc
        _ = Real.log 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ x by linarith)]
    rw [heq] at hprod
    dsimp [logConstant]
    linarith

/-- Truncation modulo `t^T` only retains denominators at positive indices strictly below `T`. -/
theorem cleared_log_integral (T : ℕ) :
    Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by
  apply (Polynomial.mem_map_range _).mpr
  intro k
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
  split_ifs with hk
  · by_cases hzero : k = 0
    · simp [hzero]
    obtain ⟨u, hu⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hzero)
      (show k ≤ T - 1 by omega)
    refine ⟨((-1 : ℤ) ^ (k + 1)) * (u : ℤ), ?_⟩
    rw [PowerSeries.coeff_log, ite_eq_right hzero, hu]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    field_simp
  · simp

/-- Exact logarithmic cost of clearing a product of Taylor polynomials. -/
theorem log_product_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F v H : ℝ)
    (hF : 0 ≤ F) (hv : 0 < v) (hH : 0 ≤ H) (hw : ∀ i ∈ s, 0 < w i) :
    Real.log (∏ i ∈ s, (Nat.lcmUpto (⌈F * w i / v⌉₊ - 1) : ℝ) ^ ⌊H / w i⌋₊) ≤
      H * (logConstant * F * s.card / v) := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast Nat.lcmUpto_ne_zero _))]
  simp_rw [Real.log_pow]
  calc
    _ ≤ ∑ i ∈ s, H * (logConstant * F / v) := by
      apply Finset.sum_le_sum
      intro i hi
      let x := F * w i / v
      have hx : 0 ≤ x := div_nonneg (mul_nonneg hF (hw i hi).le) hv.le
      have hpred : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
        by_cases hc : ⌈x⌉₊ = 0
        · simpa [hc] using hx
        · rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hx]
      have hfac := (log_lcmUpto_le (⌈x⌉₊ - 1)).trans
        (mul_le_mul_of_nonneg_left hpred logConstant_pos.le)
      have hfloor := Nat.floor_le (div_nonneg hH (hw i hi).le)
      calc
        _ ≤ (H / w i) * (logConstant * x) :=
          mul_le_mul hfloor hfac
            (Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos (⌈x⌉₊ - 1)))
            (div_nonneg hH (hw i hi).le)
        _ = _ := by dsimp [x]; field_simp [(hw i hi).ne', hv.ne']
    _ = _ := by simp; ring

/-- The common Taylor denominator clears the coefficients over the ordinary integers. -/
theorem product_coeff_integral {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by
  let φ := Int.castRingHom ℂ
  let S := (Polynomial.mapRingHom φ).range
  let L (i : Fin m) := Nat.lcmUpto (T i - 1)
  let f (i : Fin m) := PowerSeries.trunc (T i) (PowerSeries.log ℂ)
  have hi (i : Fin m) : Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S := by
    have hL : Polynomial.C (L i : ℂ) ∈ S := ⟨Polynomial.C (L i : ℤ), by simp [φ]⟩
    have h := S.mul_mem (S.pow_mem hL (e i - d i)) (S.pow_mem (cleared_log_integral (T i)) (d i))
    change Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S
    rw [show e i = (e i - d i) + d i from (Nat.sub_add_cancel (hd i)).symm, pow_add]
    simpa only [map_mul, map_pow, mul_pow, mul_assoc, L, f] using h
  have hprod := S.prod_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.prod_mul_distrib, ← map_prod] at hprod
  exact (by simpa only [Polynomial.coeff_C_mul] using
    (Polynomial.mem_map_range φ).mp hprod k)

end PiNormality.TaylorDenominator
