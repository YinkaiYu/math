/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Module: `BBPFormula.lean`

Exact Bailey--Borwein--Plouffe formula for `π` (proved from an explicit antiderivative),
the rational BBP head `H_n`, the analytic tail `τ_n`, the exact non-autonomous shift
conjugacy of the Bailey--Crandall orbit, odd reduced denominators, resultant coprimality
of the BBP numerator at every prime `p ≥ 7`, and the sharp tail bound
`0 < τ_n < 1 / (8n + 9)^2` (`carbon_bbp` Thm 1.3(1), `neon_s2` Thm 2.3(1)).
-/
import EulerBetaReciprocity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open scoped BigOperators
open MeasureTheory

namespace BBPBarriers

/-! ### Rational helpers shared by the BBP modules -/

/-- If `x = a / b` with `b > 0`, then `x.den ∣ b`. -/
theorem rat_den_dvd_div_nat {x : ℚ} {a : ℤ} {b : ℕ} (_hb : 0 < b)
    (hx : x = (a : ℚ) / (b : ℚ)) : x.den ∣ b := by
  have hq : x = Rat.divInt a b := by
    rw [hx, Rat.divInt_eq_div]; simp
  rw [hq]
  exact Int.ofNat_dvd.mp (by simpa using Rat.den_dvd a b)

/-- A rational `a / b` is `p`-integral when `p ∤ b`. -/
theorem pInt_div_nat {p : ℕ} {a : ℤ} {b : ℕ} (hb : 0 < b) (hpb : ¬(p ∣ b)) :
    pInt p ((a : ℚ) / (b : ℚ)) := by
  intro hd
  exact hpb (hd.trans (rat_den_dvd_div_nat hb rfl))

/-- Reduction of `a / b` modulo `p` when `p ∤ b`. -/
theorem ratCast_zmod_div_nat {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hpb : ¬(p ∣ b)) :
    (((a : ℚ) / (b : ℚ) : ℚ) : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  have hbZ : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hx : ((a : ℚ) / (b : ℚ)).den ∣ b := rat_den_dvd_div_nat hb rfl
  have hden_ne : (((a : ℚ) / (b : ℚ)).den : ZMod p) ≠ 0 := fun h0 =>
    hpb (((ZMod.natCast_eq_zero_iff _ p).mp h0).trans hx)
  set x : ℚ := (a : ℚ) / (b : ℚ)
  have hcross : (x.num : ℤ) * (b : ℤ) = a * (x.den : ℤ) := by
    have hq : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]
    have hdenQ : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hQ : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      have := (div_eq_div_iff hdenQ hbQ).mp hq; linarith
    exact_mod_cast hQ
  have hZ := congrArg (fun z : ℤ => (z : ZMod p)) hcross
  push_cast at hZ
  rw [Rat.cast_def, div_eq_div_iff hden_ne hbZ]
  exact hZ

/-- `∫_0^1 x^m dx = 1 / (m + 1)`. -/
theorem integral_pow_unit (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ m = 1 / ((m : ℝ) + 1) := by
  rw [integral_pow]; simp

/-! ### The BBP summand -/

/-- Exact rational BBP summand `a(k) = 4/(8k+1) - 2/(8k+4) - 1/(8k+5) - 1/(8k+6)`. -/
def bbpTerm (k : ℕ) : ℚ :=
  4 / (8 * (k : ℚ) + 1) - 2 / (8 * (k : ℚ) + 4) -
    1 / (8 * (k : ℚ) + 5) - 1 / (8 * (k : ℚ) + 6)

/-- `a(k) = (120k^2 + 151k + 47) / ((8k+1)(2k+1)(8k+5)(4k+3))`. -/
theorem bbpTerm_eq_poly (k : ℕ) :
    bbpTerm k =
      (120 * (k : ℚ) ^ 2 + 151 * (k : ℚ) + 47) /
        ((8 * (k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (8 * (k : ℚ) + 5) * (4 * (k : ℚ) + 3)) := by
  unfold bbpTerm
  have h1 : (8 * (k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (8 * (k : ℚ) + 4) ≠ 0 := by positivity
  have h3 : (8 * (k : ℚ) + 5) ≠ 0 := by positivity
  have h4 : (8 * (k : ℚ) + 6) ≠ 0 := by positivity
  have h5 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have h6 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem bbpTerm_zero : bbpTerm 0 = 47 / 15 := by
  rw [bbpTerm_eq_poly]; norm_num

/-- `0 < a(k) < 15 / (8k + 1)^2` for every `k`. -/
theorem bbpTerm_bounds (k : ℕ) :
    0 < bbpTerm k ∧ bbpTerm k < 15 / (8 * (k : ℚ) + 1) ^ 2 := by
  rw [bbpTerm_eq_poly]
  have hnum : (0 : ℚ) < 120 * (k : ℚ) ^ 2 + 151 * (k : ℚ) + 47 := by positivity
  have hden : (0 : ℚ) < (8 * (k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (8 * (k : ℚ) + 5) *
      (4 * (k : ℚ) + 3) := by positivity
  constructor
  · exact div_pos hnum hden
  · rw [div_lt_div_iff₀ hden (by positivity)]
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hk2 : (0 : ℚ) ≤ (k : ℚ) ^ 2 := sq_nonneg (k : ℚ)
    have hk3 : (0 : ℚ) ≤ (k : ℚ) ^ 3 := pow_nonneg hk 3
    nlinarith

/-- Real-valued form of `bbpTerm_bounds`. -/
theorem bbpTerm_bounds_real (k : ℕ) :
    0 < (bbpTerm k : ℝ) ∧ (bbpTerm k : ℝ) < 15 / (8 * (k : ℝ) + 1) ^ 2 := by
  have ⟨h1, h2⟩ := bbpTerm_bounds k
  have h1R : ((0 : ℚ) : ℝ) < (bbpTerm k : ℝ) := Rat.cast_lt.mpr h1
  have h2R : (bbpTerm k : ℝ) < ((15 / (8 * (k : ℚ) + 1) ^ 2 : ℚ) : ℝ) := Rat.cast_lt.mpr h2
  push_cast at h1R h2R
  exact ⟨h1R, h2R⟩

/-- Every BBP summand has an odd reduced denominator. -/
theorem bbpTerm_den_odd (k : ℕ) : Odd (bbpTerm k).den := by
  set D : ℕ := (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3)
  have hDodd : Odd D := by
    dsimp only [D]
    refine Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) ?_
    · exact ⟨4 * k, by omega⟩
    · exact ⟨k, by omega⟩
    · exact ⟨4 * k + 2, by omega⟩
    · exact ⟨2 * k + 1, by omega⟩
  have hdvd : (bbpTerm k).den ∣ D := by
    apply rat_den_dvd_div_nat hDodd.pos (a := (120 * k ^ 2 + 151 * k + 47 : ℕ))
    rw [bbpTerm_eq_poly]
    dsimp only [D]
    push_cast; rfl
  exact hDodd.of_dvd_nat hdvd

/-- **Resultant smoothness (`neon_s2` Thm 2.3(1)):** for every prime `p ≥ 7` and every `k`,
`p` cannot divide both `P(k) = 120k^2 + 151k + 47` and `V(k) = (8k+1)(2k+1)(8k+5)(4k+3)`. -/
theorem bbpTerm_resultant_coprime {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (k : ℕ) :
    ¬(p ∣ (120 * k ^ 2 + 151 * k + 47) ∧
      p ∣ ((8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3))) := by
  rintro ⟨hP, hV⟩
  have hPZ : (p : ℤ) ∣ (120 * (k : ℤ) ^ 2 + 151 * (k : ℤ) + 47) := by exact_mod_cast hP
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hVZ : (p : ℤ) ∣ ((8 * (k : ℤ) + 1) * (2 * (k : ℤ) + 1) * (8 * (k : ℤ) + 5) *
      (4 * (k : ℤ) + 3)) := by
    exact_mod_cast hV
  have hsmall : ∀ c : ℤ, (p : ℤ) ∣ c → (c = 1920 ∨ c = 6 ∨ c = -32 ∨ c = 20) → False := by
    intro c hd hc
    have hnat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hd
    rcases hc with rfl | rfl | rfl | rfl
    · have : p ∣ 2 ^ 7 * 3 * 5 := by simpa using hnat
      rcases hp.dvd_mul.mp this with h23 | h5
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · have := hp.dvd_of_dvd_pow h2
          have := Nat.le_of_dvd (by norm_num) this; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) hnat; omega
    · have : p ∣ 2 ^ 5 := by simpa using hnat
      have := hp.dvd_of_dvd_pow this
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have : p ∣ 2 ^ 2 * 5 := by simpa using hnat
      rcases hp.dvd_mul.mp this with h2 | h5
      · have := hp.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by norm_num) this; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
  rcases hprimeZ.dvd_or_dvd hVZ with h123 | h4
  · rcases hprimeZ.dvd_or_dvd h123 with h12 | h3
    · rcases hprimeZ.dvd_or_dvd h12 with h1 | h2
      · have hres : (1920 : ℤ) =
            64 * (120 * (k : ℤ) ^ 2 + 151 * (k : ℤ) + 47) -
            (960 * (k : ℤ) + 1088) * (8 * (k : ℤ) + 1) := by ring
        have hd : (p : ℤ) ∣ 1920 := by
          rw [hres]
          exact dvd_sub (dvd_mul_of_dvd_right hPZ _) (dvd_mul_of_dvd_right h1 _)
        exact hsmall 1920 hd (Or.inl rfl)
      · have hres : (6 : ℤ) =
            4 * (120 * (k : ℤ) ^ 2 + 151 * (k : ℤ) + 47) -
            (240 * (k : ℤ) + 182) * (2 * (k : ℤ) + 1) := by ring
        have hd : (p : ℤ) ∣ 6 := by
          rw [hres]
          exact dvd_sub (dvd_mul_of_dvd_right hPZ _) (dvd_mul_of_dvd_right h2 _)
        exact hsmall 6 hd (Or.inr (Or.inl rfl))
    · have hres : (-32 : ℤ) =
          64 * (120 * (k : ℤ) ^ 2 + 151 * (k : ℤ) + 47) -
          (960 * (k : ℤ) + 608) * (8 * (k : ℤ) + 5) := by ring
      have hd : (p : ℤ) ∣ (-32 : ℤ) := by
        rw [hres]
        exact dvd_sub (dvd_mul_of_dvd_right hPZ _) (dvd_mul_of_dvd_right h3 _)
      exact hsmall (-32) hd (Or.inr (Or.inr (Or.inl rfl)))
  · have hres : (20 : ℤ) =
        16 * (120 * (k : ℤ) ^ 2 + 151 * (k : ℤ) + 47) -
        (480 * (k : ℤ) + 244) * (4 * (k : ℤ) + 3) := by ring
    have hd : (p : ℤ) ∣ 20 := by
      rw [hres]
      exact dvd_sub (dvd_mul_of_dvd_right hPZ _) (dvd_mul_of_dvd_right h4 _)
    exact hsmall 20 hd (Or.inr (Or.inr (Or.inr rfl)))

/-! ### The BBP formula -/

/-- The BBP numerator polynomial `N(u) = 4 - 2u^3 - u^4 - u^5`. -/
noncomputable def bbpNum (u : ℝ) : ℝ := 4 - 2 * u ^ 3 - u ^ 4 - u ^ 5

theorem continuous_bbpNum : Continuous bbpNum := by
  unfold bbpNum; fun_prop

/-- Each BBP term is a moment of the polynomial `N(u)` against `(u^8 / 16)^k`. -/
theorem bbpTerm_div_pow_eq_integral (k : ℕ) :
    (bbpTerm k : ℝ) / (16 : ℝ) ^ k =
      ∫ u in (0 : ℝ)..1, bbpNum u * (u ^ 8 / 16) ^ k := by
  have hexp : ∀ u : ℝ, bbpNum u * (u ^ 8 / 16) ^ k =
      (4 * u ^ (8 * k) - 2 * u ^ (8 * k + 3) - u ^ (8 * k + 4) - u ^ (8 * k + 5)) *
        ((16 : ℝ) ^ k)⁻¹ := by
    intro u
    unfold bbpNum
    rw [div_pow, ← pow_mul, pow_add, pow_add, pow_add]
    field_simp
  simp_rw [hexp]
  rw [intervalIntegral.integral_mul_const, div_eq_mul_inv]
  congr 1
  have hci : ∀ m : ℕ, IntervalIntegrable (fun u : ℝ => u ^ m) volume 0 1 := fun m =>
    (continuous_pow m).intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun u : ℝ => 4 * u ^ (8 * k)) volume 0 1 := (hci _).const_mul 4
  have h43 : IntervalIntegrable (fun u : ℝ => 4 * u ^ (8 * k) - 2 * u ^ (8 * k + 3)) volume 0 1 :=
    h4.sub ((hci _).const_mul 2)
  have h434 : IntervalIntegrable
      (fun u : ℝ => 4 * u ^ (8 * k) - 2 * u ^ (8 * k + 3) - u ^ (8 * k + 4)) volume 0 1 :=
    h43.sub (hci _)
  rw [intervalIntegral.integral_sub h434 (hci _), intervalIntegral.integral_sub h43 (hci _),
    intervalIntegral.integral_sub h4 ((hci _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_unit, integral_pow_unit, integral_pow_unit, integral_pow_unit]
  unfold bbpTerm
  push_cast
  ring

/-- Algebraic identity behind the BBP antiderivative. -/
theorem bbp_integrand_identity {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    4 * (1 / (1 + (u - 1) ^ 2) * 1) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
      2 * ((-2 * u) / (2 - u ^ 2)) = bbpNum u / (1 - u ^ 8 / 16) := by
  have hq1 : u ^ 2 - 2 * u + 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (u - 1)])
  have hq2 : 2 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have hq3 : 1 - u ^ 8 / 16 ≠ 0 := ne_of_gt (by linarith)
  have key : bbpNum u / (1 - u ^ 8 / 16) = 16 * (1 - u) / ((2 - u ^ 2) * (u ^ 2 - 2 * u + 2)) := by
    unfold bbpNum
    rw [div_eq_div_iff hq3 (mul_ne_zero hq2 hq1)]
    ring
  have hL : 4 * (1 / (1 + (u - 1) ^ 2) * 1) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
      2 * ((-2 * u) / (2 - u ^ 2)) = (8 - 4 * u) / (u ^ 2 - 2 * u + 2) + (-4 * u) / (2 - u ^ 2) := by
    rw [show 1 + (u - 1) ^ 2 = u ^ 2 - 2 * u + 2 by ring]
    ring
  rw [hL, div_add_div _ _ hq1 hq2, key, div_eq_div_iff (mul_ne_zero hq1 hq2) (mul_ne_zero hq2 hq1)]
  ring

/-- `π = ∫_0^1 N(u) / (1 - u^8/16) du`. -/
theorem pi_eq_bbp_integral :
    Real.pi = ∫ u in (0 : ℝ)..1, bbpNum u / (1 - u ^ 8 / 16) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => 4 * Real.arctan (s - 1) - 2 * Real.log (s ^ 2 - 2 * s + 2) +
          2 * Real.log (2 - s ^ 2))
        (bbpNum u / (1 - u ^ 8 / 16)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hq1 : u ^ 2 - 2 * u + 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (u - 1)])
    have hq2 : 2 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hu.1, hu.2])
    have hs : HasDerivAt (fun s : ℝ => s - 1) 1 u := (hasDerivAt_id' u).sub_const 1
    have ha : HasDerivAt (fun s : ℝ => 4 * Real.arctan (s - 1))
        (4 * (1 / (1 + (u - 1) ^ 2) * 1)) u := hs.arctan.const_mul 4
    have hp1 : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * s + 2) (2 * u - 2) u := by
      have h := ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id' u).const_mul 2)).add_const 2
      convert h using 1; push_cast; ring
    have hp2 : HasDerivAt (fun s : ℝ => 2 - s ^ 2) (-2 * u) u := by
      have h := (hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)
      convert h using 1; push_cast; ring
    have hl1 : HasDerivAt (fun s : ℝ => 2 * Real.log (s ^ 2 - 2 * s + 2))
        (2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2))) u := (hp1.log hq1).const_mul 2
    have hl2 : HasDerivAt (fun s : ℝ => 2 * Real.log (2 - s ^ 2))
        (2 * ((-2 * u) / (2 - u ^ 2))) u := (hp2.log hq2).const_mul 2
    have hcomb := (ha.sub hl1).add hl2
    rw [← bbp_integrand_identity hu.1 hu.2]
    exact hcomb
  have hcont : ContinuousOn (fun u : ℝ => bbpNum u / (1 - u ^ 8 / 16)) (Set.uIcc 0 1) := by
    apply continuous_bbpNum.continuousOn.div (by fun_prop)
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    show (1 : ℝ) - u ^ 8 / 16 ≠ 0
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : Real.arctan ((1 : ℝ) - 1) = 0 := by norm_num
  have h2 : Real.arctan ((0 : ℝ) - 1) = -(Real.pi / 4) := by
    rw [zero_sub, Real.arctan_neg, Real.arctan_one]
  have h3 : Real.log ((1 : ℝ) ^ 2 - 2 * 1 + 2) = 0 := by norm_num
  have h4 : Real.log (2 - (1 : ℝ) ^ 2) = 0 := by norm_num
  have h5 : Real.log ((0 : ℝ) ^ 2 - 2 * 0 + 2) = Real.log 2 := by norm_num
  have h6 : Real.log (2 - (0 : ℝ) ^ 2) = Real.log 2 := by norm_num
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Geometric partial-sum error for the BBP series. -/
theorem bbp_partial_sum_error (n : ℕ) :
    |Real.pi - ∑ k ∈ Finset.range n, (bbpTerm k : ℝ) / (16 : ℝ) ^ k| ≤ 5 / (16 : ℝ) ^ n := by
  have hterm_cont : ∀ k : ℕ, Continuous (fun u : ℝ => bbpNum u * (u ^ 8 / 16) ^ k) := fun k =>
    continuous_bbpNum.mul (by fun_prop)
  have hsum_cont : ∀ m : ℕ,
      Continuous (fun u : ℝ => ∑ k ∈ Finset.range m, bbpNum u * (u ^ 8 / 16) ^ k) := fun m =>
    continuous_finsetSum _ (fun k _ => hterm_cont k)
  have hint_sum : ∀ m : ℕ,
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range m, bbpNum u * (u ^ 8 / 16) ^ k =
      ∑ k ∈ Finset.range m, ∫ u in (0 : ℝ)..1, bbpNum u * (u ^ 8 / 16) ^ k := fun m =>
    intervalIntegral.integral_finsetSum (fun k _ => (hterm_cont k).intervalIntegrable 0 1)
  have hsum_eq : ∑ k ∈ Finset.range n, (bbpTerm k : ℝ) / (16 : ℝ) ^ k =
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range n, bbpNum u * (u ^ 8 / 16) ^ k := by
    rw [hint_sum]
    exact Finset.sum_congr rfl (fun k _ => bbpTerm_div_pow_eq_integral k)
  have hcont1 : ContinuousOn (fun u : ℝ => bbpNum u / (1 - u ^ 8 / 16)) (Set.uIcc 0 1) := by
    apply continuous_bbpNum.continuousOn.div (by fun_prop)
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    show (1 : ℝ) - u ^ 8 / 16 ≠ 0
    linarith
  have hsub_eq : Real.pi - ∑ k ∈ Finset.range n, (bbpTerm k : ℝ) / (16 : ℝ) ^ k =
      ∫ u in (0 : ℝ)..1, bbpNum u * (u ^ 8 / 16) ^ n / (1 - u ^ 8 / 16) := by
    rw [pi_eq_bbp_integral, hsum_eq,
      ← intervalIntegral.integral_sub hcont1.intervalIntegrable ((hsum_cont n).intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    have hden : 1 - u ^ 8 / 16 ≠ 0 := ne_of_gt (by linarith)
    have hgs := geom_sum_mul (u ^ 8 / 16) n
    have hS : ∑ k ∈ Finset.range n, (u ^ 8 / 16) ^ k = (1 - (u ^ 8 / 16) ^ n) / (1 - u ^ 8 / 16) := by
      rw [eq_div_iff hden]; linear_combination -hgs
    show bbpNum u / (1 - u ^ 8 / 16) - ∑ k ∈ Finset.range n, bbpNum u * (u ^ 8 / 16) ^ k =
      bbpNum u * (u ^ 8 / 16) ^ n / (1 - u ^ 8 / 16)
    rw [← Finset.mul_sum, hS]
    ring
  rw [hsub_eq]
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖bbpNum u * (u ^ 8 / 16) ^ n / (1 - u ^ 8 / 16)‖ ≤ 5 / (16 : ℝ) ^ n := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    have h3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have h4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have h5 : 0 ≤ u ^ 5 := pow_nonneg hu0 5
    have h3' : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    have h4' : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
    have h5' : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1
    have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
    have h8' : 0 ≤ u ^ 8 := pow_nonneg hu0 8
    have hN0 : 0 ≤ bbpNum u := by unfold bbpNum; linarith
    have hN4 : bbpNum u ≤ 4 := by unfold bbpNum; linarith
    have hden : 15 / 16 ≤ 1 - u ^ 8 / 16 := by linarith
    have hx0 : 0 ≤ u ^ 8 / 16 := by positivity
    have hpow : (u ^ 8 / 16) ^ n ≤ 1 / (16 : ℝ) ^ n := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ hx0 (by linarith) n
    have hval : 0 ≤ bbpNum u * (u ^ 8 / 16) ^ n / (1 - u ^ 8 / 16) :=
      div_nonneg (mul_nonneg hN0 (pow_nonneg hx0 n)) (by linarith)
    rw [Real.norm_of_nonneg hval, div_le_iff₀ (by linarith)]
    have h16 : (0 : ℝ) < 1 / (16 : ℝ) ^ n := by positivity
    have hmul : bbpNum u * (u ^ 8 / 16) ^ n ≤ 4 * (1 / (16 : ℝ) ^ n) :=
      mul_le_mul hN4 hpow (pow_nonneg hx0 n) (by norm_num)
    have heq : 5 / (16 : ℝ) ^ n = 5 * (1 / (16 : ℝ) ^ n) := by ring
    rw [heq]
    nlinarith
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [Real.norm_eq_abs] using hnorm

/-- **Exact Bailey--Borwein--Plouffe formula:** `∑ a(k) / 16^k = π`. -/
theorem hasSum_bbp : HasSum (fun k : ℕ => (bbpTerm k : ℝ) / (16 : ℝ) ^ k) Real.pi := by
  have hnn : ∀ k : ℕ, 0 ≤ (bbpTerm k : ℝ) / (16 : ℝ) ^ k := fun k =>
    div_nonneg (bbpTerm_bounds_real k).1.le (by positivity)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hzero : Filter.Tendsto (fun n : ℕ => 5 / (16 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).const_mul 5
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hzero
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact bbp_partial_sum_error n

/-! ### Heads, tails, and the shift conjugacy -/

/-- Rational BBP head `H_n = ∑_{k=0}^n 16^{n-k} a(k)`. -/
def bbpHead (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - k) * bbpTerm k

/-- Analytic BBP tail `τ_n = ∑_{j ≥ 0} a(n + 1 + j) / 16^{j + 1}`. -/
noncomputable def bbpTail (n : ℕ) : ℝ :=
  ∑' j : ℕ, (bbpTerm (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1)

theorem bbpHead_zero : bbpHead 0 = 47 / 15 := by
  unfold bbpHead; simp [bbpTerm_zero]

theorem bbpHead_succ (n : ℕ) : bbpHead (n + 1) = 16 * bbpHead n + bbpTerm (n + 1) := by
  unfold bbpHead
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

/-- `16 * x` has a reduced denominator dividing that of `x`. -/
theorem den_sixteen_mul_dvd (x : ℚ) : ((16 : ℚ) * x).den ∣ x.den := by
  apply rat_den_dvd_div_nat x.pos (a := 16 * x.num)
  push_cast
  rw [mul_div_assoc, Rat.num_div_den]

theorem bbpHead_den_odd (n : ℕ) : Odd (bbpHead n).den := by
  induction n with
  | zero =>
      rw [bbpHead_zero]
      have h : ((47 : ℚ) / 15).den ∣ 15 :=
        rat_den_dvd_div_nat (by norm_num) (a := 47) (by norm_num)
      exact (show Odd 15 by decide).of_dvd_nat h
  | succ n ih =>
      rw [bbpHead_succ]
      have h1 : Odd ((16 : ℚ) * bbpHead n).den := ih.of_dvd_nat (den_sixteen_mul_dvd _)
      exact (h1.mul (bbpTerm_den_odd (n + 1))).of_dvd_nat (Rat.add_den_dvd _ _)

private theorem bbpTail_hasSum (n : ℕ) :
    HasSum (fun j : ℕ => (bbpTerm (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1))
      ((16 : ℝ) ^ n * (Real.pi - ∑ k ∈ Finset.range (n + 1), (bbpTerm k : ℝ) / (16 : ℝ) ^ k)) := by
  have hshift := (hasSum_nat_add_iff' (n + 1)
    (f := fun k : ℕ => (bbpTerm k : ℝ) / (16 : ℝ) ^ k)).mpr hasSum_bbp
  have hmul := hshift.mul_left ((16 : ℝ) ^ n)
  convert hmul using 1
  ext j
  rw [show j + (n + 1) = n + 1 + j by omega, show n + 1 + j = n + (j + 1) by omega, pow_add]
  have h16n : (16 : ℝ) ^ n ≠ 0 := by positivity
  have h16j : (16 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact decomposition `H_n + τ_n = 16^n π`. -/
theorem bbpHead_add_bbpTail (n : ℕ) :
    (bbpHead n : ℝ) + bbpTail n = (16 : ℝ) ^ n * Real.pi := by
  have hhead_eq :
      (16 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (bbpTerm k : ℝ) / (16 : ℝ) ^ k =
        (bbpHead n : ℝ) := by
    unfold bbpHead
    rw [Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    push_cast
    have h16k : (16 : ℝ) ^ k ≠ 0 := by positivity
    rw [show (16 : ℝ) ^ n = (16 : ℝ) ^ (n - k) * (16 : ℝ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkle]]
    field_simp
  unfold bbpTail
  rw [(bbpTail_hasSum n).tsum_eq, mul_sub, hhead_eq]
  ring

/-- Sharp tail bounds `0 < τ_n < 1 / (8n + 9)^2`. -/
theorem bbpTail_bounds (n : ℕ) :
    0 < bbpTail n ∧ bbpTail n < 1 / (8 * (n : ℝ) + 9) ^ 2 := by
  have hsumm := (bbpTail_hasSum n).summable
  have hnn : ∀ j : ℕ, 0 ≤ (bbpTerm (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) := fun j =>
    div_nonneg (bbpTerm_bounds_real _).1.le (by positivity)
  constructor
  · unfold bbpTail
    have h0 : (0 : ℝ) < (bbpTerm (n + 1 + 0) : ℝ) / (16 : ℝ) ^ (0 + 1) :=
      div_pos (bbpTerm_bounds_real _).1 (by positivity)
    exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 (fun j _ => hnn j))
  · have hmaj : ∀ j : ℕ,
        (bbpTerm (n + 1 + j) : ℝ) / (16 : ℝ) ^ (j + 1) <
          (15 / (8 * (n : ℝ) + 9) ^ 2) * (1 / 16 : ℝ) ^ (j + 1) := by
      intro j
      have h1 := (bbpTerm_bounds_real (n + 1 + j)).2
      have hle : (8 * (n : ℝ) + 9) ≤ 8 * ((n + 1 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hsq : (8 * (n : ℝ) + 9) ^ 2 ≤ (8 * ((n + 1 + j : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      have hterm : (bbpTerm (n + 1 + j) : ℝ) < 15 / (8 * (n : ℝ) + 9) ^ 2 :=
        lt_of_lt_of_le h1 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_right hterm (by positivity)
    have hgeom : HasSum (fun j : ℕ => (1 / 16 : ℝ) ^ (j + 1)) (1 / 15 : ℝ) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)
      have hmul := h.mul_left (1 / 16 : ℝ)
      convert hmul using 1
      · ext j; rw [pow_succ']
      · norm_num
    have hmaj_sum := hgeom.mul_left (15 / (8 * (n : ℝ) + 9) ^ 2)
    have hlt := hsumm.tsum_lt_tsum (i := 0) (fun j => (hmaj j).le) (hmaj 0) hmaj_sum.summable
    unfold bbpTail
    rw [hmaj_sum.tsum_eq] at hlt
    have heq : 15 / (8 * (n : ℝ) + 9) ^ 2 * (1 / 15 : ℝ) = 1 / (8 * (n : ℝ) + 9) ^ 2 := by ring
    linarith

/-- One step of the Bailey--Crandall BBP dynamical system. -/
noncomputable def bbpStep (x : ℝ) (n : ℕ) : ℝ :=
  Int.fract (16 * x + (bbpTerm n : ℝ))

/-- Non-autonomous BBP orbit `x_0 = {x₀}`, `x_{n+1} = {16 x_n + a(n)}`. -/
noncomputable def bbpOrbit (x₀ : ℝ) : ℕ → ℝ
  | 0 => Int.fract x₀
  | n + 1 => bbpStep (bbpOrbit x₀ n) n

/-- **Exact non-autonomous BBP shift conjugacy (`carbon_bbp` Thm 1.3(1)):**
`x_{n+1}(x₀) = {16^{n+1} x₀ + H_n} = {16^{n+1} (x₀ + π/16) - τ_n}`. -/
theorem bbpOrbit_eq_fract_shift (x₀ : ℝ) (n : ℕ) :
    bbpOrbit x₀ (n + 1) = Int.fract ((16 : ℝ) ^ (n + 1) * x₀ + (bbpHead n : ℝ)) ∧
    bbpOrbit x₀ (n + 1) =
      Int.fract ((16 : ℝ) ^ (n + 1) * (x₀ + Real.pi / 16) - bbpTail n) := by
  have h1 : ∀ m : ℕ,
      bbpOrbit x₀ (m + 1) = Int.fract ((16 : ℝ) ^ (m + 1) * x₀ + (bbpHead m : ℝ)) := by
    intro m
    induction m with
    | zero =>
        simp only [bbpOrbit, bbpStep, bbpHead_zero, bbpTerm_zero]
        have hdiff : 16 * Int.fract x₀ + ((47 / 15 : ℚ) : ℝ) =
            ((16 : ℝ) ^ (0 + 1) * x₀ + ((47 / 15 : ℚ) : ℝ)) + ((-(16 * ⌊x₀⌋) : ℤ) : ℝ) := by
          unfold Int.fract; push_cast; ring
        rw [hdiff, Int.fract_add_intCast]
    | succ m ih =>
        simp only [bbpOrbit, bbpStep] at ih ⊢
        rw [ih, bbpHead_succ]
        set y : ℝ := (16 : ℝ) ^ (m + 1) * x₀ + (bbpHead m : ℝ)
        have hdiff : 16 * Int.fract y + (bbpTerm (m + 1) : ℝ) =
            ((16 : ℝ) ^ (m + 1 + 1) * x₀ + (((16 : ℚ) * bbpHead m + bbpTerm (m + 1) : ℚ) : ℝ)) +
            ((-(16 * ⌊y⌋) : ℤ) : ℝ) := by
          unfold Int.fract; dsimp only [y]; rw [pow_succ']; push_cast; ring
        rw [hdiff, Int.fract_add_intCast]
  refine ⟨h1 n, ?_⟩
  rw [h1 n]
  congr 1
  have hht := bbpHead_add_bbpTail n
  rw [pow_succ]
  linarith

end BBPBarriers
