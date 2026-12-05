import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace BBPBarriers

/-!
# Euler--Beta CRT Reciprocity and Cross-Base Prime-Component Equidistribution

This module formalizes the exact arithmetic and analytic foundations of Paper 3:

1. **Euler--Beta Series and Analytic Tail Bound:**
   - `eulerBetaTerm k = 2^{k+1} / ((2k+1) * C(2k, k)) = 2 * k! / (2k+1)!!`;
   - Exact recurrence `eulerBetaTerm_succ`, odd denominator `eulerBetaTerm_den_odd`,
     and prime support bound `eulerBetaTerm_den_prime_le`;
   - Exact integral remainder `pi_sub_eulerBetaSum_eq_integral` and geometric tail
     `0 < Real.pi - eulerBetaSum K ≤ 2 / 2^K` (`eulerBeta_tail_bounds`) plus `hasSum_eulerBetaTerm`.
2. **Complete Mod-`p` Euler--Beta CRT Reciprocity (`Neon R2` Thm 1.1 & `Q3` Thm 2):**
   - Exact `p`-integrality predicate `pInt p x := ¬(p ∣ x.den)`;
   - Flat-plateau self-reference `eulerBeta_crt_reciprocity_flat`: for every odd prime `p`
     and `K` with `2K + 1 < p^2` and `K % p < (p - 1)/2`, `S_{ℓ - 1}` is `p`-integral and
     `p S_K ≡ (-1/p) S_{ℓ - 1} (mod p)` (avoiding the false blanket `t_ℓ ∈ ℤ_{(p)}` claim caught
     at `p = 3, K = 3` in the Astra R4 audit);
   - Active prime-crossing transition `eulerBeta_crt_reciprocity_active`: for every odd prime `p`
     and `K` with `2K + 1 < p^2` and `(p - 1)/2 ≤ K % p`, BOTH `S_{ℓ - 1}` and `t_ℓ` are
     `p`-integral and `p S_K ≡ (-1/p) S_{ℓ - 1} + (-2/p) t_ℓ ∑_{j=0}^{d - m} C(m, j) (-1/2)^j (mod p)`;
   - First-plateau corollary `eulerBeta_crt_first_plateau` (`Q3` Thm 2): for every odd prime `p`
     and `p - 1 ≤ K < (3p - 1)/2`, `p S_K ≡ 2 (-1/p) (mod p)`.
3. **Cross-Base CRT Unit Lift, Plateau Disjointness, and Bourgain--Chang / Gram Reduction:**
   - `crt_unit_lift_exists` (`Neon R6` Thm 2.2): exact CRT lift `γ, A ∈ (ℤ/Qℤ)^×` preserving
     every local multiplicative order `orderOf (γ : ZMod p_i) = orderOf (b_i : ZMod p_i)` and
     satisfying `∏_i e_{p_i}(A_i b_i^n) = e_Q(A γ^n)`;
   - `cross_base_band_disjoint_2_3` and `eulerBeta_plateau_bands_disjoint`;
   - `bourgain_chang_block_split` (recording the rescaled exponent `ε_BC / 4` from Astra R4)
     and `gram_conditional_cancellation` / `gram_partition_conditional_cancellation`.
-/

/-! ### Section 1: Euler--Beta Series, Double Factorials, Odd Denominators, and Tail Bound -/

/-- Product of the first `n` odd positive integers: `oddDoubleFact n = ∏_{j < n} (2j + 1)`. -/
def oddDoubleFact (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (2 * j + 1)

theorem oddDoubleFact_zero : oddDoubleFact 0 = 1 := by
  simp [oddDoubleFact]

theorem oddDoubleFact_succ (n : ℕ) : oddDoubleFact (n + 1) = oddDoubleFact n * (2 * n + 1) := by
  simp [oddDoubleFact, Finset.prod_range_succ]

theorem oddDoubleFact_pos (n : ℕ) : 0 < oddDoubleFact n := by
  induction n with
  | zero => simp [oddDoubleFact_zero]
  | succ n ih => rw [oddDoubleFact_succ]; positivity

theorem oddDoubleFact_odd (n : ℕ) : Odd (oddDoubleFact n) := by
  induction n with
  | zero => rw [oddDoubleFact_zero]; exact odd_one
  | succ n ih =>
      rw [oddDoubleFact_succ]
      exact ih.mul ⟨n, rfl⟩

theorem factorial_two_mul (k : ℕ) :
    (2 * k).factorial = 2 ^ k * k.factorial * oddDoubleFact k := by
  induction k with
  | zero => simp [oddDoubleFact_zero]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
        oddDoubleFact_succ, Nat.factorial_succ, pow_succ]
      ring

theorem centralBinom_mul_factorial (k : ℕ) :
    (2 * k + 1) * Nat.choose (2 * k) k * k.factorial = 2 ^ k * oddDoubleFact (k + 1) := by
  have hcb := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  rw [show 2 * k - k = k by omega, factorial_two_mul] at hcb
  have hcancel : Nat.choose (2 * k) k * k.factorial = 2 ^ k * oddDoubleFact k := by
    apply Nat.mul_right_cancel (Nat.factorial_pos k)
    linarith [show Nat.choose (2 * k) k * k.factorial * k.factorial =
      2 ^ k * oddDoubleFact k * k.factorial by linarith]
  rw [oddDoubleFact_succ]
  calc (2 * k + 1) * Nat.choose (2 * k) k * k.factorial
      = (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial) := by ring
    _ = (2 * k + 1) * (2 ^ k * oddDoubleFact k) := by rw [hcancel]
    _ = 2 ^ k * (oddDoubleFact k * (2 * k + 1)) := by ring

/-- The `k`-th Euler--Beta rational summand `t_k = 2^{k+1} / ((2k+1) * C(2k, k))`. -/
def eulerBetaTerm (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (k + 1) / (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ)

/-- Prefix sum `S_{n - 1} = ∑_{k = 0}^{n - 1} t_k` (equals `0` at `n = 0`). -/
def eulerBetaPrefix (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, eulerBetaTerm k

/-- Partial sum `S_K = ∑_{k = 0}^K t_k` (`K ≥ 0`). -/
def eulerBetaSum (K : ℕ) : ℚ :=
  eulerBetaPrefix (K + 1)

theorem eulerBetaTerm_eq_doubleFact (k : ℕ) :
    eulerBetaTerm k = (2 * (k.factorial : ℚ)) / (oddDoubleFact (k + 1) : ℚ) := by
  unfold eulerBetaTerm
  have h1 : (0 : ℚ) < (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (by omega))
  have h2 : (0 : ℚ) < (oddDoubleFact (k + 1) : ℚ) := by exact_mod_cast oddDoubleFact_pos (k + 1)
  have hid : (((2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) * (k.factorial : ℚ) =
      (2 : ℚ) ^ k * (oddDoubleFact (k + 1) : ℚ) := by
    exact_mod_cast centralBinom_mul_factorial k
  rw [div_eq_div_iff h1.ne' h2.ne', pow_succ]
  linarith

theorem eulerBetaTerm_zero : eulerBetaTerm 0 = 2 := by
  rw [eulerBetaTerm_eq_doubleFact, oddDoubleFact_succ, oddDoubleFact_zero]
  norm_num

theorem eulerBetaTerm_pos (k : ℕ) : 0 < eulerBetaTerm k := by
  rw [eulerBetaTerm_eq_doubleFact]
  have h1 : (0 : ℚ) < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℚ) < (oddDoubleFact (k + 1) : ℚ) := by exact_mod_cast oddDoubleFact_pos (k + 1)
  positivity

theorem eulerBetaTerm_succ (k : ℕ) :
    eulerBetaTerm (k + 1) = ((k + 1 : ℚ) / (2 * k + 3 : ℚ)) * eulerBetaTerm k := by
  rw [eulerBetaTerm_eq_doubleFact (k + 1), eulerBetaTerm_eq_doubleFact k,
    Nat.factorial_succ, oddDoubleFact_succ (k + 1)]
  have h1 : (oddDoubleFact (k + 1) : ℚ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos (k + 1)).ne'
  have h2 : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Helper: if `x = (a : ℚ) / (b : ℚ)` with `b > 0`, then `x.den ∣ b`. -/
private theorem rat_den_dvd_of_eq_div {x : ℚ} {a : ℤ} {b : ℕ} (_hb : 0 < b)
    (hx : x = (a : ℚ) / (b : ℚ)) : x.den ∣ b := by
  have hq : x = Rat.divInt a b := by
    rw [hx, Rat.divInt_eq_div]; simp
  rw [hq]
  exact Int.ofNat_dvd.mp (by simpa using Rat.den_dvd a b)

/-- Helper: if a prime `p` divides `∏ j ∈ Finset.range n, f j`, then `p ∣ f j` for some `j < n`. -/
private theorem prime_dvd_prod_range {p n : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    (h : p ∣ ∏ j ∈ Finset.range n, f j) : ∃ j < n, p ∣ f j := by
  induction n with
  | zero =>
      simp only [Finset.prod_range_zero] at h
      exact absurd h hp.not_dvd_one
  | succ n ih =>
      rw [Finset.prod_range_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · obtain ⟨j, hj, hjd⟩ := ih h1
        exact ⟨j, by omega, hjd⟩
      · exact ⟨n, by omega, h2⟩

/-- Every Euler--Beta summand `t_k` has an odd reduced denominator (`v_2(t_k) ≥ 1`). -/
theorem eulerBetaTerm_den_odd (k : ℕ) : Odd (eulerBetaTerm k).den := by
  have hdvd : (eulerBetaTerm k).den ∣ oddDoubleFact (k + 1) := by
    apply rat_den_dvd_of_eq_div (oddDoubleFact_pos (k + 1)) (a := (2 * k.factorial : ℕ))
    rw [eulerBetaTerm_eq_doubleFact]
    push_cast; rfl
  exact (oddDoubleFact_odd (k + 1)).of_dvd_nat hdvd

/-- Every prime dividing the reduced denominator of `t_k` is odd and at most `2k + 1`. -/
theorem eulerBetaTerm_den_prime_le {k p : ℕ} (hp : p.Prime) (hd : p ∣ (eulerBetaTerm k).den) :
    p ≠ 2 ∧ p ≤ 2 * k + 1 := by
  have hdvd : (eulerBetaTerm k).den ∣ oddDoubleFact (k + 1) := by
    apply rat_den_dvd_of_eq_div (oddDoubleFact_pos (k + 1)) (a := (2 * k.factorial : ℕ))
    rw [eulerBetaTerm_eq_doubleFact]; push_cast; rfl
  have hp_odf : p ∣ oddDoubleFact (k + 1) := hd.trans hdvd
  constructor
  · rintro rfl
    obtain ⟨m, hm⟩ := oddDoubleFact_odd (k + 1)
    omega
  · unfold oddDoubleFact at hp_odf
    obtain ⟨j, hjlt, hjp⟩ := prime_dvd_prod_range hp (fun j => 2 * j + 1) hp_odf
    have hle := Nat.le_of_dvd (by omega) hjp
    omega

/-- Beta integral representation: `2 * ∫_0^1 ((1 - t^2)/2)^k dt = t_k`. -/
theorem eulerBetaTerm_eq_integral (k : ℕ) :
    (eulerBetaTerm k : ℝ) = 2 * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) / 2) ^ k := by
  induction k with
  | zero =>
      rw [eulerBetaTerm_zero]
      simp
  | succ k ih =>
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => s * (1 - s ^ 2) ^ (k + 1))
            ((2 * (k : ℝ) + 3) * (1 - t ^ 2) ^ (k + 1) - 2 * ((k : ℝ) + 1) * (1 - t ^ 2) ^ k) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)
          exact h.congr_deriv (by norm_num)
        have h2 := (hasDerivAt_id t).mul (h1.pow (k + 1))
        exact h2.congr_deriv (by simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel]; push_cast; ring)
      have hcont : ContinuousOn
          (fun t : ℝ => (2 * (k : ℝ) + 3) * (1 - t ^ 2) ^ (k + 1) -
            2 * ((k : ℝ) + 1) * (1 - t ^ 2) ^ k) (Set.uIcc 0 1) := by
        have hc : Continuous (fun t : ℝ => (1 : ℝ) - t ^ 2) :=
          continuous_const.sub (continuous_id.pow 2)
        exact (((continuous_const.mul (hc.pow (k + 1))).sub
          (continuous_const.mul (hc.pow k)))).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable)
      have hzero : (1 : ℝ) * (1 - (1 : ℝ) ^ 2) ^ (k + 1) - 0 * (1 - (0 : ℝ) ^ 2) ^ (k + 1) = 0 := by
        simp
      rw [hzero] at hftc
      have hpow_cont : ∀ n : ℕ, Continuous (fun t : ℝ => (1 - t ^ 2) ^ n) := fun n =>
        (continuous_const.sub (continuous_id.pow 2)).pow n
      have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (k + 1)) MeasureTheory.volume 0 1 :=
        (hpow_cont (k + 1)).intervalIntegrable 0 1
      have hint0 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ k) MeasureTheory.volume 0 1 :=
        (hpow_cont k).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint0.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hscale : ∀ n : ℕ,
          ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) / 2) ^ n =
            (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n) / (2 : ℝ) ^ n := by
        intro n
        simp_rw [div_pow, div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const]
      rw [eulerBetaTerm_succ, Rat.cast_mul, Rat.cast_div, ih, hscale k, hscale (k + 1)]
      push_cast
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      linarith

/-- Exact integral formula for the Euler--Beta remainder `π - S_K`. -/
theorem pi_sub_eulerBetaSum_eq_integral (K : ℕ) :
    Real.pi - (eulerBetaSum K : ℝ) =
      ∫ t in (0 : ℝ)..1, 4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2) := by
  have hden_cont : Continuous (fun t : ℝ => (1 : ℝ) + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hden_ne : ∀ t : ℝ, (1 : ℝ) + t ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
  have hpi : Real.pi = ∫ t in (0 : ℝ)..1, (4 : ℝ) / (1 + t ^ 2) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => 4 * Real.arctan s) (4 / (1 + t ^ 2)) t := by
      intro t _
      exact ((Real.hasDerivAt_arctan t).const_mul 4).congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) :=
      continuous_const.div hden_cont hden_ne
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [Real.arctan_one, Real.arctan_zero] at hftc
    linarith
  have hterm_cont : ∀ k : ℕ, Continuous (fun t : ℝ => 2 * ((1 - t ^ 2) / 2) ^ k) := fun k =>
    continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).div_const 2).pow k)
  have hsum_cont : ∀ n : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.range n, 2 * ((1 - t ^ 2) / 2) ^ k) := by
    intro n
    induction n with
    | zero => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm_cont n)
  have hint_sum : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range n, 2 * ((1 - t ^ 2) / 2) ^ k =
      ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..1, 2 * ((1 - t ^ 2) / 2) ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hci_prev : IntervalIntegrable
            (fun t : ℝ => ∑ k ∈ Finset.range n, 2 * ((1 - t ^ 2) / 2) ^ k) MeasureTheory.volume 0 1 :=
          (hsum_cont n).intervalIntegrable 0 1
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add hci_prev ((hterm_cont n).intervalIntegrable 0 1), ih]
  have hsum_int : (eulerBetaSum K : ℝ) =
      ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (K + 1), 2 * ((1 - t ^ 2) / 2) ^ k := by
    unfold eulerBetaSum eulerBetaPrefix
    rw [Rat.cast_sum, hint_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eulerBetaTerm_eq_integral k, intervalIntegral.integral_const_mul]
  have hgeom : ∀ t : ℝ,
      4 / (1 + t ^ 2) - ∑ k ∈ Finset.range (K + 1), 2 * ((1 - t ^ 2) / 2) ^ k =
        4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2) := by
    intro t
    have hden : 1 + t ^ 2 ≠ 0 := hden_ne t
    have hgs := geom_sum_mul ((1 - t ^ 2) / 2) (K + 1)
    have h2 : (∑ k ∈ Finset.range (K + 1), 2 * ((1 - t ^ 2) / 2) ^ k) * (1 + t ^ 2) =
        4 * (1 - ((1 - t ^ 2) / 2) ^ (K + 1)) := by
      rw [← Finset.mul_sum]
      calc 2 * (∑ k ∈ Finset.range (K + 1), ((1 - t ^ 2) / 2) ^ k) * (1 + t ^ 2)
          = -4 * ((∑ k ∈ Finset.range (K + 1), ((1 - t ^ 2) / 2) ^ k) * ((1 - t ^ 2) / 2 - 1)) := by ring
        _ = -4 * (((1 - t ^ 2) / 2) ^ (K + 1) - 1) := by rw [hgs]
        _ = 4 * (1 - ((1 - t ^ 2) / 2) ^ (K + 1)) := by ring
    field_simp
    linarith
  have hci1 : IntervalIntegrable (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) MeasureTheory.volume 0 1 :=
    (continuous_const.div hden_cont hden_ne).intervalIntegrable 0 1
  have hci2 : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range (K + 1), 2 * ((1 - t ^ 2) / 2) ^ k) MeasureTheory.volume 0 1 :=
    (hsum_cont (K + 1)).intervalIntegrable 0 1
  rw [hpi, hsum_int, ← intervalIntegral.integral_sub hci1 hci2]
  exact intervalIntegral.integral_congr (fun t _ => hgeom t)

/-- Sharp exponential tail bound `0 < π - S_K ≤ 2 / 2^K` for every `K : ℕ`. -/
theorem eulerBeta_tail_bounds (K : ℕ) :
    0 < Real.pi - (eulerBetaSum K : ℝ) ∧ Real.pi - (eulerBetaSum K : ℝ) ≤ 2 / (2 : ℝ) ^ K := by
  rw [pi_sub_eulerBetaSum_eq_integral K]
  have hcont_all : Continuous (fun t : ℝ => 4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2)) :=
    (continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).div_const 2).pow (K + 1))).div
      (continuous_const.add (continuous_id.pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)))
  have hcont : ContinuousOn
      (fun t : ℝ => 4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2)) (Set.Icc 0 1) :=
    hcont_all.continuousOn
  constructor
  · apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont
    · intro t ht
      have ht1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h1 : 0 ≤ (1 - t ^ 2) / 2 := by linarith
      positivity
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      norm_num
  · have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2) ≤ 2 / (2 : ℝ) ^ K := by
      intro t ht
      have hbase_nn : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
      have hbase_le : (1 - t ^ 2) / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg t]
      have hpow : ((1 - t ^ 2) / 2) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
        pow_le_pow_left₀ hbase_nn hbase_le (K + 1)
      have hnum : 4 * ((1 - t ^ 2) / 2) ^ (K + 1) ≤ 2 / (2 : ℝ) ^ K := by
        calc 4 * ((1 - t ^ 2) / 2) ^ (K + 1) ≤ 4 * (1 / 2 : ℝ) ^ (K + 1) := by linarith
          _ = 2 / (2 : ℝ) ^ K := by rw [one_div_pow, pow_succ]; field_simp; ring
      have hden : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      exact (div_le_self (by positivity) hden).trans hnum
    have hint1 : IntervalIntegrable
        (fun t : ℝ => 4 * ((1 - t ^ 2) / 2) ^ (K + 1) / (1 + t ^ 2)) MeasureTheory.volume 0 1 :=
      hcont_all.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun _ : ℝ => 2 / (2 : ℝ) ^ K) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hle
    simpa using hm

/-- Convergence of the Euler--Beta series `∑_{k = 0}^∞ t_k = π`. -/
theorem hasSum_eulerBetaTerm : HasSum (fun k : ℕ => (eulerBetaTerm k : ℝ)) Real.pi := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by exact_mod_cast (eulerBetaTerm_pos k).le)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  have hK : N ≤ K := by omega
  have hsum_eq : ∑ k ∈ Finset.range (K + 1), (eulerBetaTerm k : ℝ) = (eulerBetaSum K : ℝ) := by
    unfold eulerBetaSum eulerBetaPrefix; rw [Rat.cast_sum]
  rw [hsum_eq, Real.dist_eq, abs_sub_comm]
  have ⟨hpos, hle⟩ := eulerBeta_tail_bounds K
  rw [abs_of_pos hpos]
  have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  have h2 : 2 / (2 : ℝ) ^ K = 2 * (1 / 2 : ℝ) ^ K := by rw [one_div_pow]; ring
  linarith

/-! ### Section 2: Exact Mod-`p` Euler--Beta CRT Reciprocity (`Neon R2` Thm 1.1 & `Q3` Thm 2) -/

/-- A rational number `x : ℚ` is `p`-integral when `p` does not divide its reduced denominator. -/
def pInt (p : ℕ) (x : ℚ) : Prop := ¬(p ∣ x.den)

private theorem pInt_of_eq_div {p : ℕ} (_hp : p.Prime) {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hpb : ¬(p ∣ b)) (hx : x = (a : ℚ) / (b : ℚ)) : pInt p x := by
  unfold pInt
  intro hpd
  exact hpb (hpd.trans (rat_den_dvd_of_eq_div hb hx))

private theorem ratCast_zmod_of_eq_div {p : ℕ} [Fact p.Prime] {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hpb : ¬(p ∣ b)) (hx : x = (a : ℚ) / (b : ℚ)) :
    (x : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpx : pInt p x := pInt_of_eq_div hp hb hpb hx
  have hden_ne : (x.den : ZMod p) ≠ 0 := by
    intro h0; exact hpx ((ZMod.natCast_eq_zero_iff x.den p).mp h0)
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0; exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hcross : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have hnum : (a : ℚ) / (b : ℚ) * (x.den : ℚ) = (x.num : ℚ) := by
      rw [← hx]; exact Rat.mul_den_eq_num x
    have hbR : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp at hnum
    linarith
  have hcrossZ : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast hcross
  have hmod : (x.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (x.den : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hcrossZ
    simpa using this
  rw [Rat.cast_def, div_eq_div_iff hden_ne hb_ne]
  exact hmod

theorem pInt_zero (p : ℕ) (hp : p.Prime) : pInt p 0 := by
  unfold pInt; simpa using hp.not_dvd_one

theorem pInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) := by
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have hy' : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
    have hx1 := Rat.num_div_den x
    have hy1 := Rat.num_div_den y
    conv_lhs => rw [← hx1, ← hy1]
    push_cast; field_simp
  exact pInt_of_eq_div hp (Nat.mul_pos x.pos y.pos) (hp.prime.not_dvd_mul hx hy) hxy

theorem ratCast_zmod_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    ((x + y : ℚ) : ZMod p) = (x : ZMod p) + (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have hy' : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
    have hx1 := Rat.num_div_den x
    have hy1 := Rat.num_div_den y
    conv_lhs => rw [← hx1, ← hy1]
    push_cast; field_simp
  rw [ratCast_zmod_of_eq_div (Nat.mul_pos x.pos y.pos) (hp.prime.not_dvd_mul hx hy) hxy]
  have hxne : (x.den : ZMod p) ≠ 0 := fun h0 => hx ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hyne : (y.den : ZMod p) ≠ 0 := fun h0 => hy ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  rw [Rat.cast_def, Rat.cast_def]
  push_cast
  field_simp

theorem pInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) := by
  have hxy : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hx1 := Rat.num_div_den x
    have hy1 := Rat.num_div_den y
    conv_lhs => rw [← hx1, ← hy1]
    push_cast; ring
  exact pInt_of_eq_div hp (Nat.mul_pos x.pos y.pos) (hp.prime.not_dvd_mul hx hy) hxy

theorem ratCast_zmod_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    ((x * y : ℚ) : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hxy : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hx1 := Rat.num_div_den x
    have hy1 := Rat.num_div_den y
    conv_lhs => rw [← hx1, ← hy1]
    push_cast; ring
  rw [ratCast_zmod_of_eq_div (Nat.mul_pos x.pos y.pos) (hp.prime.not_dvd_mul hx hy) hxy]
  rw [Rat.cast_def, Rat.cast_def]
  push_cast; ring

theorem pInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pInt_zero p hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact pInt_add hp (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem ratCast_zmod_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) :
    ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ratCast_zmod_add (hf a (Finset.mem_insert_self a s))
          (pInt_sum hp s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem pInt_nat_mul_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) :
    pInt p ((p : ℚ) * x) ∧ (((p : ℚ) * x : ℚ) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hpp : pInt p (p : ℚ) := by unfold pInt; simpa using hp.not_dvd_one
  refine ⟨pInt_mul hp hpp hx, ?_⟩
  rw [ratCast_zmod_mul hpp hx, Rat.cast_natCast, ZMod.natCast_self, zero_mul]

/-- Factor out `p^u` from `(u*p + r)!` with exact Wilson residue modulo `p`. -/
private theorem factorial_block_split (p : ℕ) [Fact p.Prime] (u r : ℕ) :
    ∃ F : ℕ, (u * p + r).factorial = p ^ u * F ∧
      (F : ZMod p) = (-1 : ZMod p) ^ u * (u.factorial : ZMod p) * (r.factorial : ZMod p) := by
  have hp : p.Prime := Fact.out
  -- First prove the `r = 0` case by induction on `u`:
  have hbase : ∀ n : ℕ, ∃ F0 : ℕ, (n * p).factorial = p ^ n * F0 ∧
      (F0 : ZMod p) = (-1 : ZMod p) ^ n * (n.factorial : ZMod p) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
        obtain ⟨F0, hF0, hmod0⟩ := ih
        have hstep : ∀ t : ℕ, (n * p + t).factorial =
            (n * p).factorial * ∏ j ∈ Finset.range t, (n * p + j + 1) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
              rw [show n * p + (t + 1) = (n * p + t) + 1 by omega, Nat.factorial_succ, iht,
                Finset.prod_range_succ]
              ring
        have hnp1 : ((n + 1) * p).factorial =
            (n * p + (p - 1)).factorial * ((n + 1) * p) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have heq : (n + 1) * p = (n * p + (p - 1)) + 1 := by rw [Nat.succ_mul]; omega
          rw [heq, Nat.factorial_succ]
          ring
        rw [hstep (p - 1), hF0] at hnp1
        refine ⟨F0 * (∏ j ∈ Finset.range (p - 1), (n * p + j + 1)) * (n + 1), ?_, ?_⟩
        · rw [hnp1, pow_succ]; ring
        · have hprod : ((∏ j ∈ Finset.range (p - 1), (n * p + j + 1) : ℕ) : ZMod p) = -1 := by
            rw [Nat.cast_prod]
            have heq : ∏ j ∈ Finset.range (p - 1), ((n * p + j + 1 : ℕ) : ZMod p) =
                ∏ j ∈ Finset.range (p - 1), ((j + 1 : ℕ) : ZMod p) := by
              apply Finset.prod_congr rfl
              intro j _
              push_cast
              simp
            rw [heq, ← Nat.cast_prod, show ∏ j ∈ Finset.range (p - 1), (j + 1) = (p - 1).factorial by
              clear heq; induction (p - 1) with
              | zero => simp
              | succ t iht => rw [Finset.prod_range_succ, iht, Nat.factorial_succ]; ring]
            exact ZMod.wilsons_lemma p
          rw [Nat.cast_mul, Nat.cast_mul, hmod0, hprod, Nat.factorial_succ, pow_succ]
          push_cast; ring
  obtain ⟨F0, hF0, hmod0⟩ := hbase u
  have htail : (u * p + r).factorial = (u * p).factorial * ∏ j ∈ Finset.range r, (u * p + j + 1) := by
    induction r with
    | zero => simp
    | succ r ihr =>
        rw [show u * p + (r + 1) = (u * p + r) + 1 by omega, Nat.factorial_succ, ihr,
          Finset.prod_range_succ]
        ring
  refine ⟨F0 * ∏ j ∈ Finset.range r, (u * p + j + 1), ?_, ?_⟩
  · rw [htail, hF0]; ring
  · have hprod : ((∏ j ∈ Finset.range r, (u * p + j + 1) : ℕ) : ZMod p) = (r.factorial : ZMod p) := by
      rw [Nat.cast_prod]
      have heq : ∏ j ∈ Finset.range r, ((u * p + j + 1 : ℕ) : ZMod p) =
          ∏ j ∈ Finset.range r, ((j + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro j _; push_cast; simp
      rw [heq, ← Nat.cast_prod]
      congr 1
      clear htail heq
      induction r with
      | zero => simp
      | succ t iht => rw [Finset.prod_range_succ, iht, Nat.factorial_succ]; ring
    rw [Nat.cast_mul, hmod0, hprod]

/-- Every full block of `p` consecutive odd numbers with the unique multiple of `p` removed
has product `≡ -1 (mod p)`. -/
private theorem oddBlock_prod_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    ∃ B : ℕ, (∏ j ∈ Finset.range p, (2 * (a * p + j) + 1)) = p * (2 * a + 1) * B ∧
      (B : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  set m := (p - 1) / 2
  have hm_lt : m < p := by omega
  have h2m : 2 * m + 1 = p := by omega
  have hmem : m ∈ Finset.range p := Finset.mem_range.mpr hm_lt
  have hmul_p : 2 * (a * p + m) + 1 = p * (2 * a + 1) := by
    calc 2 * (a * p + m) + 1 = 2 * a * p + (2 * m + 1) := by ring
      _ = 2 * a * p + p := by rw [h2m]
      _ = p * (2 * a + 1) := by ring
  refine ⟨∏ j ∈ (Finset.range p).erase m, (2 * (a * p + j) + 1), ?_, ?_⟩
  · rw [← hmul_p]
    exact (Finset.mul_prod_erase (Finset.range p) (fun j => 2 * (a * p + j) + 1) hmem).symm
  · -- The map `j ↦ (2 * (a * p + j) + 1 : ZMod p)` bijects `(range p).erase m` onto `Finset.univ.erase 0`.
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle := Nat.le_of_dvd (by norm_num) hd
      have := hp.two_le
      omega
    rw [Nat.cast_prod]
    have hbij :
        ∏ j ∈ (Finset.range p).erase m, ((2 * (a * p + j) + 1 : ℕ) : ZMod p) =
        ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x := by
      refine Finset.prod_bij (fun j _ => ((2 * (a * p + j) + 1 : ℕ) : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_univ, and_true] at hj ⊢
        intro h0
        have hlin : (2 : ZMod p) * (j : ZMod p) + 1 = 0 := by
          push_cast at h0; simpa [ZMod.natCast_self] using h0
        have hlin_m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
          have := congrArg (fun n : ℕ => (n : ZMod p)) h2m
          simpa [ZMod.natCast_self] using this
        have hjeq : (j : ZMod p) = (m : ZMod p) := mul_left_cancel₀ h2ne (by linear_combination hlin - hlin_m)
        have hval := congrArg ZMod.val hjeq
        rw [ZMod.val_natCast_of_lt hj.2, ZMod.val_natCast_of_lt hm_lt] at hval
        exact hj.1 hval
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
        push_cast at heq
        simp only [ZMod.natCast_self, mul_zero, zero_add] at heq
        have hjeq : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_left_cancel₀ h2ne (by linear_combination heq)
        have hval := congrArg ZMod.val hjeq
        rw [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hval
        exact hval
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        set y : ZMod p := (x - 1) * (2 : ZMod p)⁻¹
        refine ⟨y.val, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_range]
          refine ⟨?_, ZMod.val_lt y⟩
          intro hval
          have hy : y = (m : ZMod p) := by rw [← hval, ZMod.natCast_zmod_val]
          have h2y : (2 : ZMod p) * y = x - 1 := by
            dsimp only [y]; field_simp
          have h2mZ : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
            have := congrArg (fun n : ℕ => (n : ZMod p)) h2m
            simpa [ZMod.natCast_self] using this
          rw [hy] at h2y
          exact hx (by linear_combination h2mZ - h2y)
        · push_cast
          simp only [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
          dsimp only [y]; field_simp; ring
    rw [hbij]
    -- Product of all nonzero elements of `ZMod p` equals `((p - 1)! : ZMod p) = -1`:
    have hprod_nz : ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x = ((p - 1).factorial : ZMod p) := by
      have hbi2 :
          ∏ j ∈ Finset.range (p - 1), ((j + 1 : ℕ) : ZMod p) =
          ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x := by
        refine Finset.prod_bij (fun j _ => ((j + 1 : ℕ) : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          simp only [Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
          intro h0
          have hdv := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h0
          have := Nat.le_of_dvd (by omega) hdv
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_range] at hj₁ hj₂
          have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          omega
        · intro x hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx (by rw [← ZMod.natCast_zmod_val x, h0]; simp))
          refine ⟨x.val - 1, Finset.mem_range.mpr (by have := ZMod.val_lt x; omega), ?_⟩
          rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]
      rw [← hbi2, ← Nat.cast_prod]
      congr 1
      induction (p - 1) with
      | zero => simp
      | succ t iht => rw [Finset.prod_range_succ, iht, Nat.factorial_succ]; ring
    rw [hprod_nz, ZMod.wilsons_lemma p]

/-- Factor out `p^u` from `oddDoubleFact (u * p + s)` for any `s ≤ (p - 1) / 2`. -/
private theorem oddDoubleFact_block_split_flat (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u s : ℕ) :
    ∃ D : ℕ, oddDoubleFact (u * p + s) = p ^ u * D ∧
      (D : ZMod p) = (-1 : ZMod p) ^ u * (oddDoubleFact u : ZMod p) * (oddDoubleFact s : ZMod p) := by
  -- First prove `s = 0` by induction on `u`:
  have hbase : ∀ n : ℕ, ∃ D0 : ℕ, oddDoubleFact (n * p) = p ^ n * D0 ∧
      (D0 : ZMod p) = (-1 : ZMod p) ^ n * (oddDoubleFact n : ZMod p) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp [oddDoubleFact_zero], by simp [oddDoubleFact_zero]⟩
    | succ n ih =>
        obtain ⟨D0, hD0, hmod0⟩ := ih
        obtain ⟨B, hB, hBmod⟩ := oddBlock_prod_mod_p p hp2 n
        have hsplit : oddDoubleFact ((n + 1) * p) =
            oddDoubleFact (n * p) * ∏ j ∈ Finset.range p, (2 * (n * p + j) + 1) := by
          unfold oddDoubleFact
          rw [show (n + 1) * p = n * p + p by ring, Finset.prod_range_add]
        rw [hD0, hB] at hsplit
        refine ⟨D0 * (2 * n + 1) * B, ?_, ?_⟩
        · rw [hsplit, pow_succ]; ring
        · rw [Nat.cast_mul, Nat.cast_mul, hmod0, hBmod, oddDoubleFact_succ, pow_succ]
          push_cast; ring
  obtain ⟨D0, hD0, hmod0⟩ := hbase u
  have hsplit : oddDoubleFact (u * p + s) =
      oddDoubleFact (u * p) * ∏ j ∈ Finset.range s, (2 * (u * p + j) + 1) := by
    unfold oddDoubleFact; rw [Finset.prod_range_add]
  refine ⟨D0 * ∏ j ∈ Finset.range s, (2 * (u * p + j) + 1), ?_, ?_⟩
  · rw [hsplit, hD0]; ring
  · have htail : ((∏ j ∈ Finset.range s, (2 * (u * p + j) + 1) : ℕ) : ZMod p) =
        (oddDoubleFact s : ZMod p) := by
      unfold oddDoubleFact
      rw [Nat.cast_prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _; push_cast; simp
    rw [Nat.cast_mul, hmod0, htail]

/-- Every `oddDoubleFact n` with `2 * n ≤ p` is coprime to `p`. -/
private theorem oddDoubleFact_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 2 * n ≤ p) :
    ¬(p ∣ oddDoubleFact n) := by
  unfold oddDoubleFact
  intro hd
  obtain ⟨j, hjlt, hjd⟩ := prime_dvd_prod_range hp (fun j => 2 * j + 1) hd
  have hle := Nat.le_of_dvd (by omega) hjd
  omega

/-- Every Euler--Beta summand `t_u` with `2 * u + 1 < p` is `p`-integral. -/
theorem eulerBetaTerm_pInt_of_two_mul_lt {p u : ℕ} (hp : p.Prime) (hu : 2 * u + 1 < p) :
    pInt p (eulerBetaTerm u) := by
  have hd : ¬(p ∣ oddDoubleFact (u + 1)) := oddDoubleFact_not_dvd hp (by omega)
  apply pInt_of_eq_div hp (oddDoubleFact_pos (u + 1)) hd (a := (2 * u.factorial : ℕ))
  rw [eulerBetaTerm_eq_doubleFact]; push_cast; rfl

/-- Flat-zone `p`-integrality: for odd prime `p`, `2 * u < p`, and `r < (p - 1)/2`, `t_{up + r}` is `p`-integral. -/
theorem eulerBetaTerm_pInt_flat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u r : ℕ}
    (hu : 2 * u < p) (hr : r < (p - 1) / 2) :
    pInt p (eulerBetaTerm (u * p + r)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨F, hF, _⟩ := factorial_block_split p u r
  obtain ⟨D, hD, hDmod⟩ := oddDoubleFact_block_split_flat p hp2 u (r + 1)
  have hD_ne : (D : ZMod p) ≠ 0 := by
    rw [hDmod]
    have h1 : (-1 : ZMod p) ^ u ≠ 0 := pow_ne_zero u (by simp)
    have h2 : (oddDoubleFact u : ZMod p) ≠ 0 := fun h0 =>
      oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have h3 : (oddDoubleFact (r + 1) : ZMod p) ≠ 0 := fun h0 =>
      oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hpD : ¬(p ∣ D) := fun hd => hD_ne ((ZMod.natCast_eq_zero_iff D p).mpr hd)
  have hDpos : 0 < D := Nat.pos_of_ne_zero (fun h0 => hpD (by rw [h0]; exact dvd_zero p))
  apply pInt_of_eq_div hp hDpos hpD (a := (2 * F : ℕ))
  rw [eulerBetaTerm_eq_doubleFact, hF, show u * p + r + 1 = u * p + (r + 1) by omega, hD]
  have hpR : ((p : ℚ) ^ u) ≠ 0 := pow_ne_zero u (by exact_mod_cast hp.ne_zero)
  push_cast
  field_simp

/-- Auxiliary identity in `ZMod p`: `-(m!)^2 = legendreSym p (-1)` and `2^m = legendreSym p 2` for odd prime `p`. -/
private theorem neg_half_fact_sq_eq_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    -(((((p - 1) / 2).factorial : ZMod p)) ^ 2) = (legendreSym p (-1) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have hhalf : p / 2 = m := by omega
  have hpair : ((p - 1).factorial : ZMod p) = (-1 : ZMod p) ^ m * ((m.factorial : ZMod p) ^ 2) := by
    have hsplit : (2 * m).factorial = m.factorial * ∏ j ∈ Finset.range m, (m + j + 1) := by
      clear h2m hhalf
      have h1 : ∀ t : ℕ, (m + t).factorial = m.factorial * ∏ j ∈ Finset.range t, (m + j + 1) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
            rw [show m + (t + 1) = (m + t) + 1 by omega, Nat.factorial_succ, iht, Finset.prod_range_succ]
            ring
      simpa [two_mul] using h1 m
    rw [← h2m, hsplit, Nat.cast_mul, Nat.cast_prod]
    have hrev : ∏ j ∈ Finset.range m, ((m + j + 1 : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
      have hstep : ∏ j ∈ Finset.range m, ((m + j + 1 : ℕ) : ZMod p) =
          ∏ j ∈ Finset.range m, (-((m - j : ℕ) : ZMod p)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjlt : j < m := Finset.mem_range.mp hj
        have hsum : (m + j + 1) + (m - j) = p := by omega
        have hZ := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        rw [Nat.cast_add, ZMod.natCast_self] at hZ
        exact eq_neg_of_add_eq_zero_left hZ
      rw [hstep, Finset.prod_neg, Finset.card_range]
      congr 1
      have hbij : ∏ j ∈ Finset.range m, ((m - j : ℕ) : ZMod p) =
          ∏ k ∈ Finset.range m, ((k + 1 : ℕ) : ZMod p) := by
        refine Finset.prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨m - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          rw [show m - 1 - j + 1 = m - j by omega]
      rw [hbij, ← Nat.cast_prod]
      congr 1
      induction m with
      | zero => simp
      | succ t iht => rw [Finset.prod_range_succ, iht, Nat.factorial_succ]; ring
    rw [hrev]; ring
  have hwil := ZMod.wilsons_lemma p
  rw [hpair] at hwil
  have hleg := legendreSym.eq_pow p (-1)
  rw [hhalf] at hleg
  push_cast at hleg
  have hsq : (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m = 1 := by
    rw [← mul_pow]; simp
  rw [hleg]
  calc -((m.factorial : ZMod p) ^ 2)
      = ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m) * (m.factorial : ZMod p) ^ 2 * (-1) := by
          rw [hsq]; ring
    _ = (-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2) * (-1) := by ring
    _ = (-1 : ZMod p) ^ m * (-1) * (-1) := by rw [hwil]
    _ = (-1 : ZMod p) ^ m := by ring

/-- Exact first-pole residue: `p * t_{u*p + m} ≡ (-2/p) * t_u (mod p)` for odd prime `p` and `2u + 1 < p`. -/
theorem p_mul_eulerBetaTerm_pole {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℕ}
    (hu : 2 * u + 1 < p) :
    pInt p ((p : ℚ) * eulerBetaTerm (u * p + (p - 1) / 2)) ∧
    (((p : ℚ) * eulerBetaTerm (u * p + (p - 1) / 2) : ℚ) : ZMod p) =
      (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have hhalf : p / 2 = m := by omega
  obtain ⟨F, hF, hFmod⟩ := factorial_block_split p u m
  obtain ⟨D0, hD0, hD0mod⟩ := oddDoubleFact_block_split_flat p hp2 u m
  have hD_eq : oddDoubleFact (u * p + m + 1) = p ^ (u + 1) * (D0 * (2 * u + 1)) := by
    rw [oddDoubleFact_succ, hD0, show 2 * (u * p + m) + 1 = p * (2 * u + 1) by rw [← h2m]; ring, pow_succ]
    ring
  set D := D0 * (2 * u + 1)
  have hDmod : (D : ZMod p) = (-1 : ZMod p) ^ u * (oddDoubleFact (u + 1) : ZMod p) * (oddDoubleFact m : ZMod p) := by
    dsimp only [D]
    rw [Nat.cast_mul, hD0mod, oddDoubleFact_succ]
    push_cast; ring
  have hD_ne : (D : ZMod p) ≠ 0 := by
    rw [hDmod]
    have h1 : (-1 : ZMod p) ^ u ≠ 0 := pow_ne_zero u (by simp)
    have h2 : (oddDoubleFact (u + 1) : ZMod p) ≠ 0 := fun h0 =>
      oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have h3 : (oddDoubleFact m : ZMod p) ≠ 0 := fun h0 =>
      oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hpD : ¬(p ∣ D) := fun hd => hD_ne ((ZMod.natCast_eq_zero_iff D p).mpr hd)
  have hDpos : 0 < D := Nat.pos_of_ne_zero (fun h0 => hpD (by rw [h0]; exact dvd_zero p))
  have hrat : (p : ℚ) * eulerBetaTerm (u * p + m) = ((2 * F : ℕ) : ℚ) / (D : ℚ) := by
    rw [eulerBetaTerm_eq_doubleFact, hF, hD_eq]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpuQ : (p : ℚ) ^ u ≠ 0 := pow_ne_zero u hpQ
    have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    push_cast
    rw [pow_succ]
    field_simp
  refine ⟨pInt_of_eq_div hp hDpos hpD hrat, ?_⟩
  rw [ratCast_zmod_of_eq_div hDpos hpD hrat]
  -- Compute `(eulerBetaTerm u : ZMod p)` cleanly:
  have htu : (eulerBetaTerm u : ZMod p) = (2 * (u.factorial : ZMod p)) / (oddDoubleFact (u + 1) : ZMod p) := by
    have h := ratCast_zmod_of_eq_div (x := eulerBetaTerm u) (oddDoubleFact_pos (u + 1))
      (oddDoubleFact_not_dvd hp (by omega))
      (a := (2 * u.factorial : ℕ)) (by rw [eulerBetaTerm_eq_doubleFact]; push_cast; rfl)
    simpa using h
  -- Relate `oddDoubleFact m` to `(p - 1)! = -1`:
  have hodf_m : (2 : ZMod p) ^ m * (m.factorial : ZMod p) * (oddDoubleFact m : ZMod p) = -1 := by
    have hnat := factorial_two_mul m
    rw [show 2 * m = p - 1 by omega] at hnat
    have hZ := congrArg (fun n : ℕ => (n : ZMod p)) hnat
    rw [ZMod.wilsons_lemma p] at hZ
    simpa [Nat.cast_mul, Nat.cast_pow] using hZ.symm
  have hleg_neg2 : (legendreSym p (-2) : ZMod p) = -((2 : ZMod p) ^ m * ((m.factorial : ZMod p) ^ 2)) := by
    have h1 := legendreSym.eq_pow p (-2)
    rw [hhalf] at h1
    push_cast at h1
    have h2 := neg_half_fact_sq_eq_legendre p hp2
    have h3 := legendreSym.eq_pow p (-1)
    rw [hhalf] at h3
    push_cast at h3
    rw [h1, show (-2 : ZMod p) = (-1 : ZMod p) * 2 by ring, mul_pow, ← h3, ← h2]
    ring
  have hodf_u_ne : (oddDoubleFact (u + 1) : ZMod p) ≠ 0 := fun h0 =>
    oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hodf_m_ne : (oddDoubleFact m : ZMod p) ≠ 0 := fun h0 =>
    oddDoubleFact_not_dvd hp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  rw [htu, hleg_neg2]
  push_cast
  rw [hFmod, hDmod]
  have hneg1_ne : (-1 : ZMod p) ^ u ≠ 0 := pow_ne_zero u (by simp)
  have hden_ne : (-1 : ZMod p) ^ u * (oddDoubleFact (u + 1) : ZMod p) * (oddDoubleFact m : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hneg1_ne hodf_u_ne) hodf_m_ne
  rw [show -((2 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2) *
      (2 * (u.factorial : ZMod p) / (oddDoubleFact (u + 1) : ZMod p)) =
      (-((2 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2) * (2 * (u.factorial : ZMod p))) /
      (oddDoubleFact (u + 1) : ZMod p) by ring]
  rw [div_eq_div_iff hden_ne hodf_u_ne]
  linear_combination (2 * (-1 : ZMod p) ^ u * (u.factorial : ZMod p) * (m.factorial : ZMod p) *
    (oddDoubleFact (u + 1) : ZMod p)) * hodf_m

/-- Exact active-zone binomial formula: for odd prime `p`, `2u + 1 < p`, and `0 ≤ j ≤ m = (p - 1)/2`,
`p * t_{up + m + j} ≡ C(m, j) * (-1/2)^j * (-2/p) * t_u (mod p)`. -/
theorem p_mul_eulerBetaTerm_active {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u j : ℕ}
    (hu : 2 * u + 1 < p) (hj : j ≤ (p - 1) / 2) :
    pInt p ((p : ℚ) * eulerBetaTerm (u * p + (p - 1) / 2 + j)) ∧
    (((p : ℚ) * eulerBetaTerm (u * p + (p - 1) / 2 + j) : ℚ) : ZMod p) =
      (Nat.choose ((p - 1) / 2) j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j *
        (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  induction j with
  | zero =>
      simpa using p_mul_eulerBetaTerm_pole hp2 hu
  | succ j ih =>
      have ⟨hpInt_prev, hmod_prev⟩ := ih (by omega)
      set k := u * p + m + j
      have hden_eq : 2 * k + 3 = (2 * u + 1) * p + 2 * (j + 1) := by
        dsimp only [k]; rw [← h2m]; ring
      have hden_not_dvd : ¬(p ∣ (2 * k + 3)) := by
        rw [hden_eq, Nat.dvd_add_right (dvd_mul_left p (2 * u + 1))]
        intro hd
        rcases hp.dvd_mul.mp hd with h2 | hj1
        · have := Nat.le_of_dvd (by norm_num) h2; have := hp.two_le; omega
        · have := Nat.le_of_dvd (by omega) hj1; omega
      have hratio_rat : ((k + 1 : ℚ) / (2 * k + 3 : ℚ)) =
          (((k + 1 : ℕ) : ℤ) : ℚ) / ((2 * k + 3 : ℕ) : ℚ) := by push_cast; rfl
      have hratio_pInt : pInt p ((k + 1 : ℚ) / (2 * k + 3 : ℚ)) :=
        pInt_of_eq_div hp (by omega) hden_not_dvd hratio_rat
      have hsucc_eq : (p : ℚ) * eulerBetaTerm (u * p + m + (j + 1)) =
          ((k + 1 : ℚ) / (2 * k + 3 : ℚ)) * ((p : ℚ) * eulerBetaTerm k) := by
        rw [show u * p + m + (j + 1) = k + 1 by omega, eulerBetaTerm_succ k]
        ring
      refine ⟨by rw [hsucc_eq]; exact pInt_mul hp hratio_pInt hpInt_prev, ?_⟩
      rw [hsucc_eq, ratCast_zmod_mul hratio_pInt hpInt_prev, hmod_prev,
        ratCast_zmod_of_eq_div (by omega) hden_not_dvd hratio_rat]
      -- Reduce `(k + 1) / (2k + 3)` mod `p`:
      have hnum_mod : (((k + 1 : ℕ) : ℤ) : ZMod p) = -((m - j : ℕ) : ZMod p) := by
        have hsum : (k + 1) + (m - j) = (u + 1) * p := by
          dsimp only [k]
          calc u * p + m + j + 1 + (m - j) = u * p + (2 * m + 1) := by omega
            _ = u * p + p := by rw [h2m]
            _ = (u + 1) * p := by ring
        have hZ := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hZ
        simpa using eq_neg_of_add_eq_zero_left hZ
      have hden_mod : ((2 * k + 3 : ℕ) : ZMod p) = 2 * ((j + 1 : ℕ) : ZMod p) := by
        rw [hden_eq]; push_cast; simp
      have hj1_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
        omega
      have hchoose : (Nat.choose m (j + 1) : ZMod p) * ((j + 1 : ℕ) : ZMod p) =
          (Nat.choose m j : ZMod p) * ((m - j : ℕ) : ZMod p) := by
        have hnat := Nat.choose_succ_right_eq m j
        have hZ := congrArg (fun n : ℕ => (n : ZMod p)) hnat
        simpa [Nat.cast_mul, mul_comm] using hZ
      have hrat_eq : (-((m - j : ℕ) : ZMod p)) / (2 * ((j + 1 : ℕ) : ZMod p)) *
          (Nat.choose m j : ZMod p) =
          (Nat.choose m (j + 1) : ZMod p) * (-(2 : ZMod p)⁻¹) := by
        rw [show (Nat.choose m (j + 1) : ZMod p) * (-(2 : ZMod p)⁻¹) =
            (-(Nat.choose m (j + 1) : ZMod p)) / (2 : ZMod p) by ring,
          div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h2ne hj1_ne) h2ne]
        linear_combination 2 * hchoose
      rw [hnum_mod, hden_mod, pow_succ]
      calc (-((m - j : ℕ) : ZMod p)) / (2 * ((j + 1 : ℕ) : ZMod p)) *
            ((Nat.choose m j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j *
              (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p))
          = ((-((m - j : ℕ) : ZMod p)) / (2 * ((j + 1 : ℕ) : ZMod p)) *
              (Nat.choose m j : ZMod p)) * (-(2 : ZMod p)⁻¹) ^ j *
              (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p) := by ring
        _ = ((Nat.choose m (j + 1) : ZMod p) * (-(2 : ZMod p)⁻¹)) * (-(2 : ZMod p)⁻¹) ^ j *
              (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p) := by rw [hrat_eq]
        _ = (Nat.choose m (j + 1) : ZMod p) * ((-(2 : ZMod p)⁻¹) ^ j * -(2 : ZMod p)⁻¹) *
              (legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p) := by ring

/-- Complete block Euler--Beta CRT reciprocity (`Q3` Eq. (9)): for odd prime `p` and `2u + 1 < p`,
`p * ∑_{r = 0}^{p - 1} t_{up + r} ≡ (-1/p) * t_u (mod p)`. -/
theorem p_mul_eulerBetaBlock_complete {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℕ}
    (hu : 2 * u + 1 < p) :
    pInt p ((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) ∧
    (((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r) : ℚ) : ZMod p) =
      (legendreSym p (-1) : ZMod p) * (eulerBetaTerm u : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  have hp_split : p = m + (m + 1) := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  have hsum_eq :
      (p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r) =
      (∑ r ∈ Finset.range m, (p : ℚ) * eulerBetaTerm (u * p + r)) +
      (∑ j ∈ Finset.range (m + 1), (p : ℚ) * eulerBetaTerm (u * p + m + j)) := by
    rw [hp_split, Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]
  have hflat_pInt : ∀ r ∈ Finset.range m, pInt p ((p : ℚ) * eulerBetaTerm (u * p + r)) :=
    fun r hr => (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 (by omega) (Finset.mem_range.mp hr))).1
  have hact_pInt : ∀ j ∈ Finset.range (m + 1), pInt p ((p : ℚ) * eulerBetaTerm (u * p + m + j)) :=
    fun j hj => (p_mul_eulerBetaTerm_active hp2 hu (by have := Finset.mem_range.mp hj; omega)).1
  rw [hsum_eq]
  refine ⟨pInt_add hp (pInt_sum hp _ _ hflat_pInt) (pInt_sum hp _ _ hact_pInt), ?_⟩
  rw [ratCast_zmod_add (pInt_sum hp _ _ hflat_pInt) (pInt_sum hp _ _ hact_pInt),
    ratCast_zmod_sum _ _ hflat_pInt, ratCast_zmod_sum _ _ hact_pInt]
  have hflat_zero : ∑ r ∈ Finset.range m, (((p : ℚ) * eulerBetaTerm (u * p + r) : ℚ) : ZMod p) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    exact (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 (by omega) (Finset.mem_range.mp hr))).2
  rw [hflat_zero, zero_add]
  have hact_sum :
      ∑ j ∈ Finset.range (m + 1), (((p : ℚ) * eulerBetaTerm (u * p + m + j) : ℚ) : ZMod p) =
      (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j) *
        ((legendreSym p (-2) : ZMod p) * (eulerBetaTerm u : ZMod p)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(p_mul_eulerBetaTerm_active hp2 hu (by have := Finset.mem_range.mp hj; omega)).2]
    ring
  rw [hact_sum]
  -- Evaluate binomial sum `∑_{j=0}^m C(m, j) (-1/2)^j = (1 - 1/2)^m = (2⁻¹)^m = (2/p)`:
  have hbinom : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j =
      (2 : ZMod p)⁻¹ ^ m := by
    have hpow := add_pow (-(2 : ZMod p)⁻¹) (1 : ZMod p) m
    have h12 : -(2 : ZMod p)⁻¹ + 1 = (2 : ZMod p)⁻¹ := by field_simp [h2ne]; ring
    rw [h12] at hpow
    rw [hpow]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [hbinom]
  have hhalf : p / 2 = m := by omega
  have hleg2 : (2 : ZMod p) ^ m = (legendreSym p 2 : ZMod p) := by
    rw [legendreSym.eq_pow, hhalf]; push_cast; rfl
  have hleg2_inv : (2 : ZMod p)⁻¹ ^ m = (legendreSym p 2 : ZMod p) := by
    have hmul : (2 : ZMod p)⁻¹ ^ m * (2 : ZMod p) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h2ne, one_pow]
    have hsq : (legendreSym p 2 : ZMod p) * (legendreSym p 2 : ZMod p) = 1 := by
      rw [← sq, ← Int.cast_pow, legendreSym.sq_one]
      · simp
      · intro h0; exact h2ne (by simpa using h0)
    rw [hleg2] at hmul
    calc (2 : ZMod p)⁻¹ ^ m = (2 : ZMod p)⁻¹ ^ m * ((legendreSym p 2 : ZMod p) * (legendreSym p 2 : ZMod p)) := by
          rw [hsq, mul_one]
      _ = ((2 : ZMod p)⁻¹ ^ m * (legendreSym p 2 : ZMod p)) * (legendreSym p 2 : ZMod p) := by ring
      _ = (legendreSym p 2 : ZMod p) := by rw [hmul, one_mul]
  rw [hleg2_inv, ← mul_assoc, ← Int.cast_mul, ← legendreSym.mul,
    show (2 : ℤ) * (-2) = (-1) * (2 * 2) by ring, legendreSym.mul, legendreSym.mul,
    ← sq, legendreSym.sq_one]
  · simp
  · intro h0; exact h2ne (by simpa using h0)

/-- Split `eulerBetaSum K` into `ℓ = K / p` complete blocks of length `p` plus tail `d + 1 = K % p + 1`. -/
private theorem eulerBetaSum_block_decomp (p K : ℕ) (_hp0 : 0 < p) :
    eulerBetaSum K =
      (∑ u ∈ Finset.range (K / p), ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) +
      ∑ r ∈ Finset.range (K % p + 1), eulerBetaTerm ((K / p) * p + r) := by
  unfold eulerBetaSum eulerBetaPrefix
  have hK : K + 1 = (K / p) * p + (K % p + 1) := by
    have := Nat.div_add_mod K p; rw [mul_comm] at this; omega
  rw [hK, Finset.sum_range_add]
  congr 1
  generalize K / p = ℓ
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [show (ℓ + 1) * p = ℓ * p + p by ring, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- **Complete Euler--Beta CRT Reciprocity — Flat Plateau (`Neon R2` Thm 1.1(1)):**
For every odd prime `p` and `K` with `2K + 1 < p^2` and `K % p < (p - 1)/2`,
`S_{ℓ - 1}` (`ℓ = K / p`) is `p`-integral, `p S_K` is `p`-integral, and
`p S_K ≡ (-1/p) * S_{ℓ - 1} (mod p)`.
(Notice that `t_ℓ` is NOT required to be `p`-integral in the flat case, matching the
boundary case `p = 3, K = 3` caught by the Astra R4 audit!) -/
theorem eulerBeta_crt_reciprocity_flat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : ℕ}
    (hK : 2 * K + 1 < p ^ 2) (hflat : K % p < (p - 1) / 2) :
    pInt p (eulerBetaPrefix (K / p)) ∧
    pInt p ((p : ℚ) * eulerBetaSum K) ∧
    (((p : ℚ) * eulerBetaSum K : ℚ) : ZMod p) =
      (legendreSym p (-1) : ZMod p) * (eulerBetaPrefix (K / p) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set ℓ := K / p
  set d := K % p
  have hdiv : ℓ * p + d = K := by dsimp only [ℓ, d]; rw [mul_comm]; exact Nat.div_add_mod K p
  have h2ℓ : 2 * ℓ < p := by
    have : 2 * ℓ * p < p * p := by nlinarith
    exact (Nat.mul_lt_mul_right hp.pos).mp this
  have hpref_pInt : pInt p (eulerBetaPrefix ℓ) := by
    apply pInt_sum hp
    intro u hu
    have hult : u < ℓ := Finset.mem_range.mp hu
    exact eulerBetaTerm_pInt_of_two_mul_lt hp (by omega)
  have hdecomp := eulerBetaSum_block_decomp p K hp.pos
  have hblocks_pInt : ∀ u ∈ Finset.range ℓ,
      pInt p ((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) := by
    intro u hu
    have hult : u < ℓ := Finset.mem_range.mp hu
    exact (p_mul_eulerBetaBlock_complete hp2 (by omega)).1
  have htail_pInt : ∀ r ∈ Finset.range (d + 1),
      pInt p ((p : ℚ) * eulerBetaTerm (ℓ * p + r)) := by
    intro r hr
    have hrlt : r < d + 1 := Finset.mem_range.mp hr
    exact (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 h2ℓ (by omega))).1
  have hmul_eq : (p : ℚ) * eulerBetaSum K =
      (∑ u ∈ Finset.range ℓ, (p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) +
      (∑ r ∈ Finset.range (d + 1), (p : ℚ) * eulerBetaTerm (ℓ * p + r)) := by
    rw [hdecomp, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine ⟨hpref_pInt, ?_, ?_⟩
  · rw [hmul_eq]
    exact pInt_add hp (pInt_sum hp _ _ hblocks_pInt) (pInt_sum hp _ _ htail_pInt)
  · rw [hmul_eq,
      ratCast_zmod_add (pInt_sum hp _ _ hblocks_pInt) (pInt_sum hp _ _ htail_pInt),
      ratCast_zmod_sum _ _ hblocks_pInt, ratCast_zmod_sum _ _ htail_pInt]
    have htail_zero : ∑ r ∈ Finset.range (d + 1), (((p : ℚ) * eulerBetaTerm (ℓ * p + r) : ℚ) : ZMod p) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrlt : r < d + 1 := Finset.mem_range.mp hr
      exact (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 h2ℓ (by omega))).2
    rw [htail_zero, add_zero]
    have hblocks_eq :
        ∑ u ∈ Finset.range ℓ, (((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r) : ℚ) : ZMod p) =
        (legendreSym p (-1) : ZMod p) * ∑ u ∈ Finset.range ℓ, (eulerBetaTerm u : ZMod p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have hult : u < ℓ := Finset.mem_range.mp hu
      exact (p_mul_eulerBetaBlock_complete hp2 (by omega)).2
    rw [hblocks_eq]
    unfold eulerBetaPrefix
    rw [ratCast_zmod_sum _ _ (fun u hu => eulerBetaTerm_pInt_of_two_mul_lt hp (by
      have := Finset.mem_range.mp hu; omega))]

/-- **Complete Euler--Beta CRT Reciprocity — Active Transition (`Neon R2` Thm 1.1(2)):**
For every odd prime `p` and `K` with `2K + 1 < p^2` and `(p - 1)/2 ≤ K % p`,
BOTH `S_{ℓ - 1}` AND `t_ℓ` (`ℓ = K / p`) are automatically `p`-integral (since `2ℓ + 1 < p`),
`p S_K` is `p`-integral, and
`p S_K ≡ (-1/p) * S_{ℓ - 1} + (-2/p) * t_ℓ * ∑_{j=0}^{d - m} C(m, j) (-1/2)^j (mod p)`. -/
theorem eulerBeta_crt_reciprocity_active {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : ℕ}
    (hK : 2 * K + 1 < p ^ 2) (hact : (p - 1) / 2 ≤ K % p) :
    pInt p (eulerBetaPrefix (K / p)) ∧
    pInt p (eulerBetaTerm (K / p)) ∧
    pInt p ((p : ℚ) * eulerBetaSum K) ∧
    (((p : ℚ) * eulerBetaSum K : ℚ) : ZMod p) =
      (legendreSym p (-1) : ZMod p) * (eulerBetaPrefix (K / p) : ZMod p) +
      (legendreSym p (-2) : ZMod p) * (eulerBetaTerm (K / p) : ZMod p) *
        ∑ j ∈ Finset.range (K % p - (p - 1) / 2 + 1),
          (Nat.choose ((p - 1) / 2) j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set ℓ := K / p
  set d := K % p
  set m := (p - 1) / 2
  have hd_lt : d < p := Nat.mod_lt K hp.pos
  have hdiv : ℓ * p + d = K := by dsimp only [ℓ, d]; rw [mul_comm]; exact Nat.div_add_mod K p
  have h2m : 2 * m + 1 = p := by omega
  have h2ℓ1 : 2 * ℓ + 1 < p := by
    have : (2 * ℓ + 1) * p ≤ 2 * K + 1 := by
      calc (2 * ℓ + 1) * p = 2 * ℓ * p + (2 * m + 1) := by rw [h2m]; ring
        _ ≤ 2 * ℓ * p + 2 * d + 1 := by omega
        _ = 2 * (ℓ * p + d) + 1 := by ring
        _ = 2 * K + 1 := by rw [hdiv]
    have hlt : (2 * ℓ + 1) * p < p * p := by nlinarith
    exact (Nat.mul_lt_mul_right hp.pos).mp hlt
  have hpref_pInt : pInt p (eulerBetaPrefix ℓ) :=
    pInt_sum hp _ _ (fun u hu => eulerBetaTerm_pInt_of_two_mul_lt hp (by
      have := Finset.mem_range.mp hu; omega))
  have htℓ_pInt : pInt p (eulerBetaTerm ℓ) := eulerBetaTerm_pInt_of_two_mul_lt hp h2ℓ1
  have hdecomp := eulerBetaSum_block_decomp p K hp.pos
  have htail_split : d + 1 = m + (d - m + 1) := by omega
  have hmul_eq : (p : ℚ) * eulerBetaSum K =
      (∑ u ∈ Finset.range ℓ, (p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) +
      ((∑ r ∈ Finset.range m, (p : ℚ) * eulerBetaTerm (ℓ * p + r)) +
       (∑ j ∈ Finset.range (d - m + 1), (p : ℚ) * eulerBetaTerm (ℓ * p + m + j))) := by
    rw [hdecomp, htail_split, Finset.sum_range_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 2; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]
  have hblocks_pInt : ∀ u ∈ Finset.range ℓ,
      pInt p ((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r)) := fun u hu =>
    (p_mul_eulerBetaBlock_complete hp2 (by have := Finset.mem_range.mp hu; omega)).1
  have hflat_pInt : ∀ r ∈ Finset.range m, pInt p ((p : ℚ) * eulerBetaTerm (ℓ * p + r)) := fun r hr =>
    (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 (by omega) (Finset.mem_range.mp hr))).1
  have hact_pInt : ∀ j ∈ Finset.range (d - m + 1), pInt p ((p : ℚ) * eulerBetaTerm (ℓ * p + m + j)) :=
    fun j hj => (p_mul_eulerBetaTerm_active hp2 h2ℓ1 (by have := Finset.mem_range.mp hj; omega)).1
  refine ⟨hpref_pInt, htℓ_pInt, ?_, ?_⟩
  · rw [hmul_eq]
    exact pInt_add hp (pInt_sum hp _ _ hblocks_pInt)
      (pInt_add hp (pInt_sum hp _ _ hflat_pInt) (pInt_sum hp _ _ hact_pInt))
  · rw [hmul_eq,
      ratCast_zmod_add (pInt_sum hp _ _ hblocks_pInt)
        (pInt_add hp (pInt_sum hp _ _ hflat_pInt) (pInt_sum hp _ _ hact_pInt)),
      ratCast_zmod_add (pInt_sum hp _ _ hflat_pInt) (pInt_sum hp _ _ hact_pInt),
      ratCast_zmod_sum _ _ hblocks_pInt, ratCast_zmod_sum _ _ hflat_pInt,
      ratCast_zmod_sum _ _ hact_pInt]
    have hflat_zero : ∑ r ∈ Finset.range m, (((p : ℚ) * eulerBetaTerm (ℓ * p + r) : ℚ) : ZMod p) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      exact (pInt_nat_mul_zero (eulerBetaTerm_pInt_flat hp2 (by omega) (Finset.mem_range.mp hr))).2
    rw [hflat_zero, zero_add]
    have hblocks_eq :
        ∑ u ∈ Finset.range ℓ, (((p : ℚ) * ∑ r ∈ Finset.range p, eulerBetaTerm (u * p + r) : ℚ) : ZMod p) =
        (legendreSym p (-1) : ZMod p) * (eulerBetaPrefix ℓ : ZMod p) := by
      unfold eulerBetaPrefix
      rw [ratCast_zmod_sum _ _ (fun u hu => eulerBetaTerm_pInt_of_two_mul_lt hp (by
        have := Finset.mem_range.mp hu; omega)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      exact (p_mul_eulerBetaBlock_complete hp2 (by have := Finset.mem_range.mp hu; omega)).2
    have hact_eq :
        ∑ j ∈ Finset.range (d - m + 1), (((p : ℚ) * eulerBetaTerm (ℓ * p + m + j) : ℚ) : ZMod p) =
        (legendreSym p (-2) : ZMod p) * (eulerBetaTerm ℓ : ZMod p) *
          ∑ j ∈ Finset.range (d - m + 1), (Nat.choose m j : ZMod p) * (-(2 : ZMod p)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(p_mul_eulerBetaTerm_active hp2 h2ℓ1 (by have := Finset.mem_range.mp hj; omega)).2]
      ring
    rw [hblocks_eq, hact_eq]

/-- **First-Plateau Reciprocity (`Q3` Theorem 2):** For every odd prime `p` and every
`p - 1 ≤ K < (3p - 1) / 2` (equivalently `2K + 1 < 3p`), `p S_K ≡ 2 * (-1/p) (mod p)`. -/
theorem eulerBeta_crt_first_plateau {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : ℕ}
    (hlo : p - 1 ≤ K) (hhi : 2 * K + 1 < 3 * p) :
    pInt p ((p : ℚ) * eulerBetaSum K) ∧
    (((p : ℚ) * eulerBetaSum K : ℚ) : ZMod p) = 2 * (legendreSym p (-1) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hK_sq : 2 * K + 1 < p ^ 2 := by nlinarith
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · -- `K = p - 1`: one complete block `u = 0`!
    have hsum : eulerBetaSum (p - 1) = ∑ r ∈ Finset.range p, eulerBetaTerm (0 * p + r) := by
      unfold eulerBetaSum eulerBetaPrefix
      rw [show p - 1 + 1 = p by omega]
      simp
    rw [hsum]
    have ⟨hpI, hmod⟩ := p_mul_eulerBetaBlock_complete hp2 (u := 0) (by omega)
    refine ⟨hpI, ?_⟩
    rw [hmod, eulerBetaTerm_zero]
    push_cast; ring
  · -- `p ≤ K` and `2K + 1 < 3p`, so `K / p = 1` and `K % p < (p - 1)/2`:
    have hdiv : K / p = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hmod_lt : K % p < (p - 1) / 2 := by
      have hm := Nat.div_add_mod K p
      rw [hdiv, mul_one] at hm
      omega
    have ⟨_, hpI, hmod⟩ := eulerBeta_crt_reciprocity_flat hp2 hK_sq hmod_lt
    refine ⟨hpI, ?_⟩
    rw [hmod, hdiv]
    unfold eulerBetaPrefix
    simp [eulerBetaTerm_zero]
    ring

/-! ### Section 3: Cross-Base CRT Unit Lift, Plateau Disjointness, and Bourgain--Chang / Gram Reduction -/

/-- Additive circle character `e_Q(a) = exp(2π i a / Q)`. -/
noncomputable def addCharMod (Q : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (Q : ℂ)))

theorem addCharMod_norm (Q : ℕ) (a : ℤ) : ‖addCharMod Q a‖ = 1 := by
  unfold addCharMod
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (Q : ℂ)) =
      (((2 * Real.pi * ((a : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem addCharMod_eq_of_dvd {Q : ℕ} (hQ : 0 < Q) {a b : ℤ} (hd : (Q : ℤ) ∣ (a - b)) :
    addCharMod Q a = addCharMod Q b := by
  obtain ⟨k, hk⟩ := hd
  unfold addCharMod
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (Q : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) / (Q : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : (a : ℂ) = (b : ℂ) + (Q : ℂ) * (k : ℂ) := by
      have : a = b + (Q : ℤ) * k := by linarith
      exact_mod_cast this
    rw [hkC]; field_simp
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Helper: for pairwise distinct primes `p : Fin s → ℕ`, `p i` is coprime to `∏_{j ≠ i} p j`. -/
private theorem coprime_prod_erase_primes {s : ℕ} {p : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (i : Fin s) :
    Nat.Coprime (∏ j ∈ Finset.univ.erase i, p j) (p i) := by
  apply Nat.Coprime.prod_left
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact (Nat.coprime_primes (hp j) (hp i)).mpr (fun heq => hne (hinj heq))

/-- **Cross-Base CRT Unit Lift (`Neon R6` Theorem 2.2, Eq. (2.6)):**
For any `s`-tuple of pairwise distinct primes `p_i`, bases `b_i` coprime to `p_i`, and local
non-vanishing coefficients `A_loc_i` coprime to `p_i`, setting `Q = ∏_i p_i` yields integers
`γ` and `A` that are BOTH units modulo `Q` (`IsCoprime γ Q`, `IsCoprime A Q`), preserve every
local base and multiplicative order (`(γ : ZMod (p i)) = (b i : ZMod (p i))` and
`orderOf (γ : ZMod (p i)) = orderOf (b i : ZMod (p i))`), and collapse the cross-base product
of prime characters into a single modulus-`Q` exponential `∏_i e_{p_i}(A_i b_i^n) = e_Q(A γ^n)`
for every `n : ℕ`. -/
theorem crt_unit_lift_exists {s : ℕ} (p : Fin s → ℕ) (b : Fin s → ℕ) (A_loc : Fin s → ℤ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hb : ∀ i, Nat.Coprime (b i) (p i))
    (hA : ∀ i, IsCoprime (A_loc i) (p i : ℤ)) :
    let Q := ∏ i : Fin s, p i
    ∃ γ A : ℤ,
      IsCoprime γ (Q : ℤ) ∧
      IsCoprime A (Q : ℤ) ∧
      (∀ i : Fin s, (γ : ZMod (p i)) = (b i : ZMod (p i))) ∧
      (∀ i : Fin s, orderOf (γ : ZMod (p i)) = orderOf (b i : ZMod (p i))) ∧
      (∀ n : ℕ, ∏ i : Fin s, addCharMod (p i) (A_loc i * (b i : ℤ) ^ n) =
        addCharMod Q (A * γ ^ n)) := by
  intro Q
  -- Cofactors `M i = ∏_{j ≠ i} p j` satisfy `M i * p i = Q` and `Coprime (M i) (p i)`:
  let M : Fin s → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, p j
  have hMQ : ∀ i : Fin s, M i * p i = Q := by
    intro i
    dsimp only [M, Q]
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hMcop : ∀ i : Fin s, Nat.Coprime (M i) (p i) := coprime_prod_erase_primes hp hinj
  have hQpos : 0 < Q := Finset.prod_pos (fun i _ => (hp i).pos)
  -- For each `i`, choose an integer inverse `u i` of `M i` modulo `p i`:
  have hu_ex : ∀ i : Fin s, ∃ u : ℤ, ((M i : ℤ) * u : ZMod (p i)) = 1 := by
    intro i
    have ⟨u, v, huv⟩ := (hMcop i).isCoprime
    refine ⟨u, ?_⟩
    have hZ := congrArg (fun z : ℤ => (z : ZMod (p i))) huv
    simpa [mul_comm] using hZ
  choose u hu using hu_ex
  -- Explicit CRT lifts `γ` and `A`:
  let γ : ℤ := ∑ i : Fin s, (b i : ℤ) * (M i : ℤ) * u i
  let A : ℤ := ∑ i : Fin s, A_loc i * (M i : ℤ)
  have hM_zero : ∀ i j : Fin s, j ≠ i → ((M j : ℤ) : ZMod (p i)) = 0 := by
    intro i j hne
    have hd : p i ∣ M j := Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)
    exact_mod_cast (ZMod.natCast_eq_zero_iff (M j) (p i)).mpr hd
  have hγ_mod : ∀ i : Fin s, (γ : ZMod (p i)) = (b i : ZMod (p i)) := by
    intro i
    dsimp only [γ]
    rw [Int.cast_sum, Finset.sum_eq_single i]
    · have hui := hu i
      push_cast at hui ⊢
      calc (b i : ZMod (p i)) * (M i : ZMod (p i)) * (u i : ZMod (p i))
          = (b i : ZMod (p i)) * ((M i : ZMod (p i)) * (u i : ZMod (p i))) := by ring
        _ = (b i : ZMod (p i)) * 1 := by rw [hui]
        _ = (b i : ZMod (p i)) := mul_one _
    · intro j _ hne
      rw [Int.cast_mul, Int.cast_mul, hM_zero i j hne]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hA_mod : ∀ i : Fin s, (A : ZMod (p i)) = (A_loc i : ZMod (p i)) * (M i : ZMod (p i)) := by
    intro i
    dsimp only [A]
    rw [Int.cast_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      rw [Int.cast_mul, hM_zero i j hne]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcop_prod : ∀ z : ℤ, (∀ i : Fin s, IsCoprime z (p i : ℤ)) → IsCoprime z (Q : ℤ) := by
    intro z hz
    dsimp only [Q]
    rw [Nat.cast_prod]
    exact IsCoprime.prod_right (fun i _ => hz i)
  have hγ_cop : IsCoprime γ (Q : ℤ) := by
    apply hcop_prod
    intro i
    have hbi : IsCoprime (b i : ℤ) (p i : ℤ) := (hb i).isCoprime
    have hdvd : (p i : ℤ) ∣ (γ - (b i : ℤ)) := by
      have h0 : ((γ - (b i : ℤ) : ℤ) : ZMod (p i)) = 0 := by
        rw [Int.cast_sub, hγ_mod i, Int.cast_natCast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hγeq : γ = (b i : ℤ) + (p i : ℤ) * k := by linarith
    rw [hγeq]
    exact hbi.add_mul_left_left k
  have hA_cop : IsCoprime A (Q : ℤ) := by
    apply hcop_prod
    intro i
    have hAi : IsCoprime (A_loc i * (M i : ℤ)) (p i : ℤ) := (hA i).mul_left (hMcop i).isCoprime
    have hdvd : (p i : ℤ) ∣ (A - A_loc i * (M i : ℤ)) := by
      have h0 : ((A - A_loc i * (M i : ℤ) : ℤ) : ZMod (p i)) = 0 := by
        rw [Int.cast_sub, hA_mod i, Int.cast_mul, Int.cast_natCast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hAeq : A = A_loc i * (M i : ℤ) + (p i : ℤ) * k := by linarith
    rw [hAeq]
    exact hAi.add_mul_left_left k
  refine ⟨γ, A, hγ_cop, hA_cop, hγ_mod, fun i => by rw [hγ_mod i], ?_⟩
  intro n
  -- Rewrite the product of `addCharMod (p i)` as a single `addCharMod Q`:
  have hprod_eq : ∏ i : Fin s, addCharMod (p i) (A_loc i * (b i : ℤ) ^ n) =
      addCharMod Q (∑ i : Fin s, A_loc i * (b i : ℤ) ^ n * (M i : ℤ)) := by
    unfold addCharMod
    rw [← Complex.exp_sum]
    congr 1
    rw [Int.cast_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpi : (p i : ℂ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
    have hMi : (M i : ℂ) ≠ 0 := by exact_mod_cast (Finset.prod_pos (fun j _ => (hp j).pos)).ne'
    have hQM : (Q : ℂ) = (M i : ℂ) * (p i : ℂ) := by exact_mod_cast (hMQ i).symm
    rw [hQM]
    push_cast
    field_simp
  rw [hprod_eq]
  apply addCharMod_eq_of_dvd hQpos
  -- Show `(Q : ℤ) ∣ (∑ i, A_loc i * b_i^n * M_i - A * γ^n)` by checking each prime `p j`:
  have hdvd_each : ∀ j : Fin s, (p j : ℤ) ∣
      ((∑ i : Fin s, A_loc i * (b i : ℤ) ^ n * (M i : ℤ)) - A * γ ^ n) := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_sum, Finset.sum_eq_single j]
    · push_cast
      rw [hA_mod j, hγ_mod j]
      ring
    · intro i _ hne
      rw [Int.cast_mul, hM_zero j i hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Product of pairwise distinct primes dividing an integer divides that integer:
  have hprod_dvd : ∀ (t : Finset (Fin s)) (z : ℤ),
      (∀ j ∈ t, (p j : ℤ) ∣ z) → ((∏ j ∈ t, p j : ℕ) : ℤ) ∣ z := by
    intro t z hz
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Nat.cast_mul]
        have hcop : IsCoprime (p a : ℤ) ((∏ j ∈ t, p j : ℕ) : ℤ) := by
          rw [Nat.cast_prod]
          apply IsCoprime.prod_right
          intro j hj
          have hne : a ≠ j := fun heq => ha (heq ▸ hj)
          exact ((Nat.coprime_primes (hp a) (hp j)).mpr (fun heq => hne (hinj heq))).isCoprime
        exact hcop.mul_dvd (hz a (Finset.mem_insert_self a t))
          (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))
  exact hprod_dvd Finset.univ _ (fun j _ => hdvd_each j)

/-- Exact disjointness of the base-2 and base-3 first-plateau prime bands (`Neon R6` Thm 2.2):
for every `N > 0`, `(5/6) * N * log_2 3 > N`, so `((5/6) N, N]` and `((5/6) N log_2 3, N log_2 3]`
are strictly disjoint. -/
theorem cross_base_band_disjoint_2_3 {N : ℝ} (hN : 0 < N) :
    N < (5 / 6 : ℝ) * N * (Real.log 3 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h53 : 6 * Real.log 2 < 5 * Real.log 3 := by
    have h1 : Real.log ((2 : ℝ) ^ 6) < Real.log ((3 : ℝ) ^ 5) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  have hrat : (1 : ℝ) < (5 / 6 : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [show (5 / 6 : ℝ) * (Real.log 3 / Real.log 2) = (5 * Real.log 3) / (6 * Real.log 2) by ring,
      one_lt_div (by positivity)]
    exact h53
  nlinarith

/-- Algebraic band-width and disjointness inequalities for the `R` Euler--Beta Lucas plateaus
(`Neon R2` Thm 1.2 & `Neon R6` Eq. (2.1)). -/
theorem eulerBeta_plateau_bands_disjoint {R ℓ : ℕ} (hR : 1 ≤ R) (hℓ1 : 1 ≤ ℓ) (hℓR : ℓ ≤ R) :
    ((1 + 1 / (4 * (R : ℝ))) / ((ℓ : ℝ) + 1 / 2) < 1 / (ℓ : ℝ)) ∧
    ((2 : ℝ) ≤ (2 * (R : ℝ) + 1) / ((ℓ : ℝ) + 1 / 2)) ∧
    (ℓ < R → 1 / ((ℓ : ℝ) + 1) < (1 + 1 / (4 * (R : ℝ))) / ((ℓ : ℝ) + 1 / 2)) := by
  have hRp : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hℓp : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓR' : (ℓ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hℓR
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hℓp]
    have h1 : (ℓ : ℝ) / (4 * (R : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
    have h2 : (1 + 1 / (4 * (R : ℝ))) * (ℓ : ℝ) = (ℓ : ℝ) + (ℓ : ℝ) / (4 * (R : ℝ)) := by ring
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · intro hlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) < (1 / (4 * (R : ℝ))) * ((ℓ : ℝ) + 1) := by positivity
    linarith

/-- **Bourgain--Chang Block-Averaging Bound (with Astra R4 rescaled exponent):**
Splitting a window `Ico N (N + L)` into `⌊L / t⌋` blocks of length `t` plus one remainder
transfers any uniform length-`t` block saving `C * t^{1 - ε_BC}` into an average bound
`C * t^{-ε_BC} + t / L`. When `t = ⌊N^{1/4}⌋`, the leading saving scales as `O(N^{-ε_BC / 4})`. -/
theorem bourgain_chang_block_split (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    {N L t : ℕ} (hL : 0 < L) (ht : 0 < t) {C ε : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ a, N ≤ a → a + t ≤ N + L →
      ‖∑ n ∈ Finset.Ico a (a + t), g n‖ ≤ C * (t : ℝ) ^ (1 - ε)) :
    ‖(∑ n ∈ Finset.Ico N (N + L), g n) / (L : ℂ)‖ ≤
      C * (t : ℝ) ^ (-ε) + (t : ℝ) / (L : ℝ) := by
  set q := L / t
  set r := L % t
  have hqr : q * t + r = L := by dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod L t
  have hr_lt : r < t := Nat.mod_lt L ht
  -- Decompose `Ico N (N + L)` into `q` blocks of length `t` and one remainder of length `r`:
  have hdecomp : ∑ n ∈ Finset.Ico N (N + L), g n =
      (∑ j ∈ Finset.range q, ∑ n ∈ Finset.Ico (N + j * t) (N + j * t + t), g n) +
      ∑ n ∈ Finset.Ico (N + q * t) (N + L), g n := by
    have hprefix : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico N (N + k * t), g n =
        ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ico (N + j * t) (N + j * t + t), g n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show N + (k + 1) * t = N + k * t + t by ring,
            ← Finset.sum_Ico_consecutive g (by omega : N ≤ N + k * t) (by omega),
            ih, Finset.sum_range_succ]
    rw [← Finset.sum_Ico_consecutive g (by omega : N ≤ N + q * t) (by omega : N + q * t ≤ N + L),
      hprefix q]
  have hblocks_bd : ‖∑ j ∈ Finset.range q, ∑ n ∈ Finset.Ico (N + j * t) (N + j * t + t), g n‖ ≤
      (q : ℝ) * (C * (t : ℝ) ^ (1 - ε)) := by
    calc _ ≤ ∑ j ∈ Finset.range q, ‖∑ n ∈ Finset.Ico (N + j * t) (N + j * t + t), g n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (C * (t : ℝ) ^ (1 - ε)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < q := Finset.mem_range.mp hj
          exact hblock (N + j * t) (by omega) (by nlinarith)
      _ = (q : ℝ) * (C * (t : ℝ) ^ (1 - ε)) := by simp
  have hrem_bd : ‖∑ n ∈ Finset.Ico (N + q * t) (N + L), g n‖ ≤ (t : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Ico (N + q * t) (N + L), ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (N + q * t) (N + L), (1 : ℝ) := Finset.sum_le_sum (fun n _ => hg n)
      _ = (r : ℝ) := by simp [Nat.card_Ico]; omega
      _ ≤ (t : ℝ) := by exact_mod_cast hr_lt.le
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hqt : (q : ℝ) * (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : q * t ≤ L)
  have hpow : (t : ℝ) ^ (1 - ε) = (t : ℝ) * (t : ℝ) ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add htR, Real.rpow_one]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hLR]
  have htri : ‖∑ n ∈ Finset.Ico N (N + L), g n‖ ≤
      (q : ℝ) * (C * (t : ℝ) ^ (1 - ε)) + (t : ℝ) := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hblocks_bd hrem_bd)
  have hmain : (q : ℝ) * (C * (t : ℝ) ^ (1 - ε)) ≤ C * (t : ℝ) ^ (-ε) * (L : ℝ) := by
    rw [hpow]
    have hnn : 0 ≤ C * (t : ℝ) ^ (-ε) := mul_nonneg hC (Real.rpow_nonneg htR.le _)
    have := mul_le_mul_of_nonneg_left hqt hnn
    linarith
  have hdivL : (C * (t : ℝ) ^ (-ε) + (t : ℝ) / (L : ℝ)) * (L : ℝ) =
      C * (t : ℝ) ^ (-ε) * (L : ℝ) + (t : ℝ) := by field_simp
  linarith

/-- **Gram-Matrix / Bombieri--Selberg One-Prime-Deletion Inequality (`Q3` Eq. (4)):**
For any finite window `W` (`|W| = L > 0`), any family of unit-modulus functions `f : Fin M → ℕ → ℂ`
with off-diagonal correlations `‖(1/L) ∑_{n ∈ W} f p n * star (f q n)‖ ≤ δ` (`p ≠ q`), and
any weight `w : ℕ → ℂ`,
`(1/M) ∑_p ‖(1/L) ∑_{n ∈ W} w n * star (f p n)‖^2 ≤ (1/M + δ) * (1/L) ∑_{n ∈ W} ‖w n‖^2`. -/
theorem gram_conditional_cancellation {M : ℕ} (hM : 0 < M) (W : Finset ℕ) (hW : W.Nonempty)
    (f : Fin M → ℕ → ℂ) (hf : ∀ p n, ‖f p n‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcorr : ∀ p q : Fin M, p ≠ q →
      ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)‖ ≤ δ)
    (w : ℕ → ℂ) :
    (∑ p : Fin M, ‖(∑ n ∈ W, w n * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖ ^ 2) / (M : ℝ) ≤
      ((1 : ℝ) / (M : ℝ) + δ) * ((∑ n ∈ W, ‖w n‖ ^ 2) / (W.card : ℝ)) := by
  set L : ℝ := (W.card : ℝ)
  have hLpos : 0 < L := by dsimp only [L]; exact_mod_cast hW.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let c : Fin M → ℂ := fun p => (∑ n ∈ W, w n * starRingEnd ℂ (f p n)) / (W.card : ℂ)
  set S : ℝ := ∑ p : Fin M, ‖c p‖ ^ 2
  set W2 : ℝ := (∑ n ∈ W, ‖w n‖ ^ 2) / L
  -- Step 1: Bound `‖∑_p c_p f_p‖_2^2 ≤ (1 + M δ) * S`:
  have hgram_bd : (∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2) / L ≤ (1 + (M : ℝ) * δ) * S := by
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hexpandC : ((∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2 : ℝ) : ℂ) / (W.card : ℂ) =
        ∑ p : Fin M, ∑ q : Fin M,
          c p * starRingEnd ℂ (c q) * ((∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)) := by
      push_cast
      simp_rw [hnorm_sq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := W), Finset.sum_div]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm (s := W), Finset.sum_div]
      apply Finset.sum_congr rfl; intro q _
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro n _; ring
    have hre : (∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2) / L =
        ‖((∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2 : ℝ) : ℂ) / (W.card : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [hre, hexpandC]
    have htri1 :
        ‖∑ p : Fin M, ∑ q : Fin M,
          c p * starRingEnd ℂ (c q) * ((∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ))‖ ≤
        ∑ p : Fin M, ∑ q : Fin M,
          ‖c p‖ * ‖c q‖ * ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)‖ := by
      calc _ ≤ ∑ p : Fin M, ‖∑ q : Fin M,
            c p * starRingEnd ℂ (c q) * ((∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p : Fin M, ∑ q : Fin M,
            ‖c p * starRingEnd ℂ (c q) * ((∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ))‖ :=
            Finset.sum_le_sum (fun p _ => norm_sum_le _ _)
        _ = _ := by
            apply Finset.sum_congr rfl; intro p _
            apply Finset.sum_congr rfl; intro q _
            rw [norm_mul, norm_mul, Complex.norm_conj]
    have hdiag : ∀ p : Fin M,
        ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖ = 1 := by
      intro p
      have h1 : ∀ n : ℕ, f p n * starRingEnd ℂ (f p n) = 1 := fun n => by
        rw [← hnorm_sq, hf p n]; simp
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hWne : (W.card : ℂ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
      rw [div_self hWne, norm_one]
    have hterm_le : ∀ p q : Fin M,
        ‖c p‖ * ‖c q‖ * ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)‖ ≤
        (if p = q then ‖c p‖ ^ 2 else 0) + δ * (‖c p‖ * ‖c q‖) := by
      intro p q
      by_cases hpq : p = q
      · subst hpq
        rw [hdiag p]
        simp only [↓reduceIte]
        have hnn : 0 ≤ δ * (‖c p‖ * ‖c p‖) := by positivity
        nlinarith
      · simp only [hpq, ↓reduceIte, zero_add]
        have hc := hcorr p q hpq
        have hnn : 0 ≤ ‖c p‖ * ‖c q‖ := by positivity
        nlinarith
    have hsum_le :
        ∑ p : Fin M, ∑ q : Fin M,
          ‖c p‖ * ‖c q‖ * ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)‖ ≤
        S + δ * (∑ p : Fin M, ‖c p‖) ^ 2 := by
      calc _ ≤ ∑ p : Fin M, ∑ q : Fin M, ((if p = q then ‖c p‖ ^ 2 else 0) + δ * (‖c p‖ * ‖c q‖)) :=
            Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hterm_le p q))
        _ = (∑ p : Fin M, ∑ q : Fin M, if p = q then ‖c p‖ ^ 2 else 0) +
            (∑ p : Fin M, ∑ q : Fin M, δ * (‖c p‖ * ‖c q‖)) := by
            simp_rw [Finset.sum_add_distrib]
        _ = S + δ * (∑ p : Fin M, ‖c p‖) ^ 2 := by
            congr 1
            · apply Finset.sum_congr rfl; intro p _; simp
            · rw [sq, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
    have hcs : (∑ p : Fin M, ‖c p‖) ^ 2 ≤ (M : ℝ) * S := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) (fun _ => (1 : ℝ)) (fun p => ‖c p‖)
      simpa [S] using h
    have hδcs : δ * (∑ p : Fin M, ‖c p‖) ^ 2 ≤ δ * ((M : ℝ) * S) := mul_le_mul_of_nonneg_left hcs hδ
    linarith [htri1.trans hsum_le]
  -- Step 2: Duality `S^2 ≤ W2 * ((1 + M δ) * S)` via Cauchy--Schwarz on `⟨w, ∑_p c_p f_p⟩`:
  have hS_sq : S ^ 2 ≤ W2 * ((1 + (M : ℝ) * δ) * S) := by
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hinner : (S : ℂ) =
        (∑ n ∈ W, w n * starRingEnd ℂ (∑ p : Fin M, c p * f p n)) / (W.card : ℂ) := by
      dsimp only [S]
      push_cast
      simp_rw [hnorm_sq, map_sum, map_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_div]
      calc c p * starRingEnd ℂ (c p)
          = starRingEnd ℂ (c p) * c p := mul_comm _ _
        _ = starRingEnd ℂ (c p) * ((∑ n ∈ W, w n * starRingEnd ℂ (f p n)) / (W.card : ℂ)) := rfl
        _ = (∑ n ∈ W, w n * (starRingEnd ℂ (c p) * starRingEnd ℂ (f p n))) / (W.card : ℂ) := by
            rw [mul_div_assoc', Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro n _; ring
    have hS_le : S ≤ (∑ n ∈ W, ‖w n‖ * ‖∑ p : Fin M, c p * f p n‖) / L := by
      have hSnn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSnn]
        _ = ‖∑ n ∈ W, w n * starRingEnd ℂ (∑ p : Fin M, c p * f p n)‖ / L := by
            rw [hinner, norm_div, Complex.norm_natCast]
        _ ≤ (∑ n ∈ W, ‖w n * starRingEnd ℂ (∑ p : Fin M, c p * f p n)‖) / L :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hLpos.le
        _ = (∑ n ∈ W, ‖w n‖ * ‖∑ p : Fin M, c p * f p n‖) / L := by
            congr 1; apply Finset.sum_congr rfl; intro n _
            rw [norm_mul, Complex.norm_conj]
    have hcsW := Finset.sum_mul_sq_le_sq_mul_sq W (fun n => ‖w n‖) (fun n => ‖∑ p : Fin M, c p * f p n‖)
    have hS2 : S ^ 2 ≤ W2 * ((∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2) / L) := by
      have h1 : S ^ 2 ≤ ((∑ n ∈ W, ‖w n‖ * ‖∑ p : Fin M, c p * f p n‖) / L) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hS_le 2
      have h2 : ((∑ n ∈ W, ‖w n‖ * ‖∑ p : Fin M, c p * f p n‖) / L) ^ 2 ≤
          W2 * ((∑ n ∈ W, ‖∑ p : Fin M, c p * f p n‖ ^ 2) / L) := by
        dsimp only [W2]
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcsW (sq_nonneg L)
      exact h1.trans h2
    exact hS2.trans (mul_le_mul_of_nonneg_left hgram_bd (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hLpos.le))
  -- Step 3: Cancel `S` and divide by `M`:
  have hS_bd : S ≤ (1 + (M : ℝ) * δ) * W2 := by
    have hSnn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases eq_or_lt_of_le hSnn with hS0 | hSpos
    · rw [← hS0]
      exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hLpos.le)
    · exact le_of_mul_le_mul_right (by linarith [hS_sq]) hSpos
  rw [div_le_iff₀ hMpos]
  have heq : ((1 : ℝ) / (M : ℝ) + δ) * W2 * (M : ℝ) = (1 + (M : ℝ) * δ) * W2 := by field_simp
  linarith

/-- **Partition-Conditioned One-Prime-Deletion Bound (`Q3` Theorem 1 / `Neon R6` Theorem 2.1(2)):**
Summing `gram_conditional_cancellation` over any `J`-bin partition `bin : ℕ → Fin J` of the
conditioning coordinate with `‖v n‖ ≤ 1` yields
`(1/M) ∑_p (∑_j ‖(1/L) ∑_{n ∈ W, bin n = j} v n * star (f p n)‖)^2 ≤ J * (1/M + δ)`. -/
theorem gram_partition_conditional_cancellation {M J : ℕ} (hM : 0 < M) (W : Finset ℕ) (hW : W.Nonempty)
    (f : Fin M → ℕ → ℂ) (hf : ∀ p n, ‖f p n‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcorr : ∀ p q : Fin M, p ≠ q →
      ‖(∑ n ∈ W, f p n * starRingEnd ℂ (f q n)) / (W.card : ℂ)‖ ≤ δ)
    (bin : ℕ → Fin J) (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ ≤ 1) :
    (∑ p : Fin M, (∑ j : Fin J,
      ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖) ^ 2) / (M : ℝ) ≤
      (J : ℝ) * ((1 : ℝ) / (M : ℝ) + δ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have hcs : ∀ p : Fin M,
      (∑ j : Fin J,
        ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖) ^ 2 ≤
      (J : ℝ) * ∑ j : Fin J,
        ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖ ^ 2 := by
    intro p
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J)) (fun _ => (1 : ℝ))
      (fun j => ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖)
    simpa using h
  have hsum_j :
      (∑ j : Fin J, (∑ n ∈ W, ‖if bin n = j then v n else 0‖ ^ 2) / (W.card : ℝ)) ≤ 1 := by
    rw [← Finset.sum_div, Finset.sum_comm, div_le_one hLpos]
    calc ∑ n ∈ W, ∑ j : Fin J, ‖if bin n = j then v n else 0‖ ^ 2
        = ∑ n ∈ W, ‖v n‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.sum_eq_single (bin n)]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ _n ∈ W, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro n _
            have := hv n; nlinarith [norm_nonneg (v n)]
      _ = (W.card : ℝ) := by simp
  calc (∑ p : Fin M, (∑ j : Fin J,
          ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖) ^ 2) / (M : ℝ)
      ≤ (∑ p : Fin M, (J : ℝ) * ∑ j : Fin J,
          ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖ ^ 2) / (M : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => hcs p)) hMpos.le
    _ = (J : ℝ) * ∑ j : Fin J,
          ((∑ p : Fin M, ‖(∑ n ∈ W, (if bin n = j then v n else 0) * starRingEnd ℂ (f p n)) / (W.card : ℂ)‖ ^ 2) / (M : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    _ ≤ (J : ℝ) * ∑ j : Fin J,
          (((1 : ℝ) / (M : ℝ) + δ) * ((∑ n ∈ W, ‖if bin n = j then v n else 0‖ ^ 2) / (W.card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
          exact Finset.sum_le_sum (fun j _ => gram_conditional_cancellation hM W hW f hf hδ hcorr _)
    _ = (J : ℝ) * (((1 : ℝ) / (M : ℝ) + δ) *
          ∑ j : Fin J, (∑ n ∈ W, ‖if bin n = j then v n else 0‖ ^ 2) / (W.card : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (J : ℝ) * (((1 : ℝ) / (M : ℝ) + δ) * 1) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
          exact mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = (J : ℝ) * ((1 : ℝ) / (M : ℝ) + δ) := by ring

end BBPBarriers
