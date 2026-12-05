import CoboundaryBandwidth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace CantorGauss

/-!
# Gaussian Cantor Optimum and Sharp Two-Saddle Thresholds

This module formalizes the sharp ternary Cantor-set ergodic optimization thresholds:

1. **Exact Parameter Equivalence (`q = exp(-π^2 λ)`):**
   - `gaussianQ_gaussianLambda`, `gaussianLambda_gaussianQ`;
   - `gaussianQ_mem_certified_of_lambda`: `λ ∈ [0.03273, 0.03356] → q ∈ [0.718, 0.724]`;
   - `lambda_mem_outer_of_gaussianQ_mem_certified`: `q ∈ [0.718, 0.724] → λ ∈ [0.03272, 0.03357]`;
   - `gaussianQ_one_div_30_mem_certified`: `exp(-π^2 / 30) ∈ [0.718, 0.724]`.
2. **Exact Two-Saddle Thresholds (`1/6`, `2/5`, `7/5`):**
   - Normalized two-saddle `F_w(x) = (1 - w) cos(2π x) + w cos(8π x)` has exact Cantor
     maximum `1/6` at `w = 1/6` (`twoSaddleNorm_upper_bound`, `twoSaddleNorm_lower_bound`);
   - Centered raw compact kernel (`φ(π)=1, φ(2π)=1/5`) equals `(12/5) F_{1/6}` with exact
     threshold `2/5` (`twoSaddleCenteredRaw_lower_bound`, `twoSaddleCenteredRaw_period2_avg`,
     `twoSaddleCenteredRaw_period4_avg`);
   - Uncentered direct sum `Θ_φ = 1 + 2 cos(2π x) + (2/5) cos(8π x)` has exact threshold
     `7/5` (`twoSaddleUncentered_lower_bound`, `twoSaddleUncentered_period2_avg`,
     `twoSaddleUncentered_period4_avg`).
3. **Exact Gaussian Cantor Optimum (`Q2` eq. (4)):**
   - Exact period-4 Ramanujan average `period4_cos_avg` and `gaussObs_period4_avg`;
   - Certified coboundary lower bound `gaussian_cantor_lower_bound_certified`: for every
     `q ∈ [0.718, 0.724]` (in particular every `λ ∈ [0.03273, 0.03356]` and `λ = 1/30`)
     and every `x` outside the middle-third interval (`cos(2π x) ≥ -1/2`),
     `gaussObs q x - period4Bound q + gaussH q (cos(2π·3x)) - gaussH q (cos(2π x)) ≥ (14/100) D(cos(2π x))^2`.
-/

/-! ### Section 1: Pure-Integer Bernstein Polynomial Certifier -/

/-- Evaluate an integer-coefficient polynomial `a = [a_0, a_1, ..., a_d]` at `u : ℝ`. -/
def evalIntPoly (a : List ℤ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range a.length, ((a.getD j 0 : ℤ) : ℝ) * u ^ j

/-- Integer coefficients `b_r` of `∑_{j=0}^d a_j (p0 + h t)^j q^(d - j)` (`0 ≤ r ≤ d`). -/
def affineShiftIntPoly (a : List ℤ) (p0 h q : ℤ) : List ℤ :=
  let d := a.length - 1
  List.ofFn fun r : Fin a.length =>
    ∑ j ∈ Finset.range a.length,
      if r.val ≤ j then
        a.getD j 0 * q ^ (d - j) * (Nat.choose j r.val : ℤ) * p0 ^ (j - r.val) * h ^ r.val
      else 0

/-- Scaled Bernstein coefficients `B_i = ∑_{r=0}^i b_r C(d - r, i - r)` (`0 ≤ i ≤ d`). -/
def monoToBernInt (b : List ℤ) : List ℤ :=
  let d := b.length - 1
  List.ofFn fun i : Fin b.length =>
    ∑ r ∈ Finset.range b.length,
      if r ≤ i.val then
        b.getD r 0 * (Nat.choose (d - r) (i.val - r) : ℤ)
      else 0

/-- Decidable certificate for `(evalIntPoly a u) / M ≥ L_num / L_den` on `[p0/q, (p0+h)/q]`. -/
def checkBernGe (a : List ℤ) (M p0 h q L_num L_den : ℤ) : Bool :=
  let d := a.length - 1
  let B := monoToBernInt (affineShiftIntPoly a p0 h q)
  let scale := M * q ^ d
  (List.finRange a.length).all fun i =>
    decide (L_num * scale * (Nat.choose d i.val : ℤ) ≤ L_den * B.getD i.val 0)

/-- Decidable certificate for `|(evalIntPoly a u) / M| ≤ L_num / L_den` on `[p0/q, (p0+h)/q]`. -/
def checkBernAbsLe (a : List ℤ) (M p0 h q L_num L_den : ℤ) : Bool :=
  let d := a.length - 1
  let B := monoToBernInt (affineShiftIntPoly a p0 h q)
  let scale := M * q ^ d
  (List.finRange a.length).all fun i =>
    let bi := B.getD i.val 0
    let rhs := L_num * scale * (Nat.choose d i.val : ℤ)
    decide (-rhs ≤ L_den * bi ∧ L_den * bi ≤ rhs)

private theorem monoToBernInt_eval (b : List ℤ) (hb : 0 < b.length) (t : ℝ) :
    evalIntPoly b t =
      ∑ i ∈ Finset.range b.length,
        (((monoToBernInt b).getD i 0 : ℤ) : ℝ) * t ^ i * (1 - t) ^ (b.length - 1 - i) := by
  set d := b.length - 1
  have hlen : d + 1 = b.length := by omega
  have hget : ∀ i ∈ Finset.range b.length,
      ((monoToBernInt b).getD i 0 : ℤ) =
        ∑ r ∈ Finset.range b.length,
          if r ≤ i then b.getD r 0 * (Nat.choose (d - r) (i - r) : ℤ) else 0 := by
    intro i hi
    have hi' : i < b.length := Finset.mem_range.mp hi
    unfold monoToBernInt
    simp [List.getD_eq_getElem?_getD, hi', d]
  have hrhs :
      ∑ i ∈ Finset.range b.length,
        (((monoToBernInt b).getD i 0 : ℤ) : ℝ) * t ^ i * (1 - t) ^ (d - i) =
      ∑ r ∈ Finset.range b.length,
        ((b.getD r 0 : ℤ) : ℝ) *
          ∑ i ∈ Finset.range b.length,
            if r ≤ i then
              (Nat.choose (d - r) (i - r) : ℝ) * t ^ i * (1 - t) ^ (d - i)
            else 0 := by
    have h1 :
        ∑ i ∈ Finset.range b.length,
          (((monoToBernInt b).getD i 0 : ℤ) : ℝ) * t ^ i * (1 - t) ^ (d - i) =
        ∑ i ∈ Finset.range b.length,
          ∑ r ∈ Finset.range b.length,
            if r ≤ i then
              ((b.getD r 0 : ℤ) : ℝ) *
                ((Nat.choose (d - r) (i - r) : ℝ) * t ^ i * (1 - t) ^ (d - i))
            else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hget i hi]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hrhs]
  unfold evalIntPoly
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r < b.length := Finset.mem_range.mp hr
  have hinner :
      ∑ i ∈ Finset.range b.length,
        (if r ≤ i then (Nat.choose (d - r) (i - r) : ℝ) * t ^ i * (1 - t) ^ (d - i) else 0) =
      t ^ r := by
    have hbij :
        ∑ i ∈ Finset.range b.length,
          (if r ≤ i then (Nat.choose (d - r) (i - r) : ℝ) * t ^ i * (1 - t) ^ (d - i) else 0) =
        ∑ k ∈ Finset.range (d - r + 1),
          (Nat.choose (d - r) k : ℝ) * t ^ (r + k) * (1 - t) ^ (d - r - k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨r + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [show r + (i - r) = i by omega, show d - r - (i - r) = d - i by omega]
    rw [hbij]
    have hpow :
        ∑ k ∈ Finset.range (d - r + 1),
          (Nat.choose (d - r) k : ℝ) * t ^ (r + k) * (1 - t) ^ (d - r - k) =
        t ^ r * (t + (1 - t)) ^ (d - r) := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    rw [hpow]
    simp
  rw [hinner]

private theorem affineShiftIntPoly_eval (a : List ℤ) (ha : 0 < a.length) (p0 h q : ℤ)
    (hq : (q : ℝ) ≠ 0) (t : ℝ) :
    ((q : ℝ) ^ (a.length - 1)) * evalIntPoly a (((p0 : ℝ) + (h : ℝ) * t) / (q : ℝ)) =
      evalIntPoly (affineShiftIntPoly a p0 h q) t := by
  set d := a.length - 1
  have hlen : (affineShiftIntPoly a p0 h q).length = a.length := by
    unfold affineShiftIntPoly; simp
  have hget : ∀ r ∈ Finset.range a.length,
      ((affineShiftIntPoly a p0 h q).getD r 0 : ℤ) =
        ∑ j ∈ Finset.range a.length,
          if r ≤ j then
            a.getD j 0 * q ^ (d - j) * (Nat.choose j r : ℤ) * p0 ^ (j - r) * h ^ r
          else 0 := by
    intro r hr
    have hr' : r < a.length := Finset.mem_range.mp hr
    unfold affineShiftIntPoly
    simp [List.getD_eq_getElem?_getD, hr', d]
  unfold evalIntPoly
  rw [hlen, Finset.mul_sum]
  have hrhs :
      ∑ r ∈ Finset.range a.length,
        (((affineShiftIntPoly a p0 h q).getD r 0 : ℤ) : ℝ) * t ^ r =
      ∑ j ∈ Finset.range a.length,
        ((a.getD j 0 : ℤ) : ℝ) * (q : ℝ) ^ (d - j) *
          ∑ r ∈ Finset.range a.length,
            if r ≤ j then
              (Nat.choose j r : ℝ) * (p0 : ℝ) ^ (j - r) * ((h : ℝ) * t) ^ r
            else 0 := by
    have h1 :
        ∑ r ∈ Finset.range a.length,
          (((affineShiftIntPoly a p0 h q).getD r 0 : ℤ) : ℝ) * t ^ r =
        ∑ r ∈ Finset.range a.length,
          ∑ j ∈ Finset.range a.length,
            if r ≤ j then
              ((a.getD j 0 : ℤ) : ℝ) * (q : ℝ) ^ (d - j) *
                ((Nat.choose j r : ℝ) * (p0 : ℝ) ^ (j - r) * ((h : ℝ) * t) ^ r)
            else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hget r hr]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · rw [mul_pow]; ring
      · ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < a.length := Finset.mem_range.mp hj
  have hbinom :
      ∑ r ∈ Finset.range a.length,
        (if r ≤ j then (Nat.choose j r : ℝ) * (p0 : ℝ) ^ (j - r) * ((h : ℝ) * t) ^ r else 0) =
      ((p0 : ℝ) + (h : ℝ) * t) ^ j := by
    have hsub :
        ∑ r ∈ Finset.range a.length,
          (if r ≤ j then (Nat.choose j r : ℝ) * (p0 : ℝ) ^ (j - r) * ((h : ℝ) * t) ^ r else 0) =
        ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : ℝ) * (p0 : ℝ) ^ (j - r) * ((h : ℝ) * t) ^ r := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsub, add_comm (p0 : ℝ) ((h : ℝ) * t), add_pow]
    apply Finset.sum_congr rfl
    intro r _; ring
  rw [hbinom, div_pow]
  have hqp : (q : ℝ) ^ d = (q : ℝ) ^ (d - j) * (q : ℝ) ^ j := by
    rw [← pow_add, show d - j + j = d by omega]
  rw [hqp]
  field_simp

theorem intPoly_ge_of_bernstein (a : List ℤ) (ha : 0 < a.length) (M p0 h q L_num L_den : ℤ)
    (hM : 0 < M) (hh : 0 < h) (hq : 0 < q) (hLd : 0 < L_den)
    (hcert : checkBernGe a M p0 h q L_num L_den = true)
    {u : ℝ} (hlo : (p0 : ℝ) / (q : ℝ) ≤ u) (hhi : u ≤ ((p0 : ℝ) + (h : ℝ)) / (q : ℝ)) :
    (L_num : ℝ) / (L_den : ℝ) ≤ evalIntPoly a u / (M : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLdR : (0 : ℝ) < (L_den : ℝ) := by exact_mod_cast hLd
  set t : ℝ := (u * (q : ℝ) - (p0 : ℝ)) / (h : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact div_nonneg (by linarith [(div_le_iff₀ hqR).mp hlo]) hhR.le
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hhR]
    linarith [(le_div_iff₀ hqR).mp hhi]
  have hu : u = ((p0 : ℝ) + (h : ℝ) * t) / (q : ℝ) := by
    dsimp only [t]; field_simp; ring
  set d := a.length - 1
  set b := affineShiftIntPoly a p0 h q
  have hb_len : b.length = a.length := by unfold b affineShiftIntPoly; simp
  have heval : (q : ℝ) ^ d * evalIntPoly a u =
      ∑ i ∈ Finset.range a.length,
        (((monoToBernInt b).getD i 0 : ℤ) : ℝ) * t ^ i * (1 - t) ^ (d - i) := by
    rw [hu, affineShiftIntPoly_eval a ha p0 h q hqR.ne' t,
      monoToBernInt_eval b (by omega) t, hb_len]
  have hall : ∀ i ∈ Finset.range a.length,
      (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ) ≤
        (L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ) := by
    intro i hi
    have hi' : i < a.length := Finset.mem_range.mp hi
    unfold checkBernGe at hcert
    rw [List.all_eq_true] at hcert
    have hfi := hcert ⟨i, hi'⟩ (List.mem_finRange _)
    rw [decide_eq_true_eq] at hfi
    have hR : ((L_num * (M * q ^ d) * (Nat.choose d i : ℤ) : ℤ) : ℝ) ≤
        ((L_den * (monoToBernInt b).getD i 0 : ℤ) : ℝ) := by exact_mod_cast hfi
    simpa [b, d] using hR
  have hsum_le :
      ∑ i ∈ Finset.range a.length,
        ((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) ≤
      ∑ i ∈ Finset.range a.length,
        ((L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hnn : 0 ≤ t ^ i * (1 - t) ^ (d - i) := mul_nonneg (pow_nonneg ht0 i) (pow_nonneg (by linarith) _)
    have hmul := mul_le_mul_of_nonneg_right (hall i hi) hnn
    linarith
  have hlhs_eq :
      ∑ i ∈ Finset.range a.length,
        ((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) =
      (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) := by
    have hpow :
        ∑ i ∈ Finset.range (d + 1),
          (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i) = (t + (1 - t)) ^ d := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [show a.length = d + 1 by omega]
    calc ∑ i ∈ Finset.range (d + 1),
          ((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) *
            t ^ i * (1 - t) ^ (d - i)
        = (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) *
            ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) := by rw [hpow]; simp
  have hrhs_eq :
      ∑ i ∈ Finset.range a.length,
        ((L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) =
      (L_den : ℝ) * ((q : ℝ) ^ d * evalIntPoly a u) := by
    rw [heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hlhs_eq, hrhs_eq] at hsum_le
  have hqd_pos : 0 < (q : ℝ) ^ d := pow_pos hqR d
  have hcancel : (L_num : ℝ) * (M : ℝ) ≤ (L_den : ℝ) * evalIntPoly a u := by
    nlinarith
  rw [div_le_div_iff₀ hLdR hMR]
  linarith

theorem intPoly_abs_le_of_bernstein (a : List ℤ) (ha : 0 < a.length) (M p0 h q L_num L_den : ℤ)
    (hM : 0 < M) (hh : 0 < h) (hq : 0 < q) (hLd : 0 < L_den)
    (hcert : checkBernAbsLe a M p0 h q L_num L_den = true)
    {u : ℝ} (hlo : (p0 : ℝ) / (q : ℝ) ≤ u) (hhi : u ≤ ((p0 : ℝ) + (h : ℝ)) / (q : ℝ)) :
    |evalIntPoly a u / (M : ℝ)| ≤ (L_num : ℝ) / (L_den : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLdR : (0 : ℝ) < (L_den : ℝ) := by exact_mod_cast hLd
  set t : ℝ := (u * (q : ℝ) - (p0 : ℝ)) / (h : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [(div_le_iff₀ hqR).mp hlo]) hhR.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hhR]; linarith [(le_div_iff₀ hqR).mp hhi]
  have hu : u = ((p0 : ℝ) + (h : ℝ) * t) / (q : ℝ) := by dsimp only [t]; field_simp; ring
  set d := a.length - 1
  set b := affineShiftIntPoly a p0 h q
  have hb_len : b.length = a.length := by unfold b affineShiftIntPoly; simp
  have heval : (q : ℝ) ^ d * evalIntPoly a u =
      ∑ i ∈ Finset.range a.length,
        (((monoToBernInt b).getD i 0 : ℤ) : ℝ) * t ^ i * (1 - t) ^ (d - i) := by
    rw [hu, affineShiftIntPoly_eval a ha p0 h q hqR.ne' t,
      monoToBernInt_eval b (by omega) t, hb_len]
  have hall : ∀ i ∈ Finset.range a.length,
      -((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) ≤
        (L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ) ∧
      (L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ) ≤
        (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ) := by
    intro i hi
    have hi' : i < a.length := Finset.mem_range.mp hi
    unfold checkBernAbsLe at hcert
    rw [List.all_eq_true] at hcert
    have hfi := hcert ⟨i, hi'⟩ (List.mem_finRange _)
    rw [decide_eq_true_eq] at hfi
    have h1 : ((-(L_num * (M * q ^ d) * (Nat.choose d i : ℤ)) : ℤ) : ℝ) ≤
        ((L_den * (monoToBernInt b).getD i 0 : ℤ) : ℝ) := by exact_mod_cast hfi.1
    have h2 : ((L_den * (monoToBernInt b).getD i 0 : ℤ) : ℝ) ≤
        ((L_num * (M * q ^ d) * (Nat.choose d i : ℤ) : ℤ) : ℝ) := by exact_mod_cast hfi.2
    exact ⟨by simpa [b, d] using h1, by simpa [b, d] using h2⟩
  have hpow :
      ∑ i ∈ Finset.range a.length,
        ((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) =
      (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) := by
    rw [show a.length = d + 1 by omega]
    have hp : ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i) =
        (t + (1 - t)) ^ d := by
      rw [add_pow]; apply Finset.sum_congr rfl; intro i _; ring
    calc ∑ i ∈ Finset.range (d + 1),
          ((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) * (Nat.choose d i : ℝ)) *
            t ^ i * (1 - t) ^ (d - i)
        = (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) *
            ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) := by rw [hp]; simp
  have hmid :
      ∑ i ∈ Finset.range a.length,
        ((L_den : ℝ) * (((monoToBernInt b).getD i 0 : ℤ) : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) =
      (L_den : ℝ) * ((q : ℝ) ^ d * evalIntPoly a u) := by
    rw [heval, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hlo_s : -((L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d)) ≤
      (L_den : ℝ) * ((q : ℝ) ^ d * evalIntPoly a u) := by
    rw [← hpow, ← hmid, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hnn : 0 ≤ t ^ i * (1 - t) ^ (d - i) := mul_nonneg (pow_nonneg ht0 i) (pow_nonneg (by linarith) _)
    nlinarith [(hall i hi).1]
  have hhi_s : (L_den : ℝ) * ((q : ℝ) ^ d * evalIntPoly a u) ≤
      (L_num : ℝ) * ((M : ℝ) * (q : ℝ) ^ d) := by
    rw [← hpow, ← hmid]
    apply Finset.sum_le_sum
    intro i hi
    have hnn : 0 ≤ t ^ i * (1 - t) ^ (d - i) := mul_nonneg (pow_nonneg ht0 i) (pow_nonneg (by linarith) _)
    nlinarith [(hall i hi).2]
  have hqd_pos : 0 < (q : ℝ) ^ d := pow_pos hqR d
  have h1 : -((L_num : ℝ) * (M : ℝ)) ≤ (L_den : ℝ) * evalIntPoly a u := by nlinarith
  have h2 : (L_den : ℝ) * evalIntPoly a u ≤ (L_num : ℝ) * (M : ℝ) := by nlinarith
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff₀ hLdR hMR]; linarith
  · rw [div_le_div_iff₀ hMR hLdR]; linarith

/-- Certify `(evalIntPoly a u) / M ≥ L_num / L_den` on all of `[-1/2, 1]` using 8 uniform panels. -/
theorem intPoly_ge_eight_panels (a : List ℤ) (ha : 0 < a.length) (M L_num L_den : ℤ)
    (hM : 0 < M) (hLd : 0 < L_den)
    (hcert : (List.finRange 8).all
      (fun idx => checkBernGe a M (-8 + 3 * (idx.val : ℤ)) 3 16 L_num L_den) = true)
    {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    (L_num : ℝ) / (L_den : ℝ) ≤ evalIntPoly a u / (M : ℝ) := by
  rw [List.all_eq_true] at hcert
  have hp : ∀ (k : Fin 8) (p0 : ℤ), p0 = -8 + 3 * (k.val : ℤ) →
      checkBernGe a M p0 3 16 L_num L_den = true := by
    intro k p0 hp0
    rw [hp0]
    exact hcert k (List.mem_finRange k)
  by_cases h1 : u ≤ -(5 / 16 : ℝ)
  · exact intPoly_ge_of_bernstein a ha M (-8) 3 16 L_num L_den hM (by decide) (by decide) hLd
      (hp 0 (-8) rfl) (by norm_num; linarith) (by norm_num; linarith)
  · by_cases h2 : u ≤ -(1 / 8 : ℝ)
    · exact intPoly_ge_of_bernstein a ha M (-5) 3 16 L_num L_den hM (by decide) (by decide) hLd
        (hp 1 (-5) rfl) (by norm_num; linarith) (by norm_num; linarith)
    · by_cases h3 : u ≤ (1 / 16 : ℝ)
      · exact intPoly_ge_of_bernstein a ha M (-2) 3 16 L_num L_den hM (by decide) (by decide) hLd
          (hp 2 (-2) rfl) (by norm_num; linarith) (by norm_num; linarith)
      · by_cases h4 : u ≤ (1 / 4 : ℝ)
        · exact intPoly_ge_of_bernstein a ha M 1 3 16 L_num L_den hM (by decide) (by decide) hLd
            (hp 3 1 rfl) (by norm_num; linarith) (by norm_num; linarith)
        · by_cases h5 : u ≤ (7 / 16 : ℝ)
          · exact intPoly_ge_of_bernstein a ha M 4 3 16 L_num L_den hM (by decide) (by decide) hLd
              (hp 4 4 rfl) (by norm_num; linarith) (by norm_num; linarith)
          · by_cases h6 : u ≤ (5 / 8 : ℝ)
            · exact intPoly_ge_of_bernstein a ha M 7 3 16 L_num L_den hM (by decide) (by decide) hLd
                (hp 5 7 rfl) (by norm_num; linarith) (by norm_num; linarith)
            · by_cases h7 : u ≤ (13 / 16 : ℝ)
              · exact intPoly_ge_of_bernstein a ha M 10 3 16 L_num L_den hM (by decide) (by decide) hLd
                  (hp 6 10 rfl) (by norm_num; linarith) (by norm_num; linarith)
              · exact intPoly_ge_of_bernstein a ha M 13 3 16 L_num L_den hM (by decide) (by decide) hLd
                  (hp 7 13 rfl) (by norm_num; linarith) (by norm_num; linarith)

/-! ### Section 2: Parameter Equivalence `q = exp(-π^2 λ)` on `[0.718, 0.724]` -/

/-- Gaussian decay parameter `q(λ) = exp(-π^2 λ)`. -/
noncomputable def gaussianQ (lam : ℝ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * lam)

/-- Inverse parameter map `λ(q) = -log(q) / π^2`. -/
noncomputable def gaussianLambda (q : ℝ) : ℝ :=
  -Real.log q / Real.pi ^ 2

theorem gaussianQ_gaussianLambda {q : ℝ} (hq : 0 < q) :
    gaussianQ (gaussianLambda q) = q := by
  unfold gaussianQ gaussianLambda
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [show -Real.pi ^ 2 * (-Real.log q / Real.pi ^ 2) = Real.log q by field_simp]
  exact Real.exp_log hq

theorem gaussianLambda_gaussianQ (lam : ℝ) :
    gaussianLambda (gaussianQ lam) = lam := by
  unfold gaussianQ gaussianLambda
  rw [Real.log_exp]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp

/-- Degree-5 Taylor bounds on `exp(-x)` for `0 ≤ x ≤ 1` with explicit remainder `x^6 / 600`. -/
private theorem exp_neg_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 - x ^ 6 / 600 ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 600 := by
  have hb6 := Real.exp_bound (x := -x) (n := 6) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) (by omega)
  have hsum6 :
      ∑ m ∈ Finset.range 6, (-x) ^ m / (m.factorial : ℝ) =
        1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hsum6, abs_neg, abs_of_nonneg hx0] at hb6
  have habs6 := abs_le.mp hb6
  norm_num [Nat.factorial] at habs6
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx0 6
  constructor <;> linarith

private theorem pi_sq_bounds :
    (986960 : ℝ) / 100000 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 986961 / 100000 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Every `λ ∈ [0.03273, 0.03356]` maps into the certified interval `q = exp(-π^2 λ) ∈ [0.718, 0.724]`. -/
theorem gaussianQ_mem_certified_of_lambda {lam : ℝ}
    (hlo : (3273 : ℝ) / 100000 ≤ lam) (hhi : lam ≤ 3356 / 100000) :
    (718 : ℝ) / 1000 ≤ gaussianQ lam ∧ gaussianQ lam ≤ 724 / 1000 := by
  unfold gaussianQ
  have ⟨hpi_lo, hpi_hi⟩ := pi_sq_bounds
  have hx_lo : (323032 : ℝ) / 1000000 ≤ Real.pi ^ 2 * lam := by nlinarith
  have hx_hi : Real.pi ^ 2 * lam ≤ 331225 / 1000000 := by nlinarith
  have hbd_lo := (exp_neg_bounds (x := 331225 / 1000000) (by norm_num) (by norm_num)).1
  have hbd_hi := (exp_neg_bounds (x := 323032 / 1000000) (by norm_num) (by norm_num)).2
  constructor
  · have hmono : Real.exp (-(331225 / 1000000 : ℝ)) ≤ Real.exp (-Real.pi ^ 2 * lam) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum : (718 : ℝ) / 1000 ≤ 1 - (331225 / 1000000 : ℝ) + (331225 / 1000000) ^ 2 / 2 -
      (331225 / 1000000) ^ 3 / 6 + (331225 / 1000000) ^ 4 / 24 - (331225 / 1000000) ^ 5 / 120 -
      (331225 / 1000000) ^ 6 / 600 := by norm_num
    linarith
  · have hmono : Real.exp (-Real.pi ^ 2 * lam) ≤ Real.exp (-(323032 / 1000000 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum : 1 - (323032 / 1000000 : ℝ) + (323032 / 1000000) ^ 2 / 2 -
      (323032 / 1000000) ^ 3 / 6 + (323032 / 1000000) ^ 4 / 24 - (323032 / 1000000) ^ 5 / 120 +
      (323032 / 1000000) ^ 6 / 600 ≤ (724 : ℝ) / 1000 := by norm_num
    linarith

/-- Converse outer bracket: `q = exp(-π^2 λ) ∈ [0.718, 0.724]` implies `λ ∈ [0.03272, 0.03357]`.
(Exact endpoints are `-log(0.724)/π^2 ≈ 0.0327231` and `-log(0.718)/π^2 ≈ 0.0335663`.) -/
theorem lambda_mem_outer_of_gaussianQ_mem_certified {lam : ℝ}
    (hlo : (718 : ℝ) / 1000 ≤ gaussianQ lam) (hhi : gaussianQ lam ≤ 724 / 1000) :
    (3272 : ℝ) / 100000 ≤ lam ∧ lam ≤ 3357 / 100000 := by
  unfold gaussianQ at hlo hhi
  have ⟨hpi_lo, hpi_hi⟩ := pi_sq_bounds
  constructor
  · by_contra hlt
    push Not at hlt
    have hx : Real.pi ^ 2 * lam < 322934 / 1000000 := by nlinarith
    have hexp : Real.exp (-(322934 / 1000000 : ℝ)) < Real.exp (-Real.pi ^ 2 * lam) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hbd := (exp_neg_bounds (x := 322934 / 1000000) (by norm_num) (by norm_num)).1
    have hnum : (724 : ℝ) / 1000 < 1 - (322934 / 1000000 : ℝ) + (322934 / 1000000) ^ 2 / 2 -
      (322934 / 1000000) ^ 3 / 6 + (322934 / 1000000) ^ 4 / 24 - (322934 / 1000000) ^ 5 / 120 -
      (322934 / 1000000) ^ 6 / 600 := by norm_num
    linarith
  · by_contra hgt
    push Not at hgt
    have hx : 331322 / 1000000 < Real.pi ^ 2 * lam := by nlinarith
    have hexp : Real.exp (-Real.pi ^ 2 * lam) < Real.exp (-(331322 / 1000000 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hbd := (exp_neg_bounds (x := 331322 / 1000000) (by norm_num) (by norm_num)).2
    have hnum : 1 - (331322 / 1000000 : ℝ) + (331322 / 1000000) ^ 2 / 2 -
      (331322 / 1000000) ^ 3 / 6 + (331322 / 1000000) ^ 4 / 24 - (331322 / 1000000) ^ 5 / 120 +
      (331322 / 1000000) ^ 6 / 600 < (718 : ℝ) / 1000 := by norm_num
    linarith

/-- The simple rational parameter `λ = 1/30` lies strictly inside the certified interval. -/
theorem gaussianQ_one_div_30_mem_certified :
    (718 : ℝ) / 1000 ≤ gaussianQ (1 / 30) ∧ gaussianQ (1 / 30) ≤ 724 / 1000 :=
  gaussianQ_mem_certified_of_lambda (by norm_num) (by norm_num)

/-! ### Section 3: Exact Two-Saddle Thresholds (`1/6`, `2/5`, `7/5`) -/

/-- Normalized two-saddle observable `F_w(x) = (1 - w) cos(2π x) + w cos(8π x)`. -/
noncomputable def twoSaddleNorm (w x : ℝ) : ℝ :=
  (1 - w) * Real.cos (2 * Real.pi * x) + w * Real.cos (8 * Real.pi * x)

/-- Centered raw compact two-saddle observable (`φ(π) = 1, φ(2π) = 1/5`). -/
noncomputable def twoSaddleCenteredRaw (x : ℝ) : ℝ :=
  2 * Real.cos (2 * Real.pi * x) + (2 / 5 : ℝ) * Real.cos (8 * Real.pi * x)

/-- Uncentered direct sum `Θ_φ` (`φ(0) = 1, φ(π) = 1, φ(2π) = 1/5`). -/
noncomputable def twoSaddleUncentered (x : ℝ) : ℝ :=
  1 + twoSaddleCenteredRaw x

theorem twoSaddleCenteredRaw_eq_scale (x : ℝ) :
    twoSaddleCenteredRaw x = (12 / 5 : ℝ) * twoSaddleNorm (1 / 6) x := by
  unfold twoSaddleCenteredRaw twoSaddleNorm; ring

private theorem cos_pi_add (x : ℝ) : Real.cos (Real.pi + x) = -Real.cos x := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring

private theorem sin_pi_add (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring

/-- Exact trigonometric sum `cos(π/5) + cos(3π/5) = 1/2`. -/
private theorem cos_pi_div_five_add_cos_three_pi_div_five :
    Real.cos (Real.pi / 5) + Real.cos (3 * Real.pi / 5) = 1 / 2 := by
  have hsum :
      (Real.cos (Real.pi / 5) + Real.cos (3 * Real.pi / 5)) * (2 * Real.sin (Real.pi / 5)) =
        Real.sin (Real.pi / 5) := by
    have h1 : 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) =
        Real.sin (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
    have h2 : 2 * Real.sin (Real.pi / 5) * Real.cos (3 * Real.pi / 5) =
        Real.sin (4 * Real.pi / 5) - Real.sin (2 * Real.pi / 5) := by
      have ha : 4 * Real.pi / 5 = 3 * Real.pi / 5 + Real.pi / 5 := by ring
      have hb : 2 * Real.pi / 5 = 3 * Real.pi / 5 - Real.pi / 5 := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    have h4 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  nlinarith

/-- Exact trigonometric sum `cos(2π/5) + cos(4π/5) = -1/2`. -/
private theorem cos_two_pi_div_five_add_cos_four_pi_div_five :
    Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) = -(1 / 2) := by
  have h2 : Real.cos (2 * Real.pi / 5) = -Real.cos (3 * Real.pi / 5) := by
    rw [show 2 * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 by ring, Real.cos_pi_sub]
  have h4 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  linarith [cos_pi_div_five_add_cos_three_pi_div_five]

/-- Exact Ramanujan average on the period-4 Cantor orbit `O = {1/10, 3/10, 9/10, 7/10}`. -/
def ramanujanC (k : ℕ) : ℚ :=
  if 5 ∣ k then (-1 : ℚ) ^ k else -((-1 : ℚ) ^ k) / 4

theorem period4_cos_avg (k : ℕ) :
    (Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (1 / 10)) +
     Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (3 / 10)) +
     Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (9 / 10)) +
     Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (7 / 10))) / 4 =
    (ramanujanC k : ℝ) := by
  have h9 : Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (9 / 10)) =
      Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (1 / 10)) := by
    have : 2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (9 / 10) =
        -(2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (1 / 10)) + ((k ^ 2 : ℕ) : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h7 : Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (7 / 10)) =
      Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (3 / 10)) := by
    have : 2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (7 / 10) =
        -(2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (3 / 10)) + ((k ^ 2 : ℕ) : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [h9, h7]
  -- Reduce `k^2` modulo `10`.
  set q := (k ^ 2) / 10
  set r := (k ^ 2) % 10
  have hk2 : ((k ^ 2 : ℕ) : ℝ) = 10 * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (k ^ 2) 10).symm
  have hred1 : Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (1 / 10)) =
      Real.cos ((r : ℝ) * Real.pi / 5) := by
    rw [hk2, show 2 * Real.pi * (10 * (q : ℝ) + (r : ℝ)) * (1 / 10) =
      (r : ℝ) * Real.pi / 5 + (q : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hred3 : Real.cos (2 * Real.pi * ((k ^ 2 : ℕ) : ℝ) * (3 / 10)) =
      Real.cos (3 * (r : ℝ) * Real.pi / 5) := by
    rw [hk2, show 2 * Real.pi * (10 * (q : ℝ) + (r : ℝ)) * (3 / 10) =
      3 * (r : ℝ) * Real.pi / 5 + (3 * (q : ℤ) : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [hred1, hred3]
  have hrem : k % 10 = 0 ∨ k % 10 = 1 ∨ k % 10 = 2 ∨ k % 10 = 3 ∨ k % 10 = 4 ∨
      k % 10 = 5 ∨ k % 10 = 6 ∨ k % 10 = 7 ∨ k % 10 = 8 ∨ k % 10 = 9 := by omega
  have hr_eq : r = ((k % 10) ^ 2) % 10 := by
    dsimp only [r]
    rw [sq, Nat.mul_mod, sq]
  have hpow_even : ∀ n : ℕ, n % 2 = 0 → ((-1 : ℚ) ^ n : ℚ) = 1 := by
    intro n hn; rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num
  have hpow_odd : ∀ n : ℕ, n % 2 = 1 → ((-1 : ℚ) ^ n : ℚ) = -1 := by
    intro n hn; rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul]; norm_num
  rcases hrem with h | h | h | h | h | h | h | h | h | h
  · -- k % 10 = 0: r = 0, 5 | k, k even -> c = 1
    have hr0 : r = 0 := by rw [hr_eq, h]; decide
    have hd5 : 5 ∣ k := ⟨2 * (k / 10), by omega⟩
    have hc : ramanujanC k = 1 := by simp [ramanujanC, hd5, hpow_even k (by omega)]
    rw [hr0, hc]; norm_num
  · -- k % 10 = 1: r = 1, ¬5|k, k odd -> c = 1/4
    have hr1 : r = 1 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr1, hc]; push_cast; simp only [one_mul, mul_one]
    linarith [cos_pi_div_five_add_cos_three_pi_div_five]
  · -- k % 10 = 2: r = 4, ¬5|k, k even -> c = -1/4
    have hr4 : r = 4 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k (by omega)]; norm_num
    rw [hr4, hc]
    have h12 : Real.cos (3 * (4 : ℝ) * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    push_cast; rw [h12]; linarith [cos_two_pi_div_five_add_cos_four_pi_div_five]
  · -- k % 10 = 3: r = 9, ¬5|k, k odd -> c = 1/4
    have hr9 : r = 9 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr9, hc]
    have h9' : Real.cos ((9 : ℝ) * Real.pi / 5) = Real.cos (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h27 : Real.cos (3 * (9 : ℝ) * Real.pi / 5) = Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    push_cast; rw [h9', h27]; linarith [cos_pi_div_five_add_cos_three_pi_div_five]
  · -- k % 10 = 4: r = 6, ¬5|k, k even -> c = -1/4
    have hr6 : r = 6 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k (by omega)]; norm_num
    rw [hr6, hc]
    have h6' : Real.cos ((6 : ℝ) * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h18 : Real.cos (3 * (6 : ℝ) * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(2 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    push_cast; rw [h6', h18]; linarith [cos_two_pi_div_five_add_cos_four_pi_div_five]
  · -- k % 10 = 5: r = 5, 5 | k, k odd -> c = -1
    have hr5 : r = 5 := by rw [hr_eq, h]; decide
    have hd5 : 5 ∣ k := ⟨2 * (k / 10) + 1, by omega⟩
    have hc : ramanujanC k = -1 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr5, hc]
    have h5' : Real.cos ((5 : ℝ) * Real.pi / 5) = -1 := by
      rw [show (5 : ℝ) * Real.pi / 5 = Real.pi by ring, Real.cos_pi]
    have h15 : Real.cos (3 * (5 : ℝ) * Real.pi / 5) = -1 := by
      rw [show 3 * (5 : ℝ) * Real.pi / 5 = Real.pi + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    push_cast; rw [h5', h15]; norm_num
  · -- k % 10 = 6: r = 6, ¬5|k, k even -> c = -1/4
    have hr6 : r = 6 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k (by omega)]; norm_num
    rw [hr6, hc]
    have h6' : Real.cos ((6 : ℝ) * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h18 : Real.cos (3 * (6 : ℝ) * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(2 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    push_cast; rw [h6', h18]; linarith [cos_two_pi_div_five_add_cos_four_pi_div_five]
  · -- k % 10 = 7: r = 9, ¬5|k, k odd -> c = 1/4
    have hr9 : r = 9 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr9, hc]
    have h9' : Real.cos ((9 : ℝ) * Real.pi / 5) = Real.cos (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h27 : Real.cos (3 * (9 : ℝ) * Real.pi / 5) = Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    push_cast; rw [h9', h27]; linarith [cos_pi_div_five_add_cos_three_pi_div_five]
  · -- k % 10 = 8: r = 4, ¬5|k, k even -> c = -1/4
    have hr4 : r = 4 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k (by omega)]; norm_num
    rw [hr4, hc]
    have h12 : Real.cos (3 * (4 : ℝ) * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    push_cast; rw [h12]; linarith [cos_two_pi_div_five_add_cos_four_pi_div_five]
  · -- k % 10 = 9: r = 1, ¬5|k, k odd -> c = 1/4
    have hr1 : r = 1 := by rw [hr_eq, h]; decide
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr1, hc]; push_cast; simp only [one_mul, mul_one]
    linarith [cos_pi_div_five_add_cos_three_pi_div_five]

theorem twoSaddleNorm_period2_avg (w : ℝ) :
    (twoSaddleNorm w (1 / 4) + twoSaddleNorm w (3 / 4)) / 2 = w := by
  unfold twoSaddleNorm
  have h1 : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h2 : Real.cos (2 * Real.pi * (3 / 4)) = 0 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi + Real.pi / 2 by ring, cos_pi_add, Real.cos_pi_div_two, neg_zero]
  have h3 : Real.cos (8 * Real.pi * (1 / 4)) = 1 := by
    rw [show 8 * Real.pi * (1 / 4) = 2 * Real.pi by ring, Real.cos_two_pi]
  have h4 : Real.cos (8 * Real.pi * (3 / 4)) = 1 := by
    rw [show 8 * Real.pi * (3 / 4) = 0 + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  rw [h1, h2, h3, h4]; ring

theorem twoSaddleNorm_period4_avg (w : ℝ) :
    (twoSaddleNorm w (1 / 10) + twoSaddleNorm w (3 / 10) +
     twoSaddleNorm w (9 / 10) + twoSaddleNorm w (7 / 10)) / 4 = (1 - 2 * w) / 4 := by
  have hc1 := period4_cos_avg 1
  have hc2 := period4_cos_avg 2
  have h1 : (ramanujanC 1 : ℝ) = 1 / 4 := by norm_num [ramanujanC]
  have h2 : (ramanujanC 2 : ℝ) = -(1 / 4) := by norm_num [ramanujanC]
  rw [h1] at hc1
  rw [h2] at hc2
  simp only [one_pow, Nat.cast_one, mul_one, show (2 ^ 2 : ℕ) = 4 by decide, Nat.cast_ofNat] at hc1 hc2
  unfold twoSaddleNorm
  have heq : ∀ x : ℝ, 8 * Real.pi * x = 2 * Real.pi * 4 * x := fun x => by ring
  simp_rw [heq]
  linear_combination (1 - w) * hc1 + w * hc2

/-- For every weight `w : ℝ`, the minimum over the two Cantor orbits `{1/4, 3/4}` and
`{1/10, 3/10, 9/10, 7/10}` is at most `1/6`. -/
theorem twoSaddleNorm_upper_bound (w : ℝ) :
    min ((twoSaddleNorm w (1 / 4) + twoSaddleNorm w (3 / 4)) / 2)
        ((twoSaddleNorm w (1 / 10) + twoSaddleNorm w (3 / 10) +
          twoSaddleNorm w (9 / 10) + twoSaddleNorm w (7 / 10)) / 4) ≤ 1 / 6 := by
  rw [twoSaddleNorm_period2_avg, twoSaddleNorm_period4_avg, min_le_iff]
  rcases le_or_gt w (1 / 6) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Degree-6 Chebyshev coboundary `h(u)` certifying the exact two-saddle minimum `1/6`. -/
noncomputable def twoSaddleH (u : ℝ) : ℝ :=
  (5 / 4 : ℝ) * u + (21 / 4) * u ^ 2 + (61 / 20) * u ^ 3 - (57 / 5) * u ^ 4 - 14 * u ^ 5 + 21 * u ^ 6

/-- Integer coefficients of `5 * A(u)` for the degree-12 two-saddle quotient. -/
def twoSaddleQuot5Coeffs : List ℤ :=
  [170, -1082, -142, 17687, 10136, -70352, -54392, 118720, 104720, -91840, -87360, 26880, 26880]

theorem twoSaddle_coboundary_identity (u : ℝ) :
    5 * u + (8 * u ^ 4 - 8 * u ^ 2 + 1) - 1 + twoSaddleH (4 * u ^ 3 - 3 * u) - twoSaddleH u =
      u ^ 2 * (4 * u ^ 2 - 2 * u - 1) ^ 2 * (evalIntPoly twoSaddleQuot5Coeffs u / 5) := by
  unfold twoSaddleH evalIntPoly twoSaddleQuot5Coeffs
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_eq_getElem?_getD]
  norm_num
  ring

private theorem twoSaddleQuot_ge_one {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    1 ≤ evalIntPoly twoSaddleQuot5Coeffs u / 5 := by
  have hcert : (List.finRange 8).all
      (fun idx => checkBernGe twoSaddleQuot5Coeffs 5 (-8 + 3 * (idx.val : ℤ)) 3 16 1 1) = true := by
    decide
  simpa using intPoly_ge_eight_panels twoSaddleQuot5Coeffs (by decide) 5 1 1
    (by decide) (by decide) hcert hlo hhi

private theorem cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  linear_combination -2 * Real.cos θ * hs

private theorem cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
  ring

/-- **Sharp Normalized Two-Saddle Lower Bound (`1/6`):** For every `x` outside the middle-third
interval (`cos(2π x) ≥ -1/2`), `F_{1/6}(x) + (1/6)(h(cos(2π·3x)) - h(cos(2π x))) ≥ 1/6`. -/
theorem twoSaddleNorm_lower_bound {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (1 / 6 : ℝ) ≤ twoSaddleNorm (1 / 6) x +
      (1 / 6 : ℝ) * (twoSaddleH (Real.cos (2 * Real.pi * (3 * x))) -
        twoSaddleH (Real.cos (2 * Real.pi * x))) := by
  set u := Real.cos (2 * Real.pi * x)
  have hu1 : u ≤ 1 := Real.cos_le_one _
  have hv : Real.cos (2 * Real.pi * (3 * x)) = 4 * u ^ 3 - 3 * u := by
    rw [show 2 * Real.pi * (3 * x) = 3 * (2 * Real.pi * x) by ring, cos_three_mul]
  have h4 : Real.cos (8 * Real.pi * x) = 8 * u ^ 4 - 8 * u ^ 2 + 1 := by
    rw [show 8 * Real.pi * x = 4 * (2 * Real.pi * x) by ring, cos_four_mul]
  have hid := twoSaddle_coboundary_identity u
  have hq := twoSaddleQuot_ge_one hx hu1
  have hnn : 0 ≤ u ^ 2 * (4 * u ^ 2 - 2 * u - 1) ^ 2 * (evalIntPoly twoSaddleQuot5Coeffs u / 5) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  unfold twoSaddleNorm
  rw [hv, h4]
  linarith

/-- **Centered Raw Two-Saddle Threshold (`2/5`):** `φ(π) = 1, φ(2π) = 1/5` attains `2/5`. -/
theorem twoSaddleCenteredRaw_lower_bound {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (2 / 5 : ℝ) ≤ twoSaddleCenteredRaw x +
      (2 / 5 : ℝ) * (twoSaddleH (Real.cos (2 * Real.pi * (3 * x))) -
        twoSaddleH (Real.cos (2 * Real.pi * x))) := by
  rw [twoSaddleCenteredRaw_eq_scale]
  linarith [twoSaddleNorm_lower_bound hx]

theorem twoSaddleCenteredRaw_period2_avg :
    (twoSaddleCenteredRaw (1 / 4) + twoSaddleCenteredRaw (3 / 4)) / 2 = 2 / 5 := by
  simp_rw [twoSaddleCenteredRaw_eq_scale]
  linarith [twoSaddleNorm_period2_avg (1 / 6)]

theorem twoSaddleCenteredRaw_period4_avg :
    (twoSaddleCenteredRaw (1 / 10) + twoSaddleCenteredRaw (3 / 10) +
     twoSaddleCenteredRaw (9 / 10) + twoSaddleCenteredRaw (7 / 10)) / 4 = 2 / 5 := by
  simp_rw [twoSaddleCenteredRaw_eq_scale]
  linarith [twoSaddleNorm_period4_avg (1 / 6)]

/-- **Uncentered Direct-Sum Two-Saddle Threshold (`7/5`):** `Θ_φ = 1 + twoSaddleCenteredRaw`
attains `7/5 = 1 + 2/5`. -/
theorem twoSaddleUncentered_lower_bound {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (7 / 5 : ℝ) ≤ twoSaddleUncentered x +
      (2 / 5 : ℝ) * (twoSaddleH (Real.cos (2 * Real.pi * (3 * x))) -
        twoSaddleH (Real.cos (2 * Real.pi * x))) := by
  unfold twoSaddleUncentered
  linarith [twoSaddleCenteredRaw_lower_bound hx]

theorem twoSaddleUncentered_period2_avg :
    (twoSaddleUncentered (1 / 4) + twoSaddleUncentered (3 / 4)) / 2 = 7 / 5 := by
  unfold twoSaddleUncentered; linarith [twoSaddleCenteredRaw_period2_avg]

theorem twoSaddleUncentered_period4_avg :
    (twoSaddleUncentered (1 / 10) + twoSaddleUncentered (3 / 10) +
     twoSaddleUncentered (9 / 10) + twoSaddleUncentered (7 / 10)) / 4 = 7 / 5 := by
  unfold twoSaddleUncentered; linarith [twoSaddleCenteredRaw_period4_avg]

/-! ### Section 4: Exact Gaussian Cantor Optimum on `q ∈ [0.718, 0.724]` -/

/-- Centered Gaussian theta observable `f_q(x) = 2 ∑_{k ≥ 1} q^{k^2} cos(2π k^2 x)`. -/
noncomputable def gaussObs (q x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)

/-- Exact period-4 Cantor upper bound `B(q) = 2 ∑_{k ≥ 1} c_k q^{k^2}`. -/
noncomputable def period4Bound (q : ℝ) : ℝ :=
  2 * ∑' k : ℕ, (ramanujanC (k + 1) : ℝ) * q ^ ((k + 1) ^ 2)

private theorem summable_pow_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _)
  · intro k
    exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith : k ≤ (k + 1) ^ 2)
  · exact summable_geometric_of_lt_one hq0 hq1

private theorem summable_gaussObs_term {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)) := by
  apply Summable.of_norm_bounded (summable_pow_sq hq0 hq1)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  exact mul_le_of_le_one_right (pow_nonneg hq0 _) (Real.abs_cos_le_one _)

private theorem summable_period4Bound_term {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => (ramanujanC (k + 1) : ℝ) * q ^ ((k + 1) ^ 2)) := by
  apply Summable.of_norm_bounded (summable_pow_sq hq0 hq1)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  have hc : |(ramanujanC (k + 1) : ℝ)| ≤ 1 := by
    unfold ramanujanC
    split_ifs
    · simp
    · push_cast; rw [abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow]; norm_num
  exact mul_le_of_le_one_left (pow_nonneg hq0 _) hc

/-- The period-4 orbit `O = {1/10, 3/10, 9/10, 7/10} ⊂ C_3` attains `B(q)` for all `q ∈ [0, 1)`. -/
theorem gaussObs_period4_avg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (gaussObs q (1 / 10) + gaussObs q (3 / 10) + gaussObs q (9 / 10) + gaussObs q (7 / 10)) / 4 =
      period4Bound q := by
  unfold gaussObs period4Bound
  have s1 := summable_gaussObs_term hq0 hq1 (1 / 10)
  have s3 := summable_gaussObs_term hq0 hq1 (3 / 10)
  have s9 := summable_gaussObs_term hq0 hq1 (9 / 10)
  have s7 := summable_gaussObs_term hq0 hq1 (7 / 10)
  have hcomb :
      (∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (1 / 10))) +
      (∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (3 / 10))) +
      (∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (9 / 10))) +
      (∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (7 / 10))) =
      4 * ∑' k : ℕ, (ramanujanC (k + 1) : ℝ) * q ^ ((k + 1) ^ 2) := by
    rw [← s1.tsum_add s3, ← (s1.add s3).tsum_add s9, ← ((s1.add s3).add s9).tsum_add s7,
      ← tsum_mul_left]
    congr 1
    ext k
    have havg := period4_cos_avg (k + 1)
    linarith [show q ^ ((k + 1) ^ 2) *
      (Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (1 / 10)) +
       Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (3 / 10)) +
       Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (9 / 10)) +
       Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (7 / 10))) =
      q ^ ((k + 1) ^ 2) * (4 * (ramanujanC (k + 1) : ℝ)) by rw [← havg]; ring]
  linarith

/-- Sign character `η_k = (-1)^k (k/5)_Leg` governing the closed-form Hermite cubics `J_k`. -/
def hermiteEta (k : ℕ) : ℤ :=
  if k % 5 = 0 then 0
  else
    let s : ℤ := if k % 2 = 0 then 1 else -1
    if k % 5 = 1 ∨ k % 5 = 4 then s else -s

/-- Exact closed-form Hermite cubic `J_k(u)` (`k ≥ 1`) annihilating value and first derivative
of `T_{k^2}(u) - c_k + J_k(T_3 u) - J_k(u)` at both roots of `D(u) = 4u^2 - 2u - 1`. -/
noncomputable def hermiteJ (k : ℕ) (u : ℝ) : ℝ :=
  if k % 5 = 0 then 0
  else
    let s : ℝ := if k % 2 = 0 then 1 else -1
    (s * (-3 * u - 3 * u ^ 2 + 4 * u ^ 3) +
      (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (u - 2 * u ^ 3)) / 5

/-- Quadratic polynomial `D(u) = 4u^2 - 2u - 1` whose roots are `cos(π/5)` and `cos(3π/5)`. -/
def orbitD (u : ℝ) : ℝ := 4 * u ^ 2 - 2 * u - 1

/-- Base coboundary factor `P(u) = (2 + 14u + 55u^2) / 100`. -/
noncomputable def baseP (u : ℝ) : ℝ := (2 + 14 * u + 55 * u ^ 2) / 100

/-- Full infinite-series Gaussian coboundary `H_q(u) = D(u)^2 P(u) + 2 ∑_{k ≥ 1} q^{k^2} J_k(u)`. -/
noncomputable def gaussH (q u : ℝ) : ℝ :=
  orbitD u ^ 2 * baseP u + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * hermiteJ (k + 1) u

private theorem summable_sq_mul_pow_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => (((k + 1) ^ 2 : ℕ) : ℝ) * q ^ ((k + 1) ^ 2)) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hzero : (fun k : ℕ => (((k + 1) ^ 2 : ℕ) : ℝ) * (0 : ℝ) ^ ((k + 1) ^ 2)) = fun _ => 0 := by
      ext k
      have hne : (k + 1) ^ 2 ≠ 0 := by positivity
      rw [zero_pow hne, mul_zero]
    rw [hzero]
    exact summable_zero
  · set s := Real.sqrt q
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
    have hs_sq : s ^ 2 = q := Real.sq_sqrt hq0
    have hs_lt : s < 1 := by
      have : Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0 hq1
      simpa using this
    set δ := s⁻¹ - 1
    have hδ_pos : 0 < δ := by
      have h1 : (1 : ℝ) < s⁻¹ := one_lt_inv₀ hs_pos |>.mpr hs_lt
      linarith
    have hdom : ∀ k : ℕ, (((k + 1) ^ 2 : ℕ) : ℝ) * q ^ ((k + 1) ^ 2) ≤ δ⁻¹ * s ^ k := by
      intro k
      set m := (k + 1) ^ 2
      have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
      have h1δ : 1 + δ = s⁻¹ := by dsimp only [δ]; ring
      rw [h1δ, inv_pow] at hbern
      have hsm_pos : 0 < s ^ m := pow_pos hs_pos m
      have hmul : (1 + (m : ℝ) * δ) * s ^ m ≤ 1 := by
        calc (1 + (m : ℝ) * δ) * s ^ m ≤ (s ^ m)⁻¹ * s ^ m :=
              mul_le_mul_of_nonneg_right hbern hsm_pos.le
          _ = 1 := inv_mul_cancel₀ hsm_pos.ne'
      have hms : (m : ℝ) * s ^ m ≤ δ⁻¹ := by
        rw [← one_div, le_div_iff₀ hδ_pos]
        nlinarith
      have hq_eq : q ^ m = s ^ m * s ^ m := by
        rw [← hs_sq, ← pow_mul, show 2 * m = m + m by omega, pow_add]
      have hsk : s ^ m ≤ s ^ k := pow_le_pow_of_le_one hs_pos.le hs_lt.le (by dsimp only [m]; nlinarith)
      calc (m : ℝ) * q ^ m = ((m : ℝ) * s ^ m) * s ^ m := by rw [hq_eq]; ring
        _ ≤ δ⁻¹ * s ^ m := mul_le_mul_of_nonneg_right hms hsm_pos.le
        _ ≤ δ⁻¹ * s ^ k := mul_le_mul_of_nonneg_left hsk (inv_nonneg.mpr hδ_pos.le)
    exact Summable.of_nonneg_of_le (fun k => by positivity) hdom
      ((summable_geometric_of_lt_one hs_pos.le hs_lt).mul_left δ⁻¹)

private theorem hermiteJ_abs_le (k : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |hermiteJ k u| ≤ 2 + ((k ^ 2 : ℕ) : ℝ) := by
  unfold hermiteJ
  by_cases h5 : k % 5 = 0
  · simp only [h5, ↓reduceIte, abs_zero]; positivity
  · simp only [h5, ↓reduceIte]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    set s : ℝ := if k % 2 = 0 then 1 else -1
    have hs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have heta : |(hermiteEta k : ℝ)| ≤ 1 := by
      unfold hermiteEta; split_ifs <;> norm_num
    have h1 : |-3 * u - 3 * u ^ 2 + 4 * u ^ 3| ≤ 10 := by
      have := abs_le.mp hu; have := abs_le.mp hu3; rw [abs_le]; constructor <;> nlinarith
    have h2 : |u - 2 * u ^ 3| ≤ 3 := by
      have := abs_le.mp hu; have := abs_le.mp hu3; rw [abs_le]; constructor <;> nlinarith
    have hp1 : |s * (-3 * u - 3 * u ^ 2 + 4 * u ^ 3)| ≤ 10 := by
      rw [abs_mul, hs, one_mul]; exact h1
    have hp2 : |(hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (u - 2 * u ^ 3)| ≤ 3 * ((k ^ 2 : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k ^ 2))]
      have ha : |(hermiteEta k : ℝ)| * ((k ^ 2 : ℕ) : ℝ) ≤ 1 * ((k ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right heta (Nat.cast_nonneg _)
      have hb := mul_le_mul ha h2 (abs_nonneg _) (by positivity)
      linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have htri := abs_add_le (s * (-3 * u - 3 * u ^ 2 + 4 * u ^ 3))
      ((hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (u - 2 * u ^ 3))
    linarith [Nat.cast_nonneg (α := ℝ) (k ^ 2)]

private theorem summable_hermiteJ_term {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {u : ℝ} (hu : |u| ≤ 1) :
    Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * hermiteJ (k + 1) u) := by
  have hdom : Summable (fun k : ℕ => 2 * q ^ ((k + 1) ^ 2) +
      (((k + 1) ^ 2 : ℕ) : ℝ) * q ^ ((k + 1) ^ 2)) :=
    ((summable_pow_sq hq0 hq1).mul_left 2).add (summable_sq_mul_pow_sq hq0 hq1)
  apply Summable.of_norm_bounded hdom
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  have hJ := hermiteJ_abs_le (k + 1) hu
  nlinarith [pow_nonneg hq0 ((k + 1) ^ 2)]

/-- Trigonometric form of `J_k(cos(3θ)) - J_k(cos θ)`: `Q1(θ) = (2 cos 9θ - 3 cos 6θ - 2 cos 3θ + 3 cos 2θ)/10`
and `Q2(θ) = (cos θ - cos 9θ)/10`. -/
private theorem hermiteJ_diff_trig (k : ℕ) (θ : ℝ) :
    hermiteJ k (Real.cos (3 * θ)) - hermiteJ k (Real.cos θ) =
      if k % 5 = 0 then 0
      else
        let s : ℝ := if k % 2 = 0 then 1 else -1
        s * (2 * Real.cos (9 * θ) - 3 * Real.cos (6 * θ) - 2 * Real.cos (3 * θ) + 3 * Real.cos (2 * θ)) / 10 +
        (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (Real.cos θ - Real.cos (9 * θ)) / 10 := by
  unfold hermiteJ
  by_cases h5 : k % 5 = 0
  · simp [h5]
  · simp only [h5, ↓reduceIte]
    have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := cos_three_mul θ
    have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hc6 : Real.cos (6 * θ) = 2 * Real.cos (3 * θ) ^ 2 - 1 := by
      rw [show 6 * θ = 2 * (3 * θ) by ring, Real.cos_two_mul]
    have hc9 : Real.cos (9 * θ) = 4 * Real.cos (3 * θ) ^ 3 - 3 * Real.cos (3 * θ) := by
      rw [show 9 * θ = 3 * (3 * θ) by ring, cos_three_mul]
    rw [hc9, hc6, hc2, hc3]
    ring

/-- The `k`-th mode defect `g_k(θ) = cos(k^2 θ) - c_k + J_k(cos 3θ) - J_k(cos θ)`. -/
private noncomputable def modeDefect (k : ℕ) (θ : ℝ) : ℝ :=
  Real.cos (((k ^ 2 : ℕ) : ℝ) * θ) - (ramanujanC k : ℝ) +
    (hermiteJ k (Real.cos (3 * θ)) - hermiteJ k (Real.cos θ))

/-- Exact value of `cos(π/5)` and `cos(3π/5)` via `4u^2 - 2u - 1 = 0`. -/
private theorem orbitD_cos_pi_div_five : orbitD (Real.cos (Real.pi / 5)) = 0 := by
  unfold orbitD
  have h1 := cos_pi_div_five_add_cos_three_pi_div_five
  have h3 : Real.cos (3 * Real.pi / 5) = 4 * Real.cos (Real.pi / 5) ^ 3 - 3 * Real.cos (Real.pi / 5) :=
    by rw [show 3 * Real.pi / 5 = 3 * (Real.pi / 5) by ring, cos_three_mul]
  have hfac : (2 * Real.cos (Real.pi / 5) + 1) *
      (4 * Real.cos (Real.pi / 5) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1) = 0 := by
    linear_combination 2 * h1 - 2 * h3
  have hpos : 0 < 2 * Real.cos (Real.pi / 5) + 1 := by
    have := Real.cos_pos_of_mem_Ioo (x := Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'

private theorem orbitD_cos_three_pi_div_five : orbitD (Real.cos (3 * Real.pi / 5)) = 0 := by
  unfold orbitD
  have h1 := cos_pi_div_five_add_cos_three_pi_div_five
  have hd := orbitD_cos_pi_div_five
  unfold orbitD at hd
  nlinarith

/-- Exact values `cos(π/5) = (1 + √5)/4` and `cos(3π/5) = (1 - √5)/4`. -/
private theorem cos_pi_div_five_eq : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  have hd := orbitD_cos_pi_div_five
  unfold orbitD at hd
  have hpos : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq : (4 * Real.cos (Real.pi / 5) - 1) ^ 2 = 5 := by linarith
  have hge : 0 ≤ 4 * Real.cos (Real.pi / 5) - 1 := by
    by_contra hlt; push Not at hlt
    have : (4 * Real.cos (Real.pi / 5) - 1) ^ 2 < 1 := by nlinarith
    linarith
  have hsqrt : 4 * Real.cos (Real.pi / 5) - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq hge, hsq]
  linarith

private theorem cos_three_pi_div_five_eq : Real.cos (3 * Real.pi / 5) = (1 - Real.sqrt 5) / 4 := by
  linarith [cos_pi_div_five_add_cos_three_pi_div_five, cos_pi_div_five_eq]

private theorem hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
  have h := (Real.hasDerivAt_cos (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.sin (c * s)) (c * Real.cos (c * t)) t := by
  have h := (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  exact h.congr_deriv (by ring)

/-- Both `modeDefect k` and its derivative vanish at `θ = π/5` and `θ = 3π/5`. -/
private theorem modeDefect_zero_and_deriv_zero (k : ℕ) :
    modeDefect k (Real.pi / 5) = 0 ∧ modeDefect k (3 * Real.pi / 5) = 0 ∧
    deriv (modeDefect k) (Real.pi / 5) = 0 ∧ deriv (modeDefect k) (3 * Real.pi / 5) = 0 := by
  have hd_eq : ∀ θ : ℝ,
      modeDefect k θ =
        Real.cos (((k ^ 2 : ℕ) : ℝ) * θ) - (ramanujanC k : ℝ) +
        (if k % 5 = 0 then 0
         else
           let s : ℝ := if k % 2 = 0 then 1 else -1
           s * (2 * Real.cos (9 * θ) - 3 * Real.cos (6 * θ) - 2 * Real.cos (3 * θ) + 3 * Real.cos (2 * θ)) / 10 +
           (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (Real.cos θ - Real.cos (9 * θ)) / 10) :=
    fun θ => by unfold modeDefect; rw [hermiteJ_diff_trig]
  -- Exact derivative formula for `modeDefect k`:
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (modeDefect k)
        (-(((k ^ 2 : ℕ) : ℝ) * Real.sin (((k ^ 2 : ℕ) : ℝ) * θ)) +
          (if k % 5 = 0 then 0
           else
             let s : ℝ := if k % 2 = 0 then 1 else -1
             s * (-18 * Real.sin (9 * θ) + 18 * Real.sin (6 * θ) + 6 * Real.sin (3 * θ) - 6 * Real.sin (2 * θ)) / 10 +
             (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.sin θ + 9 * Real.sin (9 * θ)) / 10)) θ := by
    intro θ
    have hf : modeDefect k = fun t =>
        Real.cos (((k ^ 2 : ℕ) : ℝ) * t) - (ramanujanC k : ℝ) +
        (if k % 5 = 0 then 0
         else
           let s : ℝ := if k % 2 = 0 then 1 else -1
           s * (2 * Real.cos (9 * t) - 3 * Real.cos (6 * t) - 2 * Real.cos (3 * t) + 3 * Real.cos (2 * t)) / 10 +
           (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (Real.cos t - Real.cos (9 * t)) / 10) :=
      funext hd_eq
    rw [hf]
    have hbase : HasDerivAt (fun t => Real.cos (((k ^ 2 : ℕ) : ℝ) * t) - (ramanujanC k : ℝ))
        (-(((k ^ 2 : ℕ) : ℝ) * Real.sin (((k ^ 2 : ℕ) : ℝ) * θ))) θ :=
      ((hasDerivAt_cos_mul ((k ^ 2 : ℕ) : ℝ) θ).sub (hasDerivAt_const θ (ramanujanC k : ℝ))).congr_deriv
        (by ring)
    by_cases h5 : k % 5 = 0
    · simp only [h5, ↓reduceIte]
      exact (hbase.add (hasDerivAt_const θ (0 : ℝ))).congr_deriv (by ring)
    · simp only [h5, ↓reduceIte]
      have h1 := ((((hasDerivAt_cos_mul 9 θ).const_mul 2).sub
        ((hasDerivAt_cos_mul 6 θ).const_mul 3)).sub
        ((hasDerivAt_cos_mul 3 θ).const_mul 2)).add
        ((hasDerivAt_cos_mul 2 θ).const_mul 3)
      have h2 := (Real.hasDerivAt_cos θ).sub (hasDerivAt_cos_mul 9 θ)
      have htot := hbase.add (((h1.const_mul (if k % 2 = 0 then (1 : ℝ) else -1)).div_const 10).add
        ((h2.const_mul ((hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ))).div_const 10))
      exact htot.congr_deriv (by ring)
  -- Evaluate at θ₁ = π/5 and θ₂ = 3π/5 using exact mod-10 symmetries!
  have h9_1 : Real.cos (9 * (Real.pi / 5)) = Real.cos (Real.pi / 5) := by
    rw [show 9 * (Real.pi / 5) = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h6_1 : Real.cos (6 * (Real.pi / 5)) = -Real.cos (Real.pi / 5) := by
    rw [show 6 * (Real.pi / 5) = Real.pi + Real.pi / 5 by ring, cos_pi_add]
  have h2_1 : Real.cos (2 * (Real.pi / 5)) = -Real.cos (3 * Real.pi / 5) := by
    rw [show 2 * (Real.pi / 5) = Real.pi - 3 * Real.pi / 5 by ring, Real.cos_pi_sub]
  have h9_3 : Real.cos (9 * (3 * Real.pi / 5)) = Real.cos (3 * Real.pi / 5) := by
    rw [show 9 * (3 * Real.pi / 5) = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h6_3 : Real.cos (6 * (3 * Real.pi / 5)) = -Real.cos (3 * Real.pi / 5) := by
    rw [show 6 * (3 * Real.pi / 5) = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_sub]
  have h3_3 : Real.cos (3 * (3 * Real.pi / 5)) = Real.cos (Real.pi / 5) := by
    rw [show 3 * (3 * Real.pi / 5) = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h2_3 : Real.cos (2 * (3 * Real.pi / 5)) = -Real.cos (Real.pi / 5) := by
    rw [show 2 * (3 * Real.pi / 5) = Real.pi + Real.pi / 5 by ring, cos_pi_add]
  have hs9_1 : Real.sin (9 * (Real.pi / 5)) = -Real.sin (Real.pi / 5) := by
    rw [show 9 * (Real.pi / 5) = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hs6_1 : Real.sin (6 * (Real.pi / 5)) = -Real.sin (Real.pi / 5) := by
    rw [show 6 * (Real.pi / 5) = Real.pi + Real.pi / 5 by ring, sin_pi_add]
  have hs2_1 : Real.sin (2 * (Real.pi / 5)) = Real.sin (3 * Real.pi / 5) := by
    rw [show 2 * (Real.pi / 5) = Real.pi - 3 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have hs9_3 : Real.sin (9 * (3 * Real.pi / 5)) = -Real.sin (3 * Real.pi / 5) := by
    rw [show 9 * (3 * Real.pi / 5) = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hs6_3 : Real.sin (6 * (3 * Real.pi / 5)) = -Real.sin (3 * Real.pi / 5) := by
    rw [show 6 * (3 * Real.pi / 5) = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_sub]
  have hs3_3 : Real.sin (3 * (3 * Real.pi / 5)) = -Real.sin (Real.pi / 5) := by
    rw [show 3 * (3 * Real.pi / 5) = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hs2_3 : Real.sin (2 * (3 * Real.pi / 5)) = -Real.sin (Real.pi / 5) := by
    rw [show 2 * (3 * Real.pi / 5) = Real.pi + Real.pi / 5 by ring, sin_pi_add]
  have hsum_cos := cos_pi_div_five_add_cos_three_pi_div_five
  -- Reduce `k^2 mod 10` for `cos(k^2 * π/5)`, `sin(k^2 * π/5)`, `cos(k^2 * 3π/5)`, `sin(k^2 * 3π/5)`.
  set q := (k ^ 2) / 10
  set r := (k ^ 2) % 10
  have hk2 : ((k ^ 2 : ℕ) : ℝ) = 10 * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (k ^ 2) 10).symm
  have hrc1 : Real.cos (((k ^ 2 : ℕ) : ℝ) * (Real.pi / 5)) = Real.cos ((r : ℝ) * Real.pi / 5) := by
    rw [hk2, show (10 * (q : ℝ) + (r : ℝ)) * (Real.pi / 5) = (r : ℝ) * Real.pi / 5 + (q : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hrc3 : Real.cos (((k ^ 2 : ℕ) : ℝ) * (3 * Real.pi / 5)) = Real.cos (3 * (r : ℝ) * Real.pi / 5) := by
    rw [hk2, show (10 * (q : ℝ) + (r : ℝ)) * (3 * Real.pi / 5) =
      3 * (r : ℝ) * Real.pi / 5 + (3 * (q : ℤ) : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hrs1 : Real.sin (((k ^ 2 : ℕ) : ℝ) * (Real.pi / 5)) = Real.sin ((r : ℝ) * Real.pi / 5) := by
    rw [hk2, show (10 * (q : ℝ) + (r : ℝ)) * (Real.pi / 5) = (r : ℝ) * Real.pi / 5 + (q : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
  have hrs3 : Real.sin (((k ^ 2 : ℕ) : ℝ) * (3 * Real.pi / 5)) = Real.sin (3 * (r : ℝ) * Real.pi / 5) := by
    rw [hk2, show (10 * (q : ℝ) + (r : ℝ)) * (3 * Real.pi / 5) =
      3 * (r : ℝ) * Real.pi / 5 + (3 * (q : ℤ) : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  have hr_eq : r = ((k % 10) ^ 2) % 10 := by dsimp only [r]; rw [sq, Nat.mul_mod, sq]
  have hpow_even : ∀ n : ℕ, n % 2 = 0 → ((-1 : ℚ) ^ n : ℚ) = 1 := by
    intro n hn; rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num
  have hpow_odd : ∀ n : ℕ, n % 2 = 1 → ((-1 : ℚ) ^ n : ℚ) = -1 := by
    intro n hn; rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul]; norm_num
  -- Rewrite all 4 goals cleanly via `hd_eq` and `(hderiv _).deriv`:
  rw [hd_eq (Real.pi / 5), hd_eq (3 * Real.pi / 5), (hderiv (Real.pi / 5)).deriv,
    (hderiv (3 * Real.pi / 5)).deriv, hrc1, hrc3, hrs1, hrs3,
    h9_1, h6_1, h2_1, h9_3, h6_3, h3_3, h2_3,
    hs9_1, hs6_1, hs2_1, hs9_3, hs6_3, hs3_3, hs2_3]
  have h3_1 : 3 * (Real.pi / 5) = 3 * Real.pi / 5 := by ring
  rw [h3_1]
  have hrem : k % 10 = 0 ∨ k % 10 = 1 ∨ k % 10 = 2 ∨ k % 10 = 3 ∨ k % 10 = 4 ∨
      k % 10 = 5 ∨ k % 10 = 6 ∨ k % 10 = 7 ∨ k % 10 = 8 ∨ k % 10 = 9 := by omega
  rcases hrem with h | h | h | h | h | h | h | h | h | h
  · -- k % 10 = 0
    have hr0 : r = 0 := by rw [hr_eq, h]; decide
    have h5 : k % 5 = 0 := by omega
    have hd5 : 5 ∣ k := Nat.dvd_of_mod_eq_zero h5
    have hc : ramanujanC k = 1 := by simp [ramanujanC, hd5, hpow_even k (by omega)]
    rw [hr0, hc]; simp [h5]
  · -- k % 10 = 1: r = 1, odd, eta = -1, c = 1/4
    have hr1 : r = 1 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 ≠ 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    have heta : hermiteEta k = -1 := by unfold hermiteEta; simp [show k % 5 = 1 by omega, h2]
    rw [hr1, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast; simp only [one_mul, mul_one]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 2: r = 4, even, eta = -1, c = -1/4
    have hr4 : r = 4 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 = 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k h2]; norm_num
    have heta : hermiteEta k = -1 := by unfold hermiteEta; simp [show k % 5 = 2 by omega, h2]
    have hc4 : Real.cos ((4 : ℝ) * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
      rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
    have hc12 : Real.cos (3 * (4 : ℝ) * Real.pi / 5) = -Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    have hs4 : Real.sin ((4 : ℝ) * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    have hs12 : Real.sin (3 * (4 : ℝ) * Real.pi / 5) = Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    rw [hr4, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc4, hc12, hs4, hs12]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 3: r = 9, odd, eta = 1, c = 1/4
    have hr9 : r = 9 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 ≠ 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    have heta : hermiteEta k = 1 := by unfold hermiteEta; simp [show k % 5 = 3 by omega, h2]
    have hc9' : Real.cos ((9 : ℝ) * Real.pi / 5) = Real.cos (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hc27 : Real.cos (3 * (9 : ℝ) * Real.pi / 5) = Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hs9' : Real.sin ((9 : ℝ) * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hs27 : Real.sin (3 * (9 : ℝ) * Real.pi / 5) = -Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [hr9, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc9', hc27, hs9', hs27]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 4: r = 6, even, eta = 1, c = -1/4
    have hr6 : r = 6 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 = 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k h2]; norm_num
    have heta : hermiteEta k = 1 := by unfold hermiteEta; simp [show k % 5 = 4 by omega, h2]
    have hc6' : Real.cos ((6 : ℝ) * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = Real.pi + Real.pi / 5 by ring, cos_pi_add]
    have hc18 : Real.cos (3 * (6 : ℝ) * Real.pi / 5) = -Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_sub]
    have hs6' : Real.sin ((6 : ℝ) * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = Real.pi + Real.pi / 5 by ring, sin_pi_add]
    have hs18 : Real.sin (3 * (6 : ℝ) * Real.pi / 5) = -Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_sub]
    rw [hr6, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc6', hc18, hs6', hs18]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 5: r = 5, 5 | k, odd -> c = -1
    have hr5 : r = 5 := by rw [hr_eq, h]; decide
    have h5 : k % 5 = 0 := by omega
    have hd5 : 5 ∣ k := Nat.dvd_of_mod_eq_zero h5
    have hc : ramanujanC k = -1 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    rw [hr5, hc]; simp only [h5, ↓reduceIte]; push_cast
    have hc5 : Real.cos ((5 : ℝ) * Real.pi / 5) = -1 := by
      rw [show (5 : ℝ) * Real.pi / 5 = Real.pi by ring, Real.cos_pi]
    have hc15 : Real.cos (3 * (5 : ℝ) * Real.pi / 5) = -1 := by
      rw [show 3 * (5 : ℝ) * Real.pi / 5 = Real.pi + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hs5 : Real.sin ((5 : ℝ) * Real.pi / 5) = 0 := by
      rw [show (5 : ℝ) * Real.pi / 5 = Real.pi by ring, Real.sin_pi]
    have hs15 : Real.sin (3 * (5 : ℝ) * Real.pi / 5) = 0 := by
      rw [show 3 * (5 : ℝ) * Real.pi / 5 = Real.pi + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi]
    rw [hc5, hc15, hs5, hs15]; norm_num
  · -- k % 10 = 6: r = 6, even, eta = 1, c = -1/4
    have hr6 : r = 6 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 = 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k h2]; norm_num
    have heta : hermiteEta k = 1 := by unfold hermiteEta; simp [show k % 5 = 1 by omega, h2]
    have hc6' : Real.cos ((6 : ℝ) * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = Real.pi + Real.pi / 5 by ring, cos_pi_add]
    have hc18 : Real.cos (3 * (6 : ℝ) * Real.pi / 5) = -Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_sub]
    have hs6' : Real.sin ((6 : ℝ) * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
      rw [show (6 : ℝ) * Real.pi / 5 = Real.pi + Real.pi / 5 by ring, sin_pi_add]
    have hs18 : Real.sin (3 * (6 : ℝ) * Real.pi / 5) = -Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (6 : ℝ) * Real.pi / 5 = -(Real.pi - 3 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_sub]
    rw [hr6, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc6', hc18, hs6', hs18]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 7: r = 9, odd, eta = 1, c = 1/4
    have hr9 : r = 9 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 ≠ 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    have heta : hermiteEta k = 1 := by unfold hermiteEta; simp [show k % 5 = 2 by omega, h2]
    have hc9' : Real.cos ((9 : ℝ) * Real.pi / 5) = Real.cos (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hc27 : Real.cos (3 * (9 : ℝ) * Real.pi / 5) = Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hs9' : Real.sin ((9 : ℝ) * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
      rw [show (9 : ℝ) * Real.pi / 5 = -(Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hs27 : Real.sin (3 * (9 : ℝ) * Real.pi / 5) = -Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (9 : ℝ) * Real.pi / 5 = -(3 * Real.pi / 5) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [hr9, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc9', hc27, hs9', hs27]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 8: r = 4, even, eta = -1, c = -1/4
    have hr4 : r = 4 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 = 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = -(1 / 4) := by simp [ramanujanC, hd5, hpow_even k h2]; norm_num
    have heta : hermiteEta k = -1 := by unfold hermiteEta; simp [show k % 5 = 3 by omega, h2]
    have hc4 : Real.cos ((4 : ℝ) * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
      rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
    have hc12 : Real.cos (3 * (4 : ℝ) * Real.pi / 5) = -Real.cos (3 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    have hs4 : Real.sin ((4 : ℝ) * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    have hs12 : Real.sin (3 * (4 : ℝ) * Real.pi / 5) = Real.sin (3 * Real.pi / 5) := by
      rw [show 3 * (4 : ℝ) * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    rw [hr4, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast
    rw [hc4, hc12, hs4, hs12]
    refine ⟨by linarith, by linarith, by ring, by ring⟩
  · -- k % 10 = 9: r = 1, odd, eta = -1, c = 1/4
    have hr1 : r = 1 := by rw [hr_eq, h]; decide
    have h5 : k % 5 ≠ 0 := by omega
    have h2 : k % 2 ≠ 0 := by omega
    have hd5 : ¬(5 ∣ k) := by omega
    have hc : ramanujanC k = 1 / 4 := by simp [ramanujanC, hd5, hpow_odd k (by omega)]
    have heta : hermiteEta k = -1 := by unfold hermiteEta; simp [show k % 5 = 4 by omega, h2]
    rw [hr1, hc, heta]; simp only [h5, h2, ↓reduceIte]; push_cast; simp only [one_mul, mul_one]
    refine ⟨by linarith, by linarith, by ring, by ring⟩

/-- Second-order Taylor bound from global `|g''| ≤ M` when `g(θ₀) = g'(θ₀) = 0`. -/
private theorem abs_le_half_sq_of_second_deriv_le {g g' : ℝ → ℝ} {θ₀ M : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, ∃ g'' : ℝ, HasDerivAt g' g'' t ∧ |g''| ≤ M)
    (h0 : g θ₀ = 0) (hd0 : g' θ₀ = 0) (θ : ℝ) :
    |g θ| ≤ (M / 2) * (θ - θ₀) ^ 2 := by
  have hg'_bound : ∀ t : ℝ, |g' t| ≤ M * |t - θ₀| := by
    intro t
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := fun y => (hg' y).choose) (s := Set.univ) (C := M)
      (fun y _ => (hg' y).choose_spec.1.hasDerivWithinAt)
      (fun y _ => by simpa [Real.norm_eq_abs] using (hg' y).choose_spec.2)
      convex_univ (Set.mem_univ θ₀) (Set.mem_univ t)
    simpa [hd0, Real.norm_eq_abs] using hlip
  have hquad_d : ∀ t : ℝ, HasDerivAt (fun s => (M / 2) * (s - θ₀) ^ 2) (M * (t - θ₀)) t := by
    intro t
    exact ((((hasDerivAt_id t).sub_const θ₀).pow 2).const_mul (M / 2)).congr_deriv
      (by norm_num; ring)
  have hupper : g θ ≤ (M / 2) * (θ - θ₀) ^ 2 := by
    let F : ℝ → ℝ := fun t => (M / 2) * (t - θ₀) ^ 2 - g t
    have hF_d : ∀ t, HasDerivAt F (M * (t - θ₀) - g' t) t := fun t => (hquad_d t).sub (hg t)
    have hF0 : F θ₀ = 0 := by simp [F, h0]
    rcases le_or_gt θ₀ θ with hle | hlt
    · have hmono : MonotoneOn F (Set.Ici θ₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici θ₀)
        · exact (continuous_iff_continuousAt.mpr fun t => (hF_d t).continuousAt).continuousOn
        · exact fun t _ => (hF_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hF_d t).deriv]
          have htb := (abs_le.mp (hg'_bound t)).2
          rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp ht])] at htb
          linarith
      have hleF := hmono (Set.mem_Ici.mpr le_rfl) hle hle
      rw [hF0] at hleF
      dsimp only [F] at hleF; linarith
    · have hanti : AntitoneOn F (Set.Iic θ₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic θ₀)
        · exact (continuous_iff_continuousAt.mpr fun t => (hF_d t).continuousAt).continuousOn
        · exact fun t _ => (hF_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hF_d t).deriv]
          have htb := (abs_le.mp (hg'_bound t)).1
          have htlt : t < θ₀ := Set.mem_Iio.mp ht
          rw [abs_of_neg (by linarith)] at htb
          linarith
      have hleF := hanti hlt.le (Set.mem_Iic.mpr le_rfl) hlt.le
      rw [hF0] at hleF
      dsimp only [F] at hleF; linarith
  have hlower : -((M / 2) * (θ - θ₀) ^ 2) ≤ g θ := by
    let G : ℝ → ℝ := fun t => (M / 2) * (t - θ₀) ^ 2 + g t
    have hG_d : ∀ t, HasDerivAt G (M * (t - θ₀) + g' t) t := fun t => (hquad_d t).add (hg t)
    have hG0 : G θ₀ = 0 := by simp [G, h0]
    rcases le_or_gt θ₀ θ with hle | hlt
    · have hmono : MonotoneOn G (Set.Ici θ₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici θ₀)
        · exact (continuous_iff_continuousAt.mpr fun t => (hG_d t).continuousAt).continuousOn
        · exact fun t _ => (hG_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hG_d t).deriv]
          have htb := (abs_le.mp (hg'_bound t)).1
          rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp ht])] at htb
          linarith
      have hleG := hmono (Set.mem_Ici.mpr le_rfl) hle hle
      rw [hG0] at hleG
      dsimp only [G] at hleG; linarith
    · have hanti : AntitoneOn G (Set.Iic θ₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic θ₀)
        · exact (continuous_iff_continuousAt.mpr fun t => (hG_d t).continuousAt).continuousOn
        · exact fun t _ => (hG_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hG_d t).deriv]
          have htb := (abs_le.mp (hg'_bound t)).2
          have htlt : t < θ₀ := Set.mem_Iio.mp ht
          rw [abs_of_neg (by linarith)] at htb
          linarith
      have hleG := hanti hlt.le (Set.mem_Iic.mpr le_rfl) hlt.le
      rw [hG0] at hleG
      dsimp only [G] at hleG; linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Global second-derivative bound on `modeDefect k`: `|modeDefect k θ| ≤ (1/2)(k^4 + 30 + 9 k^2) (θ - θ_*)^2`
for `θ_* ∈ {π/5, 3π/5}`. -/
private theorem modeDefect_abs_le_theta_sq (k : ℕ) (θ θ₀ : ℝ)
    (hθ₀ : θ₀ = Real.pi / 5 ∨ θ₀ = 3 * Real.pi / 5) :
    |modeDefect k θ| ≤ ((((k ^ 4 : ℕ) : ℝ) + 30 + 9 * ((k ^ 2 : ℕ) : ℝ)) / 2) * (θ - θ₀) ^ 2 := by
  let g' : ℝ → ℝ := fun t =>
    -(((k ^ 2 : ℕ) : ℝ) * Real.sin (((k ^ 2 : ℕ) : ℝ) * t)) +
      (if k % 5 = 0 then 0
       else
         let s : ℝ := if k % 2 = 0 then 1 else -1
         s * (-18 * Real.sin (9 * t) + 18 * Real.sin (6 * t) + 6 * Real.sin (3 * t) - 6 * Real.sin (2 * t)) / 10 +
         (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.sin t + 9 * Real.sin (9 * t)) / 10)
  have hg : ∀ t, HasDerivAt (modeDefect k) (g' t) t := by
    intro t
    have hf : modeDefect k = fun s =>
        Real.cos (((k ^ 2 : ℕ) : ℝ) * s) - (ramanujanC k : ℝ) +
        (if k % 5 = 0 then 0
         else
           let sgn : ℝ := if k % 2 = 0 then 1 else -1
           sgn * (2 * Real.cos (9 * s) - 3 * Real.cos (6 * s) - 2 * Real.cos (3 * s) + 3 * Real.cos (2 * s)) / 10 +
           (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (Real.cos s - Real.cos (9 * s)) / 10) :=
      funext (fun s => by unfold modeDefect; rw [hermiteJ_diff_trig])
    rw [hf]
    dsimp only [g']
    have hbase := (hasDerivAt_cos_mul ((k ^ 2 : ℕ) : ℝ) t).sub (hasDerivAt_const t (ramanujanC k : ℝ))
    by_cases h5 : k % 5 = 0
    · simp only [h5, ↓reduceIte]
      exact (hbase.add (hasDerivAt_const t (0 : ℝ))).congr_deriv (by ring)
    · simp only [h5, ↓reduceIte]
      have h1 := ((((hasDerivAt_cos_mul 9 t).const_mul 2).sub
        ((hasDerivAt_cos_mul 6 t).const_mul 3)).sub
        ((hasDerivAt_cos_mul 3 t).const_mul 2)).add
        ((hasDerivAt_cos_mul 2 t).const_mul 3)
      have h2 := (Real.hasDerivAt_cos t).sub (hasDerivAt_cos_mul 9 t)
      have htot := hbase.add (((h1.const_mul (if k % 2 = 0 then (1 : ℝ) else -1)).div_const 10).add
        ((h2.const_mul ((hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ))).div_const 10))
      exact htot.congr_deriv (by ring)
  have hg' : ∀ t, ∃ g'' : ℝ, HasDerivAt g' g'' t ∧
      |g''| ≤ ((k ^ 4 : ℕ) : ℝ) + 30 + 9 * ((k ^ 2 : ℕ) : ℝ) := by
    intro t
    refine ⟨-(((k ^ 4 : ℕ) : ℝ) * Real.cos (((k ^ 2 : ℕ) : ℝ) * t)) +
        (if k % 5 = 0 then 0
         else
           let s : ℝ := if k % 2 = 0 then 1 else -1
           s * (-162 * Real.cos (9 * t) + 108 * Real.cos (6 * t) + 18 * Real.cos (3 * t) - 12 * Real.cos (2 * t)) / 10 +
           (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.cos t + 81 * Real.cos (9 * t)) / 10), ?_, ?_⟩
    · dsimp only [g']
      have hbase := ((hasDerivAt_sin_mul ((k ^ 2 : ℕ) : ℝ) t).const_mul ((k ^ 2 : ℕ) : ℝ)).neg
      by_cases h5 : k % 5 = 0
      · simp only [h5, ↓reduceIte]
        exact (hbase.add (hasDerivAt_const t (0 : ℝ))).congr_deriv (by push_cast; ring)
      · simp only [h5, ↓reduceIte]
        have h1 := ((((hasDerivAt_sin_mul 9 t).const_mul (-18)).add
          ((hasDerivAt_sin_mul 6 t).const_mul 18)).add
          ((hasDerivAt_sin_mul 3 t).const_mul 6)).sub
          ((hasDerivAt_sin_mul 2 t).const_mul 6)
        have h2 := (Real.hasDerivAt_sin t).neg.add ((hasDerivAt_sin_mul 9 t).const_mul 9)
        have htot := hbase.add (((h1.const_mul (if k % 2 = 0 then (1 : ℝ) else -1)).div_const 10).add
          ((h2.const_mul ((hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ))).div_const 10))
        exact htot.congr_deriv (by push_cast; ring)
    · have hc_bd : ∀ a : ℝ, |Real.cos a| ≤ 1 := Real.abs_cos_le_one
      have h0 : |-(((k ^ 4 : ℕ) : ℝ) * Real.cos (((k ^ 2 : ℕ) : ℝ) * t))| ≤ ((k ^ 4 : ℕ) : ℝ) := by
        rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hc_bd _)
      by_cases h5 : k % 5 = 0
      · simp only [h5, ↓reduceIte, add_zero]; linarith [Nat.cast_nonneg (α := ℝ) (k ^ 2)]
      · simp only [h5, ↓reduceIte]
        set s : ℝ := if k % 2 = 0 then 1 else -1
        have hs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        have heta : |(hermiteEta k : ℝ)| ≤ 1 := by unfold hermiteEta; split_ifs <;> norm_num
        have h1 : |-162 * Real.cos (9 * t) + 108 * Real.cos (6 * t) + 18 * Real.cos (3 * t) - 12 * Real.cos (2 * t)| ≤ 300 := by
          have c9 := abs_le.mp (hc_bd (9 * t)); have c6 := abs_le.mp (hc_bd (6 * t))
          have c3 := abs_le.mp (hc_bd (3 * t)); have c2 := abs_le.mp (hc_bd (2 * t))
          rw [abs_le]; constructor <;> linarith
        have h2 : |-Real.cos t + 81 * Real.cos (9 * t)| ≤ 82 := by
          have c1 := abs_le.mp (hc_bd t); have c9 := abs_le.mp (hc_bd (9 * t))
          rw [abs_le]; constructor <;> linarith
        have hp1 : |s *
            (-162 * Real.cos (9 * t) + 108 * Real.cos (6 * t) + 18 * Real.cos (3 * t) - 12 * Real.cos (2 * t)) / 10| ≤ 30 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_mul, hs, one_mul]; linarith
        have hp2 : |(hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.cos t + 81 * Real.cos (9 * t)) / 10| ≤
            9 * ((k ^ 2 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k ^ 2))]
          have hmul : |(hermiteEta k : ℝ)| * ((k ^ 2 : ℕ) : ℝ) * |-Real.cos t + 81 * Real.cos (9 * t)| ≤
              1 * ((k ^ 2 : ℕ) : ℝ) * 82 := by
            have ha := mul_le_mul_of_nonneg_right heta (Nat.cast_nonneg (α := ℝ) (k ^ 2))
            exact mul_le_mul ha h2 (abs_nonneg _) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) (k ^ 2)]
        have htri := abs_add_le (-(((k ^ 4 : ℕ) : ℝ) * Real.cos (((k ^ 2 : ℕ) : ℝ) * t)))
          (s * (-162 * Real.cos (9 * t) + 108 * Real.cos (6 * t) + 18 * Real.cos (3 * t) - 12 * Real.cos (2 * t)) / 10 +
            (hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.cos t + 81 * Real.cos (9 * t)) / 10)
        have htri2 := abs_add_le
          (s * (-162 * Real.cos (9 * t) + 108 * Real.cos (6 * t) + 18 * Real.cos (3 * t) - 12 * Real.cos (2 * t)) / 10)
          ((hermiteEta k : ℝ) * ((k ^ 2 : ℕ) : ℝ) * (-Real.cos t + 81 * Real.cos (9 * t)) / 10)
        linarith
  have hzeros := modeDefect_zero_and_deriv_zero k
  rcases hθ₀ with rfl | rfl
  · exact abs_le_half_sq_of_second_deriv_le hg hg' hzeros.1 (by rw [← (hg _).deriv]; exact hzeros.2.2.1) θ
  · exact abs_le_half_sq_of_second_deriv_le hg hg' hzeros.2.1 (by rw [← (hg _).deriv]; exact hzeros.2.2.2) θ

/-- Elementary cosine lower bound `1 - t^2 / 2 ≤ cos t` for `0 ≤ t`. -/
private theorem cos_ge_one_sub_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  let G : ℝ → ℝ := fun s => Real.cos s - 1 + s ^ 2 / 2
  have hG_d : ∀ s, HasDerivAt G (s - Real.sin s) s := by
    intro s
    exact (((Real.hasDerivAt_cos s).sub (hasDerivAt_const s (1 : ℝ))).add
      (((hasDerivAt_id s).pow 2).div_const 2)).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn G (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s => (hG_d s).continuousAt).continuousOn
    · exact fun s _ => (hG_d s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hG_d s).deriv]
      linarith [Real.sin_le (le_of_lt (Set.mem_Ioi.mp hs))]
  have h0 : G 0 = 0 := by simp [G]
  have hleG := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  rw [h0] at hleG
  dsimp only [G] at hleG; linarith

/-- Elementary sine lower bound `x - x^3 / 6 ≤ sin x` for `0 ≤ x`. -/
private theorem sin_ge_sub_cube {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let F : ℝ → ℝ := fun s => Real.sin s - s + s ^ 3 / 6
  have hF_d : ∀ s, HasDerivAt F (Real.cos s - 1 + s ^ 2 / 2) s := by
    intro s
    exact (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add
      (((hasDerivAt_id s).pow 3).div_const 6)).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s => (hF_d s).continuousAt).continuousOn
    · exact fun s _ => (hF_d s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hF_d s).deriv]
      linarith [cos_ge_one_sub_sq_div_two (le_of_lt (Set.mem_Ioi.mp hs))]
  have h0 : F 0 = 0 := by simp [F]
  have hleF := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  rw [h0] at hleF
  dsimp only [F] at hleF; linarith

/-- Global lower bound: for every `θ ∈ [0, 2π/3]`, there exists `θ₀ ∈ {π/5, 3π/5}` such that
`(9/10) * (θ - θ₀)^2 ≤ D(cos θ)^2`. -/
private theorem orbitD_sq_ge_nine_tenths_theta_sq {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / 3) :
    ∃ θ₀ : ℝ, (θ₀ = Real.pi / 5 ∨ θ₀ = 3 * Real.pi / 5) ∧
      (9 / 10 : ℝ) * (θ - θ₀) ^ 2 ≤ orbitD (Real.cos θ) ^ 2 := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hsqrt5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_hi : Real.sqrt 5 < 2237 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set a := Real.cos (Real.pi / 5)
  set b := Real.cos (3 * Real.pi / 5)
  have ha_eq : a = (1 + Real.sqrt 5) / 4 := cos_pi_div_five_eq
  have hb_eq : b = (1 - Real.sqrt 5) / 4 := cos_three_pi_div_five_eq
  have hDfac : ∀ u : ℝ, orbitD u = 4 * (u - a) * (u - b) := by
    intro u; unfold orbitD; rw [ha_eq, hb_eq]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hD_a : ∀ u : ℝ, 1 / 4 ≤ u → 5 * (u - a) ^ 2 ≤ orbitD u ^ 2 := by
    intro u hu
    rw [hDfac u]
    have hdiff : Real.sqrt 5 / 4 ≤ u - b := by rw [hb_eq]; linarith
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : 5 / 16 ≤ (u - b) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
    nlinarith [sq_nonneg (u - a)]
  have hD_b : ∀ u : ℝ, u ≤ 1 / 4 → 5 * (u - b) ^ 2 ≤ orbitD u ^ 2 := by
    intro u hu
    rw [hDfac u]
    have hdiff : Real.sqrt 5 / 4 ≤ a - u := by rw [ha_eq]; linarith
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : 5 / 16 ≤ (u - a) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
    nlinarith [sq_nonneg (u - b)]
  by_cases hsmall : θ ≤ Real.pi / 10
  · -- Subcase A: `0 ≤ θ ≤ π/10`: `cos θ ≥ 1 - θ^2/2 ≥ 17/18`, so `D(cos θ)^2 ≥ 4/9 > (9/10)(π/5)^2`.
    refine ⟨Real.pi / 5, Or.inl rfl, ?_⟩
    have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := cos_ge_one_sub_sq_div_two hθ0
    have hu_ge : (17 / 18 : ℝ) ≤ Real.cos θ := by nlinarith
    have hD_ge : (2 / 3 : ℝ) ≤ orbitD (Real.cos θ) := by
      unfold orbitD; nlinarith
    have hdist : (θ - Real.pi / 5) ^ 2 ≤ (Real.pi / 5) ^ 2 := by nlinarith
    nlinarith
  · push Not at hsmall
    rcases le_or_gt (1 / 4 : ℝ) (Real.cos θ) with hge | hlt
    · -- Subcase B: `π/10 < θ` and `cos θ ≥ 1/4`, so `θ ≤ π/2`, use root `θ₀ = π/5`.
      refine ⟨Real.pi / 5, Or.inl rfl, ?_⟩
      have hθ_le : θ ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hcos_neg : Real.cos θ < 0 := by
          rw [← Real.cos_pi_div_two]
          exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ hgt
        linarith
      have hsub : Real.cos θ - a = -2 * Real.sin ((θ + Real.pi / 5) / 2) * Real.sin ((θ - Real.pi / 5) / 2) := by
        dsimp only [a]; rw [Real.cos_sub_cos]
      have hsin_sum : (9 / 20 : ℝ) ≤ Real.sin ((θ + Real.pi / 5) / 2) := by
        have hm1 : 3 * Real.pi / 20 ≤ (θ + Real.pi / 5) / 2 := by linarith
        have hm2 : (θ + Real.pi / 5) / 2 ≤ 7 * Real.pi / 20 := by linarith
        have hs0 : (9 / 20 : ℝ) ≤ Real.sin (3 * Real.pi / 20) := by
          have hb := sin_ge_sub_cube (x := 3 * Real.pi / 20) (by positivity)
          have h1 : (4712 : ℝ) / 10000 ≤ 3 * Real.pi / 20 := by linarith
          have h2 : 3 * Real.pi / 20 ≤ 4713 / 10000 := by linarith
          have h3 : (3 * Real.pi / 20) ^ 3 ≤ (4713 / 10000 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h2 3
          have hnum : (9 / 20 : ℝ) ≤ (4712 : ℝ) / 10000 - (4713 / 10000 : ℝ) ^ 3 / 6 := by norm_num
          linarith
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hm1
        linarith
      have hsin_diff : (19 / 20 : ℝ) * |(θ - Real.pi / 5) / 2| ≤ |Real.sin ((θ - Real.pi / 5) / 2)| := by
        set y := |(θ - Real.pi / 5) / 2|
        have hy0 : 0 ≤ y := abs_nonneg _
        have hy_le : y ≤ 3 * Real.pi / 20 := by
          dsimp only [y]; rw [abs_le]; constructor <;> linarith
        have hsin_abs : |Real.sin ((θ - Real.pi / 5) / 2)| = Real.sin y := by
          dsimp only [y]
          rcases le_or_gt 0 ((θ - Real.pi / 5) / 2) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -((θ - Real.pi / 5) / 2)) (by linarith) (by linarith)
              rw [Real.sin_neg] at this; linarith)]
        rw [hsin_abs]
        have hb := sin_ge_sub_cube hy0
        have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
        have hy3 : y ^ 3 ≤ y * (1 / 4) := by
          calc y ^ 3 = y * y ^ 2 := by ring
            _ ≤ y * (1 / 4) := mul_le_mul_of_nonneg_left hy2 hy0
        linarith
      have habs_cos : (171 / 400 : ℝ) * |θ - Real.pi / 5| ≤ |Real.cos θ - a| := by
        rw [hsub, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by linarith : 0 ≤ Real.sin ((θ + Real.pi / 5) / 2))]
        have h1 : 2 * (9 / 20 : ℝ) * ((19 / 20 : ℝ) * |(θ - Real.pi / 5) / 2|) ≤
            2 * Real.sin ((θ + Real.pi / 5) / 2) * |Real.sin ((θ - Real.pi / 5) / 2)| := by
          nlinarith [abs_nonneg (Real.sin ((θ - Real.pi / 5) / 2))]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have hsq_cos : (171 / 400 : ℝ) ^ 2 * (θ - Real.pi / 5) ^ 2 ≤ (Real.cos θ - a) ^ 2 := by
        have h1 : ((171 / 400 : ℝ) * |θ - Real.pi / 5|) ^ 2 ≤ |Real.cos θ - a| ^ 2 := by
          nlinarith [abs_nonneg (θ - Real.pi / 5), abs_nonneg (Real.cos θ - a)]
        rw [mul_pow, sq_abs, sq_abs] at h1
        exact h1
      have hD5 := hD_a (Real.cos θ) hge
      linarith [hsq_cos, hD5, sq_nonneg (θ - Real.pi / 5)]
    · -- Subcase C: `cos θ < 1/4`, so `θ ≥ 2π/5`, use root `θ₀ = 3π/5`.
      refine ⟨3 * Real.pi / 5, Or.inr rfl, ?_⟩
      have hcos_2pi5 : (1 / 4 : ℝ) < Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi / 5 = Real.pi - 3 * Real.pi / 5 by ring, Real.cos_pi_sub, cos_three_pi_div_five_eq]
        linarith
      have hθ_ge : 2 * Real.pi / 5 ≤ θ := by
        by_contra hlt'; push Not at hlt'
        have hgt := Real.strictAntiOn_cos ⟨hθ0, by linarith⟩ ⟨by positivity, by linarith⟩ hlt'
        linarith
      have hsub : Real.cos θ - b = -2 * Real.sin ((θ + 3 * Real.pi / 5) / 2) * Real.sin ((θ - 3 * Real.pi / 5) / 2) := by
        dsimp only [b]; rw [Real.cos_sub_cos]
      have hsin_sum : (4 / 5 : ℝ) ≤ Real.sin ((θ + 3 * Real.pi / 5) / 2) := by
        -- `(θ + 3π/5)/2 ∈ [π/2, 19π/30]`, so `π - (θ + 3π/5)/2 ∈ [11π/30, π/2]`, `sin ≥ sin(11π/30) > sin(π/3) = √3/2 > 4/5`.
        rw [← Real.sin_pi_sub]
        have harg1 : Real.pi / 3 ≤ Real.pi - (θ + 3 * Real.pi / 5) / 2 := by linarith
        have harg2 : Real.pi - (θ + 3 * Real.pi / 5) / 2 ≤ Real.pi / 2 := by linarith
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ harg1
        rw [Real.sin_pi_div_three] at hmono
        have hsq3 : (8 / 5 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have hsin_diff : (9 / 10 : ℝ) * |(θ - 3 * Real.pi / 5) / 2| ≤ |Real.sin ((θ - 3 * Real.pi / 5) / 2)| := by
        set y := |(θ - 3 * Real.pi / 5) / 2|
        have hy0 : 0 ≤ y := abs_nonneg _
        have hy_le : y ≤ Real.pi / 10 := by
          dsimp only [y]; rw [abs_le]; constructor <;> linarith
        have hsin_abs : |Real.sin ((θ - 3 * Real.pi / 5) / 2)| = Real.sin y := by
          dsimp only [y]
          rcases le_or_gt 0 ((θ - 3 * Real.pi / 5) / 2) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -((θ - 3 * Real.pi / 5) / 2)) (by linarith) (by linarith)
              rw [Real.sin_neg] at this; linarith)]
        rw [hsin_abs]
        have hb := sin_ge_sub_cube hy0
        have hy2 : y ^ 2 ≤ 1 / 9 := by nlinarith
        have hy3 : y ^ 3 ≤ y * (1 / 9) := by
          calc y ^ 3 = y * y ^ 2 := by ring
            _ ≤ y * (1 / 9) := mul_le_mul_of_nonneg_left hy2 hy0
        linarith
      have habs_cos : (18 / 25 : ℝ) * |θ - 3 * Real.pi / 5| ≤ |Real.cos θ - b| := by
        rw [hsub, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by linarith : 0 ≤ Real.sin ((θ + 3 * Real.pi / 5) / 2))]
        have h1 : 2 * (4 / 5 : ℝ) * ((9 / 10 : ℝ) * |(θ - 3 * Real.pi / 5) / 2|) ≤
            2 * Real.sin ((θ + 3 * Real.pi / 5) / 2) * |Real.sin ((θ - 3 * Real.pi / 5) / 2)| := by
          nlinarith [abs_nonneg (Real.sin ((θ - 3 * Real.pi / 5) / 2))]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have hsq_cos : (18 / 25 : ℝ) ^ 2 * (θ - 3 * Real.pi / 5) ^ 2 ≤ (Real.cos θ - b) ^ 2 := by
        have h1 : ((18 / 25 : ℝ) * |θ - 3 * Real.pi / 5|) ^ 2 ≤ |Real.cos θ - b| ^ 2 := by
          nlinarith [abs_nonneg (θ - 3 * Real.pi / 5), abs_nonneg (Real.cos θ - b)]
        rw [mul_pow, sq_abs, sq_abs] at h1
        exact h1
      have hD5 := hD_b (Real.cos θ) hlt.le
      linarith [hsq_cos, hD5, sq_nonneg (θ - 3 * Real.pi / 5)]

/-- Uniform `D(cos θ)^2`-ratio bound on every mode `k ≥ 1` for `cos θ ≥ -1/2`. -/
private theorem modeDefect_abs_le_D_sq (k : ℕ) {x : ℝ}
    (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    |modeDefect k (2 * Real.pi * x)| ≤
      (5 / 9 : ℝ) * (((k ^ 4 : ℕ) : ℝ) + 30 + 9 * ((k ^ 2 : ℕ) : ℝ)) *
        orbitD (Real.cos (2 * Real.pi * x)) ^ 2 := by
  -- Reduce `2π x` to `θ ∈ [0, 2π/3]` preserving `cos(m θ)` for all `m : ℕ` (even & 2π-periodic).
  set y := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  set θ : ℝ := if y ≤ 1 / 2 then 2 * Real.pi * y else 2 * Real.pi * (1 - y)
  have hcos_eq : ∀ m : ℕ, Real.cos ((m : ℝ) * (2 * Real.pi * x)) = Real.cos ((m : ℝ) * θ) := by
    intro m
    have hper : Real.cos ((m : ℝ) * (2 * Real.pi * x)) = Real.cos ((m : ℝ) * (2 * Real.pi * y)) := by
      have : (m : ℝ) * (2 * Real.pi * x) = (m : ℝ) * (2 * Real.pi * y) + ((m : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) := by
        dsimp only [y]; rw [Int.fract]; push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hper]
    dsimp only [θ]
    split_ifs
    · rfl
    · have : (m : ℝ) * (2 * Real.pi * (1 - y)) = -((m : ℝ) * (2 * Real.pi * y)) + (m : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hdef_eq : modeDefect k (2 * Real.pi * x) = modeDefect k θ := by
    unfold modeDefect
    have h1 := hcos_eq (k ^ 2)
    have h2 := hcos_eq 3
    have h3 := hcos_eq 1
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h2 h3
    rw [h1, h2, h3]
  have hD_eq : orbitD (Real.cos (2 * Real.pi * x)) = orbitD (Real.cos θ) := by
    have h3 := hcos_eq 1; simp only [Nat.cast_one, one_mul] at h3; rw [h3]
  rw [hdef_eq, hD_eq]
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs <;> nlinarith [Real.pi_pos]
  have hθ_pi : θ ≤ Real.pi := by
    dsimp only [θ]; split_ifs <;> nlinarith [Real.pi_pos]
  have hθ_le : θ ≤ 2 * Real.pi / 3 := by
    by_contra hgt; push Not at hgt
    have hcos_lt : Real.cos θ < -(1 / 2) := by
      have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [← h23]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨hθ0, hθ_pi⟩ hgt
    have h3 := hcos_eq 1; simp only [Nat.cast_one, one_mul] at h3
    linarith
  obtain ⟨θ₀, hθ₀, hD_ge⟩ := orbitD_sq_ge_nine_tenths_theta_sq hθ0 hθ_le
  have hmd := modeDefect_abs_le_theta_sq k θ θ₀ hθ₀
  have hMnn : 0 ≤ (((k ^ 4 : ℕ) : ℝ) + 30 + 9 * ((k ^ 2 : ℕ) : ℝ)) := by positivity
  nlinarith

/-- Integer coefficients of `20 * R_1(u)` (also equals `20 * R_3(u)`), `20 * R_2(u)`, `20 * R_4(u)`,
and `200000 * V_mid(u)`. -/
def gaussR1Coeffs : List ℤ := [-5, 8, 44, 32, -32, -32]
def gaussR2Coeffs : List ℤ := [25, 12, -204, -192, 192, 192]
def gaussR4Coeffs : List ℤ :=
  [25, -308, -1324, 7808, 12192, -45888, -51840, 110080, 112640, -112640, -112640, 40960, 40960]
def gaussVMidCoeffs : List ℤ :=
  [60325, -20396, 1789412, -17034304, 6886304, 295247744, 141813120, -1184765440,
   -875371520, 2000107520, 1734379520, -1543905280, -1459937280, 450560000, 450560000]

private theorem modeDefect_one_eq (θ : ℝ) :
    modeDefect 1 θ = orbitD (Real.cos θ) ^ 2 * (evalIntPoly gaussR1Coeffs (Real.cos θ) / 20) := by
  unfold modeDefect ramanujanC hermiteJ hermiteEta orbitD evalIntPoly gaussR1Coeffs
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := cos_three_mul θ
  rw [hc3]
  simp only [Nat.one_pow, Nat.cast_one, one_mul, show ¬(5 ∣ 1) by decide, show (1 : ℕ) % 5 = 1 by decide,
    show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]
  norm_num; ring

private theorem modeDefect_two_eq (θ : ℝ) :
    modeDefect 2 θ = orbitD (Real.cos θ) ^ 2 * (evalIntPoly gaussR2Coeffs (Real.cos θ) / 20) := by
  unfold modeDefect ramanujanC hermiteJ hermiteEta orbitD evalIntPoly gaussR2Coeffs
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := cos_three_mul θ
  have hc4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := cos_four_mul θ
  rw [show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num, hc4, hc3]
  simp only [show ¬(5 ∣ 2) by decide, show (2 : ℕ) % 5 = 2 by decide,
    show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]
  norm_num; ring

private theorem modeDefect_three_eq (θ : ℝ) :
    modeDefect 3 θ = orbitD (Real.cos θ) ^ 2 * (evalIntPoly gaussR1Coeffs (Real.cos θ) / 20) := by
  unfold modeDefect ramanujanC hermiteJ hermiteEta orbitD evalIntPoly gaussR1Coeffs
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := cos_three_mul θ
  have hc9 : Real.cos (9 * θ) = 4 * Real.cos (3 * θ) ^ 3 - 3 * Real.cos (3 * θ) := by
    rw [show 9 * θ = 3 * (3 * θ) by ring, cos_three_mul]
  rw [show ((3 ^ 2 : ℕ) : ℝ) = 9 by norm_num, hc9, hc3]
  simp only [show ¬(5 ∣ 3) by decide, show (3 : ℕ) % 5 = 3 by decide,
    show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]
  norm_num; ring

private theorem modeDefect_four_eq (θ : ℝ) :
    modeDefect 4 θ = orbitD (Real.cos θ) ^ 2 * (evalIntPoly gaussR4Coeffs (Real.cos θ) / 20) := by
  unfold modeDefect ramanujanC hermiteJ hermiteEta orbitD evalIntPoly gaussR4Coeffs
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := cos_three_mul θ
  have hc4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := cos_four_mul θ
  have hc16 : Real.cos (16 * θ) = 8 * Real.cos (4 * θ) ^ 4 - 8 * Real.cos (4 * θ) ^ 2 + 1 := by
    rw [show 16 * θ = 4 * (4 * θ) by ring, cos_four_mul]
  rw [show ((4 ^ 2 : ℕ) : ℝ) = 16 by norm_num, hc16, hc4, hc3]
  simp only [show ¬(5 ∣ 4) by decide, show (4 : ℕ) % 5 = 4 by decide,
    show (4 : ℕ) % 2 = 0 by decide, ↓reduceIte, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]
  norm_num; ring

private theorem modeDefect_five_nonneg (θ : ℝ) : 0 ≤ modeDefect 5 θ := by
  unfold modeDefect ramanujanC hermiteJ
  simp only [show 5 ∣ 5 by decide, show (5 : ℕ) % 5 = 0 by decide, ↓reduceIte, sub_self, add_zero]
  norm_num
  linarith [Real.neg_one_le_cos (25 * θ)]

private theorem gaussVMid_identity (u : ℝ) :
    orbitD (4 * u ^ 3 - 3 * u) ^ 2 * baseP (4 * u ^ 3 - 3 * u) - orbitD u ^ 2 * baseP u +
      (721 / 500 : ℝ) * (orbitD u ^ 2 * (evalIntPoly gaussR1Coeffs u / 20)) +
      (27 / 50 : ℝ) * (orbitD u ^ 2 * (evalIntPoly gaussR2Coeffs u / 20)) +
      (21 / 200 : ℝ) * (orbitD u ^ 2 * (evalIntPoly gaussR1Coeffs u / 20)) +
      (107 / 10000 : ℝ) * (orbitD u ^ 2 * (evalIntPoly gaussR4Coeffs u / 20)) =
      orbitD u ^ 2 * (evalIntPoly gaussVMidCoeffs u / 200000) := by
  unfold orbitD baseP evalIntPoly gaussR1Coeffs gaussR2Coeffs gaussR4Coeffs gaussVMidCoeffs
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_eq_getElem?_getD]
  norm_num; ring

private theorem gaussR1_abs_le {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    |evalIntPoly gaussR1Coeffs u / 20| ≤ 11 / 5 := by
  have hcert : checkBernAbsLe gaussR1Coeffs 20 (-1) 3 2 11 5 = true := by decide
  simpa using intPoly_abs_le_of_bernstein gaussR1Coeffs (by decide) 20 (-1) 3 2 11 5
    (by decide) (by decide) (by decide) (by decide) hcert (by norm_num; linarith) (by norm_num; linarith)

private theorem gaussR2_abs_le {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    |evalIntPoly gaussR2Coeffs u / 20| ≤ 9 / 2 := by
  have h0 : checkBernAbsLe gaussR2Coeffs 20 (-2) 3 4 9 2 = true := by decide
  have h1 : checkBernAbsLe gaussR2Coeffs 20 1 3 4 9 2 = true := by decide
  by_cases hmid : u ≤ 1 / 4
  · simpa using intPoly_abs_le_of_bernstein gaussR2Coeffs (by decide) 20 (-2) 3 4 9 2
      (by decide) (by decide) (by decide) (by decide) h0 (by norm_num; linarith) (by norm_num; linarith)
  · simpa using intPoly_abs_le_of_bernstein gaussR2Coeffs (by decide) 20 1 3 4 9 2
      (by decide) (by decide) (by decide) (by decide) h1 (by norm_num; linarith) (by norm_num; linarith)

private theorem gaussR4_abs_le {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    |evalIntPoly gaussR4Coeffs u / 20| ≤ 54 := by
  have h0 : checkBernAbsLe gaussR4Coeffs 20 (-2) 3 4 54 1 = true := by decide
  have h1 : checkBernAbsLe gaussR4Coeffs 20 1 3 4 54 1 = true := by decide
  by_cases hmid : u ≤ 1 / 4
  · simpa using intPoly_abs_le_of_bernstein gaussR4Coeffs (by decide) 20 (-2) 3 4 54 1
      (by decide) (by decide) (by decide) (by decide) h0 (by norm_num; linarith) (by norm_num; linarith)
  · simpa using intPoly_abs_le_of_bernstein gaussR4Coeffs (by decide) 20 1 3 4 54 1
      (by decide) (by decide) (by decide) (by decide) h1 (by norm_num; linarith) (by norm_num; linarith)

private theorem gaussVMid_ge {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1) :
    (27 / 100 : ℝ) ≤ evalIntPoly gaussVMidCoeffs u / 200000 := by
  have hcert : (List.finRange 8).all
      (fun idx => checkBernGe gaussVMidCoeffs 200000 (-8 + 3 * (idx.val : ℤ)) 3 16 27 100) = true := by
    decide
  simpa using intPoly_ge_eight_panels gaussVMidCoeffs (by decide) 200000 27 100
    (by decide) (by decide) hcert hlo hhi

/-- Geometric term bound for tail modes `k = n + 6` at `0 ≤ q ≤ 724/1000`. -/
private theorem tail_term_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 724 / 1000) (n : ℕ) :
    q ^ ((n + 6) ^ 2) *
        ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ))) ≤
      (((724 / 1000 : ℝ) ^ 36) * ((5 / 9 : ℝ) * (6 ^ 4 + 30 + 9 * 6 ^ 2))) * (1 / 30 : ℝ) ^ n := by
  set a0 : ℝ := ((724 / 1000 : ℝ) ^ 36) * ((5 / 9 : ℝ) * (6 ^ 4 + 30 + 9 * 6 ^ 2))
  induction n with
  | zero =>
      dsimp only [a0]
      simp only [zero_add, pow_zero, mul_one]
      have hp : q ^ (6 ^ 2) ≤ (724 / 1000 : ℝ) ^ 36 := by
        simpa using pow_le_pow_left₀ hq0 hq1 36
      have hc : 0 ≤ (5 / 9 : ℝ) * (((6 ^ 4 : ℕ) : ℝ) + 30 + 9 * ((6 ^ 2 : ℕ) : ℝ)) := by norm_num
      have hstep := mul_le_mul_of_nonneg_right hp hc
      convert hstep using 2; norm_num
  | succ n ih =>
      have hq_step : q ^ ((n + 1 + 6) ^ 2) ≤ q ^ ((n + 6) ^ 2) * (724 / 1000 : ℝ) ^ 13 := by
        have hexp : (n + 1 + 6) ^ 2 = (n + 6) ^ 2 + (2 * n + 13) := by ring
        rw [hexp, pow_add]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq0 _)
        calc q ^ (2 * n + 13) ≤ (724 / 1000 : ℝ) ^ (2 * n + 13) :=
              pow_le_pow_left₀ hq0 hq1 _
          _ ≤ (724 / 1000 : ℝ) ^ 13 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpoly_step :
          ((((n + 1 + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 1 + 6) ^ 2 : ℕ) : ℝ)) ≤
          2 * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) := by
        have hdiff :
            2 * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) -
              ((((n + 1 + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 1 + 6) ^ 2 : ℕ) : ℝ)) =
            (n : ℝ) ^ 4 + 20 * (n : ℝ) ^ 3 + 147 * (n : ℝ) ^ 2 + 446 * (n : ℝ) + 428 := by
          push_cast; ring
        have hnn : 0 ≤ (n : ℝ) ^ 4 + 20 * (n : ℝ) ^ 3 + 147 * (n : ℝ) ^ 2 + 446 * (n : ℝ) + 428 := by
          positivity
        linarith
      have hrat : (724 / 1000 : ℝ) ^ 13 * 2 ≤ 1 / 30 := by norm_num
      have hmul := mul_le_mul hq_step
        (mul_le_mul_of_nonneg_left hpoly_step (by norm_num : (0 : ℝ) ≤ 5 / 9))
        (by positivity) (by positivity)
      have h1 :
          q ^ ((n + 1 + 6) ^ 2) *
            ((5 / 9 : ℝ) * ((((n + 1 + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 1 + 6) ^ 2 : ℕ) : ℝ))) ≤
          (q ^ ((n + 6) ^ 2) *
            ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) *
            ((724 / 1000 : ℝ) ^ 13 * 2) := by
        calc _ ≤ (q ^ ((n + 6) ^ 2) * (724 / 1000 : ℝ) ^ 13) *
              ((5 / 9 : ℝ) * (2 * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) := hmul
          _ = _ := by ring
      have h2 :
          (q ^ ((n + 6) ^ 2) *
            ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) *
            ((724 / 1000 : ℝ) ^ 13 * 2) ≤
          (a0 * (1 / 30 : ℝ) ^ n) * (1 / 30 : ℝ) :=
        mul_le_mul ih hrat (by positivity) (by positivity)
      calc _ ≤ (a0 * (1 / 30 : ℝ) ^ n) * (1 / 30 : ℝ) := h1.trans h2
        _ = a0 * (1 / 30 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Tail geometric majorant for `k ≥ 6` at `q ≤ 724/1000`. -/
private theorem tail_ge_six_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 724 / 1000) :
    2 * ∑' n : ℕ, q ^ ((n + 6) ^ 2) *
        ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ))) ≤
      17 / 1000 := by
  set a0 : ℝ := ((724 / 1000 : ℝ) ^ 36) * ((5 / 9 : ℝ) * (6 ^ 4 + 30 + 9 * 6 ^ 2))
  have hterm : ∀ n : ℕ,
      q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ))) ≤
        a0 * (1 / 30 : ℝ) ^ n := tail_term_le hq0 hq1
  have hgeom : Summable (fun n : ℕ => a0 * (1 / 30 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a0
  have hsum_dom : Summable (fun n : ℕ => q ^ ((n + 6) ^ 2) *
      ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hterm hgeom
  have hle : ∑' n : ℕ, q ^ ((n + 6) ^ 2) *
        ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ))) ≤
      ∑' n : ℕ, a0 * (1 / 30 : ℝ) ^ n :=
    hsum_dom.tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  have hnum : 2 * (a0 * (1 - 1 / 30 : ℝ)⁻¹) ≤ 17 / 1000 := by
    dsimp only [a0]; norm_num
  linarith

/-- Lower bound on the `k ≥ 6` tail of the Gaussian mode defect series. -/
private theorem tail_defect_lower_bound {q x : ℝ} (hq0 : 0 ≤ q) (hq_hi : q ≤ 724 / 1000)
    (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x))
    (hs : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * modeDefect (k + 1) (2 * Real.pi * x))) :
    -(17 / 1000 : ℝ) * orbitD (Real.cos (2 * Real.pi * x)) ^ 2 ≤
      2 * ∑' k : ℕ, q ^ ((k + 5 + 1) ^ 2) * modeDefect (k + 5 + 1) (2 * Real.pi * x) := by
  set u := Real.cos (2 * Real.pi * x)
  set a0 : ℝ := ((724 / 1000 : ℝ) ^ 36) * ((5 / 9 : ℝ) * (6 ^ 4 + 30 + 9 * 6 ^ 2))
  have hgeom : Summable (fun n : ℕ => (a0 * (1 / 30 : ℝ) ^ n) * orbitD u ^ 2) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a0).mul_right _
  have htail_dom : Summable (fun n : ℕ => q ^ ((n + 6) ^ 2) *
      ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) * orbitD u ^ 2)) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hgeom
    intro n
    have hmul := mul_le_mul_of_nonneg_right (tail_term_le hq0 hq_hi n) (sq_nonneg (orbitD u))
    calc q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) * orbitD u ^ 2)
        = (q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) * orbitD u ^ 2 := by ring
      _ ≤ (a0 * (1 / 30 : ℝ) ^ n) * orbitD u ^ 2 := hmul
  have hterm_lo : ∀ n : ℕ,
      -(q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) * orbitD u ^ 2)) ≤
        q ^ ((n + 5 + 1) ^ 2) * modeDefect (n + 5 + 1) (2 * Real.pi * x) := by
    intro n
    have hmd := (abs_le.mp (modeDefect_abs_le_D_sq (n + 6) hx)).1
    have hmul := mul_le_mul_of_nonneg_left hmd (pow_nonneg hq0 ((n + 6) ^ 2))
    have heq : n + 5 + 1 = n + 6 := by omega
    rw [heq]
    linarith
  have hs_tail : Summable (fun n : ℕ => q ^ ((n + 5 + 1) ^ 2) * modeDefect (n + 5 + 1) (2 * Real.pi * x)) :=
    (summable_nat_add_iff (f := fun k : ℕ => q ^ ((k + 1) ^ 2) * modeDefect (k + 1) (2 * Real.pi * x)) 5).mpr hs
  have hle := htail_dom.neg.tsum_le_tsum hterm_lo hs_tail
  rw [tsum_neg] at hle
  have hfac :
      ∑' n : ℕ, q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)) * orbitD u ^ 2) =
        (∑' n : ℕ, q ^ ((n + 6) ^ 2) *
          ((5 / 9 : ℝ) * ((((n + 6) ^ 4 : ℕ) : ℝ) + 30 + 9 * (((n + 6) ^ 2 : ℕ) : ℝ)))) * orbitD u ^ 2 := by
    rw [← tsum_mul_right]; congr 1; ext n; ring
  rw [hfac] at hle
  have htb := tail_ge_six_bound hq0 hq_hi
  have hscaled := mul_le_mul_of_nonneg_right htb (sq_nonneg (orbitD u))
  linarith

/-- **Certified Gaussian Cantor Lower Bound (`Q2` eq. (4)):** For every `q ∈ [0.718, 0.724]` and
every `x ∈ ℝ` outside the middle-third interval (`cos(2π x) ≥ -1/2`),
`f_q(x) - B(q) + H_q(cos(2π·3x)) - H_q(cos(2π x)) ≥ (14/100) * D(cos(2π x))^2`. -/
theorem gaussian_cantor_lower_bound_certified {q : ℝ}
    (hq_lo : (718 : ℝ) / 1000 ≤ q) (hq_hi : q ≤ 724 / 1000)
    {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (14 / 100 : ℝ) * orbitD (Real.cos (2 * Real.pi * x)) ^ 2 ≤
      gaussObs q x - period4Bound q +
        gaussH q (Real.cos (2 * Real.pi * (3 * x))) -
        gaussH q (Real.cos (2 * Real.pi * x)) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  set θ := 2 * Real.pi * x
  set u := Real.cos θ
  have hu1 : u ≤ 1 := Real.cos_le_one θ
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, hu1⟩
  have hv_eq : Real.cos (2 * Real.pi * (3 * x)) = 4 * u ^ 3 - 3 * u := by
    rw [show 2 * Real.pi * (3 * x) = 3 * θ by ring, cos_three_mul]
  have hv_abs : |Real.cos (2 * Real.pi * (3 * x))| ≤ 1 := Real.abs_cos_le_one _
  -- Combine all four infinite series into a single `tsum` over `modeDefect (k + 1) θ`:
  have s_obs := summable_gaussObs_term hq0 hq1 x
  have s_per := summable_period4Bound_term hq0 hq1
  have s_Jv := summable_hermiteJ_term hq0 hq1 hv_abs
  have s_Ju := summable_hermiteJ_term hq0 hq1 hu_abs
  have s_tot : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * modeDefect (k + 1) θ) := by
    have h1 := ((s_obs.sub s_per).add s_Jv).sub s_Ju
    refine h1.congr fun k => ?_
    unfold modeDefect
    rw [show 2 * Real.pi * (3 * x) = 3 * θ by ring,
      show 2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x = (((k + 1) ^ 2 : ℕ) : ℝ) * θ by ring]
    ring
  have hcomb :
      gaussObs q x - period4Bound q +
        gaussH q (Real.cos (2 * Real.pi * (3 * x))) - gaussH q (Real.cos θ) =
      (orbitD (4 * u ^ 3 - 3 * u) ^ 2 * baseP (4 * u ^ 3 - 3 * u) - orbitD u ^ 2 * baseP u) +
      2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * modeDefect (k + 1) θ := by
    unfold gaussObs period4Bound gaussH
    rw [hv_eq]
    have hts :
        (∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)) -
        (∑' k : ℕ, (ramanujanC (k + 1) : ℝ) * q ^ ((k + 1) ^ 2)) +
        (∑' k : ℕ, q ^ ((k + 1) ^ 2) * hermiteJ (k + 1) (4 * u ^ 3 - 3 * u)) -
        (∑' k : ℕ, q ^ ((k + 1) ^ 2) * hermiteJ (k + 1) u) =
        ∑' k : ℕ, q ^ ((k + 1) ^ 2) * modeDefect (k + 1) θ := by
      have s_Jv' : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * hermiteJ (k + 1) (4 * u ^ 3 - 3 * u)) := by
        simpa [hv_eq] using s_Jv
      rw [← s_obs.tsum_sub s_per, ← (s_obs.sub s_per).tsum_add s_Jv',
        ← ((s_obs.sub s_per).add s_Jv').tsum_sub s_Ju]
      congr 1; ext k
      unfold modeDefect
      rw [show Real.cos (3 * θ) = 4 * u ^ 3 - 3 * u from by rw [cos_three_mul],
        show 2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x = (((k + 1) ^ 2 : ℕ) : ℝ) * θ by ring]
      ring
    linarith
  rw [hcomb]
  -- Split off `k = 0, 1, 2, 3, 4` (modes `1, 2, 3, 4, 5`) from tail `k ≥ 5` (modes `≥ 6`):
  have hsplit := s_tot.sum_add_tsum_nat_add 5
  have hsum5 :
      ∑ k ∈ Finset.range 5, q ^ ((k + 1) ^ 2) * modeDefect (k + 1) θ =
        q ^ 1 * modeDefect 1 θ + q ^ 4 * modeDefect 2 θ + q ^ 9 * modeDefect 3 θ +
        q ^ 16 * modeDefect 4 θ + q ^ 25 * modeDefect 5 θ := by
    simp [Finset.sum_range_succ]
  rw [← hsplit, hsum5, modeDefect_one_eq, modeDefect_two_eq, modeDefect_three_eq, modeDefect_four_eq]
  -- Bound the tail `∑' n, q^((n+6)^2) * modeDefect (n+6) θ` from below by `-(17/1000) * D(u)^2`:
  have htail_lower :
      -(17 / 1000 : ℝ) * orbitD u ^ 2 ≤
        2 * ∑' k : ℕ, q ^ ((k + 5 + 1) ^ 2) * modeDefect (k + 5 + 1) θ :=
    tail_defect_lower_bound hq0 hq_hi hx s_tot
  -- Bound the 4 weight perturbations `|2 q^{k^2} - w_k| * |R_k(u)|`:
  have hw1 : |2 * q ^ 1 - 721 / 500| ≤ 6 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hw2 : |2 * q ^ 4 - 27 / 50| ≤ 96 / 10000 := by
    have hlo4 : (718 / 1000 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq_lo 4
    have hhi4 : q ^ 4 ≤ (724 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq_hi 4
    have h1 : -(96 / 10000 : ℝ) ≤ 2 * (718 / 1000 : ℝ) ^ 4 - 27 / 50 := by norm_num
    have h2 : 2 * (724 / 1000 : ℝ) ^ 4 - 27 / 50 ≤ 96 / 10000 := by norm_num
    rw [abs_le]; constructor <;> linarith
  have hw3 : |2 * q ^ 9 - 21 / 200| ≤ 44 / 10000 := by
    have hlo9 : (718 / 1000 : ℝ) ^ 9 ≤ q ^ 9 := pow_le_pow_left₀ (by norm_num) hq_lo 9
    have hhi9 : q ^ 9 ≤ (724 / 1000 : ℝ) ^ 9 := pow_le_pow_left₀ hq0 hq_hi 9
    have h1 : -(44 / 10000 : ℝ) ≤ 2 * (718 / 1000 : ℝ) ^ 9 - 21 / 200 := by norm_num
    have h2 : 2 * (724 / 1000 : ℝ) ^ 9 - 21 / 200 ≤ 44 / 10000 := by norm_num
    rw [abs_le]; constructor <;> linarith
  have hw4 : |2 * q ^ 16 - 107 / 10000| ≤ 73 / 100000 := by
    have hlo16 : (718 / 1000 : ℝ) ^ 16 ≤ q ^ 16 := pow_le_pow_left₀ (by norm_num) hq_lo 16
    have hhi16 : q ^ 16 ≤ (724 / 1000 : ℝ) ^ 16 := pow_le_pow_left₀ hq0 hq_hi 16
    have h1 : -(73 / 100000 : ℝ) ≤ 2 * (718 / 1000 : ℝ) ^ 16 - 107 / 10000 := by norm_num
    have h2 : 2 * (724 / 1000 : ℝ) ^ 16 - 107 / 10000 ≤ 73 / 100000 := by norm_num
    rw [abs_le]; constructor <;> linarith
  have hR1 := gaussR1_abs_le hx hu1
  have hR2 := gaussR2_abs_le hx hu1
  have hR4 := gaussR4_abs_le hx hu1
  have hVm := gaussVMid_ge hx hu1
  have h5nn : 0 ≤ q ^ 25 * modeDefect 5 θ := mul_nonneg (pow_nonneg hq0 25) (modeDefect_five_nonneg θ)
  have hDnn : 0 ≤ orbitD u ^ 2 := sq_nonneg _
  have he1 : -(6 / 1000 * (11 / 5 : ℝ)) ≤ (2 * q ^ 1 - 721 / 500) * (evalIntPoly gaussR1Coeffs u / 20) := by
    have hab : |(2 * q ^ 1 - 721 / 500) * (evalIntPoly gaussR1Coeffs u / 20)| ≤ 6 / 1000 * (11 / 5) := by
      rw [abs_mul]; exact mul_le_mul hw1 hR1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hab).1]
  have he2 : -(96 / 10000 * (9 / 2 : ℝ)) ≤ (2 * q ^ 4 - 27 / 50) * (evalIntPoly gaussR2Coeffs u / 20) := by
    have hab : |(2 * q ^ 4 - 27 / 50) * (evalIntPoly gaussR2Coeffs u / 20)| ≤ 96 / 10000 * (9 / 2) := by
      rw [abs_mul]; exact mul_le_mul hw2 hR2 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hab).1]
  have he3 : -(44 / 10000 * (11 / 5 : ℝ)) ≤ (2 * q ^ 9 - 21 / 200) * (evalIntPoly gaussR1Coeffs u / 20) := by
    have hab : |(2 * q ^ 9 - 21 / 200) * (evalIntPoly gaussR1Coeffs u / 20)| ≤ 44 / 10000 * (11 / 5) := by
      rw [abs_mul]; exact mul_le_mul hw3 hR1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hab).1]
  have he4 : -(73 / 100000 * (54 : ℝ)) ≤ (2 * q ^ 16 - 107 / 10000) * (evalIntPoly gaussR4Coeffs u / 20) := by
    have hab : |(2 * q ^ 16 - 107 / 10000) * (evalIntPoly gaussR4Coeffs u / 20)| ≤ 73 / 100000 * 54 := by
      rw [abs_mul]; exact mul_le_mul hw4 hR4 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hab).1]
  have hid := gaussVMid_identity u
  have hmain :
      (orbitD (4 * u ^ 3 - 3 * u) ^ 2 * baseP (4 * u ^ 3 - 3 * u) - orbitD u ^ 2 * baseP u) +
      2 * (q ^ 1 * (orbitD u ^ 2 * (evalIntPoly gaussR1Coeffs u / 20)) +
           q ^ 4 * (orbitD u ^ 2 * (evalIntPoly gaussR2Coeffs u / 20)) +
           q ^ 9 * (orbitD u ^ 2 * (evalIntPoly gaussR1Coeffs u / 20)) +
           q ^ 16 * (orbitD u ^ 2 * (evalIntPoly gaussR4Coeffs u / 20))) =
      orbitD u ^ 2 * (evalIntPoly gaussVMidCoeffs u / 200000 +
        (2 * q ^ 1 - 721 / 500) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 4 - 27 / 50) * (evalIntPoly gaussR2Coeffs u / 20) +
        (2 * q ^ 9 - 21 / 200) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 16 - 107 / 10000) * (evalIntPoly gaussR4Coeffs u / 20)) := by
    linear_combination hid
  have hbracket :
      (157 / 1000 : ℝ) ≤ evalIntPoly gaussVMidCoeffs u / 200000 +
        (2 * q ^ 1 - 721 / 500) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 4 - 27 / 50) * (evalIntPoly gaussR2Coeffs u / 20) +
        (2 * q ^ 9 - 21 / 200) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 16 - 107 / 10000) * (evalIntPoly gaussR4Coeffs u / 20) := by
    linarith
  have hscaled :
      (157 / 1000 : ℝ) * orbitD u ^ 2 ≤
      orbitD u ^ 2 * (evalIntPoly gaussVMidCoeffs u / 200000 +
        (2 * q ^ 1 - 721 / 500) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 4 - 27 / 50) * (evalIntPoly gaussR2Coeffs u / 20) +
        (2 * q ^ 9 - 21 / 200) * (evalIntPoly gaussR1Coeffs u / 20) +
        (2 * q ^ 16 - 107 / 10000) * (evalIntPoly gaussR4Coeffs u / 20)) := by
    have := mul_le_mul_of_nonneg_left hbracket hDnn
    linarith
  linarith

/-- Certified Gaussian Cantor lower bound for every `λ ∈ [0.03273, 0.03356]`. -/
theorem gaussian_cantor_lower_bound_lambda {lam : ℝ}
    (hlo : (3273 : ℝ) / 100000 ≤ lam) (hhi : lam ≤ 3356 / 100000)
    {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (14 / 100 : ℝ) * orbitD (Real.cos (2 * Real.pi * x)) ^ 2 ≤
      gaussObs (gaussianQ lam) x - period4Bound (gaussianQ lam) +
        gaussH (gaussianQ lam) (Real.cos (2 * Real.pi * (3 * x))) -
        gaussH (gaussianQ lam) (Real.cos (2 * Real.pi * x)) :=
  let ⟨hq_lo, hq_hi⟩ := gaussianQ_mem_certified_of_lambda hlo hhi
  gaussian_cantor_lower_bound_certified hq_lo hq_hi hx

/-- Certified Gaussian Cantor lower bound at the simple rational parameter `λ = 1/30`. -/
theorem gaussian_cantor_lower_bound_one_div_30
    {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x)) :
    (14 / 100 : ℝ) * orbitD (Real.cos (2 * Real.pi * x)) ^ 2 ≤
      gaussObs (gaussianQ (1 / 30)) x - period4Bound (gaussianQ (1 / 30)) +
        gaussH (gaussianQ (1 / 30)) (Real.cos (2 * Real.pi * (3 * x))) -
        gaussH (gaussianQ (1 / 30)) (Real.cos (2 * Real.pi * x)) :=
  gaussian_cantor_lower_bound_lambda (by norm_num) (by norm_num) hx

/-- Telescoped Birkhoff lower bound along any ternary orbit omitting digit `1` for `N` steps. -/
theorem gaussian_period4_birkhoff_lower {q : ℝ}
    (hq_lo : (718 : ℝ) / 1000 ≤ q) (hq_hi : q ≤ 724 / 1000)
    (x : ℝ) (N : ℕ) (hcantor : ∀ n < N, -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((3 : ℝ) ^ n * x))) :
    (N : ℝ) * period4Bound q +
      (14 / 100 : ℝ) * ∑ n ∈ Finset.range N, orbitD (Real.cos (2 * Real.pi * ((3 : ℝ) ^ n * x))) ^ 2 ≤
      (∑ n ∈ Finset.range N, gaussObs q ((3 : ℝ) ^ n * x)) +
        gaussH q (Real.cos (2 * Real.pi * ((3 : ℝ) ^ N * x))) -
        gaussH q (Real.cos (2 * Real.pi * x)) := by
  have hstep : ∀ n ∈ Finset.range N,
      period4Bound q + (14 / 100 : ℝ) * orbitD (Real.cos (2 * Real.pi * ((3 : ℝ) ^ n * x))) ^ 2 ≤
        gaussObs q ((3 : ℝ) ^ n * x) +
          gaussH q (Real.cos (2 * Real.pi * ((3 : ℝ) ^ (n + 1) * x))) -
          gaussH q (Real.cos (2 * Real.pi * ((3 : ℝ) ^ n * x))) := by
    intro n hn
    have hlb := gaussian_cantor_lower_bound_certified hq_lo hq_hi (hcantor n (Finset.mem_range.mp hn))
    have h3 : 2 * Real.pi * (3 * ((3 : ℝ) ^ n * x)) = 2 * Real.pi * ((3 : ℝ) ^ (n + 1) * x) := by
      rw [pow_succ]; ring
    rw [h3] at hlb
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have htele := coboundary_telescope (fun y => gaussObs q y)
    (fun y => gaussH q (Real.cos (2 * Real.pi * y))) 3 x N
  simp only [Nat.cast_ofNat] at htele
  rw [htele] at hsum
  exact hsum

end CantorGauss
