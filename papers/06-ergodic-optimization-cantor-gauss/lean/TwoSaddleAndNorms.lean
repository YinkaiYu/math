import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Normalized Two-Saddle Threshold, Three-Saddle Beat, and Four-Norm Classification in Base 3

Standalone Mathlib-only formalization for Paper 4 (*Ergodic Optimization on Cantor Sets and
Radian Gaussian Thresholds*, namespace `CantorGauss`):

1. **Integer Polynomial & Bernstein Positivity Engine** (pure kernel reduction via `decide`,
   zero `native_decide`, zero custom axioms).
2. **Normalized Two-Saddle Sharp Threshold `1/6`**:
   For `F_w(x) = (1 - w) cos(2πx) + w cos(8πx)`, the period-2 orbit `{1/4, 3/4}` and period-4
   orbit `{1/10, 3/10, 9/10, 7/10}` give sharp upper bounds `w` and `(1 - 2w)/4`, forcing
   minimum `≤ 1/6`. At `w = 1/6`, the certified Hermite coboundary `h(u)` on `[-1/2, 1]`
   achieves `1/6` exactly, distinguishing the three normalizations:
   - normalized Wiener-1 observable `F_{1/6}`: threshold `1/6`,
   - raw compact kernel observable `f_raw = (12/5) F_{1/6}`: threshold `2/5`,
   - uncentered direct sum `Θ_φ = 1 + f_raw`: threshold `7/5`.
3. **Four-Norm Gate-1 Classification in Base 3**:
   - **ℓ¹ / Wiener ceiling**: via exact `T_3`-invariant periodic Cantor averages and the
     Cantor Fourier transform `cantorFourierMod`, `sup_{k ≥ 1} |μ̂_Cantor(k²)| = μ̂_Cantor(1)`
     with `0.3713 < μ̂_Cantor(1) < 0.3715`, bounding every square-frequency threshold by
     `μ̂_Cantor(1) · 2‖a‖_{ℓ¹}`.
   - **Certified 3-saddle `{1, 2, 5}` beat**: `(77/100) cos(2πx) + (19/100) cos(8πx) -
     (4/100) cos(50πx)` with degree-10 Chebyshev coboundary achieves `≥ 179/1000 > 0.178 > 1/6`.
   - **Unbounded ℓ² SNR (`3^j`-stacking)**: `J` stacked copies achieve Cantor threshold `(2/5)J`
     with exact `L²(𝕋)` norm `√((52/25)J)`, ratio `√(J/13) → ∞`, and unsigned `L²` Gate-1
     threshold `‖f_J‖_{L²}² < ((2/5)J)²` for all `J ≥ 14`.
   - **Unbounded `L¹(ℝ)` ratio**: width-squeezed even compact kernel `φ_δ` fixes threshold `2/5`
     while `‖φ_δ‖_{L¹(ℝ)} = (17/5)δ → 0`.
-/

open scoped BigOperators
open Filter

namespace CantorGauss

/-! ### 1. Integer Polynomial & Bernstein Positivity Engine -/

section BernsteinEngine

/-- Evaluate a dense integer polynomial `p = [a₀, a₁, …, aₙ]` at `x : ℝ`. -/
def polyEval (p : List ℤ) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: rest => (a : ℝ) + x * polyEval rest x

@[simp] theorem polyEval_nil (x : ℝ) : polyEval [] x = 0 := rfl

@[simp] theorem polyEval_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (a :: p) x = (a : ℝ) + x * polyEval p x := rfl

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : List ℤ) : List ℤ := p.map (- ·)

def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyNeg q)

def polyScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def polyComp : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd [a] (polyMul q (polyComp p q))

/-- Trim trailing zeros so canonical equality holds. -/
def polyTrim (p : List ℤ) : List ℤ :=
  (p.reverse.dropWhile (· == 0)).reverse

theorem polyEval_polyAdd (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      simp only [polyAdd, polyEval_cons, ih, Int.cast_add]
      ring

theorem polyEval_polyNeg (p : List ℤ) (x : ℝ) :
    polyEval (polyNeg p) x = -polyEval p x := by
  induction p with
  | nil => simp [polyNeg]
  | cons a p ih =>
    simp only [polyNeg, List.map_cons, polyEval_cons, Int.cast_neg] at ih ⊢
    rw [ih]
    ring

theorem polyEval_polySub (p q : List ℤ) (x : ℝ) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  rw [polySub, polyEval_polyAdd, polyEval_polyNeg, sub_eq_add_neg]

theorem polyEval_polyScale (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyScale c p) x = (c : ℝ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale]
  | cons a p ih =>
    simp only [polyScale, List.map_cons, polyEval_cons, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem polyEval_polyMul (p q : List ℤ) (x : ℝ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, polyEval_polyAdd, polyEval_polyScale, polyEval_cons, Int.cast_zero,
      zero_add, ih]
    ring

theorem polyEval_polyPow (p : List ℤ) (n : ℕ) (x : ℝ) :
    polyEval (polyPow p n) x = (polyEval p x) ^ n := by
  induction n with
  | zero => simp [polyPow]
  | succ n ih =>
    simp only [polyPow, polyEval_polyMul, ih, pow_succ']

theorem polyEval_polyComp (p q : List ℤ) (x : ℝ) :
    polyEval (polyComp p q) x = polyEval p (polyEval q x) := by
  induction p with
  | nil => simp [polyComp]
  | cons a p ih =>
    simp only [polyComp, polyEval_polyAdd, polyEval_polyMul, polyEval_cons, polyEval_nil,
      mul_zero, add_zero, ih]

private theorem polyEval_append_zero (p : List ℤ) (x : ℝ) :
    polyEval (p ++ [0]) x = polyEval p x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, polyEval_cons, ih]

private theorem polyEval_dropWhile_zero_reverse (r : List ℤ) (x : ℝ) :
    polyEval (r.dropWhile (· == 0)).reverse x = polyEval r.reverse x := by
  induction r with
  | nil => simp
  | cons a r ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
      rw [ih, polyEval_append_zero]
    · have hbeq : (a == (0 : ℤ)) = false := beq_false_of_ne ha
      simp only [List.dropWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte]

theorem polyEval_polyTrim (p : List ℤ) (x : ℝ) :
    polyEval (polyTrim p) x = polyEval p x := by
  unfold polyTrim
  rw [polyEval_dropWhile_zero_reverse, List.reverse_reverse]

/-- Exact integer Chebyshev polynomial `Tₙ(u)` via the recurrence `T_{n+2} = 2u T_{n+1} - T_n`. -/
def chebPolyAux : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0, 1])
  | n + 1 =>
    let (prev, curr) := chebPolyAux n
    (curr, polySub (polyMul [0, 2] curr) prev)

def chebPoly (n : ℕ) : List ℤ := (chebPolyAux n).1

private theorem polyEval_chebPolyAux (n : ℕ) (θ : ℝ) :
    polyEval (chebPolyAux n).1 (Real.cos θ) = Real.cos (n * θ) ∧
    polyEval (chebPolyAux n).2 (Real.cos θ) = Real.cos ((n + 1 : ℕ) * θ) := by
  induction n with
  | zero =>
    simp [chebPolyAux]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨ih2, ?_⟩
    simp only [chebPolyAux, polyEval_polySub, polyEval_polyMul, polyEval_cons, polyEval_nil,
      Int.cast_zero, Int.cast_ofNat, mul_zero, add_zero, zero_add]
    rw [ih1, ih2]
    have h1 : ((n + 1 + 1 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

theorem polyEval_chebPoly (n : ℕ) (θ : ℝ) :
    polyEval (chebPoly n) (Real.cos θ) = Real.cos (n * θ) :=
  (polyEval_chebPolyAux n θ).1

/-- Scaled-shifted integer polynomial `d^n * P((a + (b - a) t) / d)` where `n = p.length - 1`. -/
def polyShiftScale (p : List ℤ) (a b d : ℤ) : List ℤ :=
  let n := p.length - 1
  (List.finRange p.length).foldl (fun acc i =>
    polyAdd acc (polyScale (p.get i * d ^ (n - i.val)) (polyPow [a, b - a] i.val))) []

private theorem polyEval_foldl_add {ι : Type*} (l : List ι) (f : ι → List ℤ)
    (init : List ℤ) (x : ℝ) :
    polyEval (l.foldl (fun acc i => polyAdd acc (f i)) init) x =
      polyEval init x + (l.map (fun i => polyEval (f i) x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyEval_polyAdd]
    ring

private theorem polyEval_eq_sum (p : List ℤ) (x : ℝ) :
    polyEval p x = ∑ i : Fin p.length, (p.get i : ℝ) * x ^ i.val := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [polyEval_cons, ih, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem polyEval_polyShiftScale (p : List ℤ) (a b d : ℤ) (hd : (d : ℝ) ≠ 0) (t : ℝ) :
    polyEval (polyShiftScale p a b d) t =
      (d : ℝ) ^ (p.length - 1) * polyEval p (((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) / (d : ℝ)) := by
  unfold polyShiftScale
  rw [polyEval_foldl_add, polyEval_nil, zero_add, polyEval_eq_sum, Finset.mul_sum]
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  simp only [polyEval_polyScale, polyEval_polyPow, polyEval_cons, polyEval_nil, mul_zero,
    add_zero, Int.cast_mul, Int.cast_pow, Int.cast_sub]
  have hle : i.val ≤ p.length - 1 := Nat.le_sub_one_of_lt i.isLt
  rw [div_pow]
  have hpow : (d : ℝ) ^ (p.length - 1) = (d : ℝ) ^ (p.length - 1 - i.val) * (d : ℝ) ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have hdi : (d : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ hd
  field_simp [hdi]

/-- Compute the `n`-th row of Pascal's triangle `[C(n,0), …, C(n,n)]` in `O(n²)` additions
(avoiding exponential kernel reduction of `Nat.choose`). -/
def pascalStep (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pascalStep (pascalRow n)

private theorem pascalRow_length (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, pascalStep, ih]

private theorem pascalRow_getElem (n : ℕ) :
    ∀ i (hi : i < (pascalRow n).length), (pascalRow n)[i]'hi = Nat.choose n i := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp [pascalRow] at hi; omega
    subst hi0; rfl
  | succ n ih =>
    intro i hi
    have hlen : (pascalRow n).length = n + 1 := pascalRow_length n
    have hi' : i < n + 2 := by rw [pascalRow_length] at hi; exact hi
    simp only [pascalRow, pascalStep, List.getElem_zipWith]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, zero_add, Nat.choose_zero_right]
      rw [List.getElem_append_left (by omega : 0 < (pascalRow n).length), ih 0 (by omega)]
      exact Nat.choose_zero_right n
    | succ i' =>
      simp only [List.getElem_cons_succ]
      rw [ih i' (by omega)]
      by_cases hlast : i' + 1 < (pascalRow n).length
      · rw [List.getElem_append_left hlast, ih (i' + 1) hlast, Nat.choose_succ_succ]
      · have heq : i' = n := by omega
        subst i'
        rw [List.getElem_append_right (by omega : (pascalRow n).length ≤ n + 1)]
        simp [hlen, Nat.choose_self]

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-- Bernstein evaluation on `[0, 1]` for integer control vector `b` of length `n + 1`. -/
def bernsteinEval (b : List ℤ) (t : ℝ) : ℝ :=
  let n := b.length - 1
  ∑ i : Fin b.length,
    (b.get i : ℝ) * (Nat.choose n i.val : ℝ) * t ^ i.val * (1 - t) ^ (n - i.val)

/-- Expand integer Bernstein vector `b` into monomial coefficients in `ℤ[t]` using `pascalRow`. -/
def bernsteinToPoly (b : List ℤ) : List ℤ :=
  let n := b.length - 1
  let row := pascalRow n
  (List.finRange b.length).foldl (fun acc i =>
    polyAdd acc (polyScale (b.get i * (row.getD i.val 0 : ℤ))
      (polyMul (polyPow [0, 1] i.val) (polyPow [1, -1] (n - i.val))))) []

theorem polyEval_bernsteinToPoly (b : List ℤ) (t : ℝ) :
    polyEval (bernsteinToPoly b) t = bernsteinEval b t := by
  unfold bernsteinToPoly bernsteinEval
  rw [polyEval_foldl_add, polyEval_nil, zero_add, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  have hi_row : i.val < (pascalRow (b.length - 1)).length := by
    rw [pascalRow_length]; omega
  have hgetD : (pascalRow (b.length - 1)).getD i.val 0 = Nat.choose (b.length - 1) i.val := by
    rw [getD_eq_getElem_of_lt _ _ hi_row, pascalRow_getElem]
  rw [hgetD]
  simp only [polyEval_polyScale, polyEval_polyMul, polyEval_polyPow, polyEval_cons, polyEval_nil,
    Int.cast_mul, Int.cast_natCast, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, add_zero,
    zero_add]
  ring

theorem bernsteinEval_pos_of_all_pos (b : List ℤ) (hne : b ≠ [])
    (hpos : ∀ i : Fin b.length, 0 < b.get i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < bernsteinEval b t := by
  unfold bernsteinEval
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hterm_nn : ∀ i : Fin b.length,
      0 ≤ (b.get i : ℝ) * (Nat.choose (b.length - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) := by
    intro i
    have hbi : (0 : ℝ) < (b.get i : ℝ) := Int.cast_pos.mpr (hpos i)
    positivity
  have hlen : 0 < b.length := List.length_pos_of_ne_nil hne
  have hsum_pos : 0 < ∑ i : Fin b.length,
      (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) := by
    have hbin : ∑ i : Fin b.length,
        (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) =
        (t + (1 - t)) ^ (b.length - 1) := by
      rw [add_pow]
      have hlen_eq : b.length = (b.length - 1) + 1 := (Nat.sub_add_cancel hlen).symm
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (Nat.choose (b.length - 1) i : ℝ) * t ^ i * (1 - t) ^ (b.length - 1 - i)) b.length]
      rw [hlen_eq]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hbin]
    simp
  have hle : ∑ i : Fin b.length,
      (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) ≤
      ∑ i : Fin b.length,
      (b.get i : ℝ) * (Nat.choose (b.length - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) := by
    apply Finset.sum_le_sum
    intro i _
    have hbi1 : (1 : ℝ) ≤ (b.get i : ℝ) := by
      have : (1 : ℤ) ≤ b.get i := hpos i
      exact_mod_cast this
    have hnonneg : 0 ≤ (Nat.choose (b.length - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) := by positivity
    nlinarith
  linarith

theorem bernsteinEval_reverse (b : List ℤ) (t : ℝ) :
    bernsteinEval b.reverse t = bernsteinEval b (1 - t) := by
  unfold bernsteinEval
  simp only [List.length_reverse]
  let e : Fin b.length ≃ Fin b.length :=
    { toFun := fun i => ⟨b.length - 1 - i.val, by omega⟩
      invFun := fun i => ⟨b.length - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp (finCongr List.length_reverse.symm)]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  have hget : b.reverse.get (finCongr List.length_reverse.symm i) = b.get (e i) := by
    simp only [List.get_eq_getElem, List.getElem_reverse, finCongr_apply, Fin.val_cast, e,
      Equiv.coe_fn_mk]
  have hch : Nat.choose (b.length - 1) (e i).val = Nat.choose (b.length - 1) i.val := by
    simpa [e] using Nat.choose_symm (Nat.le_sub_one_of_lt i.isLt)
  rw [hget, hch]
  have hsub : b.length - 1 - (e i).val = i.val := by dsimp [e]; omega
  rw [hsub]
  have h11 : 1 - (1 - t) = t := by ring
  rw [h11]
  simp only [finCongr_apply, Fin.val_cast, e, Equiv.coe_fn_mk]
  ring

/-- One unnormalized de Casteljau addition row: `d_{r+1, i} = d_{r, i} + d_{r, i+1}`. -/
def dcStep : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | x :: y :: rest => (x + y) :: dcStep (y :: rest)

theorem dcStep_length (b : List ℤ) : (dcStep b).length = b.length - 1 := by
  induction b with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      simp only [dcStep, List.length_cons] at ih ⊢
      omega

theorem dcStep_getElem (b : List ℤ) (i : ℕ) (hi : i < (dcStep b).length) :
    (dcStep b)[i]'hi = b[i]'(by rw [dcStep_length] at hi; omega) +
      b[i + 1]'(by rw [dcStep_length] at hi; omega) := by
  induction b generalizing i with
  | nil => simp [dcStep] at hi
  | cons x rest ih =>
    cases rest with
    | nil => simp [dcStep] at hi
    | cons y rest' =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [dcStep, List.getElem_cons_succ]
        exact ih i' (by simpa [dcStep] using hi)

/-- Build the `2^n`-scaled left half Bernstein vector `[2^n d_{0,0}, 2^{n-1} d_{1,0}, …, d_{n,0}]`. -/
def dcLeftAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, x :: _ => [x]
  | k + 1, x :: rest => (2 ^ (k + 1) * x) :: dcLeftAux k (dcStep (x :: rest))

def dcLeft (b : List ℤ) : List ℤ := dcLeftAux (b.length - 1) b

def dcRight (b : List ℤ) : List ℤ := (dcLeft b.reverse).reverse

private theorem dcStep_iter_length (r : ℕ) (b : List ℤ) :
    (dcStep^[r] b).length = b.length - r := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, dcStep_length]
    omega

private theorem dcStep_iter_getElem (r : ℕ) (b : List ℤ) (i : ℕ) (hi : i + r < b.length) :
    (dcStep^[r] b)[i]'(by rw [dcStep_iter_length]; omega) =
      ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + j.val]'(by omega) := by
  induction r generalizing i with
  | zero =>
    simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    have hlen : i < (dcStep (dcStep^[r] b)).length := by
      rw [dcStep_length, dcStep_iter_length]; omega
    rw [dcStep_getElem _ i hlen]
    rw [ih i (by omega), ih (i + 1) (by omega)]
    have hsplit1 : ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + j.val]'(by omega) =
        b[i]'(by omega) + ∑ j : Fin r, (Nat.choose r (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega) := by
      rw [Fin.sum_univ_succ]
      simp
    have hsplit2 : ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + 1 + j.val]'(by omega) =
        (∑ j : Fin r, (Nat.choose r j.val : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        b[i + (r + 1)]'(by omega) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Fin.val_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        congr 2; omega
      · congr 1; omega
    have htarget : ∑ j : Fin (r + 2), (Nat.choose (r + 1) j.val : ℤ) * b[i + j.val]'(by omega) =
        b[i]'(by omega) +
        (∑ j : Fin r, (Nat.choose (r + 1) (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        b[i + (r + 1)]'(by omega) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
        Fin.val_succ, Fin.val_last, Nat.choose_self, Fin.val_castSucc]
      ring
    rw [hsplit1, hsplit2, htarget]
    have hcomb : (∑ j : Fin r, (Nat.choose r (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        (∑ j : Fin r, (Nat.choose r j.val : ℤ) * b[i + (j.val + 1)]'(by omega)) =
        ∑ j : Fin r, (Nat.choose (r + 1) (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    linarith

private theorem dcLeftAux_length (k : ℕ) (b : List ℤ) (hb : b.length = k + 1) :
    (dcLeftAux k b).length = k + 1 := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => simp at hb
    | cons x rest => simp [dcLeftAux]
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons x rest =>
      simp only [dcLeftAux, List.length_cons]
      rw [ih (dcStep (x :: rest)) (by rw [dcStep_length, hb]; omega)]

theorem dcLeft_length (b : List ℤ) : (dcLeft b).length = b.length := by
  cases b with
  | nil => rfl
  | cons x rest =>
    unfold dcLeft
    exact dcLeftAux_length rest.length (x :: rest) rfl

private theorem dcLeftAux_getElem (k : ℕ) (b : List ℤ) (hb : b.length = k + 1)
    (r : ℕ) (hr : r ≤ k) :
    (dcLeftAux k b)[r]'(by rw [dcLeftAux_length k b hb]; omega) =
      2 ^ (k - r) * (dcStep^[r] b)[0]'(by rw [dcStep_iter_length, hb]; omega) := by
  induction k generalizing b r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    cases b with
    | nil => simp at hb
    | cons x rest => simp [dcLeftAux]
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons x rest =>
      cases r with
      | zero =>
        simp [dcLeftAux]
      | succ r' =>
        simp only [dcLeftAux, List.getElem_cons_succ]
        rw [ih (dcStep (x :: rest)) (by rw [dcStep_length, hb]; omega) r' (by omega)]
        rw [show k + 1 - (r' + 1) = k - r' by omega]
        simp only [Function.iterate_succ_apply]

theorem dcLeft_getElem (b : List ℤ) (r : ℕ) (hr : r < b.length) :
    (dcLeft b)[r]'(by rw [dcLeft_length]; exact hr) =
      2 ^ (b.length - 1 - r) *
        ∑ i : Fin (r + 1), (Nat.choose r i.val : ℤ) * b[i.val]'(by omega) := by
  cases b with
  | nil => simp at hr
  | cons x rest =>
    simp only [dcLeft, List.length_cons, Nat.add_sub_cancel]
    have h1 := dcLeftAux_getElem rest.length (x :: rest) rfl r (by simp at hr; omega)
    rw [h1]
    have h2 := dcStep_iter_getElem r (x :: rest) 0 (by simp at hr ⊢; omega)
    rw [h2]
    simp only [zero_add, Nat.cast_ofNat]

/-- Fundamental de Casteljau left-half identity on `[0, 1]`. -/
theorem bernsteinEval_dcLeft (b : List ℤ) (s : ℝ) :
    bernsteinEval (dcLeft b) s = (2 : ℝ) ^ (b.length - 1) * bernsteinEval b (s / 2) := by
  cases b with
  | nil =>
    change bernsteinEval [] s = (2 : ℝ) ^ (0 - 1) * bernsteinEval [] (s / 2)
    unfold bernsteinEval
    simp only [List.length_nil]
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero, mul_zero]
  | cons x rest =>
    set L := x :: rest
    set n := L.length - 1
    have hL_len : L.length = n + 1 := rfl
    unfold bernsteinEval
    simp only [dcLeft_length, hL_len, Nat.add_sub_cancel]
    have hLHS : ∑ r : Fin (n + 1),
        (((dcLeft L).get (r.cast (dcLeft_length L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
          s ^ r.val * (1 - s) ^ (n - r.val)) =
        ∑ r ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (r + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
              (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r) := by
      have hrewrite : ∑ r : Fin (n + 1),
          (((dcLeft L).get (r.cast (dcLeft_length L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
            s ^ r.val * (1 - s) ^ (n - r.val)) =
          ∑ r : Fin (n + 1),
            (((dcLeft L).getD r.val 0 : ℝ) * (Nat.choose n r.val : ℝ) *
              s ^ r.val * (1 - s) ^ (n - r.val)) := by
        apply Finset.sum_congr rfl
        intro r _
        have hlt : r.val < (dcLeft L).length := by rw [dcLeft_length, hL_len]; exact r.isLt
        rw [getD_eq_getElem_of_lt _ _ hlt]
        rfl
      rw [hrewrite, Fin.sum_univ_eq_sum_range (fun r =>
        ((dcLeft L).getD r 0 : ℝ) * (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r))]
      apply Finset.sum_congr rfl
      intro r hr
      have hr_lt : r < L.length := by rw [hL_len]; exact Finset.mem_range.mp hr
      have hr_dc : r < (dcLeft L).length := by rw [dcLeft_length]; exact hr_lt
      rw [getD_eq_getElem_of_lt _ _ hr_dc, dcLeft_getElem L r hr_lt]
      simp only [hL_len, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_sum, Int.cast_natCast, Finset.mul_sum, Finset.sum_mul]
      have hinner : ∑ i : Fin (r + 1),
          ((2 : ℝ) ^ (n - r) * ((Nat.choose r i.val : ℝ) * (L[i.val]'(by omega) : ℝ))) *
            (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r) =
          ∑ i : Fin (r + 1),
            ((L.getD i.val 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i.val : ℝ) *
              (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi_L : i.val < L.length := by omega
        rw [getD_eq_getElem_of_lt _ _ hi_L]
        ring
      rw [hinner, Fin.sum_univ_eq_sum_range (fun i =>
        (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
          (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r))]
    -- Re-express RHS via binomial expansion of `(2 * (1 - s) + s)^(n - i)`
    have hRHS : (2 : ℝ) ^ n * ∑ i : Fin (n + 1),
        (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n - i + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) *
              (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) := by
      rw [Finset.mul_sum]
      have hrewrite : ∑ i : Fin (n + 1),
          (2 : ℝ) ^ n * ((L.get i : ℝ) * (Nat.choose n i.val : ℝ) *
            (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val)) =
          ∑ i : Fin (n + 1),
            (2 : ℝ) ^ n * ((L.getD i.val 0 : ℝ) * (Nat.choose n i.val : ℝ) *
              (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [getD_eq_getElem_of_lt _ _ (by rw [hL_len]; exact i.isLt)]
        rfl
      rw [hrewrite, Fin.sum_univ_eq_sum_range (fun i =>
        (2 : ℝ) ^ n * ((L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) *
          (s / 2) ^ i * (1 - s / 2) ^ (n - i)))]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow2 : (2 : ℝ) ^ n * ((s / 2) ^ i * (1 - s / 2) ^ (n - i)) =
          s ^ i * (s + 2 * (1 - s)) ^ (n - i) := by
        have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ i * (2 : ℝ) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        have hmul : (2 : ℝ) ^ (n - i) * (1 - s / 2) ^ (n - i) = (s + 2 * (1 - s)) ^ (n - i) := by
          rw [← mul_pow]; congr 1; ring
        have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
        calc (2 : ℝ) ^ n * ((s / 2) ^ i * (1 - s / 2) ^ (n - i))
            = ((2 : ℝ) ^ i * (s ^ i / (2 : ℝ) ^ i)) *
              ((2 : ℝ) ^ (n - i) * (1 - s / 2) ^ (n - i)) := by rw [h2n, div_pow]; ring
          _ = s ^ i * (s + 2 * (1 - s)) ^ (n - i) := by rw [hmul, mul_div_cancel₀ _ h2i]
      have hstep : (2 : ℝ) ^ n * ((L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) *
          (s / 2) ^ i * (1 - s / 2) ^ (n - i)) =
          (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (s ^ i * (s + 2 * (1 - s)) ^ (n - i)) := by
        rw [← hpow2]; ring
      rw [hstep, add_pow, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_le : m ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [mul_pow, pow_add, show n - i - m = n - (i + m) by omega]
      ring
    -- Both double sums equal the sum over `{(i, r) : i ≤ r ≤ n}` via `choose_mul`
    have hswap :
        ∑ r ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (r + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
              (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n - i + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) *
              (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) := by
      have hreidx : ∀ i ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n - i + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) *
              (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) =
          ∑ r ∈ Finset.Ico i (n + 1),
            (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
              (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r) := by
        intro i hi
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine Finset.sum_bij (fun m _ => i + m) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_Ico]
          have := Finset.mem_range.mp hm
          omega
        · intro m₁ _ m₂ _ h; omega
        · intro r hr
          rw [Finset.mem_Ico] at hr
          exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          have hm_lt := Finset.mem_range.mp hm
          have hch : Nat.choose n (i + m) * Nat.choose (i + m) i =
              Nat.choose n i * Nat.choose (n - i) m := by
            have h1 := Nat.choose_mul (n := n) (k := i + m) (s := i) (by omega)
            simpa only [Nat.add_sub_cancel_left] using h1
          have hchR : (Nat.choose n (i + m) : ℝ) * (Nat.choose (i + m) i : ℝ) =
              (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) := by exact_mod_cast hch
          calc (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) *
                (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m))
              = (L.getD i 0 : ℝ) * ((Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ)) *
                (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) := by ring
            _ = (L.getD i 0 : ℝ) * ((Nat.choose n (i + m) : ℝ) * (Nat.choose (i + m) i : ℝ)) *
                (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) := by rw [hchR]
            _ = _ := by ring
      rw [Finset.sum_congr rfl hreidx]
      let F : ℕ → ℕ → ℝ := fun r i =>
        (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
          (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r)
      have h1 : ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1), F r i =
          ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            if i ≤ r then F r i else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (n + 1)).filter (· ≤ r) = Finset.range (r + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      have h2 : ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico i (n + 1), F r i =
          ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            if i ≤ r then F r i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (n + 1)).filter (i ≤ ·) = Finset.Ico i (n + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt]
      change ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1), F r i =
        ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico i (n + 1), F r i
      rw [h1, h2, Finset.sum_comm]
    -- Connect LHS (with Fin (dcLeft L).length) to hLHS
    have hcast : ∑ i : Fin (dcLeft L).length,
        ((dcLeft L).get i : ℝ) * (Nat.choose n i.val : ℝ) * s ^ i.val * (1 - s) ^ (n - i.val) =
        ∑ r : Fin (n + 1),
          ((dcLeft L).get (r.cast (dcLeft_length L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
            s ^ r.val * (1 - s) ^ (n - r.val) := by
      refine (Equiv.sum_comp (finCongr (by rw [dcLeft_length, hL_len])) _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro r _
      rfl
    have hcastR : ∑ i : Fin L.length,
        (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) =
        ∑ i : Fin (n + 1),
          (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) :=
      rfl
    rw [hcast, hLHS, hswap, ← hRHS, hcastR]

theorem bernsteinEval_dcRight (b : List ℤ) (s : ℝ) :
    bernsteinEval (dcRight b) s = (2 : ℝ) ^ (b.length - 1) * bernsteinEval b ((1 + s) / 2) := by
  unfold dcRight
  rw [bernsteinEval_reverse, bernsteinEval_dcLeft, List.length_reverse, bernsteinEval_reverse]
  have h : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
  rw [h]

/-- Recursive adaptive de Casteljau positivity checker on `[0, 1]` (pure kernel `Bool`). -/
def bernsteinCheck : ℕ → List ℤ → Bool
  | _, [] => false
  | 0, b => b.all (0 < ·)
  | d + 1, b => b.all (0 < ·) || (bernsteinCheck d (dcLeft b) && bernsteinCheck d (dcRight b))

theorem bernsteinEval_pos_of_check (d : ℕ) :
    ∀ (b : List ℤ), bernsteinCheck d b = true →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < bernsteinEval b t := by
  induction d with
  | zero =>
    intro b hchk t ht0 ht1
    cases b with
    | nil => simp [bernsteinCheck] at hchk
    | cons x rest =>
      simp only [bernsteinCheck, List.all_eq_true, decide_eq_true_eq] at hchk
      exact bernsteinEval_pos_of_all_pos (x :: rest) (List.cons_ne_nil _ _)
        (fun i => hchk _ (List.get_mem _ _)) ht0 ht1
  | succ d ih =>
    intro b hchk t ht0 ht1
    cases b with
    | nil => simp [bernsteinCheck] at hchk
    | cons x rest =>
      simp only [bernsteinCheck, Bool.or_eq_true, Bool.and_eq_true] at hchk
      set L := x :: rest
      rcases hchk with hall | ⟨hL, hR⟩
      · simp only [List.all_eq_true, decide_eq_true_eq] at hall
        exact bernsteinEval_pos_of_all_pos L (List.cons_ne_nil _ _)
          (fun i => hall _ (List.get_mem _ _)) ht0 ht1
      · by_cases ht : t ≤ 1 / 2
        · have hpos := ih (dcLeft L) hL (2 * t) (by linarith) (by linarith)
          rw [bernsteinEval_dcLeft, show 2 * t / 2 = t by ring] at hpos
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (L.length - 1) := by positivity
          nlinarith
        · have hpos := ih (dcRight L) hR (2 * t - 1) (by linarith) (by linarith)
          rw [bernsteinEval_dcRight, show (1 + (2 * t - 1)) / 2 = t by ring] at hpos
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (L.length - 1) := by positivity
          nlinarith

end BernsteinEngine

/-! ### 2. Normalized Two-Saddle Sharp Threshold `1/6` & Three Normalizations -/

/-- Normalized two-saddle observable `F_w(x) = (1 - w) cos(2πx) + w cos(8πx)` (`w ∈ [0, 1]`). -/
noncomputable def twoSaddle (w x : ℝ) : ℝ :=
  (1 - w) * Real.cos (2 * Real.pi * x) + w * Real.cos (8 * Real.pi * x)

/-- Raw compact kernel observable `f_raw(x) = 2(cos(2πx) + (1/5) cos(8πx)) = (12/5) F_{1/6}(x)`. -/
noncomputable def twoSaddleRaw (x : ℝ) : ℝ :=
  2 * (Real.cos (2 * Real.pi * x) + (1 / 5 : ℝ) * Real.cos (8 * Real.pi * x))

/-- Uncentered direct sum `Θ_φ(x) = 1 + f_raw(x)`. -/
noncomputable def twoSaddleThetaPhi (x : ℝ) : ℝ :=
  1 + twoSaddleRaw x

theorem twoSaddleRaw_eq_scale (x : ℝ) :
    twoSaddleRaw x = (12 / 5 : ℝ) * twoSaddle (1 / 6) x := by
  unfold twoSaddleRaw twoSaddle
  ring

/-- Period-2 Cantor orbit `02̄ = {1/4, 3/4}`. -/
noncomputable def orbit02 : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Period-4 Cantor orbit `0022̄ = {1/10, 3/10, 9/10, 7/10}`. -/
noncomputable def orbit0022 : Fin 4 → ℝ := ![1 / 10, 3 / 10, 9 / 10, 7 / 10]

theorem cos_pi_div_five_add_cos_three_pi_div_five :
    Real.cos (Real.pi / 5) + Real.cos (3 * Real.pi / 5) = 1 / 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : 2 * Real.sin (Real.pi / 5) * (Real.cos (Real.pi / 5) + Real.cos (3 * Real.pi / 5)) =
      Real.sin (4 * Real.pi / 5) := by
    have ha : Real.sin (2 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
      have : 2 * Real.pi / 5 = Real.pi / 5 + Real.pi / 5 := by ring
      rw [this, Real.sin_add]; ring
    have hb : Real.sin (4 * Real.pi / 5) - Real.sin (2 * Real.pi / 5) =
        2 * Real.sin (Real.pi / 5) * Real.cos (3 * Real.pi / 5) := by
      have h4 : 4 * Real.pi / 5 = 3 * Real.pi / 5 + Real.pi / 5 := by ring
      have h2 : 2 * Real.pi / 5 = 3 * Real.pi / 5 - Real.pi / 5 := by ring
      rw [h4, h2, Real.sin_add, Real.sin_sub]; ring
    linarith
  have h2 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    have : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
    rw [this, Real.sin_pi_sub]
  nlinarith

theorem twoSaddle_orbit02_avg (w : ℝ) :
    (∑ i : Fin 2, twoSaddle w (orbit02 i)) / 2 = w := by
  simp only [Fin.sum_univ_two, orbit02, Matrix.cons_val_zero, Matrix.cons_val_one, twoSaddle]
  have h1 : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h2 : Real.cos (2 * Real.pi * (3 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have h3 : Real.cos (8 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 8 * Real.pi * (1 / 4 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi]
  have h4 : Real.cos (8 * Real.pi * (3 / 4 : ℝ)) = 1 := by
    rw [show 8 * Real.pi * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  rw [h1, h2, h3, h4]
  ring

theorem twoSaddle_orbit0022_avg (w : ℝ) :
    (∑ i : Fin 4, twoSaddle w (orbit0022 i)) / 4 = (1 - 2 * w) / 4 := by
  have hsum_exp : (∑ i : Fin 4, twoSaddle w (orbit0022 i)) =
      twoSaddle w (1 / 10) + twoSaddle w (3 / 10) + twoSaddle w (9 / 10) + twoSaddle w (7 / 10) := by
    simp [Fin.sum_univ_four, orbit0022]
  rw [hsum_exp]
  unfold twoSaddle
  have hc1 : 2 * Real.pi * (1 / 10 : ℝ) = Real.pi / 5 := by ring
  have hc2 : 2 * Real.pi * (3 / 10 : ℝ) = 3 * Real.pi / 5 := by ring
  have hc3 : Real.cos (2 * Real.pi * (9 / 10 : ℝ)) = Real.cos (Real.pi / 5) := by
    rw [show 2 * Real.pi * (9 / 10 : ℝ) = 2 * Real.pi - Real.pi / 5 by ring,
      Real.cos_two_pi_sub]
  have hc4 : Real.cos (2 * Real.pi * (7 / 10 : ℝ)) = Real.cos (3 * Real.pi / 5) := by
    rw [show 2 * Real.pi * (7 / 10 : ℝ) = 2 * Real.pi - 3 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub]
  have hd1 : Real.cos (8 * Real.pi * (1 / 10 : ℝ)) = -Real.cos (Real.pi / 5) := by
    rw [show 8 * Real.pi * (1 / 10 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have hd2 : Real.cos (8 * Real.pi * (3 / 10 : ℝ)) = -Real.cos (3 * Real.pi / 5) := by
    rw [show 8 * Real.pi * (3 / 10 : ℝ) = (Real.pi - 3 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_sub]
  have hd3 : Real.cos (8 * Real.pi * (9 / 10 : ℝ)) = -Real.cos (Real.pi / 5) := by
    rw [show 8 * Real.pi * (9 / 10 : ℝ) = (Real.pi / 5 + Real.pi) + ((3 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hd4 : Real.cos (8 * Real.pi * (7 / 10 : ℝ)) = -Real.cos (3 * Real.pi / 5) := by
    rw [show 8 * Real.pi * (7 / 10 : ℝ) = (3 * Real.pi / 5 + Real.pi) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  rw [hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4]
  have hfac : ((1 - w) * Real.cos (Real.pi / 5) + w * -Real.cos (Real.pi / 5) +
      ((1 - w) * Real.cos (3 * Real.pi / 5) + w * -Real.cos (3 * Real.pi / 5)) +
      ((1 - w) * Real.cos (Real.pi / 5) + w * -Real.cos (Real.pi / 5)) +
      ((1 - w) * Real.cos (3 * Real.pi / 5) + w * -Real.cos (3 * Real.pi / 5))) / 4 =
      (1 - 2 * w) * (Real.cos (Real.pi / 5) + Real.cos (3 * Real.pi / 5)) / 2 := by ring
  rw [hfac, cos_pi_div_five_add_cos_three_pi_div_five]
  ring

/-- Sharp upper bound `≤ 1/6` across all `w ∈ ℝ`, attained uniquely at `w = 1/6`. -/
theorem twoSaddle_upper_bound (w : ℝ) :
    min ((∑ i : Fin 2, twoSaddle w (orbit02 i)) / 2)
        ((∑ i : Fin 4, twoSaddle w (orbit0022 i)) / 4) ≤ 1 / 6 := by
  rw [twoSaddle_orbit02_avg, twoSaddle_orbit0022_avg]
  rcases le_or_gt w (1 / 6) with hw | hw
  · exact (min_le_left _ _).trans hw
  · exact (min_le_right _ _).trans (by linarith)

/-- Certified degree-6 Hermite coboundary `h(u)` on `[-1/2, 1]` for the `w = 1/6` two-saddle
threshold (`h(u) = (5/4)u + (21/4)u² + (61/20)u³ - (57/5)u⁴ - 14u⁵ + 21u⁶`). -/
noncomputable def twoSaddleCoboundaryH (u : ℝ) : ℝ :=
  (5 / 4 : ℝ) * u + (21 / 4 : ℝ) * u ^ 2 + (61 / 20 : ℝ) * u ^ 3 -
  (57 / 5 : ℝ) * u ^ 4 - 14 * u ^ 5 + 21 * u ^ 6

/-- Exact scaled degree-12 quotient `5 * A(u)` for `(5u + T₄(u) - 1 + h(T₃(u)) - h(u)) / (u² D(u)²)`. -/
def twoSaddleQuot5Poly : List ℤ :=
  [170, -1082, -142, 17687, 10136, -70352, -54392, 118720, 104720, -91840, -87360, 26880, 26880]

private def twoSaddleBern : List ℤ :=
  [24935680, 127339520, 375043200, 794416000, 1064123648, 144748800,
   -2519903360, -1753158400, 9812006400, -5549247872, 1505477120, -159075840, 39424000]

private theorem twoSaddleBern_eq :
    polyTrim (polyScale 385 (polyShiftScale twoSaddleQuot5Poly (-1) 2 2)) =
      polyTrim (bernsteinToPoly twoSaddleBern) := by
  decide

private theorem twoSaddleBern_check : bernsteinCheck 4 twoSaddleBern = true := by
  decide

/-- The Hermite quotient polynomial `5 * A(u)` is strictly positive on `[-1/2, 1]`. -/
theorem twoSaddleQuot5_pos {u : ℝ} (hu1 : -1 / 2 ≤ u) (hu2 : u ≤ 1) :
    0 < polyEval twoSaddleQuot5Poly u := by
  let t : ℝ := (2 * u + 1) / 3
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpos := bernsteinEval_pos_of_check 4 twoSaddleBern twoSaddleBern_check t ht0 ht1
  rw [← polyEval_bernsteinToPoly, ← polyEval_polyTrim, ← twoSaddleBern_eq, polyEval_polyTrim,
    polyEval_polyScale, polyEval_polyShiftScale twoSaddleQuot5Poly (-1) 2 2 (by norm_num)] at hpos
  have hu_eq : (((-1 : ℤ) : ℝ) + (((2 : ℤ) : ℝ) - ((-1 : ℤ) : ℝ)) * t) / ((2 : ℤ) : ℝ) = u := by
    dsimp [t]; push_cast; ring
  rw [hu_eq] at hpos
  have hscale : (0 : ℝ) < ((385 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) ^ (twoSaddleQuot5Poly.length - 1) := by
    norm_num [twoSaddleQuot5Poly]
  nlinarith

/-- Exact algebraic factorization of the two-saddle Hermite coboundary defect on `u = cos(2πx)`. -/
theorem twoSaddle_factorization (u : ℝ) :
    5 * u + (8 * u ^ 4 - 8 * u ^ 2 + 1) - 1 + twoSaddleCoboundaryH (4 * u ^ 3 - 3 * u) - twoSaddleCoboundaryH u =
      u ^ 2 * (4 * u ^ 2 - 2 * u - 1) ^ 2 * (polyEval twoSaddleQuot5Poly u / 5) := by
  unfold twoSaddleCoboundaryH twoSaddleQuot5Poly polyEval
  norm_num
  ring

/-- Sharp coboundary lower bound `1/6` for `F_{1/6}(x)` on the middle-thirds complement
`cos(2πx) ∈ [-1/2, 1]`. -/
theorem twoSaddle_coboundary_ge {x : ℝ} (hx : -1 / 2 ≤ Real.cos (2 * Real.pi * x)) :
    (1 / 6 : ℝ) ≤ twoSaddle (1 / 6) x +
      (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 * x))) - twoSaddleCoboundaryH (Real.cos (2 * Real.pi * x))) / 6 := by
  set u := Real.cos (2 * Real.pi * x)
  have hu2 : u ≤ 1 := Real.cos_le_one _
  have hcos3 : Real.cos (2 * Real.pi * (3 * x)) = 4 * u ^ 3 - 3 * u := by
    have h := polyEval_chebPoly 3 (2 * Real.pi * x)
    have hmul : (3 : ℕ) * (2 * Real.pi * x) = 2 * Real.pi * (3 * x) := by push_cast; ring
    rw [hmul] at h
    rw [← h]
    norm_num [chebPoly, chebPolyAux, polySub, polyMul, polyAdd, polyNeg, polyScale, polyEval, u]
    ring
  have hcos4 : Real.cos (8 * Real.pi * x) = 8 * u ^ 4 - 8 * u ^ 2 + 1 := by
    have h := polyEval_chebPoly 4 (2 * Real.pi * x)
    have hmul : (4 : ℕ) * (2 * Real.pi * x) = 8 * Real.pi * x := by push_cast; ring
    rw [hmul] at h
    rw [← h]
    norm_num [chebPoly, chebPolyAux, polySub, polyMul, polyAdd, polyNeg, polyScale, polyEval, u]
    ring
  have hfac := twoSaddle_factorization u
  have hqpos := twoSaddleQuot5_pos hx hu2
  have hnonneg : 0 ≤ u ^ 2 * (4 * u ^ 2 - 2 * u - 1) ^ 2 * (polyEval twoSaddleQuot5Poly u / 5) := by
    positivity
  unfold twoSaddle
  rw [hcos3, hcos4]
  change (1 / 6 : ℝ) ≤ (1 - 1 / 6) * u + (1 / 6) * (8 * u ^ 4 - 8 * u ^ 2 + 1) +
    (twoSaddleCoboundaryH (4 * u ^ 3 - 3 * u) - twoSaddleCoboundaryH u) / 6
  linarith

/-- Raw compact kernel threshold `2/5` (matching `φ(0) = φ(π) = 1, φ(2π) = 1/5`). -/
theorem twoSaddleRaw_coboundary_ge {x : ℝ} (hx : -1 / 2 ≤ Real.cos (2 * Real.pi * x)) :
    (2 / 5 : ℝ) ≤ twoSaddleRaw x +
      (2 / 5 : ℝ) * (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 * x))) -
        twoSaddleCoboundaryH (Real.cos (2 * Real.pi * x))) := by
  have h := twoSaddle_coboundary_ge hx
  rw [twoSaddleRaw_eq_scale]
  linarith

/-- Uncentered `Θ_φ` direct-sum threshold `7/5 = 1 + 2/5`. -/
theorem twoSaddleThetaPhi_coboundary_ge {x : ℝ} (hx : -1 / 2 ≤ Real.cos (2 * Real.pi * x)) :
    (7 / 5 : ℝ) ≤ twoSaddleThetaPhi x +
      (2 / 5 : ℝ) * (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 * x))) -
        twoSaddleCoboundaryH (Real.cos (2 * Real.pi * x))) := by
  have h := twoSaddleRaw_coboundary_ge hx
  unfold twoSaddleThetaPhi
  linarith

/-- Birkhoff-sum corollary for any orbit segment avoiding ternary digit `1`. -/
theorem twoSaddle_birkhoff_ge (x : ℝ) (N : ℕ)
    (havoid : ∀ n < N, -1 / 2 ≤ Real.cos (2 * Real.pi * (3 ^ n * x))) :
    (N : ℝ) / 6 - (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ N * x))) -
      twoSaddleCoboundaryH (Real.cos (2 * Real.pi * x))) / 6 ≤
      ∑ n ∈ Finset.range N, twoSaddle (1 / 6) (3 ^ n * x) := by
  have hsum : ∑ n ∈ Finset.range N, (1 / 6 : ℝ) ≤
      ∑ n ∈ Finset.range N, (twoSaddle (1 / 6) (3 ^ n * x) +
        (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ (n + 1) * x))) -
          twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ n * x)))) / 6) := by
    apply Finset.sum_le_sum
    intro n hn
    have h1 := twoSaddle_coboundary_ge (havoid n (Finset.mem_range.mp hn))
    have hpow : 3 * (3 ^ n * x) = 3 ^ (n + 1) * x := by rw [pow_succ']; ring
    rw [hpow] at h1
    exact h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have htel : ∑ n ∈ Finset.range N,
      (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ (n + 1) * x))) -
        twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ n * x)))) / 6 =
      (twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ N * x))) -
        twoSaddleCoboundaryH (Real.cos (2 * Real.pi * x))) / 6 := by
    rw [← Finset.sum_div, Finset.sum_range_sub (fun n => twoSaddleCoboundaryH (Real.cos (2 * Real.pi * (3 ^ n * x))))]
    simp
  rw [htel] at hsum
  linarith

/-! ### 3. Certified Three-Saddle `{1, 2, 5}` Kernel Beating `1/6` (`≥ 179/1000 > 0.178 > 1/6`) -/

/-- Wiener-normalized three-saddle observable `(77/100) cos(2πx) + (19/100) cos(8πx) -
(4/100) cos(50πx)` (exact `ℓ¹` norm `|77/100| + |19/100| + |-4/100| = 1`). -/
noncomputable def threeSaddle (x : ℝ) : ℝ :=
  (77 / 100 : ℝ) * Real.cos (2 * Real.pi * x) +
  (19 / 100 : ℝ) * Real.cos (8 * Real.pi * x) -
  (4 / 100 : ℝ) * Real.cos (50 * Real.pi * x)

/-- Integer tenths of the degree-10 Chebyshev coboundary `1000 · h₃(u) = ∑_{j=1}^{10} c_j T_j(u)`
(so `h₃(u) = (1/1000) ∑ c_j T_j(u)` corresponds to `(1/100)` times the scaled `100 F_{1,2,5}`). -/
private def threeSaddleChebCoeffs : List ℤ :=
  [127, 219, 63, -19, 65, 33, -12, 47, -43, 1]

/-- Integer polynomial `1000 · h₃(u)` in `ℤ[u]`. -/
def threeSaddleH1000Poly : List ℤ :=
  (List.finRange threeSaddleChebCoeffs.length).foldl (fun acc i =>
    polyAdd acc (polyScale (threeSaddleChebCoeffs.get i) (chebPoly (i.val + 1)))) []

/-- Certified degree-10 Chebyshev coboundary `h₃(u)` for the `{1, 2, 5}` kernel. -/
noncomputable def threeSaddleH (u : ℝ) : ℝ :=
  polyEval threeSaddleH1000Poly u / 1000

/-- Exact integer polynomial `1000 · (F_{1,2,5}(u) + h₃(T₃(u)) - h₃(u) - 179/1000)`. -/
private def threeSaddleDefectPoly : List ℤ :=
  let v := chebPoly 3
  let f1000 := polySub (polyAdd (polyScale 770 (chebPoly 1)) (polyScale 190 (chebPoly 4)))
    (polyScale 40 (chebPoly 25))
  let cob := polySub (polyComp threeSaddleH1000Poly v) threeSaddleH1000Poly
  polySub (polyAdd f1000 cob) [179]

private def threeSaddleBern : List ℤ :=
  [17366950523751628800, 507114955293547560960, 125820562242766110720,
   -417630245569010073600, -74053361445120245760, 652560369054646272000,
   -590723232541792272384, -2512131120742489128960, 3535911727499071979520,
   14030061620310621290496, -9233899076537076940800, -62235827181415915585536,
   17438759942601603809280, 233346609537173824733184, -49386498829279071043584,
   -738808288753474464645120, 272518066609772184993792, 1866488555552799146901504,
   -923271018997810766807040, -5945419395527844625907712, 11971704703354184411381760,
   -8730943632327298793865216, -1477823962517367372644352, 9070671829645918275108864,
   -9451965756704366801190912, 5734216765825355454873600, -2283645634368248626544640,
   587150050583670549381120, -84070892271957505474560, 3207675761736925839360,
   4289636779366652313600]

set_option maxRecDepth 4096 in
private theorem threeSaddleBern_eq :
    polyTrim (polyScale 5391411025 (polyShiftScale (polyTrim threeSaddleDefectPoly) (-1) 2 2)) =
      polyTrim (bernsteinToPoly threeSaddleBern) := by
  decide

set_option maxRecDepth 4096 in
private theorem threeSaddleBern_check : bernsteinCheck 7 threeSaddleBern = true := by
  decide

set_option maxRecDepth 4096 in
/-- Certified three-saddle `{1, 2, 5}` coboundary inequality: achieves `≥ 179/1000 > 0.178 > 1/6`
uniformly on the middle-thirds Cantor complement `cos(2πx) ∈ [-1/2, 1]`. -/
theorem threeSaddle_coboundary_ge {x : ℝ} (hx : -1 / 2 ≤ Real.cos (2 * Real.pi * x)) :
    (179 / 1000 : ℝ) ≤ threeSaddle x +
      threeSaddleH (Real.cos (2 * Real.pi * (3 * x))) -
      threeSaddleH (Real.cos (2 * Real.pi * x)) := by
  set u := Real.cos (2 * Real.pi * x)
  have hu2 : u ≤ 1 := Real.cos_le_one _
  let t : ℝ := (2 * u + 1) / 3
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpos := bernsteinEval_pos_of_check 7 threeSaddleBern threeSaddleBern_check t ht0 ht1
  rw [← polyEval_bernsteinToPoly, ← polyEval_polyTrim, ← threeSaddleBern_eq, polyEval_polyTrim,
    polyEval_polyScale,
    polyEval_polyShiftScale (polyTrim threeSaddleDefectPoly) (-1) 2 2 (by norm_num)] at hpos
  have hu_eq : (((-1 : ℤ) : ℝ) + (((2 : ℤ) : ℝ) - ((-1 : ℤ) : ℝ)) * t) / ((2 : ℤ) : ℝ) = u := by
    dsimp [t]; push_cast; ring
  rw [hu_eq, polyEval_polyTrim] at hpos
  have hscale : (0 : ℝ) <
      ((5391411025 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) ^ ((polyTrim threeSaddleDefectPoly).length - 1) := by
    positivity
  have hdef_pos : 0 < polyEval threeSaddleDefectPoly u := by nlinarith
  have heval : polyEval threeSaddleDefectPoly u =
      1000 * (threeSaddle x + threeSaddleH (Real.cos (2 * Real.pi * (3 * x))) -
        threeSaddleH (Real.cos (2 * Real.pi * x)) - 179 / 1000) := by
    unfold threeSaddleDefectPoly threeSaddle threeSaddleH
    simp only [polyEval_polySub, polyEval_polyAdd, polyEval_polyScale, polyEval_polyComp,
      polyEval_cons, polyEval_nil, mul_zero, add_zero]
    have h1 := polyEval_chebPoly 1 (2 * Real.pi * x)
    have h3 := polyEval_chebPoly 3 (2 * Real.pi * x)
    have h4 := polyEval_chebPoly 4 (2 * Real.pi * x)
    have h25 := polyEval_chebPoly 25 (2 * Real.pi * x)
    rw [show (1 : ℕ) * (2 * Real.pi * x) = 2 * Real.pi * x by push_cast; ring] at h1
    rw [show (3 : ℕ) * (2 * Real.pi * x) = 2 * Real.pi * (3 * x) by push_cast; ring] at h3
    rw [show (4 : ℕ) * (2 * Real.pi * x) = 8 * Real.pi * x by push_cast; ring] at h4
    rw [show (25 : ℕ) * (2 * Real.pi * x) = 50 * Real.pi * x by push_cast; ring] at h25
    change _ = _
    rw [h1, h3, h4, h25]
    push_cast
    ring
  rw [heval] at hdef_pos
  linarith

theorem threeSaddle_beats_one_sixth :
    (1 / 6 : ℝ) < 178 / 1000 ∧ (178 / 1000 : ℝ) < 179 / 1000 := by
  norm_num

/-! ### 4. Four-Norm Classification: `ℓ¹` Cantor Fourier Ceiling -/

section CantorFourierCeiling

/-- Elementary Taylor bounds for `sin` and `cos` on `[0, ∞)` (proved via MVT). -/
private theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      linarith
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt f (-Real.sin t + t) t := by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
          ring
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      linarith [Real.sin_le ht0]
  have := hmono Set.self_mem_Ici hy hy
  rw [hf0] at this; dsimp [f] at this
  linarith

private theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t _
      have hd : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1
          ring
        exact h1.sub h2
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos t]
  have := hmono Set.self_mem_Ici hx hx
  rw [hf0] at this; dsimp [f] at this
  linarith

private theorem cos_le_one_sub_sq_add_fourth (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ y ≥ 0, 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      linarith
  intro y hy
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24) using 1
          ring
        convert h1.sub (Real.hasDerivAt_cos t) using 1
        ring
      rw [hd.deriv]
      linarith [sub_cube_div_six_le_sin ht0]
  have := hmono Set.self_mem_Ici hy hy
  rw [hf0] at this; dsimp [f] at this
  linarith

private theorem sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t _
      have hd : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
            (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
          convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120) using 1
          ring
        exact h1.sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [cos_le_one_sub_sq_add_fourth t]
  have := hmono Set.self_mem_Ici hx hx
  rw [hf0] at this; dsimp [f] at this
  linarith

private theorem one_sub_sq_add_fourth_sub_sixth_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices h : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      linarith
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
            (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
          convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1
          ring
        convert (Real.hasDerivAt_cos t).sub h1 using 1
        ring
      rw [hd.deriv]
      linarith [sin_le_sub_cube_add_fifth ht0]
  have := hmono Set.self_mem_Ici hy hy
  rw [hf0] at this; dsimp [f] at this
  linarith

private theorem cos_ge_of_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    1 - hi ^ 2 / 2 + lo ^ 4 / 24 - hi ^ 6 / 720 ≤ Real.cos x := by
  have hx0 : 0 ≤ x := hlo.trans h1
  have hsq : x ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hx0 h2 2
  have h4 : lo ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hlo h1 4
  have h6 : x ^ 6 ≤ hi ^ 6 := pow_le_pow_left₀ hx0 h2 6
  linarith [one_sub_sq_add_fourth_sub_sixth_le_cos x]

private theorem cos_le_of_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    Real.cos x ≤ 1 - lo ^ 2 / 2 + hi ^ 4 / 24 := by
  have hx0 : 0 ≤ x := hlo.trans h1
  have hsq : lo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hlo h1 2
  have h4 : x ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hx0 h2 4
  linarith [cos_le_one_sub_sq_add_fourth x]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hga := hfg a (Finset.mem_insert_self _ _)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs (hfa.trans hga)

private theorem prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg s f (fun _ => 1) hf hf1

private theorem tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Periodic Cantor point of period dividing `M ≥ 1` corresponding to digits `w : Fin M → Bool`
in `{0, 2}`. -/
noncomputable def cantorPerPoint (M : ℕ) (w : Fin M → Bool) : ℝ :=
  (∑ j : Fin M, (if w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val) / ((3 : ℝ) ^ M - 1)

/-- Uniform `T₃`-invariant probability average over all `2^M` periodic Cantor points of length `M`. -/
noncomputable def cantorPerAvg (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ w : Fin M → Bool, f (cantorPerPoint M w)) / (2 : ℝ) ^ M

/-- Cyclic digit rotation `rot w j = w ((j + M - 1) % M)` witnessing `3 x_M(w) ≡ x_M(rot w) (mod 1)`. -/
def cantorRot (M : ℕ) (hM : 0 < M) (w : Fin M → Bool) : Fin M → Bool :=
  fun j => w ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM⟩

private theorem cantorRot_bijective (M : ℕ) (hM : 0 < M) :
    Function.Bijective (cantorRot M hM) := by
  let inv : (Fin M → Bool) → (Fin M → Bool) :=
    fun w j => w ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro w
    funext j
    simp only [inv, cantorRot]
    congr 1
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases hlast : j.val + 1 = M
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      omega
    · have h1 : (j.val + 1) % M = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show j.val + 1 + M - 1 = j.val + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
  · intro w
    funext j
    simp only [inv, cantorRot]
    congr 1
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        show M - 1 + 1 = M by omega, Nat.mod_self]
    · have h1 : (j.val + M - 1) % M = j.val - 1 := by
        rw [show j.val + M - 1 = (j.val - 1) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

theorem cantorPerPoint_mul_three (M : ℕ) (hM : 0 < M) (w : Fin M → Bool) :
    3 * cantorPerPoint M w =
      cantorPerPoint M (cantorRot M hM w) + (if w ⟨M - 1, by omega⟩ then (2 : ℝ) else 0) := by
  unfold cantorPerPoint
  have hden : (3 : ℝ) ^ M - 1 ≠ 0 := by
    have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
    linarith
  field_simp [hden]
  rw [Finset.mul_sum]
  -- Split `j = M - 1` from `j < M - 1` on LHS, and `j = 0` from `j > 0` on RHS
  have htop : (⟨M - 1, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  have hbot : (⟨0, hM⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ htop, ← Finset.add_sum_erase _ _ hbot]
  have hrot0 : cantorRot M hM w ⟨0, hM⟩ = w ⟨M - 1, by omega⟩ := by
    simp only [cantorRot, zero_add]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (show M - 1 < M by omega)]
  have hrest :
      ∑ j ∈ Finset.univ.erase ⟨M - 1, by omega⟩,
        3 * ((if w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val) =
      ∑ j ∈ Finset.univ.erase ⟨0, hM⟩,
        (if cantorRot M hM w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val := by
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        have hne : j ≠ ⟨M - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have : j.val ≠ M - 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase]
      exact ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj
      have hne : j ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j hj
      have hne : j ≠ ⟨M - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
      have hlt : j.val < M - 1 := by
        have : j.val ≠ M - 1 := fun h => hne (Fin.ext h); omega
      have hrot : cantorRot M hM w ⟨j.val + 1, by omega⟩ = w j := by
        simp only [cantorRot]
        congr 1; apply Fin.ext
        dsimp only
        rw [show j.val + 1 + M - 1 = j.val + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      rw [hrot, pow_succ']
      ring
  rw [hrest, hrot0, pow_zero, mul_one]
  have hpowM : 3 * (3 : ℝ) ^ (M - 1) = (3 : ℝ) ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  set d := if w ⟨M - 1, by omega⟩ then (2 : ℝ) else 0
  calc 3 * (d * (3 : ℝ) ^ (M - 1)) +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩,
          (if cantorRot M hM w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val
      = d * (3 * (3 : ℝ) ^ (M - 1)) +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩,
          (if cantorRot M hM w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val := by ring
    _ = d * (3 : ℝ) ^ M +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩,
          (if cantorRot M hM w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val := by rw [hpowM]
    _ = _ := by ring

theorem cantorPerPoint_mem_Icc (M : ℕ) (hM : 0 < M) (w : Fin M → Bool) :
    0 ≤ cantorPerPoint M w ∧ cantorPerPoint M w ≤ 1 := by
  unfold cantorPerPoint
  have hden_pos : (0 : ℝ) < (3 : ℝ) ^ M - 1 := by
    have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
    linarith
  constructor
  · apply div_nonneg _ hden_pos.le
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity
  · rw [div_le_one hden_pos]
    calc ∑ j : Fin M, (if w j then (2 : ℝ) else 0) * (3 : ℝ) ^ j.val
        ≤ ∑ j : Fin M, 2 * (3 : ℝ) ^ j.val := by
          apply Finset.sum_le_sum; intro j _
          have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ j.val := by positivity
          split_ifs <;> linarith
      _ = 2 * ∑ j ∈ Finset.range M, (3 : ℝ) ^ j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ = (3 : ℝ) ^ M - 1 := by
          rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
          ring

/-- Every periodic Cantor point avoids `(1/3, 2/3)`, hence satisfies `cos(2π x) ≥ -1/2`. -/
theorem cantorPerPoint_cos_ge (M : ℕ) (hM : 0 < M) (w : Fin M → Bool) :
    -1 / 2 ≤ Real.cos (2 * Real.pi * cantorPerPoint M w) := by
  have hmul := cantorPerPoint_mul_three M hM w
  have hmem := cantorPerPoint_mem_Icc M hM (cantorRot M hM w)
  by_cases htop : w ⟨M - 1, by omega⟩ = true
  · simp only [htop, ↓reduceIte] at hmul
    have hx_ge : 2 / 3 ≤ cantorPerPoint M w := by linarith
    have hx_le : cantorPerPoint M w ≤ 1 := (cantorPerPoint_mem_Icc M hM w).2
    have hθ1 : 4 * Real.pi / 3 ≤ 2 * Real.pi * cantorPerPoint M w := by
      nlinarith [Real.pi_pos]
    have hθ2 : 2 * Real.pi * cantorPerPoint M w ≤ 2 * Real.pi := by
      nlinarith [Real.pi_pos]
    have hcos_eq : Real.cos (2 * Real.pi * cantorPerPoint M w) =
        Real.cos (2 * Real.pi - 2 * Real.pi * cantorPerPoint M w) :=
      (Real.cos_two_pi_sub _).symm
    rw [hcos_eq]
    have hle : Real.cos (2 * Real.pi / 3) ≤
        Real.cos (2 * Real.pi - 2 * Real.pi * cantorPerPoint M w) :=
      Real.antitoneOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    linarith
  · simp only [htop, Bool.false_eq_true, ↓reduceIte, add_zero] at hmul
    have hx_le : cantorPerPoint M w ≤ 1 / 3 := by linarith
    have hx_ge : 0 ≤ cantorPerPoint M w := (cantorPerPoint_mem_Icc M hM w).1
    have hle : Real.cos (2 * Real.pi / 3) ≤ Real.cos (2 * Real.pi * cantorPerPoint M w) :=
      Real.antitoneOn_cos ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
    have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    linarith

/-- `cantorPerAvg M` is `T₃`-invariant on every 1-periodic function `f`. -/
theorem cantorPerAvg_shift_invariant (M : ℕ) (hM : 0 < M) {f : ℝ → ℝ}
    (hper : ∀ x, f (x + 1) = f x) :
    cantorPerAvg M (fun x => f (3 * x)) = cantorPerAvg M f := by
  unfold cantorPerAvg
  congr 1
  have hper2 : ∀ x, f (x + 2) = f x := fun x => by
    rw [show x + 2 = (x + 1) + 1 by ring, hper, hper]
  have hstep : ∀ w : Fin M → Bool, f (3 * cantorPerPoint M w) = f (cantorPerPoint M (cantorRot M hM w)) := by
    intro w
    rw [cantorPerPoint_mul_three M hM w]
    split_ifs
    · exact hper2 _
    · simp
  simp_rw [hstep]
  exact Fintype.sum_bijective (cantorRot M hM) (cantorRot_bijective M hM) _ _ (fun _ => rfl)

theorem cantorPerAvg_coboundary_zero (M : ℕ) (hM : 0 < M) {h : ℝ → ℝ}
    (hper : ∀ x, h (x + 1) = h x) :
    cantorPerAvg M (fun x => h (3 * x) - h x) = 0 := by
  have hlin : cantorPerAvg M (fun x => h (3 * x) - h x) =
      cantorPerAvg M (fun x => h (3 * x)) - cantorPerAvg M h := by
    unfold cantorPerAvg
    rw [Finset.sum_sub_distrib, sub_div]
  rw [hlin, cantorPerAvg_shift_invariant M hM hper, sub_self]

/-- Exact finite-product formula for the periodic Cantor cosine average at frequency `N`. -/
theorem cantorPerAvg_cos_abs_le (M : ℕ) (_hM : 0 < M) (N : ℕ) :
    |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * N * x))| ≤
      ∏ j : Fin M, |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| := by
  -- Express as `Re` of the complex exponential product
  have hcexp : (cantorPerAvg M (fun x => Real.cos (2 * Real.pi * N * x)) : ℂ).re =
      ((∑ w : Fin M → Bool, Complex.exp (2 * Real.pi * N * cantorPerPoint M w * Complex.I)) /
        (2 : ℂ) ^ M).re := by
    simp only [Complex.ofReal_re, cantorPerAvg]
    rw [show (2 : ℂ) ^ M = (((2 : ℝ) ^ M : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    have : (2 * Real.pi * N * cantorPerPoint M w * Complex.I : ℂ) =
        ((2 * Real.pi * N * cantorPerPoint M w : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have habs_le : |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * N * x))| ≤
      ‖(∑ w : Fin M → Bool, Complex.exp (2 * Real.pi * N * cantorPerPoint M w * Complex.I)) /
        (2 : ℂ) ^ M‖ := by
    have h1 := Complex.abs_re_le_norm
      ((∑ w : Fin M → Bool, Complex.exp (2 * Real.pi * N * cantorPerPoint M w * Complex.I)) /
        (2 : ℂ) ^ M)
    rw [← hcexp, Complex.ofReal_re] at h1
    exact h1
  -- Factor the sum over `w : Fin M → Bool` as a product over `j : Fin M`
  have hprod :
      (∑ w : Fin M → Bool, Complex.exp (2 * Real.pi * N * cantorPerPoint M w * Complex.I)) /
        (2 : ℂ) ^ M =
      ∏ j : Fin M,
        ((1 + Complex.exp (2 * Real.pi * N * (2 * (3 : ℂ) ^ j.val) / ((3 : ℂ) ^ M - 1) * Complex.I)) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have h1 : ∏ j : Fin M,
        (1 + Complex.exp (2 * Real.pi * N * (2 * (3 : ℂ) ^ j.val) / ((3 : ℂ) ^ M - 1) * Complex.I)) =
        ∏ j : Fin M, ∑ b : Bool,
          Complex.exp (2 * Real.pi * N * ((if b then (2 : ℂ) else 0) * (3 : ℂ) ^ j.val) /
            ((3 : ℂ) ^ M - 1) * Complex.I) := by
      apply Finset.prod_congr rfl
      intro j _
      simp [add_comm]
    rw [h1, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Complex.exp_sum]
    congr 1
    unfold cantorPerPoint
    push_cast
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> (push_cast; ring)
  rw [hprod, norm_prod] at habs_le
  refine habs_le.trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
  -- `‖(1 + exp(2 θ i)) / 2‖ = |cos θ|`
  set θ : ℝ := 2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1)
  have harg : (2 * Real.pi * (N : ℂ) * (2 * (3 : ℂ) ^ j.val) / ((3 : ℂ) ^ M - 1) * Complex.I) =
      ((2 * θ : ℝ) : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg]
  have hhalf : (1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) / 2 =
      Complex.exp ((θ : ℂ) * Complex.I) * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos]
    unfold Complex.cos
    rw [show ((2 * θ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination -hinv / 2
  rw [hhalf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Partial product of the base-3 Bernoulli Cantor Fourier transform modulus. -/
noncomputable def cantorFourierPartial (N K : ℕ) : ℝ :=
  ∏ j ∈ Finset.range K, |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))|

/-- Exact modulus `|μ̂_Cantor(N)| = ∏_{j=1}^∞ |cos(2πN / 3^j)|` of the Cantor Fourier transform. -/
noncomputable def cantorFourierMod (N : ℕ) : ℝ :=
  ⨅ K : ℕ, cantorFourierPartial N K

theorem cantorFourierPartial_antitone (N : ℕ) : Antitone (cantorFourierPartial N) := by
  refine antitone_nat_of_succ_le fun K => ?_
  unfold cantorFourierPartial
  rw [Finset.prod_range_succ]
  have hnn : 0 ≤ ∏ j ∈ Finset.range K, |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hle1 : |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (K + 1))| ≤ 1 := Real.abs_cos_le_one _
  nlinarith

theorem cantorFourierPartial_nonneg (N K : ℕ) : 0 ≤ cantorFourierPartial N K :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

theorem cantorFourierMod_le_partial (N K : ℕ) :
    cantorFourierMod N ≤ cantorFourierPartial N K :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact cantorFourierPartial_nonneg N k⟩ K

theorem cantorFourierMod_nonneg (N : ℕ) : 0 ≤ cantorFourierMod N :=
  le_ciInf fun K => cantorFourierPartial_nonneg N K

theorem cantorFourierMod_mul_three (N : ℕ) :
    cantorFourierMod (3 * N) = cantorFourierMod N := by
  unfold cantorFourierMod
  have hshift : ∀ K : ℕ, cantorFourierPartial (3 * N) (K + 1) = cantorFourierPartial N K := by
    intro K
    unfold cantorFourierPartial
    rw [Finset.prod_range_succ']
    have h0 : |Real.cos (2 * Real.pi * ((3 * N : ℕ) : ℝ) / (3 : ℝ) ^ (0 + 1))| = 1 := by
      have : 2 * Real.pi * ((3 * N : ℕ) : ℝ) / (3 : ℝ) ^ (0 + 1) = (N : ℕ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.cos_nat_mul_two_pi, abs_one]
    rw [h0, mul_one]
    apply Finset.prod_congr rfl
    intro j _
    congr 2
    rw [pow_succ']
    push_cast
    ring
  apply le_antisymm
  · apply le_ciInf; intro K
    rw [← hshift K]
    exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact cantorFourierPartial_nonneg _ k⟩ (K + 1)
  · apply le_ciInf; intro K
    cases K with
    | zero =>
      calc ⨅ k, cantorFourierPartial N k ≤ cantorFourierPartial N 0 :=
            ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact cantorFourierPartial_nonneg _ k⟩ 0
        _ = 1 := by simp [cantorFourierPartial]
        _ = cantorFourierPartial (3 * N) 0 := by simp [cantorFourierPartial]
    | succ K' =>
      rw [hshift K']
      exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact cantorFourierPartial_nonneg _ k⟩ K'

/-- Elementary Weierstrass product lower bound `1 - ∑ a_j ≤ ∏ (1 - a_j)` for `0 ≤ a_j ≤ 1`. -/
private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self _ _)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self _ _)
    have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi =>
      h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Explicit numerical lower bound `0.3713 < |μ̂_Cantor(1)|`. -/
theorem cantorFourierMod_one_gt : (3713 / 10000 : ℝ) < cantorFourierMod 1 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  -- Lower bounds on `|cos(2π/3^j)|` for `j = 1, 2, 3, 4`
  have hc1 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 1)| = 1 / 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 1 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hc2 : (0.7660 : ℝ) < |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| := by
    set x := 2 * Real.pi / 9
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 2 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq]
    have h1 := cos_ge_of_bounds (x := x) (lo := 0.6981) (hi := 0.69814) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    have hcos_gt : (0.7660 : ℝ) < Real.cos x := by norm_num at h1; linarith
    exact lt_of_lt_of_le hcos_gt (le_abs_self _)
  have hc3 : (0.9730 : ℝ) < |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| := by
    set x := 2 * Real.pi / 27
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 3 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq]
    have h1 := cos_ge_of_bounds (x := x) (lo := 0.2327) (hi := 0.23272) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    have hcos_gt : (0.9730 : ℝ) < Real.cos x := by norm_num at h1; linarith
    exact lt_of_lt_of_le hcos_gt (le_abs_self _)
  have hc4 : (0.9969 : ℝ) < |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| := by
    set x := 2 * Real.pi / 81
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 4 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq]
    have h1 := one_sub_sq_div_two_le_cos x
    have hx_hi : x < (0.0776 : ℝ) := by dsimp [x]; linarith
    have hx_lo : (0 : ℝ) < x := by dsimp [x]; linarith
    have hcos_gt : (0.9969 : ℝ) < Real.cos x := by nlinarith
    exact lt_of_lt_of_le hcos_gt (le_abs_self _)
  -- Tail bound for `j ≥ 4`: `∏_{j=4}^{K-1} |cos(2π/3^{j+1})| ≥ 0.9996`
  have htail : ∀ K ≥ 4, (0.9996 : ℝ) ≤
      ∏ j ∈ Finset.Ico 4 K, |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ (j + 1))| := by
    intro K hK
    let a : ℕ → ℝ := fun j => (2 * Real.pi / (3 : ℝ) ^ (j + 1)) ^ 2 / 2
    have hle_prod : ∏ j ∈ Finset.Ico 4 K, (1 - a j) ≤
        ∏ j ∈ Finset.Ico 4 K, |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ (j + 1))| := by
      apply prod_le_prod_nonneg
      · intro j hj
        have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
        have h3j : (243 : ℝ) ≤ (3 : ℝ) ^ (j + 1) := by
          calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
            _ ≤ (3 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv : 2 * Real.pi / (3 : ℝ) ^ (j + 1) ≤ 7 / 243 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hdiv_nn : 0 ≤ 2 * Real.pi / (3 : ℝ) ^ (j + 1) := by positivity
        dsimp [a]; nlinarith
      · intro j _
        have hcos := one_sub_sq_div_two_le_cos (2 * Real.pi / (3 : ℝ) ^ (j + 1))
        have heq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ (j + 1) =
            2 * Real.pi / (3 : ℝ) ^ (j + 1) := by push_cast; ring
        rw [heq]
        exact hcos.trans (le_abs_self _)
    have hweier : 1 - ∑ j ∈ Finset.Ico 4 K, a j ≤ ∏ j ∈ Finset.Ico 4 K, (1 - a j) := by
      apply one_sub_sum_le_prod
      · intro j _; dsimp [a]; positivity
      · intro j hj
        have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
        have h3j : (243 : ℝ) ≤ (3 : ℝ) ^ (j + 1) := by
          calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
            _ ≤ (3 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv : 2 * Real.pi / (3 : ℝ) ^ (j + 1) ≤ 7 / 243 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hdiv_nn : 0 ≤ 2 * Real.pi / (3 : ℝ) ^ (j + 1) := by positivity
        dsimp [a]; nlinarith
    have hsum_le : ∑ j ∈ Finset.Ico 4 K, a j ≤ (0.0004 : ℝ) := by
      have hgeom : ∑ j ∈ Finset.Ico 4 K, a j =
          ((2 * Real.pi) ^ 2 / (2 * (3 : ℝ) ^ 10)) * ∑ m ∈ Finset.range (K - 4), (1 / 9 : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - 4) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega
        · intro m hm; exact ⟨m + 4, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩
        · intro j hj
          have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
          dsimp [a]
          have hpow : ((3 : ℝ) ^ (j + 1)) ^ 2 = (3 : ℝ) ^ 10 * (9 : ℝ) ^ (j - 4) := by
            rw [← pow_mul, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1; omega
          rw [div_pow, hpow, one_div_pow]
          ring
      rw [hgeom, geom_sum_eq (by norm_num : (1 / 9 : ℝ) ≠ 1)]
      have hpow_nn : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ (K - 4) := by positivity
      have hfrac_eq : ((1 / 9 : ℝ) ^ (K - 4) - 1) / (1 / 9 - 1) =
          (9 / 8 : ℝ) * (1 - (1 / 9 : ℝ) ^ (K - 4)) := by ring
      have hfrac : ((1 / 9 : ℝ) ^ (K - 4) - 1) / (1 / 9 - 1) ≤ 9 / 8 := by rw [hfrac_eq]; linarith
      have hcoef : (2 * Real.pi) ^ 2 / (2 * (3 : ℝ) ^ 10) ≤ 40 / (2 * 59049) := by
        have : (2 * Real.pi) ^ 2 ≤ 40 := by nlinarith
        linarith
      have hcoef_nn : 0 ≤ (2 * Real.pi) ^ 2 / (2 * (3 : ℝ) ^ 10) := by positivity
      nlinarith
    linarith
  have hp4_gt : (0.3715 : ℝ) < cantorFourierPartial 1 4 := by
    unfold cantorFourierPartial
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd]
    rw [hc1]
    have h23 : (0.7660 : ℝ) * 0.9730 <
        |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
        |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| :=
      mul_lt_mul'' hc2 hc3 (by norm_num) (by norm_num)
    have h234 : (0.7660 : ℝ) * 0.9730 * 0.9969 <
        |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
        |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| *
        |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| :=
      mul_lt_mul'' h23 hc4 (by norm_num) (by norm_num)
    linarith
  -- Combine for all `K`
  have hbound : (37135 / 100000 : ℝ) ≤ cantorFourierMod 1 := by
    apply le_ciInf
    intro K
    by_cases hK : K < 4
    · calc (37135 / 100000 : ℝ) ≤ cantorFourierPartial 1 4 := by linarith
        _ ≤ cantorFourierPartial 1 K := cantorFourierPartial_antitone 1 (by omega)
    · have hK4 : 4 ≤ K := by omega
      have hsplit : cantorFourierPartial 1 K =
          cantorFourierPartial 1 4 *
          ∏ j ∈ Finset.Ico 4 K, |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ (j + 1))| := by
        unfold cantorFourierPartial
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
          have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega)]
        congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsplit]
      have ht := htail K hK4
      nlinarith
  linarith

/-- Explicit numerical upper bound `|μ̂_Cantor(1)| < 0.3717`. -/
theorem cantorFourierMod_one_lt : cantorFourierMod 1 < (3717 / 10000 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hle := cantorFourierMod_le_partial 1 5
  unfold cantorFourierPartial at hle
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd] at hle
  have hc1 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 1)| = 1 / 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 1 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hc2 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| < (0.7663 : ℝ) := by
    set x := 2 * Real.pi / 9
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 2 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)]
    have h1 := cos_le_of_bounds (x := x) (lo := 0.69811) (hi := 0.69814) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    norm_num at h1; linarith
  have hc3 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| < (0.9731 : ℝ) := by
    set x := 2 * Real.pi / 27
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 3 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)]
    have h1 := cos_le_of_bounds (x := x) (lo := 0.23270) (hi := 0.23272) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    norm_num at h1; linarith
  have hc4 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| < (0.9971 : ℝ) := by
    set x := 2 * Real.pi / 81
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 4 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)]
    have h1 := cos_le_of_bounds (x := x) (lo := 0.07756) (hi := 0.07758) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    norm_num at h1; linarith
  have hc5 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 5)| < (0.9997 : ℝ) := by
    set x := 2 * Real.pi / 243
    have hx_eq : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℝ) ^ 5 = x := by dsimp [x]; push_cast; ring
    rw [hx_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)]
    have h1 := cos_le_of_bounds (x := x) (lo := 0.02585) (hi := 0.02586) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    norm_num at h1; linarith
  rw [hc1] at hle
  have h23 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| < 0.7663 * 0.9731 :=
    mul_lt_mul'' hc2 hc3 (abs_nonneg _) (abs_nonneg _)
  have h234 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| < 0.7663 * 0.9731 * 0.9971 :=
    mul_lt_mul'' h23 hc4 (by positivity) (abs_nonneg _)
  have h2345 : |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 5)| < 0.7663 * 0.9731 * 0.9971 * 0.9997 :=
    mul_lt_mul'' h234 hc5 (by positivity) (abs_nonneg _)
  have hreassoc : (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 5)| =
      (1 / 2 : ℝ) * (|Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 2)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 3)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 4)| *
      |Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℝ) ^ 5)|) := by ring
  rw [hreassoc] at hle
  linarith

/-- Exact maximum over all square frequencies: `|μ̂_Cantor(k²)| ≤ |μ̂_Cantor(1)|` for every `k ≥ 1`. -/
theorem cantorFourierMod_sq_le_one : ∀ k : ℕ, 1 ≤ k → cantorFourierMod (k ^ 2) ≤ cantorFourierMod 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h3 : 3 ∣ k
    · rcases h3 with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      have hm_lt : m < 3 * m := by omega
      rw [show (3 * m) ^ 2 = 3 * (3 * m ^ 2) by ring, cantorFourierMod_mul_three,
        cantorFourierMod_mul_three]
      exact ih m hm_lt hm
    · have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have h1gt := cantorFourierMod_one_gt
      by_cases hk1 : k = 1
      · subst hk1; simp
      · by_cases hk2 : k = 2
        · subst hk2
          have hle := cantorFourierMod_le_partial 4 3
          unfold cantorFourierPartial at hle
          simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd] at hle
          have hf0 : |Real.cos (2 * Real.pi * (4 : ℕ) / (3 : ℝ) ^ 1)| = 1 / 2 := by
            rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / (3 : ℝ) ^ 1 = (Real.pi - Real.pi / 3) + 2 * Real.pi by
              push_cast; ring, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
          have hf1 : |Real.cos (2 * Real.pi * (4 : ℕ) / (3 : ℝ) ^ 2)| < (0.94 : ℝ) := by
            have h1 : |Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / (3 : ℝ) ^ 2)| = Real.cos (Real.pi / 9) := by
              rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / (3 : ℝ) ^ 2 = Real.pi - Real.pi / 9 by
                push_cast; ring, Real.cos_pi_sub, abs_neg,
                abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
            rw [h1]
            have hcos := cos_le_of_bounds (x := Real.pi / 9) (lo := 0.3490) (hi := 0.3491)
              (by norm_num) (by linarith) (by linarith)
            norm_num at hcos; linarith
          have hf2 : |Real.cos (2 * Real.pi * (4 : ℕ) / (3 : ℝ) ^ 3)| < (0.60 : ℝ) := by
            set x := 8 * Real.pi / 27
            have hx_eq : 2 * Real.pi * ((4 : ℕ) : ℝ) / (3 : ℝ) ^ 3 = x := by dsimp [x]; ring
            rw [hx_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)]
            have hcos := cos_le_of_bounds (x := x) (lo := 0.9308) (hi := 0.9309)
              (by norm_num) (by dsimp [x]; linarith) (by dsimp [x]; linarith)
            norm_num at hcos; linarith
          rw [hf0] at hle
          have hmul : |Real.cos (2 * Real.pi * (4 : ℕ) / (3 : ℝ) ^ 2)| *
              |Real.cos (2 * Real.pi * (4 : ℕ) / (3 : ℝ) ^ 3)| < 0.94 * 0.60 :=
            mul_lt_mul'' hf1 hf2 (abs_nonneg _) (abs_nonneg _)
          have h4_eq : (2 : ℕ) ^ 2 = 4 := by norm_num
          rw [h4_eq]
          linarith
        · have hk4 : 4 ≤ k := by omega
          set N := k ^ 2
          have hN16 : 16 ≤ N := by dsimp [N]; nlinarith
          have hexL : ∃ L, N < 3 ^ (L + 1) := by
            refine ⟨N, ?_⟩
            have : N < 2 ^ N := Nat.lt_pow_self (by decide : 1 < 2)
            have : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by decide) N
            have : 3 ^ N < 3 ^ (N + 1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self N)
            omega
          classical
          let L := Nat.find hexL
          have hL_lt : N < 3 ^ (L + 1) := Nat.find_spec hexL
          have hL_ge2 : 2 ≤ L := by
            by_contra hlt
            have hL1 : L ≤ 1 := by omega
            have hpow : 3 ^ (L + 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hL_le : 3 ^ L ≤ N := by
            have hmin := Nat.find_min hexL (show L - 1 < L by omega)
            rw [show L - 1 + 1 = L by omega] at hmin
            omega
          have hle := cantorFourierMod_le_partial N (L + 2)
          unfold cantorFourierPartial at hle
          have hsub : ({0, 1, L + 1} : Finset ℕ) ⊆ Finset.range (L + 2) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_range]
            omega
          have hprod_le :
              ∏ j ∈ Finset.range (L + 2), |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| ≤
              ∏ j ∈ ({0, 1, L + 1} : Finset ℕ), |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| := by
            rw [← Finset.prod_sdiff hsub]
            have hrest_le : ∏ j ∈ Finset.range (L + 2) \ {0, 1, L + 1},
                |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| ≤ 1 :=
              prod_le_one_nonneg _ _ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
            have h3_nn : 0 ≤ ∏ j ∈ ({0, 1, L + 1} : Finset ℕ),
                |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| :=
              Finset.prod_nonneg fun _ _ => abs_nonneg _
            nlinarith
          have hprod3 :
              ∏ j ∈ ({0, 1, L + 1} : Finset ℕ), |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (j + 1))| =
              |Real.cos (2 * Real.pi * N / 3)| *
              |Real.cos (2 * Real.pi * N / 9)| *
              |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (L + 2))| := by
            rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp; omega),
              Finset.prod_singleton]
            norm_num [add_assoc]
            ring
          have hNmod3 : N % 3 = 1 := by
            have : k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases this with h | h <;> simp [N, Nat.pow_mod, h]
          have hf0 : |Real.cos (2 * Real.pi * N / 3)| = 1 / 2 := by
            have hdiv : N = 3 * (N / 3) + 1 := by omega
            have harg : 2 * Real.pi * (N : ℝ) / 3 = 2 * Real.pi / 3 + (N / 3 : ℕ) * (2 * Real.pi) := by
              conv_lhs => rw [hdiv]
              push_cast; ring
            rw [harg, Real.cos_add_nat_mul_two_pi,
              show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_three]
            norm_num
          have hf1 : |Real.cos (2 * Real.pi * N / 9)| ≤ Real.cos (Real.pi / 9) := by
            have hrem : N % 9 = 1 ∨ N % 9 = 4 ∨ N % 9 = 7 := by omega
            have hdiv : N = 9 * (N / 9) + N % 9 := (Nat.div_add_mod N 9).symm
            have harg : 2 * Real.pi * (N : ℝ) / 9 =
                2 * Real.pi * ((N % 9 : ℕ) : ℝ) / 9 + (N / 9 : ℕ) * (2 * Real.pi) := by
              conv_lhs => rw [hdiv]
              push_cast; ring
            rw [harg, Real.cos_add_nat_mul_two_pi]
            rcases hrem with hr | hr | hr
            · rw [hr]; push_cast
              rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
              exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            · rw [hr]; push_cast
              rw [show 2 * Real.pi * 4 / 9 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub,
                abs_neg, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
            · rw [hr]; push_cast
              rw [show 2 * Real.pi * 7 / 9 = 2 * Real.pi - 4 * Real.pi / 9 by ring,
                Real.cos_two_pi_sub,
                abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
              exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have hf2 : |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (L + 2))| ≤ Real.cos (2 * Real.pi / 9) := by
            set θ := 2 * Real.pi * N / (3 : ℝ) ^ (L + 2)
            have hθ_lo : 2 * Real.pi / 9 ≤ θ := by
              dsimp [θ]
              rw [show (3 : ℝ) ^ (L + 2) = 9 * (3 : ℝ) ^ L by rw [pow_add]; norm_num; ring]
              have hleR : (3 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast hL_le
              have h3pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith [Real.pi_pos]
            have hθ_hi : θ ≤ 2 * Real.pi / 3 := by
              dsimp [θ]
              rw [show (3 : ℝ) ^ (L + 2) = 3 * (3 : ℝ) ^ (L + 1) by rw [pow_succ']]
              have hltR : (N : ℝ) ≤ (3 : ℝ) ^ (L + 1) := by exact_mod_cast hL_lt.le
              have h3pos : (0 : ℝ) < (3 : ℝ) ^ (L + 1) := by positivity
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [Real.pi_pos]
            have hcos_hi : Real.cos θ ≤ Real.cos (2 * Real.pi / 9) :=
              Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_lo
            have hcos_lo : -Real.cos (2 * Real.pi / 9) ≤ Real.cos θ := by
              have h1 : Real.cos (2 * Real.pi / 3) ≤ Real.cos θ :=
                Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_hi
              have h2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
                rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
                  Real.cos_pi_div_three]; ring
              have h3 : 1 / 2 ≤ Real.cos (2 * Real.pi / 9) := by
                have := Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                  (show 2 * Real.pi / 9 ≤ Real.pi / 3 by linarith)
                rw [Real.cos_pi_div_three] at this
                exact this
              linarith
            exact abs_le.mpr ⟨hcos_lo, hcos_hi⟩
          have hc19 : Real.cos (Real.pi / 9) < (0.94 : ℝ) := by
            have h := cos_le_of_bounds (x := Real.pi / 9) (lo := 0.3490) (hi := 0.3491)
              (by norm_num) (by linarith) (by linarith)
            norm_num at h; linarith
          have hc29 : Real.cos (2 * Real.pi / 9) < (0.767 : ℝ) := by
            have h := cos_le_of_bounds (x := 2 * Real.pi / 9) (lo := 0.6981) (hi := 0.6982)
              (by norm_num) (by linarith) (by linarith)
            norm_num at h; linarith
          have hc19_nn : 0 ≤ Real.cos (Real.pi / 9) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hc29_nn : 0 ≤ Real.cos (2 * Real.pi / 9) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          rw [hprod3, hf0] at hprod_le
          have hmul_le : (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * N / 9)| *
              |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (L + 2))| ≤
              (1 / 2 : ℝ) * Real.cos (Real.pi / 9) * Real.cos (2 * Real.pi / 9) := by
            have := mul_le_mul hf1 hf2 (abs_nonneg _) hc19_nn
            linarith
          nlinarith

/-- As `M → ∞`, the periodic Cantor cosine average at frequency `N` is eventually bounded by
`cantorFourierPartial N K + ε` for every `K` and `ε > 0`. -/
theorem cantorPerAvg_cos_eventually_le (N K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * N * x))| ≤
        cantorFourierPartial N K + ε := by
  -- For `M ≥ K`, keep the `K` leading digits `j = M - 1, …, M - K` (so `3^j / (3^M - 1) → 1 / 3^(i+1)`)
  have htend_factor : ∀ i ∈ Finset.range K,
      Tendsto (fun M : ℕ =>
        |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ (M - 1 - i) / ((3 : ℝ) ^ M - 1))|)
        atTop (nhds |Real.cos (2 * Real.pi * N / (3 : ℝ) ^ (i + 1))|) := by
    intro i _
    have hcont : Continuous (fun y : ℝ => |Real.cos y|) := continuous_abs.comp Real.continuous_cos
    refine hcont.continuousAt.tendsto.comp ?_
    have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / (3 : ℝ) ^ M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
    have hrat : Tendsto (fun M : ℕ =>
        2 * Real.pi * N / ((3 : ℝ) ^ (i + 1) * (1 - 1 / (3 : ℝ) ^ M)))
        atTop (nhds (2 * Real.pi * N / (3 : ℝ) ^ (i + 1))) := by
      have hden : Tendsto (fun M : ℕ => (3 : ℝ) ^ (i + 1) * (1 - 1 / (3 : ℝ) ^ M))
          atTop (nhds ((3 : ℝ) ^ (i + 1) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      have hdiv : Tendsto (fun M : ℕ =>
          2 * Real.pi * N / ((3 : ℝ) ^ (i + 1) * (1 - 1 / (3 : ℝ) ^ M)))
          atTop (nhds (2 * Real.pi * N / ((3 : ℝ) ^ (i + 1) * (1 - 0)))) :=
        tendsto_const_nhds.div hden (by positivity)
      simpa only [sub_zero, mul_one] using hdiv
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with M hM
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ M := by positivity
    have hpow : (3 : ℝ) ^ M = (3 : ℝ) ^ (i + 1) * (3 : ℝ) ^ (M - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    have hden_ne : (3 : ℝ) ^ M - 1 ≠ 0 := by
      have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h1_ne : 1 - 1 / (3 : ℝ) ^ M ≠ 0 := by
      have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 1 / (3 : ℝ) ^ M ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    field_simp [h3pos.ne', hden_ne, h1_ne]
    rw [hpow]
    ring
  have htend_prod :
      Tendsto (fun M : ℕ =>
        ∏ i ∈ Finset.range K,
          |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ (M - 1 - i) / ((3 : ℝ) ^ M - 1))|)
        atTop (nhds (cantorFourierPartial N K)) :=
    tendsto_finset_prod_real _ _ _ htend_factor
  have hev_close := (Metric.tendsto_atTop.mp htend_prod ε hε)
  rcases hev_close with ⟨M₀, hM₀⟩
  filter_upwards [eventually_ge_atTop (max M₀ (max K 1))] with M hM
  have hM_M₀ : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM_K : K ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM_1 : 1 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hclose : ∏ i ∈ Finset.range K,
      |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ (M - 1 - i) / ((3 : ℝ) ^ M - 1))| ≤
      cantorFourierPartial N K + ε := by
    have hdist := hM₀ M hM_M₀
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  refine (cantorPerAvg_cos_abs_le M hM_1 N).trans ?_
  -- Drop factors outside `{M - 1 - i : i < K}` (all `≤ 1`)
  let S : Finset (Fin M) := (Finset.range K).attach.image (fun ⟨i, hi⟩ =>
    ⟨M - 1 - i, by have := Finset.mem_range.mp hi; omega⟩)
  have hdrop :
      ∏ j : Fin M, |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| ≤
      ∏ j ∈ S, |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : ∏ j ∈ Finset.univ \ S,
        |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| ≤ 1 :=
      prod_le_one_nonneg _ _ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
    have h2 : 0 ≤ ∏ j ∈ S,
        |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hSeq :
      ∏ j ∈ S, |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ j.val / ((3 : ℝ) ^ M - 1))| =
      ∏ i ∈ Finset.range K,
        |Real.cos (2 * Real.pi * N * (3 : ℝ) ^ (M - 1 - i) / ((3 : ℝ) ^ M - 1))| := by
    refine (Finset.prod_bij (fun i hi => ⟨M - 1 - i, by have := Finset.mem_range.mp hi; omega⟩)
      ?_ ?_ ?_ ?_).symm
    · intro i hi
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have hval := congrArg Fin.val heq
      have h1 := Finset.mem_range.mp hi₁
      have h2 := Finset.mem_range.mp hi₂
      dsimp at hval; omega
    · intro j hj
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, hi, rfl⟩
    · intro _ _; rfl
  linarith

/-- **Universal `ℓ¹` / Wiener ceiling for finite square-frequency observables on `ℂ₃`:**
for any finite set `S` of positive integers `k ≥ 1`, weights `a : ℕ → ℝ`, constant `C : ℝ`,
and 1-periodic coboundary `h` satisfying
`2 ∑_{k ∈ S} a_k cos(2π k² x) + h(3x) - h(x) ≥ C` on `cos(2πx) ≥ -1/2`,
we have `C ≤ |μ̂_Cantor(1)| · (2 ∑_{k ∈ S} |a_k|) < (3715/10000) · (2 ∑_{k ∈ S} |a_k|)`. -/
theorem l1_cantor_ceiling_finite (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (a : ℕ → ℝ)
    (C : ℝ) (h : ℝ → ℝ) (hper : ∀ x, h (x + 1) = h x)
    (hcob : ∀ x : ℝ, -1 / 2 ≤ Real.cos (2 * Real.pi * x) →
      C ≤ 2 * ∑ k ∈ S, a k * Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x) + (h (3 * x) - h x)) :
    C ≤ cantorFourierMod 1 * (2 * ∑ k ∈ S, |a k|) := by
  by_contra hlt
  push Not at hlt
  set δ := C - cantorFourierMod 1 * (2 * ∑ k ∈ S, |a k|)
  have hδ : 0 < δ := sub_pos.mpr hlt
  set A := 2 * ∑ k ∈ S, |a k|
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- Pick `K_k` for each `k ∈ S` so `cantorFourierPartial (k^2) K_k ≤ cantorFourierMod 1 + δ / (2 * (A + 1))`
  have hη : 0 < δ / (4 * (A + 1)) := by positivity
  have hexK : ∀ k ∈ S, ∃ K : ℕ, cantorFourierPartial (k ^ 2) K < cantorFourierMod 1 + δ / (4 * (A + 1)) := by
    intro k hk
    have hle := cantorFourierMod_sq_le_one k (hS k hk)
    have hlt' : cantorFourierMod (k ^ 2) < cantorFourierMod 1 + δ / (4 * (A + 1)) := by linarith
    obtain ⟨K, hK⟩ := exists_lt_of_ciInf_lt hlt'
    exact ⟨K, hK⟩
  classical
  let K : ℕ → ℕ := fun k => if hk : k ∈ S then Classical.choose (hexK k hk) else 0
  have hK_spec : ∀ k ∈ S, cantorFourierPartial (k ^ 2) (K k) <
      cantorFourierMod 1 + δ / (4 * (A + 1)) := by
    intro k hk
    simp only [K, hk, dite_true]
    exact Classical.choose_spec (hexK k hk)
  -- For all sufficiently large `M ≥ 1`, every `k ∈ S` has `|cantorPerAvg M (cos(2π k^2 ·))| ≤ μ̂(1) + δ / (2(A+1))`
  have hev_all : ∀ᶠ M : ℕ in atTop,
      1 ≤ M ∧ ∀ k ∈ S,
        |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x))| ≤
          cantorFourierPartial (k ^ 2) (K k) + δ / (4 * (A + 1)) := by
    refine (eventually_ge_atTop 1).and ?_
    exact (Filter.eventually_all_finset S).mpr fun k _ =>
      cantorPerAvg_cos_eventually_le (k ^ 2) (K k) hη
  obtain ⟨M, hM1, hM_bound⟩ := hev_all.exists
  -- Average the coboundary inequality over `cantorPerAvg M`
  have havg_ge : C ≤
      cantorPerAvg M (fun x => 2 * ∑ k ∈ S, a k * Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x) +
        (h (3 * x) - h x)) := by
    unfold cantorPerAvg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    calc C * (2 : ℝ) ^ M
        = ∑ _w : Fin M → Bool, C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_comm]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum fun w _ => hcob _ (cantorPerPoint_cos_ge M hM1 w)
  have havg_split :
      cantorPerAvg M (fun x => 2 * ∑ k ∈ S, a k * Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x) +
        (h (3 * x) - h x)) =
      2 * ∑ k ∈ S, a k * cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x)) := by
    have h1 : cantorPerAvg M (fun x => 2 * ∑ k ∈ S, a k * Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x) +
        (h (3 * x) - h x)) =
        cantorPerAvg M (fun x => 2 * ∑ k ∈ S, a k * Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x)) +
        cantorPerAvg M (fun x => h (3 * x) - h x) := by
      unfold cantorPerAvg; rw [Finset.sum_add_distrib, add_div]
    rw [h1, cantorPerAvg_coboundary_zero M hM1 hper, add_zero]
    unfold cantorPerAvg
    rw [Finset.mul_sum, Finset.sum_div]
    conv_lhs =>
      arg 2; ext w
      dsimp only
      rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  rw [havg_split] at havg_ge
  have havg_le : 2 * ∑ k ∈ S, a k * cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x)) ≤
      (cantorFourierMod 1 + δ / (2 * (A + 1))) * A := by
    have hsum : ∑ k ∈ S, a k * cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x)) ≤
        ∑ k ∈ S, |a k| * (cantorFourierMod 1 + δ / (2 * (A + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hb1 := hM_bound k hk
      have hb2 := hK_spec k hk
      have hhalf : δ / (4 * (A + 1)) + δ / (4 * (A + 1)) = δ / (2 * (A + 1)) := by
        have hne : A + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have htot : |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x))| ≤
          cantorFourierMod 1 + δ / (2 * (A + 1)) := by linarith
      calc a k * cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x))
          ≤ |a k * cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x))| := le_abs_self _
        _ = |a k| * |cantorPerAvg M (fun x => Real.cos (2 * Real.pi * (k ^ 2 : ℕ) * x))| := abs_mul _ _
        _ ≤ |a k| * (cantorFourierMod 1 + δ / (2 * (A + 1))) :=
            mul_le_mul_of_nonneg_left htot (abs_nonneg _)
    rw [← Finset.sum_mul] at hsum
    dsimp [A]; linarith
  have hstrict : (cantorFourierMod 1 + δ / (2 * (A + 1))) * A < C := by
    have hA_lt : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpart : δ / (2 * (A + 1)) * A < δ := by
      have hne : A + 1 ≠ 0 := by linarith
      have : δ / (2 * (A + 1)) * A = (δ / 2) * (A / (A + 1)) := by field_simp [hne]
      rw [this]
      nlinarith
    dsimp [δ] at hpart ⊢
    linarith
  linarith

end CantorFourierCeiling

/-! ### 5. Four-Norm Classification: Unbounded `ℓ²` SNR via `3^j`-Stacking -/

section L2Stacking

/-- `J`-copy `3^j`-stacked two-saddle observable `f_J(x) = ∑_{j=0}^{J-1} f_raw(3^(2j) x)`. -/
noncomputable def stackedTwoSaddle (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x)

/-- Matching stacked coboundary `H_J(x) = (2/5) ∑_{j=0}^{J-1} h(cos(2π 3^(2j) x))`. -/
noncomputable def stackedTwoSaddleH (J : ℕ) (x : ℝ) : ℝ :=
  (2 / 5 : ℝ) * ∑ j ∈ Finset.range J, twoSaddleCoboundaryH (Real.cos (2 * Real.pi * ((3 : ℝ) ^ (2 * j) * x)))

/-- Exact pointwise Cantor threshold `(2/5) J` for the `J`-copy stacked kernel. -/
theorem stackedTwoSaddle_coboundary_ge (J : ℕ) {x : ℝ}
    (hx : ∀ n : ℕ, -1 / 2 ≤ Real.cos (2 * Real.pi * ((3 : ℝ) ^ n * x))) :
    (2 / 5 : ℝ) * J ≤ stackedTwoSaddle J x +
      (stackedTwoSaddleH J (3 * x) - stackedTwoSaddleH J x) := by
  unfold stackedTwoSaddle stackedTwoSaddleH
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc (2 / 5 : ℝ) * J
      = ∑ _j ∈ Finset.range J, (2 / 5 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have h1 := twoSaddleRaw_coboundary_ge (hx (2 * j))
      have h3 : 3 * ((3 : ℝ) ^ (2 * j) * x) = (3 : ℝ) ^ (2 * j) * (3 * x) := by ring
      rw [h3] at h1
      exact h1

private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hci : Continuous (f i) := hf i (Finset.mem_insert_self _ _)
    have hcs : Continuous (fun x => ∑ j ∈ s, f j x) :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd : Continuous (fun x => f i x + ∑ j ∈ s, f j x) := Continuous.add hci hcs
    simpa only [Finset.sum_insert hi] using hadd

private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hci : Continuous (f i) := hf i (Finset.mem_insert_self _ _)
    have hcs : Continuous (fun x => ∑ j ∈ s, f j x) :=
      continuous_finset_sum_real s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hci.intervalIntegrable a b) (hcs.intervalIntegrable a b),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Integral of `cos(2π m x)` over `[0, 1]` vanishes for `m ≥ 1`. -/
private theorem integral_cos_two_pi_nat_mul {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) = 0 := by
  have hne : 2 * Real.pi * (m : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (2 * Real.pi * (m : ℝ) * t) / (2 * Real.pi * (m : ℝ)))
        (Real.cos (2 * Real.pi * (m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (m : ℝ) * t) (2 * Real.pi * (m : ℝ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * Real.pi * (m : ℝ))
    convert (h1.sin).div_const (2 * Real.pi * (m : ℝ)) using 1
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (m : ℝ) * x))).intervalIntegrable 0 1)]
  have hsin : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  simp [hsin]

/-- Exact orthogonality `∫₀¹ cos(2π m x) cos(2π n x) dx = (if m = n then 1/2 else 0)` for `m, n ≥ 1`. -/
private theorem integral_cos_mul_cos_two_pi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
      if m = n then 1 / 2 else 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos (2 * Real.pi * (m : ℝ) * x) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
      (Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) +
        Real.cos (2 * Real.pi * (if n ≤ m then ((m - n : ℕ) : ℝ) else ((n - m : ℕ) : ℝ)) * x)) / 2 := by
    intro x
    split_ifs with hnm
    · have h1 : 2 * Real.pi * ((m + n : ℕ) : ℝ) * x =
          2 * Real.pi * (m : ℝ) * x + 2 * Real.pi * (n : ℝ) * x := by push_cast; ring
      have h2 : 2 * Real.pi * ((m - n : ℕ) : ℝ) * x =
          2 * Real.pi * (m : ℝ) * x - 2 * Real.pi * (n : ℝ) * x := by
        rw [Nat.cast_sub hnm]; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    · have hmn : m ≤ n := by omega
      have h1 : 2 * Real.pi * ((m + n : ℕ) : ℝ) * x =
          2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
      have h2 : 2 * Real.pi * ((n - m : ℕ) : ℝ) * x =
          2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (m : ℝ) * x := by
        rw [Nat.cast_sub hmn]; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    integral_cos_two_pi_nat_mul (by omega : 1 ≤ m + n), zero_add]
  by_cases heq : m = n
  · subst heq
    simp
  · simp only [heq, ↓reduceIte]
    split_ifs with hnm
    · rw [integral_cos_two_pi_nat_mul (by omega : 1 ≤ m - n)]; norm_num
    · rw [integral_cos_two_pi_nat_mul (by omega : 1 ≤ n - m)]; norm_num

private theorem pow9_ne_four_mul_pow9 (i j : ℕ) : 3 ^ (2 * i) ≠ 4 * 3 ^ (2 * j) := by
  intro heq
  have hodd : (3 ^ (2 * i)) % 2 = 1 := by simp [Nat.pow_mod]
  have heven : (4 * 3 ^ (2 * j)) % 2 = 0 := by omega
  omega

private theorem pow9_inj {i j : ℕ} (h : 3 ^ (2 * i) = 3 ^ (2 * j)) : i = j := by
  have := Nat.pow_right_injective (by decide : 2 ≤ 3) h
  omega

/-- Exact `L²(𝕋)` norm squared of the `J`-copy stacked two-saddle observable: `(52/25) J`. -/
theorem stackedTwoSaddle_l2_sq (J : ℕ) :
    ∫ x in (0 : ℝ)..1, (stackedTwoSaddle J x) ^ 2 = (52 / 25 : ℝ) * J := by
  have hexpand : ∀ x : ℝ, (stackedTwoSaddle J x) ^ 2 =
      ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J,
        twoSaddleRaw ((3 : ℝ) ^ (2 * i) * x) * twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x) := by
    intro x
    unfold stackedTwoSaddle
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  have hcont_cell : ∀ i j : ℕ, Continuous (fun x : ℝ =>
      twoSaddleRaw ((3 : ℝ) ^ (2 * i) * x) * twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x)) := fun i j => by
    unfold twoSaddleRaw; fun_prop
  rw [integral_finset_sum_real _ _ 0 1 (fun i _ => continuous_finset_sum_real _ _ fun j _ => hcont_cell i j)]
  have hrow : ∀ i ∈ Finset.range J,
      ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range J,
        twoSaddleRaw ((3 : ℝ) ^ (2 * i) * x) * twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x) =
      (52 / 25 : ℝ) := by
    intro i hi
    rw [integral_finset_sum_real _ _ 0 1 (fun j _ => hcont_cell i j)]
    have hcell : ∀ j ∈ Finset.range J,
        ∫ x in (0 : ℝ)..1,
          twoSaddleRaw ((3 : ℝ) ^ (2 * i) * x) * twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x) =
        if j = i then (52 / 25 : ℝ) else 0 := by
      intro j _
      have hmul : ∀ x : ℝ,
          twoSaddleRaw ((3 : ℝ) ^ (2 * i) * x) * twoSaddleRaw ((3 : ℝ) ^ (2 * j) * x) =
          4 * (Real.cos (2 * Real.pi * ((3 ^ (2 * i) : ℕ) : ℝ) * x) *
                Real.cos (2 * Real.pi * ((3 ^ (2 * j) : ℕ) : ℝ) * x)) +
          (4 / 5 : ℝ) * (Real.cos (2 * Real.pi * ((3 ^ (2 * i) : ℕ) : ℝ) * x) *
                Real.cos (2 * Real.pi * ((4 * 3 ^ (2 * j) : ℕ) : ℝ) * x)) +
          (4 / 5 : ℝ) * (Real.cos (2 * Real.pi * ((4 * 3 ^ (2 * i) : ℕ) : ℝ) * x) *
                Real.cos (2 * Real.pi * ((3 ^ (2 * j) : ℕ) : ℝ) * x)) +
          (4 / 25 : ℝ) * (Real.cos (2 * Real.pi * ((4 * 3 ^ (2 * i) : ℕ) : ℝ) * x) *
                Real.cos (2 * Real.pi * ((4 * 3 ^ (2 * j) : ℕ) : ℝ) * x)) := by
        intro x
        unfold twoSaddleRaw
        have h1 : 2 * Real.pi * ((3 : ℝ) ^ (2 * i) * x) =
            2 * Real.pi * ((3 ^ (2 * i) : ℕ) : ℝ) * x := by push_cast; ring
        have h2 : 8 * Real.pi * ((3 : ℝ) ^ (2 * i) * x) =
            2 * Real.pi * ((4 * 3 ^ (2 * i) : ℕ) : ℝ) * x := by push_cast; ring
        have h3 : 2 * Real.pi * ((3 : ℝ) ^ (2 * j) * x) =
            2 * Real.pi * ((3 ^ (2 * j) : ℕ) : ℝ) * x := by push_cast; ring
        have h4 : 8 * Real.pi * ((3 : ℝ) ^ (2 * j) * x) =
            2 * Real.pi * ((4 * 3 ^ (2 * j) : ℕ) : ℝ) * x := by push_cast; ring
        rw [h1, h2, h3, h4]
        ring
      simp_rw [hmul]
      rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp1 : 1 ≤ 3 ^ (2 * i) := Nat.one_le_pow _ 3 (by decide)
      have hp2 : 1 ≤ 3 ^ (2 * j) := Nat.one_le_pow _ 3 (by decide)
      rw [integral_cos_mul_cos_two_pi hp1 hp2,
        integral_cos_mul_cos_two_pi hp1 (by omega : 1 ≤ 4 * 3 ^ (2 * j)),
        integral_cos_mul_cos_two_pi (by omega : 1 ≤ 4 * 3 ^ (2 * i)) hp2,
        integral_cos_mul_cos_two_pi (by omega : 1 ≤ 4 * 3 ^ (2 * i)) (by omega : 1 ≤ 4 * 3 ^ (2 * j))]
      have hne1 : 3 ^ (2 * i) ≠ 4 * 3 ^ (2 * j) := pow9_ne_four_mul_pow9 i j
      have hne2 : 4 * 3 ^ (2 * i) ≠ 3 ^ (2 * j) := (pow9_ne_four_mul_pow9 j i).symm
      simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero]
      by_cases hji : j = i
      · subst hji; simp; norm_num
      · have h1 : 3 ^ (2 * i) ≠ 3 ^ (2 * j) := fun h => hji (pow9_inj h).symm
        have h2 : 4 * 3 ^ (2 * i) ≠ 4 * 3 ^ (2 * j) := fun h => h1 (by omega)
        simp [hji, h1, h2]
    rw [Finset.sum_congr rfl hcell, Finset.sum_ite_eq' (Finset.range J) i]
    simp [hi]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Exact `ℓ²` SNR formula `C(φ_J) / ‖f_J‖_{L²(𝕋)} = √(J / 13)`. -/
theorem stackedTwoSaddle_snr {J : ℕ} (hJ : 1 ≤ J) :
    ((2 / 5 : ℝ) * J) / Real.sqrt (∫ x in (0 : ℝ)..1, (stackedTwoSaddle J x) ^ 2) =
      Real.sqrt ((J : ℝ) / 13) := by
  rw [stackedTwoSaddle_l2_sq]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hLHS_nn : 0 ≤ ((2 / 5 : ℝ) * J) / Real.sqrt ((52 / 25 : ℝ) * J) := by positivity
  rw [← Real.sqrt_sq hLHS_nn]
  congr 1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hJpos.ne']
  ring

/-- The `ℓ²` SNR diverges to `+∞` as `J → ∞`. -/
theorem stackedTwoSaddle_snr_unbounded (B : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧
      B < ((2 / 5 : ℝ) * J) / Real.sqrt (∫ x in (0 : ℝ)..1, (stackedTwoSaddle J x) ^ 2) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (13 * (max B 0 + 1) ^ 2)
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) < (J : ℝ) := by
      have : (1 : ℝ) ≤ 13 * (max B 0 + 1) ^ 2 := by nlinarith [le_max_right B 0]
      linarith
    exact_mod_cast this.le
  refine ⟨J, hJ1, ?_⟩
  rw [stackedTwoSaddle_snr hJ1]
  have hB : B < max B 0 + 1 := by linarith [le_max_left B 0]
  have hnn : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
  have hsq : (max B 0 + 1) ^ 2 < (J : ℝ) / 13 := by linarith
  have hsqrt : max B 0 + 1 < Real.sqrt ((J : ℝ) / 13) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- For every `J ≥ 14`, the Cantor threshold squared strictly exceeds the normal-orbit `L²` norm
squared (`‖f_J‖_{L²(𝕋)}² < ((2/5) J)²`), yielding an unsigned `L²` Gate-1 threshold. -/
theorem stackedTwoSaddle_unsigned_l2_gate1 {J : ℕ} (hJ : 14 ≤ J) :
    ∫ x in (0 : ℝ)..1, (stackedTwoSaddle J x) ^ 2 < ((2 / 5 : ℝ) * J) ^ 2 := by
  rw [stackedTwoSaddle_l2_sq]
  have hJR : (14 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  nlinarith

end L2Stacking

/-! ### 6. Four-Norm Classification: Unbounded `L¹(ℝ)` Ratio via Width Squeezing -/

section L1WidthSqueezing

/-- Even compactly supported unit-area tent bump `ψ(t) = max(0, 1 - |t|)` on `[-1, 1]`. -/
def tentBump (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tentBump_nonneg (t : ℝ) : 0 ≤ tentBump t := le_max_left _ _

theorem tentBump_even (t : ℝ) : tentBump (-t) = tentBump t := by
  simp [tentBump]

theorem tentBump_zero : tentBump 0 = 1 := by
  simp [tentBump]

theorem tentBump_eq_zero_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) : tentBump t = 0 := by
  unfold tentBump
  exact max_eq_left (by linarith)

/-- Exact `L¹` integral of the scaled shifted tent bump `ψ((t - c)/δ)` equals `δ`. -/
theorem integral_tentBump_scaled {δ c a b : ℝ} (hδ : 0 < δ)
    (ha : a ≤ c - δ) (hb : c + δ ≤ b) :
    ∫ t in a..b, tentBump ((t - c) / δ) = δ := by
  have hcont : Continuous (fun t => tentBump ((t - c) / δ)) := by
    unfold tentBump; fun_prop
  have hsplit1 : ∫ t in a..b, tentBump ((t - c) / δ) =
      (∫ t in a..(c - δ), tentBump ((t - c) / δ)) +
      (∫ t in (c - δ)..(c + δ), tentBump ((t - c) / δ)) +
      (∫ t in (c + δ)..b, tentBump ((t - c) / δ)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (c - δ))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (c - δ) (c + δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (c + δ))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (c + δ) b)).symm
    linarith
  have hleft : ∫ t in a..(c - δ), tentBump ((t - c) / δ) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    apply tentBump_eq_zero_of_abs_ge_one
    rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]
  have hright : ∫ t in (c + δ)..b, tentBump ((t - c) / δ) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    apply tentBump_eq_zero_of_abs_ge_one
    rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  have hmid : ∫ t in (c - δ)..(c + δ), tentBump ((t - c) / δ) = δ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (c - δ) c)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) c (c + δ))]
    have hL : ∫ t in (c - δ)..c, tentBump ((t - c) / δ) = δ / 2 := by
      have heq : Set.EqOn (fun t => tentBump ((t - c) / δ)) (fun t => 1 + (t - c) / δ)
          (Set.uIcc (c - δ) c) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [tentBump]
        rw [abs_div, abs_of_pos hδ, abs_of_nonpos (by linarith [ht.2])]
        have hge : 0 ≤ 1 - -(t - c) / δ := by
          rw [neg_div, sub_neg_eq_add]
          have : -1 ≤ (t - c) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.1])
          linarith
        rw [max_eq_right hge]; ring
      rw [intervalIntegral.integral_congr heq]
      have hd : ∀ t ∈ Set.uIcc (c - δ) c,
          HasDerivAt (fun s => s + (s - c) ^ 2 / (2 * δ)) (1 + (t - c) / δ) t := by
        intro t _
        have h1 := hasDerivAt_id' t
        have h2 : HasDerivAt (fun s : ℝ => (s - c) ^ 2 / (2 * δ)) ((t - c) / δ) t := by
          convert (((hasDerivAt_id' t).sub_const c).pow 2).div_const (2 * δ) using 1
          field_simp [hδ.ne']; ring
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => 1 + (s - c) / δ)).intervalIntegrable (c - δ) c)]
      field_simp [hδ.ne']; ring
    have hR : ∫ t in c..(c + δ), tentBump ((t - c) / δ) = δ / 2 := by
      have heq : Set.EqOn (fun t => tentBump ((t - c) / δ)) (fun t => 1 - (t - c) / δ)
          (Set.uIcc c (c + δ)) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [tentBump]
        rw [abs_div, abs_of_pos hδ, abs_of_nonneg (by linarith [ht.1])]
        have hge : 0 ≤ 1 - (t - c) / δ := by
          have : (t - c) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.2])
          linarith
        rw [max_eq_right hge]
      rw [intervalIntegral.integral_congr heq]
      have hd : ∀ t ∈ Set.uIcc c (c + δ),
          HasDerivAt (fun s => s - (s - c) ^ 2 / (2 * δ)) (1 - (t - c) / δ) t := by
        intro t _
        have h1 := hasDerivAt_id' t
        have h2 : HasDerivAt (fun s : ℝ => (s - c) ^ 2 / (2 * δ)) ((t - c) / δ) t := by
          convert (((hasDerivAt_id' t).sub_const c).pow 2).div_const (2 * δ) using 1
          field_simp [hδ.ne']; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => 1 - (s - c) / δ)).intervalIntegrable c (c + δ))]
      field_simp [hδ.ne']; ring
    linarith
  linarith

/-- Width-squeezed even compact kernel `φ_δ` realizing `φ_δ(0) = 1, φ_δ(±π) = 1, φ_δ(±2π) = 1/5`
and `φ_δ(±kπ) = 0` for all `k ≥ 3`. -/
noncomputable def squeezedKernel (δ t : ℝ) : ℝ :=
  tentBump (t / δ) +
  tentBump ((t - Real.pi) / δ) + tentBump ((t + Real.pi) / δ) +
  (1 / 5 : ℝ) * tentBump ((t - 2 * Real.pi) / δ) +
  (1 / 5 : ℝ) * tentBump ((t + 2 * Real.pi) / δ)

theorem squeezedKernel_nonneg (δ t : ℝ) : 0 ≤ squeezedKernel δ t := by
  unfold squeezedKernel
  have h1 := tentBump_nonneg (t / δ)
  have h2 := tentBump_nonneg ((t - Real.pi) / δ)
  have h3 := tentBump_nonneg ((t + Real.pi) / δ)
  have h4 := tentBump_nonneg ((t - 2 * Real.pi) / δ)
  have h5 := tentBump_nonneg ((t + 2 * Real.pi) / δ)
  linarith

theorem squeezedKernel_even (δ t : ℝ) : squeezedKernel δ (-t) = squeezedKernel δ t := by
  unfold squeezedKernel
  rw [show -t / δ = -(t / δ) by ring, tentBump_even,
    show (-t - Real.pi) / δ = -((t + Real.pi) / δ) by ring, tentBump_even,
    show (-t + Real.pi) / δ = -((t - Real.pi) / δ) by ring, tentBump_even,
    show (-t - 2 * Real.pi) / δ = -((t + 2 * Real.pi) / δ) by ring, tentBump_even,
    show (-t + 2 * Real.pi) / δ = -((t - 2 * Real.pi) / δ) by ring, tentBump_even]
  ring

theorem squeezedKernel_saddle_values {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    squeezedKernel δ 0 = 1 ∧
    squeezedKernel δ Real.pi = 1 ∧
    squeezedKernel δ (2 * Real.pi) = 1 / 5 ∧
    ∀ k : ℕ, 3 ≤ k → squeezedKernel δ ((k : ℝ) * Real.pi) = 0 := by
  have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hvan : ∀ x : ℝ, δ ≤ |x| → tentBump (x / δ) = 0 := fun x hx => by
    apply tentBump_eq_zero_of_abs_ge_one
    rw [abs_div, abs_of_pos hδ0, one_le_div hδ0]
    exact hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold squeezedKernel
    rw [zero_div, tentBump_zero,
      hvan (0 - Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]; linarith),
      hvan (0 + Real.pi) (by rw [zero_add, abs_of_pos Real.pi_pos]; linarith),
      hvan (0 - 2 * Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith),
      hvan (0 + 2 * Real.pi) (by rw [zero_add, abs_of_pos (by positivity)]; linarith)]
    ring
  · unfold squeezedKernel
    have hsub1 : Real.pi - 2 * Real.pi = -Real.pi := by ring
    rw [sub_self, zero_div, tentBump_zero,
      hvan Real.pi (by rw [abs_of_pos Real.pi_pos]; linarith),
      hvan (Real.pi + Real.pi) (by rw [abs_of_pos (by positivity)]; linarith),
      hvan (Real.pi - 2 * Real.pi) (by rw [hsub1, abs_neg, abs_of_pos Real.pi_pos]; linarith),
      hvan (Real.pi + 2 * Real.pi) (by rw [abs_of_pos (by positivity)]; linarith)]
    ring
  · unfold squeezedKernel
    have hsub2 : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [sub_self, zero_div, tentBump_zero,
      hvan (2 * Real.pi) (by rw [abs_of_pos (by positivity)]; linarith),
      hvan (2 * Real.pi - Real.pi) (by rw [hsub2, abs_of_pos Real.pi_pos]; linarith),
      hvan (2 * Real.pi + Real.pi) (by rw [abs_of_pos (by positivity)]; linarith),
      hvan (2 * Real.pi + 2 * Real.pi) (by rw [abs_of_pos (by positivity)]; linarith)]
    ring
  · intro k hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold squeezedKernel
    rw [hvan ((k : ℝ) * Real.pi) (by rw [abs_of_pos (by nlinarith)]; nlinarith),
      hvan ((k : ℝ) * Real.pi - Real.pi) (by rw [abs_of_pos (by nlinarith)]; nlinarith),
      hvan ((k : ℝ) * Real.pi + Real.pi) (by rw [abs_of_pos (by nlinarith)]; nlinarith),
      hvan ((k : ℝ) * Real.pi - 2 * Real.pi) (by rw [abs_of_pos (by nlinarith)]; nlinarith),
      hvan ((k : ℝ) * Real.pi + 2 * Real.pi) (by rw [abs_of_pos (by nlinarith)]; nlinarith)]
    ring

theorem squeezedKernel_support {δ t : ℝ} (hδ0 : 0 < δ) (ht : 2 * Real.pi + δ ≤ |t|) :
    squeezedKernel δ t = 0 := by
  have hvan : ∀ x : ℝ, δ ≤ |x| → tentBump (x / δ) = 0 := fun x hx => by
    apply tentBump_eq_zero_of_abs_ge_one
    rw [abs_div, abs_of_pos hδ0, one_le_div hδ0]
    exact hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  unfold squeezedKernel
  rw [hvan t (by linarith),
    hvan (t - Real.pi) (by have := abs_sub_abs_le_abs_sub t Real.pi; rw [abs_of_pos hpi] at this; linarith),
    hvan (t + Real.pi) (by have := abs_sub_abs_le_abs_sub t (-Real.pi); simp only [sub_neg_eq_add, abs_neg, abs_of_pos hpi] at this; linarith),
    hvan (t - 2 * Real.pi) (by have := abs_sub_abs_le_abs_sub t (2 * Real.pi); rw [abs_of_pos h2pi] at this; linarith),
    hvan (t + 2 * Real.pi) (by have := abs_sub_abs_le_abs_sub t (-(2 * Real.pi)); simp only [sub_neg_eq_add, abs_neg, abs_of_pos h2pi] at this; linarith)]
  ring

/-- Exact `L¹(ℝ)` norm of the compactly supported kernel `φ_δ` equals `(17/5) δ`. -/
theorem squeezedKernel_l1_norm {δ : ℝ} (hδ0 : 0 < δ) :
    ∫ t in (-(2 * Real.pi + δ))..(2 * Real.pi + δ), |squeezedKernel δ t| = (17 / 5 : ℝ) * δ := by
  have heq : ∀ t : ℝ, |squeezedKernel δ t| =
      tentBump ((t - 0) / δ) +
      tentBump ((t - Real.pi) / δ) + tentBump ((t - (-Real.pi)) / δ) +
      (1 / 5 : ℝ) * tentBump ((t - 2 * Real.pi) / δ) +
      (1 / 5 : ℝ) * tentBump ((t - (-(2 * Real.pi))) / δ) := by
    intro t
    rw [abs_of_nonneg (squeezedKernel_nonneg δ t)]
    unfold squeezedKernel
    simp only [sub_zero, sub_neg_eq_add]
  simp_rw [heq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : ∀ c : ℝ, Continuous (fun t => tentBump ((t - c) / δ)) := fun c => by
    unfold tentBump; fun_prop
  have hc01 : Continuous (fun t => tentBump ((t - 0) / δ) + tentBump ((t - Real.pi) / δ)) :=
    (hc 0).add (hc Real.pi)
  have hc012 : Continuous (fun t => tentBump ((t - 0) / δ) + tentBump ((t - Real.pi) / δ) +
      tentBump ((t - (-Real.pi)) / δ)) := hc01.add (hc (-Real.pi))
  have hc0123 : Continuous (fun t => tentBump ((t - 0) / δ) + tentBump ((t - Real.pi) / δ) +
      tentBump ((t - (-Real.pi)) / δ) + (1 / 5 : ℝ) * tentBump ((t - 2 * Real.pi) / δ)) :=
    hc012.add ((hc (2 * Real.pi)).const_mul _)
  have hc4 : Continuous (fun t => (1 / 5 : ℝ) * tentBump ((t - (-(2 * Real.pi))) / δ)) :=
    (hc (-(2 * Real.pi))).const_mul _
  have hc3 : Continuous (fun t => (1 / 5 : ℝ) * tentBump ((t - 2 * Real.pi) / δ)) :=
    (hc (2 * Real.pi)).const_mul _
  rw [intervalIntegral.integral_add (hc0123.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc012.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc01.intervalIntegrable _ _) ((hc (-Real.pi)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hc 0).intervalIntegrable _ _) ((hc Real.pi).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_tentBump_scaled hδ0 (by linarith) (by linarith),
    integral_tentBump_scaled hδ0 (by linarith) (by linarith),
    integral_tentBump_scaled hδ0 (by linarith) (by linarith),
    integral_tentBump_scaled hδ0 (by linarith) (by linarith),
    integral_tentBump_scaled hδ0 (by linarith) (by linarith)]
  ring

/-- The `L¹(ℝ)`-normalized threshold ratio `C(φ_δ) / ‖φ_δ‖_{L¹(ℝ)} = 2 / (17 δ)` is unbounded. -/
theorem squeezedKernel_l1_ratio_unbounded (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      B < (2 / 5 : ℝ) / ∫ t in (-(2 * Real.pi + δ))..(2 * Real.pi + δ), |squeezedKernel δ t| := by
  let δ : ℝ := 1 / (17 * (max B 0 + 1))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith [le_max_right B 0]
  refine ⟨δ, hδ0, hδ1, ?_⟩
  rw [squeezedKernel_l1_norm hδ0]
  have hval : (2 / 5 : ℝ) / ((17 / 5 : ℝ) * δ) = 2 * (max B 0 + 1) := by
    dsimp [δ]
    have hpos : (max B 0 + 1) ≠ 0 := by linarith [le_max_right B 0]
    field_simp [hpos]
  rw [hval]
  linarith [le_max_left B 0, le_max_right B 0]

end L1WidthSqueezing

end CantorGauss
