import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# All-Base Uniqueness of `(b, a) = (3, 1)`, Base-4 Bandwidth-2 Lift, and Universal `1/(b-1)` Ceiling

Standalone Mathlib-only formalization for Paper 4 (*Ergodic Optimization on Cantor Sets and
Radian Gaussian Thresholds*, namespace `CantorGauss`):

1. **Radian Gaussian Observable & Prime-Grid Negative Witnesses**:
   For `f_q(x) = 2 ∑_{k ≥ 1} q^(k²) cos(2π k² x)` and any prime `p`, the uniform average over
   `{j / p : 1 ≤ j < p}` is strictly negative for all `q ∈ (0, 1)`. Likewise for the base-6
   fixed points `2/5` and `3/5`.
2. **All-Base Uniqueness of `(b, a) = (3, 1)` for `h = 1` Radian Gaussian**:
   For every integer base `b ≥ 3`, every digit `a : Fin b` with `(b, a) ≠ (3, 1)`, and every
   `q ∈ (0, 1)`, there is an explicit finite `T_b`-invariant periodic Cantor witness avoiding
   digit `a` on which the average of `f_q` is strictly negative (`C_b(q; a, 1) < 0`).
3. **Prime-`(b - 1)` Edge-Digit Obstruction at Bandwidth `H = b - 2`**:
   Whenever `b - 1` is prime and `a ∈ {0, b - 1}`, every bandwidth-`(b - 2)` multi-frequency
   radian Gaussian has Cantor threshold `≤ 0` for all `q ∈ (0, 1)`.
4. **Certified Base-4 Bandwidth-2 Lift for Interior Digits `a ∈ {1, 2}`**:
   Using an explicit degree-2 trigonometric polynomial `P_{4,1}` (`H = 2 = b - 2`), exact
   complex coboundary factorization `P_{4,1} + Δ₄ g_{4,1} = sin²(3π(x - 2/9)) U(x - 2/9)`,
   and pure-kernel Weierstrass–Bernstein certification `U ≥ 1/2` outside `(1/4, 1/2)`, the
   full radian Gaussian at `q = 1/10` achieves a strictly positive Cantor threshold for both
   interior digits `a = 1` and `a = 2`.
5. **Universal `1 / (b - 1)` Wiener Ceiling**:
   For every base `b ≥ 3`, every digit `a : Fin b`, and every finite mean-zero trigonometric
   observable `F`, any Cantor threshold `C` obeys `C ≤ ‖F‖_{A(𝕋)} / (b - 1)`.
-/

open scoped BigOperators
open Filter

namespace CantorGauss

/-! ### 1. Radian Gaussian Observable & Prime/Fixed-Point Negative Witnesses -/

/-- Single-frequency (`h = 1`) radian Gaussian observable
`f_q(x) = 2 ∑_{k ≥ 1} q^(k²) cos(2π k² x)`. -/
noncomputable def radianGauss (q x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)

/-- Base-`b` digit avoidance predicate: the `T_b`-orbit of `x` never enters `(a/b, (a+1)/b)`. -/
def avoidsDigit (b : ℕ) (a : Fin b) (x : ℝ) : Prop :=
  ∀ n : ℕ, ¬ ((a.val : ℝ) / b < Int.fract ((b : ℝ) ^ n * x) ∧
    Int.fract ((b : ℝ) ^ n * x) < ((a.val + 1 : ℕ) : ℝ) / b)

theorem radianGauss_term_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => q ^ k) (summable_geometric_of_lt_one hq0 hq1) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  have hcos : |Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
  have hpow : q ^ ((k + 1) ^ 2) ≤ q ^ k :=
    pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  nlinarith [pow_nonneg hq0 ((k + 1) ^ 2)]

private theorem periodic_add_int {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x) (k : ℤ) (x : ℝ) :
    f (x + k) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
  | pred n ih =>
    have h1 := hper (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    have h2 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [h2] at h1
    rw [← h1, ih]

theorem radianGauss_periodic (q x : ℝ) : radianGauss q (x + 1) = radianGauss q x := by
  unfold radianGauss
  apply congrArg (2 * ·)
  apply tsum_congr
  intro k
  apply congrArg (q ^ ((k + 1) ^ 2) * ·)
  rw [show 2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (x + 1) =
    2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x + (((k + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

theorem radianGauss_neg (q x : ℝ) : radianGauss q (-x) = radianGauss q x := by
  unfold radianGauss
  apply congrArg (2 * ·)
  apply tsum_congr
  intro k
  apply congrArg (q ^ ((k + 1) ^ 2) * ·)
  rw [show 2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (-x) =
    -(2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * x) by ring, Real.cos_neg]

/-- Uniform average of `f` over the punctured `p`-grid `{j / p : 1 ≤ j ≤ p - 1}`. -/
noncomputable def primeOrbitAvg (p : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ j : Fin (p - 1), f (((j.val + 1 : ℕ) : ℝ) / p)) / ((p - 1 : ℕ) : ℝ)

/-- Digit set `D_m(b) = {⌊j b / m⌋ : 1 ≤ j < m}` of the `m`-grid in base `b`. -/
def gridAvoidsDigit (m b a : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < m → (j * b) / m ≠ a

private theorem fract_mul_div_eq {m b : ℕ} (hm : 0 < m) (n j : ℕ) :
    Int.fract ((b : ℝ) ^ n * ((j : ℝ) / m)) = (((b ^ n * j) % m : ℕ) : ℝ) / m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdiv : b ^ n * j = m * ((b ^ n * j) / m) + (b ^ n * j) % m := (Nat.div_add_mod _ _).symm
  have hcast : (b : ℝ) ^ n * ((j : ℝ) / m) =
      (((b ^ n * j) / m : ℕ) : ℤ) + (((b ^ n * j) % m : ℕ) : ℝ) / m := by
    have h1 : (b : ℝ) ^ n * (j : ℝ) = ((b ^ n * j : ℕ) : ℝ) := by push_cast; rfl
    have hdivR : ((b ^ n * j : ℕ) : ℝ) =
        (m : ℝ) * (((b ^ n * j) / m : ℕ) : ℝ) + (((b ^ n * j) % m : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [mul_div_assoc', h1, hdivR, Int.cast_natCast]
    field_simp [hmR]
  rw [hcast, Int.fract_intCast_add]
  refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
  rw [div_lt_one (by exact_mod_cast hm)]
  exact_mod_cast Nat.mod_lt (b ^ n * j) hm

/-- If `gcd(m, b) = 1` and `gridAvoidsDigit m b a`, then every point `j / m` (`1 ≤ j < m`)
avoids base-`b` digit `a` along its entire `T_b`-orbit. -/
theorem grid_point_avoidsDigit {m b : ℕ} (hb : 0 < b) (hm : 2 ≤ m) (hcop : Nat.Coprime m b)
    {a : Fin b} (havoid : gridAvoidsDigit m b a.val) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    avoidsDigit b a ((j : ℝ) / m) := by
  intro n
  rw [fract_mul_div_eq (by omega : 0 < m)]
  set r := (b ^ n * j) % m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hdvd : m ∣ b ^ n * j := Nat.dvd_of_mod_eq_zero hr0
    have hcop_pow : Nat.Coprime m (b ^ n) := hcop.pow_right n
    have hdvd_j : m ∣ j := hcop_pow.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hdvd_j
    omega
  have hne : (r * b) / m ≠ a.val := havoid r hr_pos hr_lt
  intro ⟨hlo, hhi⟩
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_lt_div_iff₀ hbR hmR] at hlo
  rw [div_lt_div_iff₀ hmR hbR] at hhi
  have hloN : a.val * m < r * b := by exact_mod_cast hlo
  have hhiN : r * b < (a.val + 1) * m := by exact_mod_cast hhi
  have hdiv_eq : (r * b) / m = a.val := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hhiN)
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr hloN.le
  exact hne hdiv_eq

/-- For `gcd(p, b) = 1` with `p ≥ 2`, `primeOrbitAvg p` is `T_b`-invariant on 1-periodic functions. -/
theorem primeOrbitAvg_shift_invariant {p b : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p b)
    {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x) :
    primeOrbitAvg p (fun x => f ((b : ℝ) * x)) = primeOrbitAvg p f := by
  have hperZ : ∀ (k : ℤ) (x : ℝ), f (x + k) = f x := periodic_add_int hper
  have hcop' : Nat.Coprime b p := hcop.symm
  -- Bijection `j ↦ ((b * (j + 1)) % p) - 1` on `Fin (p - 1)`
  have hmod_pos : ∀ j : Fin (p - 1), 1 ≤ (b * (j.val + 1)) % p := by
    intro j
    by_contra h0
    have hzero : (b * (j.val + 1)) % p = 0 := by omega
    have hdvd : p ∣ b * (j.val + 1) := Nat.dvd_of_mod_eq_zero hzero
    have hdvd2 : p ∣ j.val + 1 := hcop.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hdvd2
    omega
  let φ : Fin (p - 1) → Fin (p - 1) := fun j =>
    ⟨(b * (j.val + 1)) % p - 1, by
      have h1 := Nat.mod_lt (b * (j.val + 1)) (by omega : 0 < p)
      have h2 := hmod_pos j
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    dsimp [φ] at hval
    have h1 := hmod_pos j₁
    have h2 := hmod_pos j₂
    have hmod_eq : (b * (j₁.val + 1)) % p = (b * (j₂.val + 1)) % p := by omega
    have hcong : b * (j₁.val + 1) ≡ b * (j₂.val + 1) [MOD p] := hmod_eq
    have hcong2 : j₁.val + 1 ≡ j₂.val + 1 [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop hcong
    have hlt1 : j₁.val + 1 < p := by omega
    have hlt2 : j₂.val + 1 < p := by omega
    have heq2 : j₁.val + 1 = j₂.val + 1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcong2
      exact hcong2
    exact Fin.ext (by omega)
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  unfold primeOrbitAvg
  congr 1
  have hterm : ∀ j : Fin (p - 1),
      f ((b : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) = f ((((φ j).val + 1 : ℕ) : ℝ) / p) := by
    intro j
    have hmR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hpos := hmod_pos j
    have hphi_val : (φ j).val + 1 = (b * (j.val + 1)) % p := by dsimp [φ]; omega
    have hdiv := (Nat.div_add_mod (b * (j.val + 1)) p).symm
    have harg : (b : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p) =
        ((((φ j).val + 1 : ℕ) : ℝ) / p) + (((b * (j.val + 1)) / p : ℕ) : ℤ) := by
      have hdivR : ((b * (j.val + 1) : ℕ) : ℝ) =
          (p : ℝ) * (((b * (j.val + 1)) / p : ℕ) : ℝ) + (((b * (j.val + 1)) % p : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [hphi_val, mul_div_assoc', show (b : ℝ) * ((j.val + 1 : ℕ) : ℝ) =
        ((b * (j.val + 1) : ℕ) : ℝ) by push_cast; rfl, hdivR, Int.cast_natCast]
      field_simp [hmR]
      ring
    rw [harg, hperZ]
  simp_rw [hterm]
  exact Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)

theorem primeOrbitAvg_coboundary_zero {p b : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p b)
    {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x) :
    primeOrbitAvg p (fun x => g ((b : ℝ) * x) - g x) = 0 := by
  have hsplit : primeOrbitAvg p (fun x => g ((b : ℝ) * x) - g x) =
      primeOrbitAvg p (fun x => g ((b : ℝ) * x)) - primeOrbitAvg p g := by
    unfold primeOrbitAvg
    rw [Finset.sum_sub_distrib, sub_div]
  rw [hsplit, primeOrbitAvg_shift_invariant hp hcop hper, sub_self]

/-- Exact root-of-unity sum over `j = 1, …, p - 1`: equals `p - 1` if `p ∣ n`, else `-1`. -/
theorem sum_cos_punctured_grid {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ j : Fin (p - 1), Real.cos (2 * Real.pi * (n : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) =
      if p ∣ n then ((p - 1 : ℕ) : ℝ) else -1 := by
  -- Use complex geometric sum `∑_{j=0}^{p-1} ζ^j` where `ζ = exp(2π i n / p)`
  set ζ : ℂ := Complex.exp (2 * Real.pi * (n : ℂ) / (p : ℂ) * Complex.I)
  have hζ_pow : ∀ j : ℕ, ζ ^ j = Complex.exp (2 * Real.pi * (n : ℂ) * (j : ℂ) / (p : ℂ) * Complex.I) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_full : ∑ j ∈ Finset.range p, ζ ^ j = if p ∣ n then (p : ℂ) else 0 := by
    by_cases hdvd : p ∣ n
    · simp only [hdvd, ↓reduceIte]
      rcases hdvd with ⟨m, rfl⟩
      have hζ1 : ζ = 1 := by
        dsimp [ζ]
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have harg : 2 * ↑Real.pi * ((p * m : ℕ) : ℂ) / (p : ℂ) * Complex.I =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hpC]
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
      simp [hζ1]
    · simp only [hdvd, ↓reduceIte]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have hmul : (n : ℂ) = (k : ℂ) * (p : ℂ) := by
          have h2 : (2 * ↑Real.pi * (n : ℂ) / (p : ℂ)) * Complex.I =
              ((k : ℂ) * (2 * ↑Real.pi)) * Complex.I := by linear_combination hk
          have h3 := mul_right_cancel₀ hI h2
          have h4 : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
            have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
            apply mul_left_cancel₀ h2pi
            linear_combination h3
          exact (div_eq_iff hpC).mp h4
        have hmulZ : (n : ℤ) = k * (p : ℤ) := by exact_mod_cast hmul
        have hk_nn : 0 ≤ k := by
          have : (0 : ℤ) ≤ k * (p : ℤ) := by omega
          nlinarith
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
        have hnat : n = k.toNat * p := by
          have : (n : ℤ) = ((k.toNat * p : ℕ) : ℤ) := by push_cast; rw [hk_eq]; exact hmulZ
          exact_mod_cast this
        exact hdvd ⟨k.toNat, by rw [mul_comm]; exact hnat⟩
      have hζp : ζ ^ p = 1 := by
        rw [hζ_pow]
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have harg : 2 * ↑Real.pi * (n : ℂ) * (p : ℂ) / (p : ℂ) * Complex.I =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hpC]
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
      have hgeom := geom_sum_mul ζ p
      rw [hζp, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  -- Take real part and subtract the `j = 0` term (`ζ^0 = 1`)
  have hsplit : ∑ j ∈ Finset.range p, ζ ^ j = 1 + ∑ j : Fin (p - 1), ζ ^ (j.val + 1) := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
    conv_lhs => rw [hp_eq]
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j => ζ ^ (j + 1)) (p - 1)).symm
  have hre : (∑ j : Fin (p - 1), ζ ^ (j.val + 1)).re =
      ∑ j : Fin (p - 1), Real.cos (2 * Real.pi * (n : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hζ_pow]
    have harg : (2 * ↑Real.pi * (n : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (p : ℂ) * Complex.I) =
        ((2 * Real.pi * (n : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [← hre]
  have hsub : ∑ j : Fin (p - 1), ζ ^ (j.val + 1) = (if p ∣ n then (p : ℂ) else 0) - 1 := by
    linear_combination hsum_full - hsplit
  rw [hsub]
  split_ifs with hdvd
  · simp [Nat.cast_sub (by omega : 1 ≤ p)]
  · simp

/-- If a summable series `∑' k, g k` has every `m`-block strictly negative, then `∑' k, g k < 0`. -/
private theorem tsum_neg_of_block_neg {m : ℕ} (hm : 0 < m) {g : ℕ → ℝ} (hg : Summable g)
    (hB : ∀ r : ℕ, ∑ s ∈ Finset.range m, g (m * r + s) < 0) :
    ∑' k : ℕ, g k < 0 := by
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (nhds (∑' k, g k)) :=
    hg.hasSum.tendsto_sum_nat
  have hmul : Tendsto (fun M : ℕ => m * M) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun M hM => by nlinarith⟩
  have hsub : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (m * M), g k) atTop (nhds (∑' k, g k)) :=
    hlim.comp hmul
  have hblock : ∀ M : ℕ, ∑ k ∈ Finset.range (m * M), g k =
      ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range m, g (m * r + s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hle : ∀ᶠ M : ℕ in atTop,
      ∑ k ∈ Finset.range (m * M), g k ≤ ∑ s ∈ Finset.range m, g (m * 0 + s) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [hblock M]
    cases M with
    | zero => omega
    | succ M' =>
      rw [Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range M', ∑ s ∈ Finset.range m, g (m * (x + 1) + s) ≤ 0 :=
        Finset.sum_nonpos fun x _ => (hB (x + 1)).le
      linarith
  exact (le_of_tendsto hsub hle).trans_lt (hB 0)

/-- **Prime Grid Lemma**: for every prime `p` and every `q ∈ (0, 1)`, the average of
`radianGauss q` over `{j / p : 1 ≤ j < p}` is strictly negative. -/
theorem radianGauss_primeOrbitAvg_neg {p : ℕ} (hp : Nat.Prime p) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    primeOrbitAvg p (radianGauss q) < 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  unfold primeOrbitAvg
  rw [div_lt_iff₀ hp1_pos, zero_mul]
  -- Exchange finite sum over `j : Fin (p - 1)` with `∑' k : ℕ`
  let g : ℕ → ℝ := fun k =>
    q ^ ((k + 1) ^ 2) * (if p ∣ (k + 1) then ((p - 1 : ℕ) : ℝ) else -1)
  have hsum_comm :
      ∑ j : Fin (p - 1), radianGauss q (((j.val + 1 : ℕ) : ℝ) / p) = 2 * ∑' k : ℕ, g k := by
    unfold radianGauss
    rw [← Finset.mul_sum]
    apply congrArg (2 * ·)
    rw [← Summable.tsum_finsetSum (fun j _ => radianGauss_term_summable hq0.le hq1 _)]
    apply tsum_congr
    intro k
    dsimp [g]
    rw [← Finset.mul_sum, sum_cos_punctured_grid hp2]
    have hdvd_iff : p ∣ (k + 1) ^ 2 ↔ p ∣ (k + 1) :=
      ⟨fun h => hp.dvd_of_dvd_pow h, fun h => dvd_pow h (by decide)⟩
    simp only [hdvd_iff]
  rw [hsum_comm]
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (p : ℝ) * q ^ k)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (p : ℝ)) ?_
    intro k
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
    have hpow : q ^ ((k + 1) ^ 2) ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    have hcoef : |if p ∣ (k + 1) then ((p - 1 : ℕ) : ℝ) else -1| ≤ (p : ℝ) := by
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : p - 1 ≤ p)
      · rw [abs_neg, abs_one]
        exact_mod_cast (by omega : 1 ≤ p)
    have hqnn : 0 ≤ q ^ ((k + 1) ^ 2) := pow_nonneg hq0.le _
    nlinarith
  have hB_neg : ∀ r : ℕ, ∑ s ∈ Finset.range p, g (p * r + s) < 0 := by
    intro r
    have hsplit : ∑ s ∈ Finset.range p, g (p * r + s) =
        (∑ s ∈ Finset.range (p - 1), g (p * r + s)) + g (p * r + (p - 1)) := by
      rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [hsplit]
    have htop : g (p * r + (p - 1)) = ((p - 1 : ℕ) : ℝ) * q ^ ((p * (r + 1)) ^ 2) := by
      dsimp [g]
      have heq : p * r + (p - 1) + 1 = p * (r + 1) := by
        have : p * r + p = p * (r + 1) := by ring
        omega
      rw [heq]
      simp only [dvd_mul_right, ↓reduceIte, mul_comm]
    have hrest : ∀ s ∈ Finset.range (p - 1),
        g (p * r + s) < -q ^ ((p * (r + 1)) ^ 2) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hndvd : ¬ p ∣ (p * r + s + 1) := by
        intro hdvd
        have h1 : p ∣ s + 1 := by
          have : p * r + s + 1 = p * r + (s + 1) := by omega
          rw [this] at hdvd
          exact (Nat.dvd_add_right (dvd_mul_right p r)).mp hdvd
        have := Nat.le_of_dvd (by omega) h1
        omega
      dsimp [g]
      simp only [hndvd, ↓reduceIte, mul_neg_one]
      have hsq_lt : (p * r + s + 1) ^ 2 < (p * (r + 1)) ^ 2 := by
        have hlin : p * r + s + 1 < p * (r + 1) := by
          have : p * (r + 1) = p * r + p := by ring
          omega
        exact Nat.pow_lt_pow_left hlin (by decide)
      have hpow_lt : q ^ ((p * (r + 1)) ^ 2) < q ^ ((p * r + s + 1) ^ 2) :=
        pow_lt_pow_right_of_lt_one₀ hq0 hq1 hsq_lt
      linarith
    have hnonempty : (Finset.range (p - 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (by omega)
    have hsum_lt : ∑ s ∈ Finset.range (p - 1), g (p * r + s) <
        ∑ _s ∈ Finset.range (p - 1), (-q ^ ((p * (r + 1)) ^ 2)) :=
      Finset.sum_lt_sum_of_nonempty hnonempty hrest
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    rw [htop]
    linarith
  have htsum_neg : ∑' k : ℕ, g k < 0 := tsum_neg_of_block_neg hp.pos hg_sum hB_neg
  linarith

/-- Base-6 fixed-point witness: `radianGauss q (2/5) < 0` and `radianGauss q (3/5) < 0` for all `q ∈ (0, 1)`. -/
theorem radianGauss_two_fifths_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    radianGauss q (2 / 5) < 0 := by
  have hcos45 : Real.cos (4 * Real.pi / 5) ≤ -1 / 2 := by
    have hle : Real.cos (4 * Real.pi / 5) ≤ Real.cos (2 * Real.pi / 3) :=
      Real.antitoneOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    linarith
  have hcos_mod5 : ∀ n : ℕ, ¬ 5 ∣ n →
      Real.cos (2 * Real.pi * ((n ^ 2 : ℕ) : ℝ) * (2 / 5 : ℝ)) = Real.cos (4 * Real.pi / 5) := by
    intro n hndvd
    have hsq_mod : (2 * n ^ 2) % 5 = 2 ∨ (2 * n ^ 2) % 5 = 3 := by
      have : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases this with h | h | h | h <;> simp [Nat.mul_mod, Nat.pow_mod, h]
    have hdiv := (Nat.div_add_mod (2 * n ^ 2) 5).symm
    have harg : 2 * Real.pi * ((n ^ 2 : ℕ) : ℝ) * (2 / 5 : ℝ) =
        2 * Real.pi * (((2 * n ^ 2) % 5 : ℕ) : ℝ) / 5 +
        (((2 * n ^ 2) / 5 : ℕ) : ℝ) * (2 * Real.pi) := by
      have h1 : 2 * Real.pi * ((n ^ 2 : ℕ) : ℝ) * (2 / 5 : ℝ) =
          2 * Real.pi * ((2 * n ^ 2 : ℕ) : ℝ) / 5 := by push_cast; ring
      have hdivR : ((2 * n ^ 2 : ℕ) : ℝ) =
          5 * (((2 * n ^ 2) / 5 : ℕ) : ℝ) + (((2 * n ^ 2) % 5 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [h1, hdivR]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    rcases hsq_mod with hr | hr
    · rw [hr]; push_cast; congr 1; ring
    · rw [hr]; push_cast
      rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  let g : ℕ → ℝ := fun k =>
    q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (2 / 5 : ℝ))
  have hg_sum : Summable g := radianGauss_term_summable hq0.le hq1 (2 / 5)
  have hB_neg : ∀ r : ℕ, ∑ s ∈ Finset.range 5, g (5 * r + s) < 0 := by
    intro r
    have h4 : g (5 * r + 4) = q ^ ((5 * (r + 1)) ^ 2) := by
      dsimp [g]
      have heq : 5 * r + 4 + 1 = 5 * (r + 1) := by ring
      rw [heq]
      have harg : 2 * Real.pi * (((5 * (r + 1)) ^ 2 : ℕ) : ℝ) * (2 / 5 : ℝ) =
          (((2 * 5 * (r + 1) ^ 2 : ℕ) : ℝ)) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_nat_mul_two_pi, mul_one]
    have hterm : ∀ s : ℕ, s ≤ 3 → g (5 * r + s) < -(1 / 2 : ℝ) * q ^ ((5 * (r + 1)) ^ 2) := by
      intro s hs
      have hndvd : ¬ 5 ∣ (5 * r + s + 1) := by omega
      dsimp [g]
      rw [hcos_mod5 (5 * r + s + 1) hndvd]
      have hsq : (5 * r + s + 1) ^ 2 < (5 * (r + 1)) ^ 2 :=
        Nat.pow_lt_pow_left (by omega : 5 * r + s + 1 < 5 * (r + 1)) (by decide)
      have hpow := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hsq
      have hqpos : 0 < q ^ ((5 * r + s + 1) ^ 2) := pow_pos hq0 _
      nlinarith
    have h0 := hterm 0 (by decide)
    have h1 := hterm 1 (by decide)
    have h2 := hterm 2 (by decide)
    have h3 := hterm 3 (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [h4]
    have hqpos : 0 < q ^ ((5 * (r + 1)) ^ 2) := pow_pos hq0 _
    linarith
  have htsum_neg : ∑' k : ℕ, g k < 0 := tsum_neg_of_block_neg (by decide) hg_sum hB_neg
  have hrad : radianGauss q (2 / 5) = 2 * ∑' k : ℕ, g k := rfl
  rw [hrad]
  linarith

theorem radianGauss_three_fifths_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    radianGauss q (3 / 5) < 0 := by
  have heq : radianGauss q (3 / 5) = radianGauss q (2 / 5) := by
    rw [show (3 / 5 : ℝ) = -(2 / 5 : ℝ) + 1 by ring, radianGauss_periodic, radianGauss_neg]
  rw [heq]
  exact radianGauss_two_fifths_neg hq0 hq1

/-! ### 2. All-Base Uniqueness of `(b, a) = (3, 1)` for `h = 1` Radian Gaussian -/

section AllBaseWitnesses

/-- Primorial `P(n) = ∏_{p ≤ n prime} p`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

/-- Elementary Bertrand induction: `P(n) > (n + 1)^3` for all `n ≥ 11`. -/
theorem primorial_gt_cube : ∀ n : ℕ, 11 ≤ n → (n + 1) ^ 3 < primorial n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h12 : n ≤ 12
    · have h11 : primorial 11 = 2310 := by decide
      have h12v : primorial 12 = 2310 := by decide
      interval_cases n
      · rw [h11]; norm_num
      · rw [h12v]; norm_num
    · by_cases h21 : n ≤ 21
      · have h13 : primorial 13 = 30030 := by decide
        have hsub : (Finset.range 14).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        have hle : primorial 13 ≤ primorial n := by
          unfold primorial
          rw [← Finset.prod_sdiff hsub]
          have hpos : 1 ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime \
              (Finset.range 14).filter Nat.Prime, p :=
            Finset.one_le_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_le
          exact Nat.le_mul_of_pos_left _ hpos
        have hcube : (n + 1) ^ 3 ≤ 22 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · -- `n ≥ 22`: apply Bertrand's postulate to `m = n / 2 ≥ 11`
        set m := n / 2
        have hm11 : 11 ≤ m := by omega
        have hm_lt : m < n := by omega
        have hih := ih m hm_lt hm11
        obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
        have hq_mem : q ∈ (Finset.range (n + 1)).filter Nat.Prime := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hq_prime⟩
        have hq_not_m : q ∉ (Finset.range (m + 1)).filter Nat.Prime := by
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        have hsub : insert q ((Finset.range (m + 1)).filter Nat.Prime) ⊆
            (Finset.range (n + 1)).filter Nat.Prime := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hq_mem
          · rw [Finset.mem_filter, Finset.mem_range] at hp' ⊢
            exact ⟨by omega, hp'.2⟩
        have hmul_le : q * primorial m ≤ primorial n := by
          have h1 : ∏ p ∈ insert q ((Finset.range (m + 1)).filter Nat.Prime), p =
              q * primorial m := by
            rw [Finset.prod_insert hq_not_m]; rfl
          rw [← h1]
          unfold primorial
          rw [← Finset.prod_sdiff hsub]
          have hpos : 1 ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime \
              insert q ((Finset.range (m + 1)).filter Nat.Prime), p :=
            Finset.one_le_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_le
          exact Nat.le_mul_of_pos_left _ hpos
        have hq12 : 12 ≤ q := by omega
        have h2m : n + 1 ≤ 2 * m + 2 := by omega
        have hcube : (n + 1) ^ 3 ≤ 8 * (m + 1) ^ 3 := by
          calc (n + 1) ^ 3 ≤ (2 * m + 2) ^ 3 := Nat.pow_le_pow_left h2m 3
            _ = 8 * (m + 1) ^ 3 := by ring
        nlinarith

/-- For every odd `b ≥ 5`, there exists an odd prime `p < b` not dividing `b`. -/
theorem exists_odd_prime_lt_not_dvd {b : ℕ} (hb5 : 5 ≤ b) (hodd : b % 2 = 1) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ b ∧ p < b := by
  by_cases h3 : ¬ 3 ∣ b
  · exact ⟨3, by decide, le_rfl, h3, by omega⟩
  · push Not at h3
    by_cases h5 : ¬ 5 ∣ b
    · have hb9 : 9 ≤ b := by omega
      exact ⟨5, by decide, by decide, h5, by omega⟩
    · push Not at h5
      have hex : ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ b := by
        obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (b + 1)
        refine ⟨p, hp_prime, by omega, fun hdvd => ?_⟩
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      classical
      obtain ⟨hp_prime, hp3, hp_ndvd⟩ := Nat.find_spec hex
      set p := Nat.find hex
      have hp7 : 7 ≤ p := by
        by_contra hlt
        have : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
        rcases this with h | h | h | h
        · rw [h] at hp_ndvd; exact hp_ndvd h3
        · rw [h] at hp_prime; exact absurd hp_prime (by decide)
        · rw [h] at hp_ndvd; exact hp_ndvd h5
        · rw [h] at hp_prime; exact absurd hp_prime (by decide)
      -- Apply Bertrand's postulate to `m = (p - 1) / 2 ≥ 3`
      obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
      have hq_lt_p : q < p := by omega
      have hq5 : 5 ≤ q := by
        have hq4 : 4 ≤ q := by omega
        by_contra hlt
        have : q = 4 := by omega
        subst this
        exact absurd hq_prime (by decide)
      have hq_dvd : q ∣ b := by
        by_contra hndvd
        exact Nat.find_min hex hq_lt_p ⟨hq_prime, by omega, hndvd⟩
      have hcop3q : Nat.Coprime 3 q := by
        rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
        intro hdvd
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq_prime).mp hdvd
        omega
      have h3q_dvd : 3 * q ∣ b := hcop3q.mul_dvd_of_dvd_of_dvd h3 hq_dvd
      have h3q_le : 3 * q ≤ b := Nat.le_of_dvd (by omega) h3q_dvd
      exact ⟨p, hp_prime, hp3, hp_ndvd, by omega⟩

/-- For odd `b ≥ 5` and any odd prime `p < b`, the `p`-grid avoids the middle digit `(b - 1) / 2`. -/
theorem odd_prime_avoids_middle {b p : ℕ} (hodd_b : b % 2 = 1) (hp_odd : p % 2 = 1) (hpb : p < b) :
    gridAvoidsDigit p b ((b - 1) / 2) := by
  intro j hj1 hjp heq
  have hp_pos : 0 < p := by omega
  have hlo : ((b - 1) / 2) * p ≤ j * b := by
    rw [← heq]; exact Nat.div_mul_le_self (j * b) p
  have hhi : j * b < ((b - 1) / 2 + 1) * p := by
    rw [add_mul, one_mul, ← heq]; exact Nat.lt_div_mul_add hp_pos
  have h2b : 2 * ((b - 1) / 2) = b - 1 := by omega
  have h2b1 : 2 * ((b - 1) / 2 + 1) = b + 1 := by omega
  have hbp : (b - 1) * p + p = b * p := by
    have : b = (b - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h2lo : (b - 1) * p ≤ 2 * j * b := by nlinarith
  have h2hi : 2 * j * b < (b + 1) * p := by nlinarith
  have hne : 2 * j ≠ p := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 * j + 1 ≤ p := by omega
    nlinarith
  · have : p + 1 ≤ 2 * j := by omega
    nlinarith

/-- Two-prime disjointness: if distinct primes `p₁, p₂` satisfy `p₁ * p₂ < b`, then no digit `a`
appears in both `D_{p₁}(b)` and `D_{p₂}(b)`. -/
theorem two_primes_disjoint_digits {b p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) (hprod : p₁ * p₂ < b) (a : ℕ) :
    gridAvoidsDigit p₁ b a ∨ gridAvoidsDigit p₂ b a := by
  by_contra hboth
  push Not at hboth
  unfold gridAvoidsDigit at hboth
  push Not at hboth
  rcases hboth with ⟨⟨j₁, hj₁1, hj₁p, heq₁⟩, ⟨j₂, hj₂1, hj₂p, heq₂⟩⟩
  have h1lo : a * p₁ ≤ j₁ * b := by rw [← heq₁]; exact Nat.div_mul_le_self _ _
  have h1hi : j₁ * b < (a + 1) * p₁ := by rw [add_mul, one_mul, ← heq₁]; exact Nat.lt_div_mul_add hp₁.pos
  have h2lo : a * p₂ ≤ j₂ * b := by rw [← heq₂]; exact Nat.div_mul_le_self _ _
  have h2hi : j₂ * b < (a + 1) * p₂ := by rw [add_mul, one_mul, ← heq₂]; exact Nat.lt_div_mul_add hp₂.pos
  have hneq : j₁ * p₂ ≠ j₂ * p₁ := by
    intro h
    have hdvd : p₁ ∣ j₁ * p₂ := ⟨j₂, by linarith⟩
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hdvd_j₁ : p₁ ∣ j₁ := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) hdvd_j₁
    omega
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have h1 : (j₁ * p₂ + 1) * b ≤ j₂ * p₁ * b := Nat.mul_le_mul_right b (by omega)
    nlinarith
  · have h1 : (j₂ * p₁ + 1) * b ≤ j₁ * p₂ * b := Nat.mul_le_mul_right b (by omega)
    nlinarith

/-- Computable prime witness finder for all 35 even bases `8 ≤ b ≤ 76`. -/
private def smallEvenCheck : Bool :=
  (List.range 35).all fun k =>
    let b := 2 * k + 8
    (List.range b).all fun a =>
      [3, 5, 7, 11, 13].any fun p =>
        (b % p != 0) && (List.range (p - 1)).all fun j => ((j + 1) * b) / p != a

private theorem smallEvenCheck_true : smallEvenCheck = true := by decide

private theorem small_even_witness {b : ℕ} (hb8 : 8 ≤ b) (hb76 : b ≤ 76) (heven : b % 2 = 0)
    (a : ℕ) (ha : a < b) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ b ∧ gridAvoidsDigit p b a := by
  have hk : (b - 8) / 2 < 35 := by omega
  have hchk := smallEvenCheck_true
  unfold smallEvenCheck at hchk
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hchk
  have hrow := hchk ((b - 8) / 2) hk a (by omega)
  rcases hrow with ⟨p, hp_mem, hmod, hav⟩
  have hb_eq : 2 * ((b - 8) / 2) + 8 = b := by omega
  rw [hb_eq] at hmod hav
  have hp_prime : Nat.Prime p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨p, hp_prime, fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd), ?_⟩
  intro j hj1 hjp
  have := hav (j - 1) (by omega)
  rwa [show j - 1 + 1 = j by omega] at this

/-- For every even `b ≥ 8` and every digit `a < b`, there is a prime `p ∤ b` avoiding `a`. -/
theorem even_base_ge_eight_witness {b : ℕ} (hb8 : 8 ≤ b) (heven : b % 2 = 0) (a : ℕ) (ha : a < b) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ b ∧ gridAvoidsDigit p b a := by
  by_cases hsmall : b ≤ 76
  · exact small_even_witness hb8 hsmall heven a ha
  · -- `b ≥ 78`: take the two smallest odd primes `p₁ < p₂` not dividing `b`
    have hex1 : ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ b := by
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (b + 1)
      exact ⟨p, hp_prime, by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
    classical
    obtain ⟨hp₁_prime, hp₁_3, hp₁_ndvd⟩ := Nat.find_spec hex1
    set p₁ := Nat.find hex1
    have hex2 : ∃ p, Nat.Prime p ∧ p₁ < p ∧ ¬ p ∣ b := by
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max b p₁ + 1)
      exact ⟨p, hp_prime, by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
    obtain ⟨hp₂_prime, hp₁_lt_p₂, hp₂_ndvd⟩ := Nat.find_spec hex2
    set p₂ := Nat.find hex2
    have hprod_lt : p₁ * p₂ < b := by
      by_cases hp2_le11 : p₂ ≤ 11
      · have hp1_le7 : p₁ ≤ 10 := by omega
        -- Actually `p₁ < p₂ ≤ 11` and both prime, so `p₁ ≤ 7, p₂ ≤ 11`, `p₁ * p₂ ≤ 77 < 78 ≤ b`
        have : p₁ ≤ 7 := by
          by_contra hgt
          have : p₁ = 8 ∨ p₁ = 9 ∨ p₁ = 10 := by omega
          rcases this with h | h | h <;> rw [h] at hp₁_prime <;> exact absurd hp₁_prime (by decide)
        have hb78 : 78 ≤ b := by omega
        nlinarith
      · -- `p₂ ≥ 13`: every prime `q ≤ p₂ - 1` except `p₁` divides `b`, so `primorial (p₂ - 1) ∣ b * p₁`
        have hp2_13 : 13 ≤ p₂ := by
          have : 12 ≤ p₂ := by omega
          by_contra hlt
          have : p₂ = 12 := by omega
          rw [this] at hp₂_prime
          exact absurd hp₂_prime (by decide)
        have hdvd_prim : primorial (p₂ - 1) ∣ b * p₁ := by
          unfold primorial
          -- Every prime `q ∈ (range p₂).filter Nat.Prime` divides `b * p₁` and distinct primes are coprime
          have hall : ∀ q ∈ (Finset.range (p₂ - 1 + 1)).filter Nat.Prime, q ∣ b * p₁ := by
            intro q hq
            rw [Finset.mem_filter, Finset.mem_range] at hq
            rcases hq with ⟨hq_lt, hq_prime⟩
            by_cases hq2 : q = 2
            · subst hq2
              exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero heven) p₁
            · have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
              by_cases hqp1 : q = p₁
              · rw [hqp1]; exact dvd_mul_left p₁ b
              · by_cases hlt1 : q < p₁
                · have : q ∣ b := by
                    by_contra hnd; exact Nat.find_min hex1 hlt1 ⟨hq_prime, hq3, hnd⟩
                  exact dvd_mul_of_dvd_left this p₁
                · have hgt1 : p₁ < q := by omega
                  have : q ∣ b := by
                    by_contra hnd; exact Nat.find_min hex2 (by omega : q < p₂) ⟨hq_prime, hgt1, hnd⟩
                  exact dvd_mul_of_dvd_left this p₁
          -- Product of pairwise coprime divisors divides `b * p₁`
          suffices hgen : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → (∀ q ∈ s, q ∣ b * p₁) →
              (∏ q ∈ s, q) ∣ b * p₁ from
            hgen _ (fun q hq => (Finset.mem_filter.mp hq).2) hall
          intro s
          induction s using Finset.induction with
          | empty => intro _ _; simp
          | insert q s hqs ih =>
            intro hprimes hdvds
            rw [Finset.prod_insert hqs]
            have hqp := hprimes q (Finset.mem_insert_self _ _)
            have hqd := hdvds q (Finset.mem_insert_self _ _)
            have hsd := ih (fun r hr => hprimes r (Finset.mem_insert_of_mem hr))
              (fun r hr => hdvds r (Finset.mem_insert_of_mem hr))
            have hcop : Nat.Coprime q (∏ r ∈ s, r) :=
              Nat.Coprime.prod_right fun r hr =>
                (Nat.coprime_primes hqp (hprimes r (Finset.mem_insert_of_mem hr))).mpr
                  (fun h => hqs (h ▸ hr))
            exact hcop.mul_dvd_of_dvd_of_dvd hqd hsd
        have hprim_gt : p₂ ^ 3 < primorial (p₂ - 1) := by
          have := primorial_gt_cube (p₂ - 1) (by omega)
          rwa [show p₂ - 1 + 1 = p₂ by omega] at this
        have hle_bp1 : primorial (p₂ - 1) ≤ b * p₁ :=
          Nat.le_of_dvd (by positivity) hdvd_prim
        have hcube_gt : p₁ ^ 2 * p₂ < p₂ ^ 3 := by
          have hsq : p₁ ^ 2 < p₂ ^ 2 := Nat.pow_lt_pow_left hp₁_lt_p₂ (by decide)
          nlinarith
        nlinarith
    rcases two_primes_disjoint_digits hp₁_prime hp₂_prime (by omega) hprod_lt a with h1 | h2
    · exact ⟨p₁, hp₁_prime, hp₁_ndvd, h1⟩
    · exact ⟨p₂, hp₂_prime, hp₂_ndvd, h2⟩

/-- **Main All-Base Uniqueness Theorem (Theorem 3.1(1)):**
For EVERY integer base `b ≥ 3`, EVERY digit `a : Fin b` with `(b, a.val) ≠ (3, 1)`, every
`q ∈ (0, 1)`, every 1-periodic coboundary `g`, and every constant `C : ℝ`:
if `radianGauss q x + (g (b * x) - g x) ≥ C` holds for all `x` avoiding base-`b` digit `a`,
then **`C < 0`**. Thus `(b, a) = (3, 1)` is the unique base-digit pair admitting a positive
single-frequency (`h = 1`) radian Gaussian Cantor survivor threshold. -/
theorem allBase_radianGauss_threshold_neg {b : ℕ} (hb : 3 ≤ b) (a : Fin b)
    (hne31 : ¬ (b = 3 ∧ a.val = 1)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {C : ℝ} {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x)
    (hcob : ∀ x : ℝ, avoidsDigit b a x → C ≤ radianGauss q x + (g ((b : ℝ) * x) - g x)) :
    C < 0 := by
  -- Helper: any prime `p ∤ b` avoiding `a` yields `C < 0`
  have hfrom_prime : ∀ p : ℕ, Nat.Prime p → ¬ p ∣ b → gridAvoidsDigit p b a.val → C < 0 := by
    intro p hp hndvd hav
    have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hndvd
    have hp2 : 2 ≤ p := hp.two_le
    have havg_ge : C ≤ primeOrbitAvg p (fun x => radianGauss q x + (g ((b : ℝ) * x) - g x)) := by
      unfold primeOrbitAvg
      have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      rw [le_div_iff₀ hp1]
      calc C * ((p - 1 : ℕ) : ℝ)
          = ∑ _j : Fin (p - 1), C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
            hcob _ (grid_point_avoidsDigit (by omega) hp2 hcop hav (by omega) (by omega))
    have hsplit : primeOrbitAvg p (fun x => radianGauss q x + (g ((b : ℝ) * x) - g x)) =
        primeOrbitAvg p (radianGauss q) + primeOrbitAvg p (fun x => g ((b : ℝ) * x) - g x) := by
      unfold primeOrbitAvg; rw [Finset.sum_add_distrib, add_div]
    rw [hsplit, primeOrbitAvg_coboundary_zero hp2 hcop hper, add_zero] at havg_ge
    exact havg_ge.trans_lt (radianGauss_primeOrbitAvg_neg hp hq0 hq1)
  -- Helper: a fixed point `x = r / (b - 1)` avoiding `a` with `radianGauss q x < 0` yields `C < 0`
  have hperZ : ∀ (k : ℤ) (x : ℝ), g (x + k) = g x := periodic_add_int hper
  have hfrom_fixed : ∀ (r : ℕ), 1 ≤ r → r < b - 1 → r ≠ a.val →
      radianGauss q ((r : ℝ) / ((b - 1 : ℕ) : ℝ)) < 0 → C < 0 := by
    intro r hr1 hrb hrne hneg
    set x : ℝ := (r : ℝ) / ((b - 1 : ℕ) : ℝ)
    have hbx : (b : ℝ) * x = x + (r : ℤ) := by
      dsimp [x]
      have hne : ((b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : b - 1 ≠ 0)
      have hb_eq : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
      rw [hb_eq]; push_cast; field_simp [hne]; ring
    have hg0 : g ((b : ℝ) * x) - g x = 0 := by rw [hbx, hperZ, sub_self]
    have havx : avoidsDigit b a x := by
      intro n
      have hpow_x : ∃ k : ℤ, (b : ℝ) ^ n * x = x + k := by
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
          rcases ih with ⟨k, hk⟩
          refine ⟨(r : ℤ) + (b : ℤ) * k, ?_⟩
          rw [pow_succ', mul_assoc, hk, mul_add, hbx]
          push_cast; ring
      rcases hpow_x with ⟨k, hk⟩
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hx1 : x < 1 := by
        dsimp [x]
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < b - 1))]
        exact_mod_cast hrb
      have hfr : Int.fract ((b : ℝ) ^ n * x) = x := by
        rw [hk, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
      rw [hfr]
      rintro ⟨hlo, hhi⟩
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hb1pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
      have hloN : a.val * (b - 1) < r * b := by
        have h1 : (a.val : ℝ) * ((b - 1 : ℕ) : ℝ) < (r : ℝ) * (b : ℝ) := by
          dsimp [x] at hlo
          rw [div_lt_div_iff₀ hbpos hb1pos] at hlo
          exact hlo
        exact_mod_cast h1
      have hhiN : r * b < (a.val + 1) * (b - 1) := by
        have h1 : (r : ℝ) * (b : ℝ) < ((a.val + 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) := by
          dsimp [x] at hhi
          rw [div_lt_div_iff₀ hb1pos hbpos] at hhi
          exact hhi
        exact_mod_cast h1
      have hge : a.val ≤ r := by
        by_contra hlt
        have h1 : r + 1 ≤ a.val := by omega
        have h2 : (r + 1) * (b - 1) ≤ a.val * (b - 1) := Nat.mul_le_mul_right (b - 1) h1
        have h3 : r * b = r * (b - 1) + r := by
          have : b = (b - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        nlinarith
      have hle : r ≤ a.val := by
        by_contra hlt
        have h1 : a.val + 1 ≤ r := by omega
        have h2 : (a.val + 1) * b ≤ r * b := Nat.mul_le_mul_right b h1
        have h3 : (a.val + 1) * (b - 1) < (a.val + 1) * b :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      omega
    have h1 := hcob x havx
    rw [hg0, add_zero] at h1
    exact h1.trans_lt hneg
  by_cases hodd : b % 2 = 1
  · -- Odd base `b ≥ 3`
    by_cases hb3 : b = 3
    · subst hb3
      -- `a.val ∈ {0, 2}`: use `p = 2`, `D_2(3) = {1}`
      have hne1 : a.val ≠ 1 := fun h => hne31 ⟨rfl, h⟩
      refine hfrom_prime 2 (by decide) (by decide) ?_
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this; omega
    · -- Odd `b ≥ 5`
      have hb5 : 5 ≤ b := by omega
      by_cases hmid : a.val = (b - 1) / 2
      · obtain ⟨p, hp_prime, hp3, hp_ndvd, hpb⟩ := exists_odd_prime_lt_not_dvd hb5 hodd
        have hp_odd : p % 2 = 1 := by
          have := hp_prime.eq_two_or_odd
          rcases this with h2 | h1
          · omega
          · exact h1
        have hav := odd_prime_avoids_middle hodd hp_odd hpb
        rw [← hmid] at hav
        exact hfrom_prime p hp_prime hp_ndvd hav
      · -- Use `p = 2`, `D_2(b) = {(b - 1) / 2}`
        refine hfrom_prime 2 (by decide) (by omega) ?_
        intro j hj1 hj2
        have : j = 1 := by omega
        subst this
        have : (1 * b) / 2 = (b - 1) / 2 := by omega
        omega
  · -- Even base `b ≥ 4`
    have heven : b % 2 = 0 := by omega
    by_cases hb4 : b = 4
    · subst hb4
      -- Use fixed points `1/3` (avoids `0, 2, 3`) and `2/3` (avoids `1`)
      have hneg13 : radianGauss q (1 / 3) < 0 := by
        have havg := radianGauss_primeOrbitAvg_neg (p := 3) (by decide) hq0 hq1
        have hsym : radianGauss q (2 / 3) = radianGauss q (1 / 3) := by
          rw [show (2 / 3 : ℝ) = -(1 / 3 : ℝ) + 1 by ring, radianGauss_periodic, radianGauss_neg]
        unfold primeOrbitAvg at havg
        change (∑ j : Fin 2, radianGauss q (((j.val + 1 : ℕ) : ℝ) / (3 : ℕ))) / ((2 : ℕ) : ℝ) < 0 at havg
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at havg
        norm_num at havg
        rw [hsym] at havg
        linarith
      have hneg23 : radianGauss q (2 / 3) < 0 := by
        rw [show (2 / 3 : ℝ) = -(1 / 3 : ℝ) + 1 by ring, radianGauss_periodic, radianGauss_neg]
        exact hneg13
      by_cases ha1 : a.val = 1
      · exact hfrom_fixed 2 (by decide) (by decide) (by omega) (by simpa using hneg23)
      · exact hfrom_fixed 1 (by decide) (by decide) (by omega) (by simpa using hneg13)
    · by_cases hb6 : b = 6
      · subst hb6
        by_cases ha2 : a.val = 2
        · exact hfrom_fixed 3 (by decide) (by decide) (by omega)
            (by simpa using radianGauss_three_fifths_neg hq0 hq1)
        · exact hfrom_fixed 2 (by decide) (by decide) (by omega)
            (by simpa using radianGauss_two_fifths_neg hq0 hq1)
      · -- Even `b ≥ 8`
        have hb8 : 8 ≤ b := by omega
        obtain ⟨p, hp_prime, hp_ndvd, hav⟩ := even_base_ge_eight_witness hb8 heven a.val a.isLt
        exact hfrom_prime p hp_prime hp_ndvd hav

end AllBaseWitnesses

/-! ### 3. Prime-`(b - 1)` Edge-Digit Obstruction at Bandwidth `H = b - 2` -/

section PrimeEdgeObstruction

/-- Real mean-zero trigonometric polynomial of bandwidth `H`:
`P_c(x) = ∑_{h=1}^H Re(c_h e(h x))`. -/
noncomputable def radianTrigPoly (H : ℕ) (c : Fin H → ℂ) (x : ℝ) : ℝ :=
  ∑ h : Fin H, (c h * Complex.exp (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * x * Complex.I)).re

/-- Multi-frequency radian Gaussian observable `F_{q, c}(x) = 2 ∑_{k ≥ 1} q^(k²) P_c(k² x)`. -/
noncomputable def radianGaussMulti (H : ℕ) (c : Fin H → ℂ) (q x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * radianTrigPoly H c ((((k + 1) ^ 2 : ℕ) : ℝ) * x)

theorem radianTrigPoly_abs_le (H : ℕ) (c : Fin H → ℂ) (x : ℝ) :
    |radianTrigPoly H c x| ≤ ∑ h : Fin H, ‖c h‖ := by
  unfold radianTrigPoly
  calc |∑ h : Fin H, (c h * Complex.exp (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * x * Complex.I)).re|
      ≤ ∑ h : Fin H, |(c h * Complex.exp (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * x * Complex.I)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : Fin H, ‖c h * Complex.exp (2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * x * Complex.I)‖ :=
        Finset.sum_le_sum fun h _ => Complex.abs_re_le_norm _
    _ = ∑ h : Fin H, ‖c h‖ := by
        apply Finset.sum_congr rfl
        intro h _
        rw [norm_mul]
        have harg : (2 * ↑Real.pi * (((h.val + 1 : ℕ) : ℝ) : ℂ) * (x : ℂ) * Complex.I) =
            ((2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem radianGaussMulti_term_summable (H : ℕ) (c : Fin H → ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (x : ℝ) :
    Summable (fun k : ℕ => q ^ ((k + 1) ^ 2) * radianTrigPoly H c ((((k + 1) ^ 2 : ℕ) : ℝ) * x)) := by
  set M := ∑ h : Fin H, ‖c h‖
  refine Summable.of_norm_bounded (g := fun k : ℕ => M * q ^ k)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  have h1 := radianTrigPoly_abs_le H c ((((k + 1) ^ 2 : ℕ) : ℝ) * x)
  have hpow : q ^ ((k + 1) ^ 2) ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith [pow_nonneg hq0 ((k + 1) ^ 2)]

/-- **Exact Prime-`(b - 1)` Edge-Digit Obstruction (Theorem 3.2(3)):**
Whenever `p = b - 1` is prime (`b = 4, 6, 8, 12, …`), `a ∈ {0, b - 1}` is an edge digit,
`c : Fin (b - 2) → ℂ`, and `q ∈ (0, 1)`:
1. Every fixed point `j / p` (`0 ≤ j < p`) avoids digit `a` under `T_b`, and
2. `min (radianGaussMulti (b - 2) c q 0) (primeOrbitAvg (b - 1) (radianGaussMulti (b - 2) c q)) ≤ 0`.
Hence no bandwidth-`(b - 2)` radian Gaussian can achieve a positive Cantor threshold for edge
digits when `b - 1` is prime. -/
theorem prime_edge_bandwidth_obstruction {b : ℕ} (hb : 3 ≤ b) (hp : Nat.Prime (b - 1))
    (c : Fin (b - 2) → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    min (radianGaussMulti (b - 2) c q 0)
        (primeOrbitAvg (b - 1) (radianGaussMulti (b - 2) c q)) ≤ 0 := by
  set p := b - 1
  have hp2 : 2 ≤ p := hp.two_le
  -- First compute `∑_{j=1}^{p-1} P_c(m * j / p)`: equals `(p-1) P_c(0)` if `p ∣ m`, else `-P_c(0)`
  have hsum_P : ∀ m : ℕ,
      ∑ j : Fin (p - 1), radianTrigPoly (b - 2) c ((m : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) =
      (if p ∣ m then ((p - 1 : ℕ) : ℝ) else -1) * radianTrigPoly (b - 2) c 0 := by
    intro m
    unfold radianTrigPoly
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hndvd_h : ¬ p ∣ (h.val + 1) := by
      have := h.isLt
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    -- Complex sum `∑_{j=1}^{p-1} e(m (h+1) j / p)`
    have hcop_m : p ∣ m * (h.val + 1) ↔ p ∣ m :=
      ⟨fun hd => (hp.dvd_mul.mp hd).resolve_right hndvd_h, fun hd => dvd_mul_of_dvd_left hd _⟩
    set n := m * (h.val + 1)
    set ζ : ℂ := Complex.exp (2 * Real.pi * (n : ℂ) / (p : ℂ) * Complex.I)
    have hζ_pow : ∀ j : ℕ,
        Complex.exp (2 * ↑Real.pi * ((h.val + 1 : ℕ) : ℝ) *
          (((m : ℝ) * ((j : ℝ) / p) : ℝ) : ℂ) * Complex.I) =
        ζ ^ j := by
      intro j
      dsimp [ζ, n]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum_ζ : ∑ j : Fin (p - 1), ζ ^ (j.val + 1) =
        if p ∣ m then ((p - 1 : ℕ) : ℂ) else -1 := by
      -- Reuse geometric sum logic!
      have hfull : ∑ j ∈ Finset.range p, ζ ^ j = if p ∣ n then (p : ℂ) else 0 := by
        by_cases hdvd : p ∣ n
        · simp only [hdvd, ↓reduceIte]
          rcases hdvd with ⟨t, ht⟩
          have hζ1 : ζ = 1 := by
            dsimp [ζ]
            have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
            rw [ht]
            have harg : 2 * ↑Real.pi * ((p * t : ℕ) : ℂ) / (p : ℂ) * Complex.I =
                (t : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hpC]
            rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
          simp [hζ1]
        · simp only [hdvd, ↓reduceIte]
          have hζ_ne1 : ζ ≠ 1 := by
            intro h1
            rw [Complex.exp_eq_one_iff] at h1
            rcases h1 with ⟨k, hk⟩
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            have hI : Complex.I ≠ 0 := Complex.I_ne_zero
            have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
            have hmul : (n : ℂ) = (k : ℂ) * (p : ℂ) := by
              have h2 : (2 * ↑Real.pi * (n : ℂ) / (p : ℂ)) * Complex.I =
                  ((k : ℂ) * (2 * ↑Real.pi)) * Complex.I := by linear_combination hk
              have h3 := mul_right_cancel₀ hI h2
              have h4 : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
                have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
                apply mul_left_cancel₀ h2pi
                linear_combination h3
              exact (div_eq_iff hpC).mp h4
            have hmulZ : (n : ℤ) = k * (p : ℤ) := by exact_mod_cast hmul
            have hk_nn : 0 ≤ k := by nlinarith
            have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
            have hnat : n = k.toNat * p := by
              have : (n : ℤ) = ((k.toNat * p : ℕ) : ℤ) := by push_cast; rw [hk_eq]; exact hmulZ
              exact_mod_cast this
            exact hdvd ⟨k.toNat, by rw [mul_comm]; exact hnat⟩
          have hζp : ζ ^ p = 1 := by
            dsimp [ζ]
            rw [← Complex.exp_nat_mul]
            have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
            have harg : (p : ℂ) * (2 * ↑Real.pi * (n : ℂ) / (p : ℂ) * Complex.I) =
                (n : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hpC]
            rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
          have hgeom := geom_sum_mul ζ p
          rw [hζp, sub_self] at hgeom
          exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
      have hsplit : ∑ j ∈ Finset.range p, ζ ^ j = 1 + ∑ j : Fin (p - 1), ζ ^ (j.val + 1) := by
        have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
        conv_lhs => rw [hp_eq]
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun j => ζ ^ (j + 1)) (p - 1)).symm
      have hsub : ∑ j : Fin (p - 1), ζ ^ (j.val + 1) = (if p ∣ n then (p : ℂ) else 0) - 1 := by
        linear_combination hfull - hsplit
      rw [hsub]
      by_cases hm : p ∣ m
      · have hn : p ∣ n := hcop_m.mpr hm
        simp only [hm, hn, ↓reduceIte]
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; rfl
      · have hn : ¬ p ∣ n := fun h => hm (hcop_m.mp h)
        simp only [hm, hn, ↓reduceIte]; ring
    have hre : ∑ j : Fin (p - 1),
        (c h * Complex.exp (2 * ↑Real.pi * ((h.val + 1 : ℕ) : ℝ) *
          (((m : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p) : ℝ) : ℂ) * Complex.I)).re =
        (c h * ∑ j : Fin (p - 1), ζ ^ (j.val + 1)).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hζ_pow]
    rw [hre, hsum_ζ]
    split_ifs
    · rw [show ((p - 1 : ℕ) : ℂ) = (((p - 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    · simp
  -- Relate `F_{q,c}(0)` and `primeOrbitAvg p F_{q,c}` directly to `P_c(0)`!
  have hF0 : radianGaussMulti (b - 2) c q 0 =
      radianTrigPoly (b - 2) c 0 * (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) := by
    unfold radianGaussMulti
    simp only [mul_zero]
    rw [tsum_mul_right]; ring
  have hFavg : primeOrbitAvg p (radianGaussMulti (b - 2) c q) =
      radianTrigPoly (b - 2) c 0 * primeOrbitAvg p (radianGauss q) := by
    unfold primeOrbitAvg radianGaussMulti radianGauss
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [← Summable.tsum_finsetSum (fun j _ => radianGaussMulti_term_summable (b - 2) c hq0.le hq1 _)]
    rw [← Summable.tsum_finsetSum (fun j _ => radianGauss_term_summable hq0.le hq1 _)]
    have hts :
        ∑' k : ℕ, ∑ j : Fin (p - 1),
          q ^ ((k + 1) ^ 2) * radianTrigPoly (b - 2) c ((((k + 1) ^ 2 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) =
        radianTrigPoly (b - 2) c 0 *
        ∑' k : ℕ, ∑ j : Fin (p - 1),
          q ^ ((k + 1) ^ 2) * Real.cos (2 * Real.pi * (((k + 1) ^ 2 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) / p)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_P, sum_cos_punctured_grid hp2]
      ring
    rw [hts]; ring
  have hpos_sum : 0 < 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hsum_q : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0.le _)
        (fun k => pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith : k ≤ (k + 1) ^ 2))
        (summable_geometric_of_lt_one hq0.le hq1)
    have hgt : 0 < ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
      rw [← (tsum_zero : ∑' _k : ℕ, (0 : ℝ) = 0)]
      exact Summable.tsum_lt_tsum (i := 0) (fun k => pow_nonneg hq0.le _)
        (pow_pos hq0 _) summable_zero hsum_q
    linarith
  have hneg_avg : primeOrbitAvg p (radianGauss q) < 0 :=
    radianGauss_primeOrbitAvg_neg hp hq0 hq1
  rw [hF0, hFavg]
  rcases le_total (radianTrigPoly (b - 2) c 0) 0 with hP | hP
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonpos_of_nonneg hP hpos_sum.le)
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hP hneg_avg.le)

end PrimeEdgeObstruction

/-! ### 4. Certified Base-4 Bandwidth-2 Lift for Interior Digits `a ∈ {1, 2}` -/

section Base4Bandwidth2Lift

-- Private lightweight integer polynomial + Bernstein checker (standalone, zero collision)
private def b4PolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, x => (a : ℝ) + x * b4PolyEval rest x

private def b4PolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: b4PolyAdd p q

private def b4PolyScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

private def b4PolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => b4PolyAdd (b4PolyScale a q) (0 :: b4PolyMul p q)

private def b4PolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => b4PolyMul p (b4PolyPow p n)

private def b4PolyTrim (p : List ℤ) : List ℤ :=
  (p.reverse.dropWhile (· == 0)).reverse

private theorem b4PolyEval_add (p q : List ℤ) (x : ℝ) :
    b4PolyEval (b4PolyAdd p q) x = b4PolyEval p x + b4PolyEval q x := by
  induction p generalizing q with
  | nil => simp [b4PolyAdd, b4PolyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [b4PolyAdd, b4PolyEval]
    | cons b q => simp only [b4PolyAdd, b4PolyEval, ih, Int.cast_add]; ring

private theorem b4PolyEval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    b4PolyEval (b4PolyScale c p) x = (c : ℝ) * b4PolyEval p x := by
  induction p with
  | nil => simp [b4PolyScale, b4PolyEval]
  | cons a p ih => simp only [b4PolyScale, List.map_cons, b4PolyEval, Int.cast_mul] at ih ⊢; rw [ih]; ring

private theorem b4PolyEval_mul (p q : List ℤ) (x : ℝ) :
    b4PolyEval (b4PolyMul p q) x = b4PolyEval p x * b4PolyEval q x := by
  induction p with
  | nil => simp [b4PolyMul, b4PolyEval]
  | cons a p ih =>
    simp only [b4PolyMul, b4PolyEval_add, b4PolyEval_scale, b4PolyEval, Int.cast_zero, zero_add, ih]
    ring

private theorem b4PolyEval_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    b4PolyEval (b4PolyPow p n) x = (b4PolyEval p x) ^ n := by
  induction n with
  | zero => simp [b4PolyPow, b4PolyEval]
  | succ n ih => simp only [b4PolyPow, b4PolyEval_mul, ih, pow_succ']

private theorem b4PolyEval_append_zero (p : List ℤ) (x : ℝ) :
    b4PolyEval (p ++ [0]) x = b4PolyEval p x := by
  induction p with
  | nil => simp [b4PolyEval]
  | cons a p ih => simp only [List.cons_append, b4PolyEval, ih]

private theorem b4PolyEval_trim (p : List ℤ) (x : ℝ) :
    b4PolyEval (b4PolyTrim p) x = b4PolyEval p x := by
  have h : ∀ r : List ℤ, b4PolyEval (r.dropWhile (· == 0)).reverse x = b4PolyEval r.reverse x := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
        rw [ih, b4PolyEval_append_zero]
      · have hbeq : (a == (0 : ℤ)) = false := beq_false_of_ne ha
        simp only [List.dropWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
  unfold b4PolyTrim
  rw [h, List.reverse_reverse]

private def b4PascalStep (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

private def b4PascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => b4PascalStep (b4PascalRow n)

private theorem b4PascalRow_len (n : ℕ) : (b4PascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [b4PascalRow, b4PascalStep, ih]

private theorem b4PascalRow_get (n : ℕ) :
    ∀ i (hi : i < (b4PascalRow n).length), (b4PascalRow n)[i]'hi = Nat.choose n i := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp [b4PascalRow] at hi; omega
    subst hi0; rfl
  | succ n ih =>
    intro i hi
    have hlen : (b4PascalRow n).length = n + 1 := b4PascalRow_len n
    have hi' : i < n + 2 := by rw [b4PascalRow_len] at hi; exact hi
    simp only [b4PascalRow, b4PascalStep, List.getElem_zipWith]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, zero_add, Nat.choose_zero_right]
      rw [List.getElem_append_left (by omega : 0 < (b4PascalRow n).length), ih 0 (by omega)]
      exact Nat.choose_zero_right n
    | succ i' =>
      simp only [List.getElem_cons_succ]
      rw [ih i' (by omega)]
      by_cases hlast : i' + 1 < (b4PascalRow n).length
      · rw [List.getElem_append_left hlast, ih (i' + 1) hlast, Nat.choose_succ_succ]
      · have : i' = n := by omega
        subst i'
        rw [List.getElem_append_right (by omega : (b4PascalRow n).length ≤ n + 1)]
        simp [hlen, Nat.choose_self]

private theorem b4GetD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by simp [List.getD, hi]

private def b4ShiftScale (p : List ℤ) (a b d : ℤ) : List ℤ :=
  let n := p.length - 1
  (List.finRange p.length).foldl (fun acc i =>
    b4PolyAdd acc (b4PolyScale (p.get i * d ^ (n - i.val)) (b4PolyPow [a, b - a] i.val))) []

private theorem b4PolyEval_foldl_add {ι : Type*} (l : List ι) (f : ι → List ℤ)
    (init : List ℤ) (x : ℝ) :
    b4PolyEval (l.foldl (fun acc i => b4PolyAdd acc (f i)) init) x =
      b4PolyEval init x + (l.map (fun i => b4PolyEval (f i) x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, b4PolyEval_add]; ring

private theorem b4PolyEval_eq_sum (p : List ℤ) (x : ℝ) :
    b4PolyEval p x = ∑ i : Fin p.length, (p.get i : ℝ) * x ^ i.val := by
  induction p with
  | nil => simp [b4PolyEval]
  | cons a p ih =>
    simp only [b4PolyEval, ih, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring

private theorem b4PolyEval_shiftScale (p : List ℤ) (a b d : ℤ) (hd : (d : ℝ) ≠ 0) (t : ℝ) :
    b4PolyEval (b4ShiftScale p a b d) t =
      (d : ℝ) ^ (p.length - 1) * b4PolyEval p (((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) / (d : ℝ)) := by
  unfold b4ShiftScale
  rw [b4PolyEval_foldl_add, b4PolyEval, zero_add, b4PolyEval_eq_sum, Finset.mul_sum, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  simp only [b4PolyEval_scale, b4PolyEval_pow, b4PolyEval, mul_zero, add_zero, Int.cast_mul,
    Int.cast_pow, Int.cast_sub]
  have hle : i.val ≤ p.length - 1 := Nat.le_sub_one_of_lt i.isLt
  rw [div_pow, show (d : ℝ) ^ (p.length - 1) = (d : ℝ) ^ (p.length - 1 - i.val) * (d : ℝ) ^ i.val by
    rw [← pow_add, Nat.sub_add_cancel hle]]
  have hdi : (d : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ hd
  field_simp [hdi]

private def b4BernEval (b : List ℤ) (t : ℝ) : ℝ :=
  let n := b.length - 1
  ∑ i : Fin b.length,
    (b.get i : ℝ) * (Nat.choose n i.val : ℝ) * t ^ i.val * (1 - t) ^ (n - i.val)

private def b4BernToPoly (b : List ℤ) : List ℤ :=
  let n := b.length - 1
  let row := b4PascalRow n
  (List.finRange b.length).foldl (fun acc i =>
    b4PolyAdd acc (b4PolyScale (b.get i * (row.getD i.val 0 : ℤ))
      (b4PolyMul (b4PolyPow [0, 1] i.val) (b4PolyPow [1, -1] (n - i.val))))) []

private theorem b4PolyEval_bernToPoly (b : List ℤ) (t : ℝ) :
    b4PolyEval (b4BernToPoly b) t = b4BernEval b t := by
  unfold b4BernToPoly b4BernEval
  rw [b4PolyEval_foldl_add, b4PolyEval, zero_add, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  have hi_row : i.val < (b4PascalRow (b.length - 1)).length := by rw [b4PascalRow_len]; omega
  rw [b4GetD_eq _ _ hi_row, b4PascalRow_get]
  simp only [b4PolyEval_scale, b4PolyEval_mul, b4PolyEval_pow, b4PolyEval, Int.cast_mul,
    Int.cast_natCast, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, add_zero, zero_add]
  ring

private def b4DcStep : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | x :: y :: rest => (x + y) :: b4DcStep (y :: rest)

private def b4DcLeftAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, x :: _ => [x]
  | k + 1, x :: rest => (2 ^ (k + 1) * x) :: b4DcLeftAux k (b4DcStep (x :: rest))

private def b4DcLeft (b : List ℤ) : List ℤ := b4DcLeftAux (b.length - 1) b
private def b4DcRight (b : List ℤ) : List ℤ := (b4DcLeft b.reverse).reverse

private def b4BernCheck : ℕ → List ℤ → Bool
  | _, [] => false
  | 0, b => b.all (0 < ·)
  | d + 1, b => b.all (0 < ·) || (b4BernCheck d (b4DcLeft b) && b4BernCheck d (b4DcRight b))

private theorem b4DcStep_len (b : List ℤ) : (b4DcStep b).length = b.length - 1 := by
  induction b with
  | nil => rfl
  | cons x rest ih => cases rest with | nil => rfl | cons y rest' => simp [b4DcStep] at ih ⊢; omega

private theorem b4DcStep_get (b : List ℤ) (i : ℕ) (hi : i < (b4DcStep b).length) :
    (b4DcStep b)[i]'hi = b[i]'(by rw [b4DcStep_len] at hi; omega) +
      b[i + 1]'(by rw [b4DcStep_len] at hi; omega) := by
  induction b generalizing i with
  | nil => simp [b4DcStep] at hi
  | cons x rest ih =>
    cases rest with
    | nil => simp [b4DcStep] at hi
    | cons y rest' =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simpa [b4DcStep] using hi)

private theorem b4DcStep_iter_len (r : ℕ) (b : List ℤ) :
    (b4DcStep^[r] b).length = b.length - r := by
  induction r generalizing b with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, ih, b4DcStep_len]; omega

private theorem b4DcStep_iter_get (r : ℕ) (b : List ℤ) (i : ℕ) (hi : i + r < b.length) :
    (b4DcStep^[r] b)[i]'(by rw [b4DcStep_iter_len]; omega) =
      ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + j.val]'(by omega) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    have hlen : i < (b4DcStep (b4DcStep^[r] b)).length := by
      rw [b4DcStep_len, b4DcStep_iter_len]; omega
    rw [b4DcStep_get _ i hlen, ih i (by omega), ih (i + 1) (by omega)]
    have h1 : ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + j.val]'(by omega) =
        b[i]'(by omega) + ∑ j : Fin r, (Nat.choose r (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega) := by
      rw [Fin.sum_univ_succ]; simp
    have h2 : ∑ j : Fin (r + 1), (Nat.choose r j.val : ℤ) * b[i + 1 + j.val]'(by omega) =
        (∑ j : Fin r, (Nat.choose r j.val : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        b[i + (r + 1)]'(by omega) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Fin.val_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; congr 2; omega
      · congr 1; omega
    have h3 : ∑ j : Fin (r + 2), (Nat.choose (r + 1) j.val : ℤ) * b[i + j.val]'(by omega) =
        b[i]'(by omega) +
        (∑ j : Fin r, (Nat.choose (r + 1) (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        b[i + (r + 1)]'(by omega) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
        Fin.val_succ, Fin.val_last, Nat.choose_self, Fin.val_castSucc]; ring
    rw [h1, h2, h3]
    have hcomb : (∑ j : Fin r, (Nat.choose r (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega)) +
        (∑ j : Fin r, (Nat.choose r j.val : ℤ) * b[i + (j.val + 1)]'(by omega)) =
        ∑ j : Fin r, (Nat.choose (r + 1) (j.val + 1) : ℤ) * b[i + (j.val + 1)]'(by omega) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; rw [Nat.choose_succ_succ]; push_cast; ring
    linarith

private theorem b4DcLeftAux_len (k : ℕ) (b : List ℤ) (hb : b.length = k + 1) :
    (b4DcLeftAux k b).length = k + 1 := by
  induction k generalizing b with
  | zero => cases b with | nil => simp at hb | cons _ _ => rfl
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons x rest =>
      simp only [b4DcLeftAux, List.length_cons]
      rw [ih _ (by rw [b4DcStep_len, hb]; omega)]

private theorem b4DcLeft_len (b : List ℤ) : (b4DcLeft b).length = b.length := by
  cases b with | nil => rfl | cons x rest => exact b4DcLeftAux_len rest.length (x :: rest) rfl

private theorem b4DcLeftAux_get (k : ℕ) (b : List ℤ) (hb : b.length = k + 1)
    (r : ℕ) (hr : r ≤ k) :
    (b4DcLeftAux k b)[r]'(by rw [b4DcLeftAux_len k b hb]; omega) =
      2 ^ (k - r) * (b4DcStep^[r] b)[0]'(by rw [b4DcStep_iter_len, hb]; omega) := by
  induction k generalizing b r with
  | zero =>
    have : r = 0 := by omega
    subst this; cases b with | nil => simp at hb | cons _ _ => simp [b4DcLeftAux]
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons x rest =>
      cases r with
      | zero => simp [b4DcLeftAux]
      | succ r' =>
        simp only [b4DcLeftAux, List.getElem_cons_succ]
        rw [ih _ (by rw [b4DcStep_len, hb]; omega) r' (by omega),
          show k + 1 - (r' + 1) = k - r' by omega]
        simp only [Function.iterate_succ_apply]

private theorem b4DcLeft_get (b : List ℤ) (r : ℕ) (hr : r < b.length) :
    (b4DcLeft b)[r]'(by rw [b4DcLeft_len]; exact hr) =
      2 ^ (b.length - 1 - r) *
        ∑ i : Fin (r + 1), (Nat.choose r i.val : ℤ) * b[i.val]'(by omega) := by
  cases b with
  | nil => simp at hr
  | cons x rest =>
    simp only [b4DcLeft, List.length_cons, Nat.add_sub_cancel]
    rw [b4DcLeftAux_get rest.length (x :: rest) rfl r (by simp at hr; omega),
      b4DcStep_iter_get r (x :: rest) 0 (by simp at hr ⊢; omega)]
    simp only [zero_add, Nat.cast_ofNat]

private theorem b4BernEval_reverse (b : List ℤ) (t : ℝ) :
    b4BernEval b.reverse t = b4BernEval b (1 - t) := by
  unfold b4BernEval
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
  rw [hget, hch, show b.length - 1 - (e i).val = i.val by dsimp [e]; omega,
    show 1 - (1 - t) = t by ring]
  simp only [finCongr_apply, Fin.val_cast, e, Equiv.coe_fn_mk]; ring

private theorem b4BernEval_dcLeft (b : List ℤ) (s : ℝ) :
    b4BernEval (b4DcLeft b) s = (2 : ℝ) ^ (b.length - 1) * b4BernEval b (s / 2) := by
  cases b with
  | nil =>
    change b4BernEval [] s = (2 : ℝ) ^ (0 - 1) * b4BernEval [] (s / 2)
    unfold b4BernEval; simp only [List.length_nil]
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero, mul_zero]
  | cons x rest =>
    set L := x :: rest
    set n := L.length - 1
    have hL_len : L.length = n + 1 := rfl
    unfold b4BernEval
    simp only [b4DcLeft_len, hL_len, Nat.add_sub_cancel]
    have hLHS : ∑ r : Fin (n + 1),
        (((b4DcLeft L).get (r.cast (b4DcLeft_len L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
          s ^ r.val * (1 - s) ^ (n - r.val)) =
        ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
          (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
            (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r) := by
      have hrew : ∑ r : Fin (n + 1),
          (((b4DcLeft L).get (r.cast (b4DcLeft_len L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
            s ^ r.val * (1 - s) ^ (n - r.val)) =
          ∑ r : Fin (n + 1), (((b4DcLeft L).getD r.val 0 : ℝ) * (Nat.choose n r.val : ℝ) *
            s ^ r.val * (1 - s) ^ (n - r.val)) := by
        apply Finset.sum_congr rfl; intro r _
        rw [b4GetD_eq _ _ (by rw [b4DcLeft_len, hL_len]; exact r.isLt)]; rfl
      rw [hrew, Fin.sum_univ_eq_sum_range (fun r =>
        ((b4DcLeft L).getD r 0 : ℝ) * (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r))]
      apply Finset.sum_congr rfl; intro r hr
      have hr_lt : r < L.length := by rw [hL_len]; exact Finset.mem_range.mp hr
      rw [b4GetD_eq _ _ (by rw [b4DcLeft_len]; exact hr_lt), b4DcLeft_get L r hr_lt]
      simp only [hL_len, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_sum, Int.cast_natCast, Finset.mul_sum, Finset.sum_mul]
      have hinner : ∑ i : Fin (r + 1),
          ((2 : ℝ) ^ (n - r) * ((Nat.choose r i.val : ℝ) * (L[i.val]'(by omega) : ℝ))) *
            (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r) =
          ∑ i : Fin (r + 1), ((L.getD i.val 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i.val : ℝ) *
            (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r)) := by
        apply Finset.sum_congr rfl; intro i _; rw [b4GetD_eq _ _ (by omega)]; ring
      rw [hinner, Fin.sum_univ_eq_sum_range (fun i =>
        (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
          (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r))]
    have hRHS : (2 : ℝ) ^ n * ∑ i : Fin (n + 1),
        (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) =
        ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - i + 1),
          (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) *
            (2 : ℝ) ^ (n - (i + m)) * s ^ (i + m) * (1 - s) ^ (n - (i + m)) := by
      rw [Finset.mul_sum]
      have hrew : ∑ i : Fin (n + 1),
          (2 : ℝ) ^ n * ((L.get i : ℝ) * (Nat.choose n i.val : ℝ) *
            (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val)) =
          ∑ i : Fin (n + 1), (2 : ℝ) ^ n * ((L.getD i.val 0 : ℝ) * (Nat.choose n i.val : ℝ) *
            (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val)) := by
        apply Finset.sum_congr rfl; intro i _
        rw [b4GetD_eq _ _ (by rw [hL_len]; exact i.isLt)]; rfl
      rw [hrew, Fin.sum_univ_eq_sum_range (fun i =>
        (2 : ℝ) ^ n * ((L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (s / 2) ^ i * (1 - s / 2) ^ (n - i)))]
      apply Finset.sum_congr rfl; intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ i * (2 : ℝ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hmul : (2 : ℝ) ^ (n - i) * (1 - s / 2) ^ (n - i) = (s + 2 * (1 - s)) ^ (n - i) := by
        rw [← mul_pow]; congr 1; ring
      have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
      have hpow2 : (2 : ℝ) ^ n * ((s / 2) ^ i * (1 - s / 2) ^ (n - i)) =
          s ^ i * (s + 2 * (1 - s)) ^ (n - i) := by
        calc (2 : ℝ) ^ n * ((s / 2) ^ i * (1 - s / 2) ^ (n - i))
            = ((2 : ℝ) ^ i * (s ^ i / (2 : ℝ) ^ i)) * ((2 : ℝ) ^ (n - i) * (1 - s / 2) ^ (n - i)) := by
              rw [h2n, div_pow]; ring
          _ = s ^ i * (s + 2 * (1 - s)) ^ (n - i) := by rw [hmul, mul_div_cancel₀ _ h2i]
      have hstep : (2 : ℝ) ^ n * ((L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) *
          (s / 2) ^ i * (1 - s / 2) ^ (n - i)) =
          (L.getD i 0 : ℝ) * (Nat.choose n i : ℝ) * (s ^ i * (s + 2 * (1 - s)) ^ (n - i)) := by
        rw [← hpow2]; ring
      rw [hstep, add_pow, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have := Finset.mem_range.mp hm
      rw [mul_pow, pow_add, show n - i - m = n - (i + m) by omega]; ring
    have hswap :
        ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
          (L.getD i 0 : ℝ) * (Nat.choose n r : ℝ) * (Nat.choose r i : ℝ) *
            (2 : ℝ) ^ (n - r) * s ^ r * (1 - s) ^ (n - r) =
        ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - i + 1),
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
        refine Finset.sum_bij (fun m _ => i + m)
          (fun m hm => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun r hr => ⟨r - i, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
            by have := Finset.mem_Ico.mp hr; omega⟩)
          (fun m hm => ?_)
        have := Finset.mem_range.mp hm
        have hch : Nat.choose n (i + m) * Nat.choose (i + m) i =
            Nat.choose n i * Nat.choose (n - i) m := by
          simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (k := i + m) (s := i) (by omega)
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
          ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), if i ≤ r then F r i else 0 := by
        apply Finset.sum_congr rfl; intro r hr
        have := Finset.mem_range.mp hr
        rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have h2 : ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico i (n + 1), F r i =
          ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), if i ≤ r then F r i else 0 := by
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      change ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1), F r i =
        ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico i (n + 1), F r i
      rw [h1, h2, Finset.sum_comm]
    have hcast : ∑ i : Fin (b4DcLeft L).length,
        ((b4DcLeft L).get i : ℝ) * (Nat.choose n i.val : ℝ) * s ^ i.val * (1 - s) ^ (n - i.val) =
        ∑ r : Fin (n + 1),
          ((b4DcLeft L).get (r.cast (b4DcLeft_len L).symm) : ℝ) * (Nat.choose n r.val : ℝ) *
            s ^ r.val * (1 - s) ^ (n - r.val) :=
      (Equiv.sum_comp (finCongr (by rw [b4DcLeft_len, hL_len])) _).symm.trans
        (Finset.sum_congr rfl fun _ _ => rfl)
    have hcastR : ∑ i : Fin L.length,
        (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) =
        ∑ i : Fin (n + 1),
          (L.get i : ℝ) * (Nat.choose n i.val : ℝ) * (s / 2) ^ i.val * (1 - s / 2) ^ (n - i.val) := rfl
    rw [hcast, hLHS, hswap, ← hRHS, hcastR]

private theorem b4BernEval_pos_of_all_pos (b : List ℤ) (hne : b ≠ [])
    (hpos : ∀ i : Fin b.length, 0 < b.get i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < b4BernEval b t := by
  unfold b4BernEval
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlen : 0 < b.length := List.length_pos_of_ne_nil hne
  have hsum1 : ∑ i : Fin b.length,
      (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) = 1 := by
    have hbin : ∑ i : Fin b.length,
        (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) =
        (t + (1 - t)) ^ (b.length - 1) := by
      rw [add_pow, Fin.sum_univ_eq_sum_range (fun i =>
        (Nat.choose (b.length - 1) i : ℝ) * t ^ i * (1 - t) ^ (b.length - 1 - i)) b.length,
        (Nat.sub_add_cancel hlen).symm]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hbin]; simp
  have hle : ∑ i : Fin b.length,
      (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) ≤
      ∑ i : Fin b.length, (b.get i : ℝ) * (Nat.choose (b.length - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (b.length - 1 - i.val) := by
    apply Finset.sum_le_sum; intro i _
    have hbi1 : (1 : ℝ) ≤ (b.get i : ℝ) := by exact_mod_cast (hpos i : (1 : ℤ) ≤ b.get i)
    have hnn : 0 ≤ (Nat.choose (b.length - 1) i.val : ℝ) * t ^ i.val *
        (1 - t) ^ (b.length - 1 - i.val) := by positivity
    nlinarith
  linarith

private theorem b4BernEval_pos_of_check (d : ℕ) :
    ∀ (b : List ℤ), b4BernCheck d b = true →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < b4BernEval b t := by
  induction d with
  | zero =>
    intro b hchk t ht0 ht1
    cases b with
    | nil => simp [b4BernCheck] at hchk
    | cons x rest =>
      simp only [b4BernCheck, List.all_eq_true, decide_eq_true_eq] at hchk
      exact b4BernEval_pos_of_all_pos (x :: rest) (List.cons_ne_nil _ _)
        (fun i => hchk _ (List.get_mem _ _)) ht0 ht1
  | succ d ih =>
    intro b hchk t ht0 ht1
    cases b with
    | nil => simp [b4BernCheck] at hchk
    | cons x rest =>
      simp only [b4BernCheck, Bool.or_eq_true, Bool.and_eq_true] at hchk
      set L := x :: rest
      rcases hchk with hall | ⟨hL, hR⟩
      · simp only [List.all_eq_true, decide_eq_true_eq] at hall
        exact b4BernEval_pos_of_all_pos L (List.cons_ne_nil _ _)
          (fun i => hall _ (List.get_mem _ _)) ht0 ht1
      · by_cases ht : t ≤ 1 / 2
        · have hpos := ih (b4DcLeft L) hL (2 * t) (by linarith) (by linarith)
          rw [b4BernEval_dcLeft, show 2 * t / 2 = t by ring] at hpos
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (L.length - 1) := by positivity
          nlinarith
        · have hpos := ih (b4DcRight L) hR (2 * t - 1) (by linarith) (by linarith)
          unfold b4DcRight at hpos
          rw [b4BernEval_reverse, b4BernEval_dcLeft, List.length_reverse, b4BernEval_reverse,
            show 1 - (1 - (2 * t - 1)) / 2 = t by ring] at hpos
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (L.length - 1) := by positivity
          nlinarith

-- Elementary Taylor bounds for `tan(π/36) ≤ 11/125` and `cot(5π/18) ≤ 21/25`
private theorem b4_one_sub_sq_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith); rw [Real.cos_neg] at this; linarith
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (Differentiable.differentiableOn (by fun_prop))
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hd : HasDerivAt f (-Real.sin t + t) t := by
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h2 using 1; ring
    rw [hd.deriv]; linarith [Real.sin_le ht0]
  have := hmono Set.self_mem_Ici hy hy; rw [hf0] at this; dsimp [f] at this; linarith

private theorem b4_sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (Differentiable.differentiableOn (by fun_prop))
    intro t _
    have hd : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      exact (Real.hasDerivAt_sin t).sub h2
    rw [hd.deriv]; linarith [b4_one_sub_sq_le_cos t]
  have := hmono Set.self_mem_Ici hx hx; rw [hf0] at this; dsimp [f] at this; linarith

private theorem b4_cos_le_fourth (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ y ≥ 0, 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith); rw [Real.cos_neg] at this; linarith
  intro y hy
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (Differentiable.differentiableOn (by fun_prop))
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]; linarith [b4_sub_cube_le_sin ht0]
  have := hmono Set.self_mem_Ici hy hy; rw [hf0] at this; dsimp [f] at this; linarith

private theorem b4_sin_le_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (Differentiable.differentiableOn (by fun_prop))
    intro t _
    have hd : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120) using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]; linarith [b4_cos_le_fourth t]
  have := hmono Set.self_mem_Ici hx hx; rw [hf0] at this; dsimp [f] at this; linarith

private theorem b4_sixth_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices h : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith); rw [Real.cos_neg] at this; linarith
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (Differentiable.differentiableOn (by fun_prop))
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hd : HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring
    rw [hd.deriv]; linarith [b4_sin_le_fifth ht0]
  have := hmono Set.self_mem_Ici hy hy; rw [hf0] at this; dsimp [f] at this; linarith

/-- Base-4 `a = 1` weak-certificate quotient `U(t)`. -/
noncomputable def base4U (t : ℝ) : ℝ :=
  3 + 6 * Real.cos (6 * Real.pi * t) + 4 * Real.cos (12 * Real.pi * t) +
  2 * Real.cos (18 * Real.pi * t) -
  (49 / 10 : ℝ) * Real.cos (2 * Real.pi * t) - 3 * Real.sin (2 * Real.pi * t) -
  (7 / 10 : ℝ) * Real.cos (4 * Real.pi * t) - (43 / 10 : ℝ) * Real.sin (4 * Real.pi * t) -
  (7 / 20 : ℝ) * Real.cos (10 * Real.pi * t) - (43 / 20 : ℝ) * Real.sin (10 * Real.pi * t)

/-- Exact Weierstrass numerator `R_int(s) = 20 (1 + s²)^9 (U(t) - 1/2)` for `s = tan(π t)`. -/
private def base4RIntPoly : List ℤ :=
  [171, -894, -12203, 416, 139068, -952, -727276, -20480, 1678842, -32996,
   -1799210, -10848, 796268, 8680, -86908, 4544, 2995, -206, 61]

private def base4RRecPoly : List ℤ := base4RIntPoly.reverse

private def base4Bern1 : List ℤ :=
  [22276452682490344159305095672607421875000000000,
   10761660405478323809802532196044921875000000000,
   7243334197482909075915813446044921875000000000,
   3615393110128934495151042938232421875000000000,
   531432279655034653842449188232421875000000000,
   -832541751625631935894489288330078125000000000,
   -707323359353428490459918975830078125000000000,
   -60134018699941859066486358642578125000000000,
   353242710888255103213787078857421875000000000,
   341504358255620478902629852294921875000000000,
   103427657151692530534645477294921875000000000,
   -98465686881652490527978530517578125000000000,
   -139840035663487872509876407517578125000000000,
   -51183521409976789861704225216078125000000000,
   69092785232227896540680347231838675000000000,
   141463970660780130980552037144981939000000000,
   140556503285461740906514368057095080760000000,
   83942779833911029090049083164619955382976000,
   3057446207426232986656943847053370620050944]

private def base4Bern2 : List ℤ :=
  [99273853003978729248046875000000000,
   3392807543277740478515625000000000,
   26173715794086456298828125000000000,
   42749963573455810546875000000000000,
   7406513444622039794921875000000000,
   -30019343424134063720703125000000000,
   -15025233989292938232421875000000000,
   20962280265513688964843750000000000,
   16383997130552319091796875000000000,
   -15169445487882170026171875000000000,
   -14786430968938491586171875000000000,
   11649542103261407792562500000000000,
   14464562270235151711159875000000000,
   -7591539285374871953231105000000000,
   -17187726092139443396636840760000000,
   2137030264160410897469759568000000,
   26324686394195368396390625932480000,
   38318191531183594183774637451635200,
   1901226749098392907955256197472768]

set_option maxRecDepth 4096 in
private theorem base4Bern1_eq :
    b4PolyTrim (b4PolyScale 9009 (b4ShiftScale base4RIntPoly (-125) 11 125)) =
      b4PolyTrim (b4BernToPoly base4Bern1) := by decide

set_option maxRecDepth 4096 in
private theorem base4Bern1_chk : b4BernCheck 5 base4Bern1 = true := by decide

set_option maxRecDepth 4096 in
private theorem base4Bern2_eq :
    b4PolyTrim (b4PolyScale 153153 (b4ShiftScale base4RRecPoly (-25) 21 25)) =
      b4PolyTrim (b4BernToPoly base4Bern2) := by decide

set_option maxRecDepth 4096 in
private theorem base4Bern2_chk : b4BernCheck 6 base4Bern2 = true := by decide

set_option maxRecDepth 4096 in
private theorem base4RInt_pos {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 11 / 125) :
    0 < b4PolyEval base4RIntPoly s := by
  let t : ℝ := (125 * s + 125) / 136
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpos := b4BernEval_pos_of_check 5 base4Bern1 base4Bern1_chk t ht0 ht1
  rw [← b4PolyEval_bernToPoly, ← b4PolyEval_trim, ← base4Bern1_eq, b4PolyEval_trim,
    b4PolyEval_scale, b4PolyEval_shiftScale base4RIntPoly (-125) 11 125 (by norm_num)] at hpos
  have hs_eq : (((-125 : ℤ) : ℝ) + (((11 : ℤ) : ℝ) - ((-125 : ℤ) : ℝ)) * t) / ((125 : ℤ) : ℝ) = s := by
    dsimp [t]; push_cast; ring
  rw [hs_eq] at hpos
  have hsc : (0 : ℝ) < ((9009 : ℤ) : ℝ) * ((125 : ℤ) : ℝ) ^ (base4RIntPoly.length - 1) := by positivity
  nlinarith

set_option maxRecDepth 4096 in
private theorem base4RRec_pos {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 21 / 25) :
    0 < b4PolyEval base4RRecPoly r := by
  let t : ℝ := (25 * r + 25) / 46
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpos := b4BernEval_pos_of_check 6 base4Bern2 base4Bern2_chk t ht0 ht1
  rw [← b4PolyEval_bernToPoly, ← b4PolyEval_trim, ← base4Bern2_eq, b4PolyEval_trim,
    b4PolyEval_scale, b4PolyEval_shiftScale base4RRecPoly (-25) 21 25 (by norm_num)] at hpos
  have hr_eq : (((-25 : ℤ) : ℝ) + (((21 : ℤ) : ℝ) - ((-25 : ℤ) : ℝ)) * t) / ((25 : ℤ) : ℝ) = r := by
    dsimp [t]; push_cast; ring
  rw [hr_eq] at hpos
  have hsc : (0 : ℝ) < ((153153 : ℤ) : ℝ) * ((25 : ℤ) : ℝ) ^ (base4RRecPoly.length - 1) := by positivity
  nlinarith

/-- Homogeneous Weierstrass identity linking `base4U(t) - 1/2` to `base4RIntPoly` and `base4RRecPoly`:
writing `c = cos(π t), s = sin(π t)` (`c² + s² = 1`),
`20 (U(t) - 1/2) = ∑_{k=0}^{18} R_k c^{18 - k} s^k`. -/
private theorem base4U_weierstrass_homog (t : ℝ) :
    20 * (base4U t - 1 / 2) =
      let c := Real.cos (Real.pi * t)
      let s := Real.sin (Real.pi * t)
      (171 : ℝ) * c ^ 18 - 894 * c ^ 17 * s - 12203 * c ^ 16 * s ^ 2 + 416 * c ^ 15 * s ^ 3 +
      139068 * c ^ 14 * s ^ 4 - 952 * c ^ 13 * s ^ 5 - 727276 * c ^ 12 * s ^ 6 -
      20480 * c ^ 11 * s ^ 7 + 1678842 * c ^ 10 * s ^ 8 - 32996 * c ^ 9 * s ^ 9 -
      1799210 * c ^ 8 * s ^ 10 - 10848 * c ^ 7 * s ^ 11 + 796268 * c ^ 6 * s ^ 12 +
      8680 * c ^ 5 * s ^ 13 - 86908 * c ^ 4 * s ^ 14 + 4544 * c ^ 3 * s ^ 15 +
      2995 * c ^ 2 * s ^ 16 - 206 * c * s ^ 17 + 61 * s ^ 18 := by
  set c := Real.cos (Real.pi * t)
  set s := Real.sin (Real.pi * t)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi * t)
  -- Express `cos(2kπt), sin(2kπt)` as real/imag parts of `z^k = ((c² - s²) + i(2cs))^k`
  set z : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
  have hz : z = ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * c * s : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    rw [show (2 * ↑Real.pi * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    have hcos2 : Real.cos (2 * Real.pi * t) = c ^ 2 - s ^ 2 := by
      rw [show 2 * Real.pi * t = Real.pi * t + Real.pi * t by ring, Real.cos_add]; ring
    have hsin2 : Real.sin (2 * Real.pi * t) = 2 * c * s := by
      rw [show 2 * Real.pi * t = Real.pi * t + Real.pi * t by ring, Real.sin_add]; ring
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
  have hzpow : ∀ k : ℕ, (z ^ k).re = Real.cos (2 * k * Real.pi * t) ∧
      (z ^ k).im = Real.sin (2 * k * Real.pi * t) := by
    intro k
    dsimp [z]
    rw [← Complex.exp_nat_mul,
      show (k : ℂ) * (2 * ↑Real.pi * (t : ℂ) * Complex.I) =
        ((2 * (k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  -- Pull each `cos` / `sin` into `(z^k).re` / `(z^k).im`, then evaluate via `hz` and `c² + s² = 1`
  have h1c : Real.cos (2 * Real.pi * t) = (z ^ 1).re := by
    have h := (hzpow 1).1.symm
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi * t = 2 * Real.pi * t by push_cast; ring] at h
    exact h
  have h1s : Real.sin (2 * Real.pi * t) = (z ^ 1).im := by
    have h := (hzpow 1).2.symm
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi * t = 2 * Real.pi * t by push_cast; ring] at h
    exact h
  have h2c : Real.cos (4 * Real.pi * t) = (z ^ 2).re := by
    have h := (hzpow 2).1.symm
    rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi * t = 4 * Real.pi * t by push_cast; ring] at h
    exact h
  have h2s : Real.sin (4 * Real.pi * t) = (z ^ 2).im := by
    have h := (hzpow 2).2.symm
    rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi * t = 4 * Real.pi * t by push_cast; ring] at h
    exact h
  have h3c : Real.cos (6 * Real.pi * t) = (z ^ 3).re := by
    have h := (hzpow 3).1.symm
    rw [show 2 * ((3 : ℕ) : ℝ) * Real.pi * t = 6 * Real.pi * t by push_cast; ring] at h
    exact h
  have h5c : Real.cos (10 * Real.pi * t) = (z ^ 5).re := by
    have h := (hzpow 5).1.symm
    rw [show 2 * ((5 : ℕ) : ℝ) * Real.pi * t = 10 * Real.pi * t by push_cast; ring] at h
    exact h
  have h5s : Real.sin (10 * Real.pi * t) = (z ^ 5).im := by
    have h := (hzpow 5).2.symm
    rw [show 2 * ((5 : ℕ) : ℝ) * Real.pi * t = 10 * Real.pi * t by push_cast; ring] at h
    exact h
  have h6c : Real.cos (12 * Real.pi * t) = (z ^ 6).re := by
    have h := (hzpow 6).1.symm
    rw [show 2 * ((6 : ℕ) : ℝ) * Real.pi * t = 12 * Real.pi * t by push_cast; ring] at h
    exact h
  have h9c : Real.cos (18 * Real.pi * t) = (z ^ 9).re := by
    have h := (hzpow 9).1.symm
    rw [show 2 * ((9 : ℕ) : ℝ) * Real.pi * t = 18 * Real.pi * t by push_cast; ring] at h
    exact h
  unfold base4U
  rw [h1c, h1s, h2c, h2s, h3c, h5c, h5s, h6c, h9c, hz]
  -- Multiply each degree-`2k` term by `(c² + s²)^(9 - k) = 1`
  have hre_z : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by intro a b; simp
  have him_z : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by intro a b; simp
  set u := c ^ 2 - s ^ 2
  set v := 2 * c * s
  have hpow_re_im : ∀ n : ℕ,
      (((u : ℂ) + (v : ℂ) * Complex.I) ^ (n + 1)).re =
        (((u : ℂ) + (v : ℂ) * Complex.I) ^ n).re * u -
        (((u : ℂ) + (v : ℂ) * Complex.I) ^ n).im * v ∧
      (((u : ℂ) + (v : ℂ) * Complex.I) ^ (n + 1)).im =
        (((u : ℂ) + (v : ℂ) * Complex.I) ^ n).re * v +
        (((u : ℂ) + (v : ℂ) * Complex.I) ^ n).im * u := by
    intro n
    rw [pow_succ, Complex.mul_re, Complex.mul_im]
    simp
  -- Compute powers 1..9 cleanly via `Complex.add_re` / `pow_succ`
  have hp1r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 1).re = u := by simp
  have hp1i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 1).im = v := by simp
  have hp2r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = u ^ 2 - v ^ 2 := by
    rw [(hpow_re_im 1).1, hp1r, hp1i]; ring
  have hp2i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).im = 2 * u * v := by
    rw [(hpow_re_im 1).2, hp1r, hp1i]; ring
  have hp3r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 3).re = u ^ 3 - 3 * u * v ^ 2 := by
    rw [(hpow_re_im 2).1, hp2r, hp2i]; ring
  have hp3i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 3).im = 3 * u ^ 2 * v - v ^ 3 := by
    rw [(hpow_re_im 2).2, hp2r, hp2i]; ring
  have hp4r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 4).re = u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 := by
    rw [(hpow_re_im 3).1, hp3r, hp3i]; ring
  have hp4i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 4).im = 4 * u ^ 3 * v - 4 * u * v ^ 3 := by
    rw [(hpow_re_im 3).2, hp3r, hp3i]; ring
  have hp5r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 5).re =
      u ^ 5 - 10 * u ^ 3 * v ^ 2 + 5 * u * v ^ 4 := by
    rw [(hpow_re_im 4).1, hp4r, hp4i]; ring
  have hp5i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 5).im =
      5 * u ^ 4 * v - 10 * u ^ 2 * v ^ 3 + v ^ 5 := by
    rw [(hpow_re_im 4).2, hp4r, hp4i]; ring
  have hp6r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 6).re =
      u ^ 6 - 15 * u ^ 4 * v ^ 2 + 15 * u ^ 2 * v ^ 4 - v ^ 6 := by
    rw [(hpow_re_im 5).1, hp5r, hp5i]; ring
  have hp6i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 6).im =
      6 * u ^ 5 * v - 20 * u ^ 3 * v ^ 3 + 6 * u * v ^ 5 := by
    rw [(hpow_re_im 5).2, hp5r, hp5i]; ring
  have hp7r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 7).re =
      u ^ 7 - 21 * u ^ 5 * v ^ 2 + 35 * u ^ 3 * v ^ 4 - 7 * u * v ^ 6 := by
    rw [(hpow_re_im 6).1, hp6r, hp6i]; ring
  have hp7i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 7).im =
      7 * u ^ 6 * v - 35 * u ^ 4 * v ^ 3 + 21 * u ^ 2 * v ^ 5 - v ^ 7 := by
    rw [(hpow_re_im 6).2, hp6r, hp6i]; ring
  have hp8r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 8).re =
      u ^ 8 - 28 * u ^ 6 * v ^ 2 + 70 * u ^ 4 * v ^ 4 - 28 * u ^ 2 * v ^ 6 + v ^ 8 := by
    rw [(hpow_re_im 7).1, hp7r, hp7i]; ring
  have hp8i : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 8).im =
      8 * u ^ 7 * v - 56 * u ^ 5 * v ^ 3 + 56 * u ^ 3 * v ^ 5 - 8 * u * v ^ 7 := by
    rw [(hpow_re_im 7).2, hp7r, hp7i]; ring
  have hp9r : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 9).re =
      u ^ 9 - 36 * u ^ 7 * v ^ 2 + 126 * u ^ 5 * v ^ 4 - 84 * u ^ 3 * v ^ 6 + 9 * u * v ^ 8 := by
    rw [(hpow_re_im 8).1, hp8r, hp8i]; ring
  rw [hp1r, hp1i, hp2r, hp2i, hp3r, hp5r, hp5i, hp6r, hp9r]
  dsimp [u, v]
  -- Homogenize by replacing `1` with `(c^2 + s^2)^k`
  have h1 : (1 : ℝ) = c ^ 2 + s ^ 2 := hcs.symm
  -- Just prove LHS - RHS is a multiple of `(c^2 + s^2 - 1)`? Even simpler: substitute `c^2 = 1 - s^2`? No!
  -- Multiply each term of LHS by `1 = (c^2 + s^2)^k` so BOTH sides are homogeneous degree 18 in `(c, s)`!
  have hlhs_homog :
      20 * (3 + 6 * ((c ^ 2 - s ^ 2) ^ 3 - 3 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 2) +
        4 * ((c ^ 2 - s ^ 2) ^ 6 - 15 * (c ^ 2 - s ^ 2) ^ 4 * (2 * c * s) ^ 2 +
          15 * (c ^ 2 - s ^ 2) ^ 2 * (2 * c * s) ^ 4 - (2 * c * s) ^ 6) +
        2 * ((c ^ 2 - s ^ 2) ^ 9 - 36 * (c ^ 2 - s ^ 2) ^ 7 * (2 * c * s) ^ 2 +
          126 * (c ^ 2 - s ^ 2) ^ 5 * (2 * c * s) ^ 4 -
          84 * (c ^ 2 - s ^ 2) ^ 3 * (2 * c * s) ^ 6 + 9 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 8) -
        49 / 10 * (c ^ 2 - s ^ 2) - 3 * (2 * c * s) -
        7 / 10 * ((c ^ 2 - s ^ 2) ^ 2 - (2 * c * s) ^ 2) -
        43 / 10 * (2 * (c ^ 2 - s ^ 2) * (2 * c * s)) -
        7 / 20 * ((c ^ 2 - s ^ 2) ^ 5 - 10 * (c ^ 2 - s ^ 2) ^ 3 * (2 * c * s) ^ 2 +
          5 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 4) -
        43 / 20 * (5 * (c ^ 2 - s ^ 2) ^ 4 * (2 * c * s) -
          10 * (c ^ 2 - s ^ 2) ^ 2 * (2 * c * s) ^ 3 + (2 * c * s) ^ 5) - 1 / 2) =
      50 * (c ^ 2 + s ^ 2) ^ 9 +
      120 * ((c ^ 2 - s ^ 2) ^ 3 - 3 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 2) * (c ^ 2 + s ^ 2) ^ 6 +
      80 * ((c ^ 2 - s ^ 2) ^ 6 - 15 * (c ^ 2 - s ^ 2) ^ 4 * (2 * c * s) ^ 2 +
        15 * (c ^ 2 - s ^ 2) ^ 2 * (2 * c * s) ^ 4 - (2 * c * s) ^ 6) * (c ^ 2 + s ^ 2) ^ 3 +
      40 * ((c ^ 2 - s ^ 2) ^ 9 - 36 * (c ^ 2 - s ^ 2) ^ 7 * (2 * c * s) ^ 2 +
        126 * (c ^ 2 - s ^ 2) ^ 5 * (2 * c * s) ^ 4 -
        84 * (c ^ 2 - s ^ 2) ^ 3 * (2 * c * s) ^ 6 + 9 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 8) -
      98 * (c ^ 2 - s ^ 2) * (c ^ 2 + s ^ 2) ^ 8 -
      60 * (2 * c * s) * (c ^ 2 + s ^ 2) ^ 8 -
      14 * ((c ^ 2 - s ^ 2) ^ 2 - (2 * c * s) ^ 2) * (c ^ 2 + s ^ 2) ^ 7 -
      86 * (2 * (c ^ 2 - s ^ 2) * (2 * c * s)) * (c ^ 2 + s ^ 2) ^ 7 -
      7 * ((c ^ 2 - s ^ 2) ^ 5 - 10 * (c ^ 2 - s ^ 2) ^ 3 * (2 * c * s) ^ 2 +
        5 * (c ^ 2 - s ^ 2) * (2 * c * s) ^ 4) * (c ^ 2 + s ^ 2) ^ 4 -
      43 * (5 * (c ^ 2 - s ^ 2) ^ 4 * (2 * c * s) -
        10 * (c ^ 2 - s ^ 2) ^ 2 * (2 * c * s) ^ 3 + (2 * c * s) ^ 5) * (c ^ 2 + s ^ 2) ^ 4 := by
    rw [hcs]; ring
  rw [hlhs_homog]
  ring

/-- Certified lower bound `base4U(x - 2/9) ≥ 1/2` for every `x` outside `(1/4, 1/2) + ℤ`. -/
theorem base4U_ge_half {x : ℝ}
    (hx : ¬ ((1 / 4 : ℝ) < Int.fract x ∧ Int.fract x < (1 / 2 : ℝ))) :
    (1 / 2 : ℝ) ≤ base4U (x - 2 / 9) := by
  -- Reduce to `y = Int.fract x ∈ [0, 1/4] ∪ [1/2, 1)`
  have hper : ∀ t : ℝ, base4U (t + 1) = base4U t := by
    intro t; unfold base4U
    rw [show 6 * Real.pi * (t + 1) = 6 * Real.pi * t + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 12 * Real.pi * (t + 1) = 12 * Real.pi * t + ((6 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 18 * Real.pi * (t + 1) = 18 * Real.pi * t + ((9 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 10 * Real.pi * (t + 1) = 10 * Real.pi * t + ((5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hperZ : ∀ (k : ℤ) (t : ℝ), base4U (t + k) = base4U t := periodic_add_int hper
  set y := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hU_y : base4U (x - 2 / 9) = base4U (y - 2 / 9) := by
    have : x - 2 / 9 = (y - 2 / 9) + ⌊x⌋ := by dsimp [y]; rw [Int.fract]; ring
    rw [this, hperZ]
  rw [hU_y]
  -- Helper 1: if `cos(π t) ≠ 0` and `sin(π t) / cos(π t) ∈ [-1, 11/125]`, then `1/2 ≤ base4U t`
  have hvia_tan : ∀ t : ℝ, Real.cos (Real.pi * t) ≠ 0 →
      -1 ≤ Real.sin (Real.pi * t) / Real.cos (Real.pi * t) →
      Real.sin (Real.pi * t) / Real.cos (Real.pi * t) ≤ 11 / 125 →
      (1 / 2 : ℝ) ≤ base4U t := by
    intro t hcne hlo hhi
    set c := Real.cos (Real.pi * t)
    set s := Real.sin (Real.pi * t)
    have hpos := base4RInt_pos hlo hhi
    have hhom := base4U_weierstrass_homog t
    have heq : 20 * (base4U t - 1 / 2) = c ^ 18 * b4PolyEval base4RIntPoly (s / c) := by
      rw [hhom]
      dsimp only
      simp only [base4RIntPoly, b4PolyEval]
      push_cast
      field_simp [hcne]
      ring
    have hc18 : 0 < c ^ 18 := by
      have : 0 < c ^ 2 := sq_pos_of_ne_zero hcne
      have : c ^ 18 = (c ^ 2) ^ 9 := by ring
      rw [this]; positivity
    linarith [mul_pos hc18 hpos]
  -- Helper 2: if `sin(π t) ≠ 0` and `cos(π t) / sin(π t) ∈ [-1, 21/25]`, then `1/2 ≤ base4U t`
  have hvia_cot : ∀ t : ℝ, Real.sin (Real.pi * t) ≠ 0 →
      -1 ≤ Real.cos (Real.pi * t) / Real.sin (Real.pi * t) →
      Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ 21 / 25 →
      (1 / 2 : ℝ) ≤ base4U t := by
    intro t hsne hlo hhi
    set c := Real.cos (Real.pi * t)
    set s := Real.sin (Real.pi * t)
    have hpos := base4RRec_pos hlo hhi
    have hhom := base4U_weierstrass_homog t
    have heq : 20 * (base4U t - 1 / 2) = s ^ 18 * b4PolyEval base4RRecPoly (c / s) := by
      rw [hhom]
      dsimp only
      have hrec : base4RRecPoly =
          [61, -206, 2995, 4544, -86908, 8680, 796268, -10848, -1799210, -32996,
           1678842, -20480, -727276, -952, 139068, 416, -12203, -894, 171] := rfl
      rw [hrec]
      simp only [b4PolyEval]
      push_cast
      field_simp [hsne]
      ring
    have hs18 : 0 < s ^ 18 := by
      have : 0 < s ^ 2 := sq_pos_of_ne_zero hsne
      have : s ^ 18 = (s ^ 2) ^ 9 := by ring
      rw [this]; positivity
    linarith [mul_pos hs18 hpos]
  -- Elementary angle bounds: `tan(π/36) ≤ 11/125` and `cot(5π/18) ≤ 21/25`
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have htan36 : Real.sin (Real.pi / 36) / Real.cos (Real.pi / 36) ≤ 11 / 125 := by
    have hsin : Real.sin (Real.pi / 36) ≤ Real.pi / 36 := Real.sin_le (by positivity)
    have hcos : 1 - (Real.pi / 36) ^ 2 / 2 ≤ Real.cos (Real.pi / 36) := b4_one_sub_sq_le_cos _
    have hcpos : 0 < Real.cos (Real.pi / 36) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [div_le_iff₀ hcpos]
    nlinarith
  have hcot518 : Real.cos (5 * Real.pi / 18) / Real.sin (5 * Real.pi / 18) ≤ 21 / 25 := by
    have harg : 5 * Real.pi / 18 = Real.pi / 2 - 2 * Real.pi / 9 := by ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    set θ := 2 * Real.pi / 9
    have hθ_lo : (0.6981 : ℝ) < θ := by dsimp [θ]; linarith
    have hθ_hi : θ < (0.69814 : ℝ) := by dsimp [θ]; linarith
    have hsin : Real.sin θ ≤ 0.643 := by
      have h1 := b4_sin_le_fifth (show 0 ≤ θ by linarith)
      have h3 : (0.6981 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hθ_lo.le 3
      have h5 : θ ^ 5 ≤ (0.69814 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hθ_hi.le 5
      norm_num at h3 h5; linarith
    have hcos : (0.766 : ℝ) ≤ Real.cos θ := by
      have h1 := b4_sixth_le_cos θ
      have h2 : θ ^ 2 ≤ (0.69814 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hθ_hi.le 2
      have h4 : (0.6981 : ℝ) ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ (by norm_num) hθ_lo.le 4
      have h6 : θ ^ 6 ≤ (0.69814 : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith) hθ_hi.le 6
      norm_num at h2 h4 h6; linarith
    have hcpos : 0 < Real.cos θ := by linarith
    rw [div_le_iff₀ hcpos]
    linarith
  -- Split `y ∈ [0, 1/4] ∪ [1/2, 35/36] ∪ [35/36, 1)`
  by_cases hy_small : y ≤ 1 / 4
  · -- `y - 2/9 ∈ [-2/9, 1/36] ⊂ (-1/4, 1/36]` → use `hvia_tan`
    set t := y - 2 / 9
    have hφ_lo : -Real.pi / 4 < Real.pi * t := by dsimp [t]; nlinarith
    have hφ_hi : Real.pi * t ≤ Real.pi / 36 := by dsimp [t]; nlinarith
    have hcpos : 0 < Real.cos (Real.pi * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hlo : -1 ≤ Real.sin (Real.pi * t) / Real.cos (Real.pi * t) := by
      rw [le_div_iff₀ hcpos]
      have hsum_nn : 0 ≤ Real.sin (Real.pi * t + Real.pi / 4) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsum_nn
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hhi : Real.sin (Real.pi * t) / Real.cos (Real.pi * t) ≤ 11 / 125 := by
      -- `tan` is monotone on `(-π/2, π/2)`
      have htan_mono : Real.sin (Real.pi * t) / Real.cos (Real.pi * t) ≤
          Real.sin (Real.pi / 36) / Real.cos (Real.pi / 36) := by
        have hc36 : 0 < Real.cos (Real.pi / 36) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [div_le_div_iff₀ hcpos hc36]
        have hsub : 0 ≤ Real.sin (Real.pi / 36 - Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_sub] at hsub
        linarith
      exact htan_mono.trans htan36
    exact hvia_tan t hcpos.ne' hlo hhi
  · have hy_half : 1 / 2 ≤ y := by
      by_contra hlt; exact hx ⟨by linarith, by linarith⟩
    by_cases hy_mid : y ≤ 35 / 36
    · -- `t = y - 2/9 ∈ [5/18, 3/4]` → `π t ∈ [5π/18, 3π/4]` → use `hvia_cot`
      set t := y - 2 / 9
      have hφ_lo : 5 * Real.pi / 18 ≤ Real.pi * t := by dsimp [t]; nlinarith
      have hφ_hi : Real.pi * t ≤ 3 * Real.pi / 4 := by dsimp [t]; nlinarith
      have hspos : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hlo : -1 ≤ Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
        rw [le_div_iff₀ hspos]
        have hsum_nn : 0 ≤ Real.sin (Real.pi * t + Real.pi / 4) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsum_nn
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hhi : Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ 21 / 25 := by
        have hcot_mono : Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤
            Real.cos (5 * Real.pi / 18) / Real.sin (5 * Real.pi / 18) := by
          have hs518 : 0 < Real.sin (5 * Real.pi / 18) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [div_le_div_iff₀ hspos hs518]
          have hsub : 0 ≤ Real.sin (Real.pi * t - 5 * Real.pi / 18) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_sub] at hsub
          linarith
        exact hcot_mono.trans hcot518
      exact hvia_cot t hspos.ne' hlo hhi
    · -- `y ∈ (35/36, 1)` → shift by `-1`: `t₁ = y - 1 - 2/9 ∈ (-1/4, -2/9)` → use `hvia_tan`
      have hshift : base4U (y - 2 / 9) = base4U (y - 1 - 2 / 9) := by
        rw [show y - 2 / 9 = (y - 1 - 2 / 9) + 1 by ring, hper]
      rw [hshift]
      set t := y - 1 - 2 / 9
      have hφ_lo : -Real.pi / 4 < Real.pi * t := by dsimp [t]; nlinarith
      have hφ_hi : Real.pi * t < 0 := by dsimp [t]; nlinarith
      have hcpos : 0 < Real.cos (Real.pi * t) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hlo : -1 ≤ Real.sin (Real.pi * t) / Real.cos (Real.pi * t) := by
        rw [le_div_iff₀ hcpos]
        have hsum_nn : 0 ≤ Real.sin (Real.pi * t + Real.pi / 4) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsum_nn
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hhi : Real.sin (Real.pi * t) / Real.cos (Real.pi * t) ≤ 11 / 125 := by
        have hsneg : Real.sin (Real.pi * t) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(Real.pi * t) by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        have hdiv_np : Real.sin (Real.pi * t) / Real.cos (Real.pi * t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsneg hcpos.le
        linarith
      exact hvia_tan t hcpos.ne' hlo hhi

/-- Exact complex constants for the base-4, `a = 1` bandwidth-2 certificate (`H = 2 = b - 2`). -/
private noncomputable def base4c1 : ℂ := (-49 / 10 : ℝ) + (3 : ℝ) * Complex.I
private noncomputable def base4c2 : ℂ := (-7 / 10 : ℝ) + (43 / 10 : ℝ) * Complex.I
private noncomputable def base4Alpha1 : ℂ :=
  -(1 / 4 : ℂ) * base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) +
  (1 / 2 : ℂ) * base4c1 - (1 / 4 : ℂ) * starRingEnd ℂ base4c2
private noncomputable def base4Alpha2 : ℂ :=
  -(1 / 8 : ℂ) * base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) -
  (1 / 4 : ℂ) * starRingEnd ℂ base4c1 + (3 / 8 : ℂ) * base4c2

/-- Bandwidth-2 complex coefficient pair `(w₁, w₂)` for base-4 interior digit `a = 1`. -/
noncomputable def base4CoeffsA1 : Fin 2 → ℂ :=
  ![base4Alpha1 * Complex.exp (-(4 * Real.pi / 9 : ℝ) * Complex.I),
    base4Alpha2 * Complex.exp (-(8 * Real.pi / 9 : ℝ) * Complex.I)]

/-- Reflected bandwidth-2 coefficient pair for base-4 interior digit `a = 2`. -/
noncomputable def base4CoeffsA2 : Fin 2 → ℂ :=
  fun h => starRingEnd ℂ (base4CoeffsA1 h)

/-- Base-4 weak-certificate coboundary `g_{4,1}(x)`. -/
noncomputable def base4WeakG (x : ℝ) : ℝ :=
  let t := x - 2 / 9
  let z := Complex.exp (2 * Real.pi * t * Complex.I)
  (Real.sin (3 * Real.pi * t)) ^ 2 -
  (1 / 4 : ℝ) * (base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) * z).re -
  (1 / 8 : ℝ) * (base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) * z ^ 2).re

/-- Exact algebraic coboundary factorization:
`P_{4,1}(x) + g_{4,1}(4 x) - g_{4,1}(x) = sin²(3π(x - 2/9)) · U(x - 2/9)`. -/
theorem base4_weak_coboundary_identity (x : ℝ) :
    radianTrigPoly 2 base4CoeffsA1 x + (base4WeakG (4 * x) - base4WeakG x) =
      (Real.sin (3 * Real.pi * (x - 2 / 9))) ^ 2 * base4U (x - 2 / 9) := by
  set t := x - 2 / 9
  set z := Complex.exp (2 * Real.pi * t * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    dsimp [z]
    rw [show (2 * ↑Real.pi * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.exp_neg]
  -- Rewrite `P_{4,1}(x)` in terms of `z`
  have hP_z : radianTrigPoly 2 base4CoeffsA1 x = (base4Alpha1 * z + base4Alpha2 * z ^ 2).re := by
    unfold radianTrigPoly base4CoeffsA1
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, zero_add]
    have hterm0 : base4Alpha1 * Complex.exp (-(4 * Real.pi / 9 : ℝ) * Complex.I) *
        Complex.exp (2 * Real.pi * ((1 : ℕ) : ℝ) * x * Complex.I) = base4Alpha1 * z := by
      dsimp [z, t]
      rw [mul_assoc, ← Complex.exp_add]
      apply congrArg (base4Alpha1 * ·)
      apply congrArg Complex.exp
      push_cast; ring
    have hterm1 : base4Alpha2 * Complex.exp (-(8 * Real.pi / 9 : ℝ) * Complex.I) *
        Complex.exp (2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * x * Complex.I) = base4Alpha2 * z ^ 2 := by
      dsimp [z, t]
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_nat_mul]
      apply congrArg (base4Alpha2 * ·)
      apply congrArg Complex.exp
      push_cast; ring
    rw [hterm0, hterm1, Complex.add_re]
  -- Rewrite `base4WeakG (4 * x)` in terms of `z`: note `4x - 2/9 = 4t + 2/3`
  have hG4 : base4WeakG (4 * x) =
      (Real.sin (12 * Real.pi * t)) ^ 2 -
      (1 / 4 : ℝ) * (base4c1 * z ^ 4).re -
      (1 / 8 : ℝ) * (base4c2 * z ^ 8).re := by
    unfold base4WeakG
    have h4t : 4 * x - 2 / 9 = 4 * t + 2 / 3 := by dsimp [t]; ring
    rw [h4t]
    dsimp only
    have hsin4 : Real.sin (3 * Real.pi * (4 * t + 2 / 3)) = Real.sin (12 * Real.pi * t) := by
      rw [show 3 * Real.pi * (4 * t + 2 / 3) = 12 * Real.pi * t + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    have hz4 : Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) *
        Complex.exp (2 * Real.pi * (4 * t + 2 / 3 : ℝ) * Complex.I) = z ^ 4 := by
      dsimp [z]
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hz8 : Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) *
        (Complex.exp (2 * Real.pi * (4 * t + 2 / 3 : ℝ) * Complex.I)) ^ 2 = z ^ 8 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsin4, mul_assoc base4c1, hz4, mul_assoc base4c2, hz8]
  -- Algebraic identity for `-4 sin²(3π t) = z^3 - 2 + z⁻¹^3`
  have hsin_sq : ((Real.sin (3 * Real.pi * t)) ^ 2 : ℂ) =
      -(1 / 4 : ℂ) * (z ^ 3 - 2 + (z ^ 3)⁻¹) := by
    have h1 : (Real.sin (3 * Real.pi * t) : ℂ) =
        (Complex.exp ((3 * Real.pi * t : ℝ) * Complex.I) -
          Complex.exp (-(3 * Real.pi * t : ℝ) * Complex.I)) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin]; unfold Complex.sin
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have he1 : Complex.exp ((3 * Real.pi * t : ℝ) * Complex.I) ^ 2 = z ^ 3 := by
      dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : Complex.exp (-(3 * Real.pi * t : ℝ) * Complex.I) ^ 2 = (z ^ 3)⁻¹ := by
      dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    have he12 : Complex.exp ((3 * Real.pi * t : ℝ) * Complex.I) *
        Complex.exp (-(3 * Real.pi * t : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hI2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
    rw [h1, div_pow, hI2]
    linear_combination (-he1 + 2 * he12 - he2) / 4
  have hsin12_sq : ((Real.sin (12 * Real.pi * t)) ^ 2 : ℂ) =
      -(1 / 4 : ℂ) * (z ^ 12 - 2 + (z ^ 12)⁻¹) := by
    have h1 : (Real.sin (12 * Real.pi * t) : ℂ) =
        (Complex.exp ((12 * Real.pi * t : ℝ) * Complex.I) -
          Complex.exp (-(12 * Real.pi * t : ℝ) * Complex.I)) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin]; unfold Complex.sin
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have he1 : Complex.exp ((12 * Real.pi * t : ℝ) * Complex.I) ^ 2 = z ^ 12 := by
      dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : Complex.exp (-(12 * Real.pi * t : ℝ) * Complex.I) ^ 2 = (z ^ 12)⁻¹ := by
      dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    have he12 : Complex.exp ((12 * Real.pi * t : ℝ) * Complex.I) *
        Complex.exp (-(12 * Real.pi * t : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hI2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
    rw [h1, div_pow, hI2]
    linear_combination (-he1 + 2 * he12 - he2) / 4
  -- Part 1: `sin²(12πt) - sin²(3πt) = sin²(3πt) * (3 + 6 cos(6πt) + 4 cos(12πt) + 2 cos(18πt))`
  have hpart1 : (Real.sin (12 * Real.pi * t)) ^ 2 - (Real.sin (3 * Real.pi * t)) ^ 2 =
      (Real.sin (3 * Real.pi * t)) ^ 2 *
        (3 + 6 * Real.cos (6 * Real.pi * t) + 4 * Real.cos (12 * Real.pi * t) +
          2 * Real.cos (18 * Real.pi * t)) := by
    have hcos_z : ∀ k : ℕ, (Real.cos (2 * k * Real.pi * t) : ℂ) = (z ^ k + (z ^ k)⁻¹) / 2 := by
      intro k
      rw [Complex.ofReal_cos]; unfold Complex.cos
      have ha : Complex.exp (((2 * (k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I) = z ^ k := by
        dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hb : Complex.exp (-((2 * (k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I) = (z ^ k)⁻¹ := by
        rw [neg_mul, Complex.exp_neg, ha]
      rw [ha, hb]
    have hc3 : (Real.cos (6 * Real.pi * t) : ℂ) = (z ^ 3 + (z ^ 3)⁻¹) / 2 := by
      have h := hcos_z 3
      rw [show 2 * ((3 : ℕ) : ℝ) * Real.pi * t = 6 * Real.pi * t by push_cast; ring] at h
      exact h
    have hc6 : (Real.cos (12 * Real.pi * t) : ℂ) = (z ^ 6 + (z ^ 6)⁻¹) / 2 := by
      have h := hcos_z 6
      rw [show 2 * ((6 : ℕ) : ℝ) * Real.pi * t = 12 * Real.pi * t by push_cast; ring] at h
      exact h
    have hc9 : (Real.cos (18 * Real.pi * t) : ℂ) = (z ^ 9 + (z ^ 9)⁻¹) / 2 := by
      have h := hcos_z 9
      rw [show 2 * ((9 : ℕ) : ℝ) * Real.pi * t = 18 * Real.pi * t by push_cast; ring] at h
      exact h
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    rw [hsin12_sq, hsin_sq, hc3, hc6, hc9]
    have hz12 : z ^ 12 ≠ 0 := pow_ne_zero 12 hz_ne
    have hz9 : z ^ 9 ≠ 0 := pow_ne_zero 9 hz_ne
    have hz6 : z ^ 6 ≠ 0 := pow_ne_zero 6 hz_ne
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
    field_simp [hz12, hz9, hz6, hz3]
    ring
  -- Part 2: `c₁, c₂` coboundary terms equal `sin²(3π t) * (Re(c₁ z) + Re(c₂ (z² + z⁵/2)))`
  have hre_conj : ∀ w : ℂ, (starRingEnd ℂ w).re = w.re := fun w => Complex.conj_re w
  have hpart2 :
      (base4Alpha1 * z + base4Alpha2 * z ^ 2).re +
      (-(1 / 4 : ℝ) * (base4c1 * z ^ 4).re - (1 / 8 : ℝ) * (base4c2 * z ^ 8).re) -
      (-(1 / 4 : ℝ) * (base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) * z).re -
       (1 / 8 : ℝ) * (base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) * z ^ 2).re) =
      (Real.sin (3 * Real.pi * t)) ^ 2 *
        ((base4c1 * z).re + (base4c2 * z ^ 2).re + (1 / 2 : ℝ) * (base4c2 * z ^ 5).re) := by
    -- Rewrite `Re(conj(c₂) * z) = Re(c₂ * z⁻¹)` and `Re(conj(c₁) * z²) = Re(c₁ * z⁻²)`
    have hconj1 : (starRingEnd ℂ base4c2 * z).re = (base4c2 * z⁻¹).re := by
      rw [← hre_conj (starRingEnd ℂ base4c2 * z), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, hz_conj]
    have hconj2 : (starRingEnd ℂ base4c1 * z ^ 2).re = (base4c1 * (z ^ 2)⁻¹).re := by
      rw [← hre_conj (starRingEnd ℂ base4c1 * z ^ 2), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, map_pow, hz_conj, inv_pow]
    -- Expand `base4Alpha1 * z + base4Alpha2 * z^2`
    have hexp_P : (base4Alpha1 * z + base4Alpha2 * z ^ 2).re =
        -(1 / 4 : ℝ) * (base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) * z).re +
        (1 / 2 : ℝ) * (base4c1 * z).re - (1 / 4 : ℝ) * (base4c2 * z⁻¹).re -
        (1 / 8 : ℝ) * (base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) * z ^ 2).re -
        (1 / 4 : ℝ) * (base4c1 * (z ^ 2)⁻¹).re + (3 / 8 : ℝ) * (base4c2 * z ^ 2).re := by
      unfold base4Alpha1 base4Alpha2
      have h1 : ((-(1 / 4 : ℂ) * base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) +
          (1 / 2 : ℂ) * base4c1 - (1 / 4 : ℂ) * starRingEnd ℂ base4c2) * z +
          (-(1 / 8 : ℂ) * base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) -
          (1 / 4 : ℂ) * starRingEnd ℂ base4c1 + (3 / 8 : ℂ) * base4c2) * z ^ 2) =
          ((-1 / 4 : ℝ) : ℂ) * (base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) * z) +
          ((1 / 2 : ℝ) : ℂ) * (base4c1 * z) +
          ((-1 / 4 : ℝ) : ℂ) * (starRingEnd ℂ base4c2 * z) +
          ((-1 / 8 : ℝ) : ℂ) * (base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) * z ^ 2) +
          ((-1 / 4 : ℝ) : ℂ) * (starRingEnd ℂ base4c1 * z ^ 2) +
          ((3 / 8 : ℝ) : ℂ) * (base4c2 * z ^ 2) := by push_cast; ring
      rw [h1]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      rw [hconj1, hconj2]
      ring
    rw [hexp_P]
    -- Now use `z^4 - 2z + z⁻² = -4 sin²(3πt) z` and `z^8 - 3z² + 2z⁻¹ = -4 sin²(3πt) (2z² + z⁵)`!
    have hid1 : -(1 / 4 : ℂ) * (base4c1 * z ^ 4) + (1 / 2 : ℂ) * (base4c1 * z) -
        (1 / 4 : ℂ) * (base4c1 * (z ^ 2)⁻¹) =
        ((Real.sin (3 * Real.pi * t)) ^ 2 : ℂ) * (base4c1 * z) := by
      rw [hsin_sq]
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
      field_simp [hz3, hz2]; ring
    have hid2 : -(1 / 8 : ℂ) * (base4c2 * z ^ 8) + (3 / 8 : ℂ) * (base4c2 * z ^ 2) -
        (1 / 4 : ℂ) * (base4c2 * z⁻¹) =
        ((Real.sin (3 * Real.pi * t)) ^ 2 : ℂ) * (base4c2 * z ^ 2 + (1 / 2 : ℂ) * (base4c2 * z ^ 5)) := by
      rw [hsin_sq]
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
      field_simp [hz3, hz_ne]; ring
    have hre1 := congrArg Complex.re hid1
    have hre2 := congrArg Complex.re hid2
    rw [show -(1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow] at hre1
    rw [show -(1 / 8 : ℂ) = ((-1 / 8 : ℝ) : ℂ) by push_cast; ring,
      show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow] at hre2
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hre1 hre2
    linarith
  -- Part 3: Match `base4U t` with the `Re` expressions
  have hU_match : base4U t =
      (3 + 6 * Real.cos (6 * Real.pi * t) + 4 * Real.cos (12 * Real.pi * t) +
        2 * Real.cos (18 * Real.pi * t)) +
      ((base4c1 * z).re + (base4c2 * z ^ 2).re + (1 / 2 : ℝ) * (base4c2 * z ^ 5).re) := by
    have hz_re : ∀ k : ℕ, (z ^ k).re = Real.cos (2 * k * Real.pi * t) := fun k => by
      dsimp [z]; rw [← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑Real.pi * (t : ℂ) * Complex.I) =
          ((2 * (k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hz_im : ∀ k : ℕ, (z ^ k).im = Real.sin (2 * k * Real.pi * t) := fun k => by
      dsimp [z]; rw [← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑Real.pi * (t : ℂ) * Complex.I) =
          ((2 * (k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    unfold base4U base4c1 base4c2
    rw [Complex.mul_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have h1r : z.re = Real.cos (2 * Real.pi * t) := by
      have h := hz_re 1
      rw [pow_one, show 2 * ((1 : ℕ) : ℝ) * Real.pi * t = 2 * Real.pi * t by push_cast; ring] at h
      exact h
    have h1i : z.im = Real.sin (2 * Real.pi * t) := by
      have h := hz_im 1
      rw [pow_one, show 2 * ((1 : ℕ) : ℝ) * Real.pi * t = 2 * Real.pi * t by push_cast; ring] at h
      exact h
    have h2r : (z ^ 2).re = Real.cos (4 * Real.pi * t) := by
      have h := hz_re 2
      rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi * t = 4 * Real.pi * t by push_cast; ring] at h
      exact h
    have h2i : (z ^ 2).im = Real.sin (4 * Real.pi * t) := by
      have h := hz_im 2
      rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi * t = 4 * Real.pi * t by push_cast; ring] at h
      exact h
    have h5r : (z ^ 5).re = Real.cos (10 * Real.pi * t) := by
      have h := hz_re 5
      rw [show 2 * ((5 : ℕ) : ℝ) * Real.pi * t = 10 * Real.pi * t by push_cast; ring] at h
      exact h
    have h5i : (z ^ 5).im = Real.sin (10 * Real.pi * t) := by
      have h := hz_im 5
      rw [show 2 * ((5 : ℕ) : ℝ) * Real.pi * t = 10 * Real.pi * t by push_cast; ring] at h
      exact h
    rw [h1r, h1i, h2r, h2i, h5r, h5i]
    ring
  rw [hP_z, hG4, hU_match]
  unfold base4WeakG
  linarith

/-- Full-Gaussian bandwidth-2 coboundary for base-4 interior digit `a = 1` at `q = 1 / 10`. -/
noncomputable def base4LiftG (x : ℝ) : ℝ :=
  2 * ((1 / 10 : ℝ) * base4WeakG x + (1 / 10 : ℝ) ^ 4 * base4WeakG (4 * x))

set_option maxHeartbeats 400000 in
/-- **Certified Base-4 Bandwidth-2 Lift for Interior Digit `a = 1` (Theorem 3.2(2)):**
At bandwidth `H = 2 = 4 - 2` and `q = 1 / 10`, the full radian Gaussian observable
`F_{1/10, P_{4,1}}` with coboundary `base4LiftG` is strictly bounded below by
`(1/5) * (1/10)^9 > 0` on every point `x` whose orbit avoids base-4 digit `1`. -/
theorem base4_bandwidth2_lift_a1 {x : ℝ} (hx : avoidsDigit 4 ⟨1, by decide⟩ x) :
    (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ 9 ≤
      radianGaussMulti 2 base4CoeffsA1 (1 / 10) x + (base4LiftG (4 * x) - base4LiftG x) := by
  set q : ℝ := 1 / 10
  have hq0 : 0 < q := by norm_num
  have hq1 : q < 1 := by norm_num
  -- `x` and `4 * x` both avoid `(1/4, 1/2)` modulo 1
  have hx0 : ¬ ((1 / 4 : ℝ) < Int.fract x ∧ Int.fract x < (1 / 2 : ℝ)) := by
    rintro ⟨h1, h2⟩
    refine hx 0 ⟨?_, ?_⟩
    · simpa using h1
    · norm_num at h2 ⊢; linarith
  have hx1 : ¬ ((1 / 4 : ℝ) < Int.fract (4 * x) ∧ Int.fract (4 * x) < (1 / 2 : ℝ)) := by
    rintro ⟨h1, h2⟩
    refine hx 1 ⟨?_, ?_⟩
    · simpa using h1
    · norm_num at h2 ⊢; linarith
  -- Bound `‖w₁‖ ≤ 6`, `‖w₂‖ ≤ 4`, hence `∑ ‖w_h‖ ≤ 10`
  have hnorm_neg_exp : ∀ θ : ℝ, ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := fun θ => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hc1_norm : ‖base4c1‖ ≤ 6 := by
    have hsq : ‖base4c1‖ ^ 2 ≤ 6 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      unfold base4c1; simp; norm_num
    nlinarith [norm_nonneg base4c1]
  have hc2_norm : ‖base4c2‖ ≤ 5 := by
    have hsq : ‖base4c2‖ ^ 2 ≤ 5 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      unfold base4c2; simp; norm_num
    nlinarith [norm_nonneg base4c2]
  have hw1_norm : ‖base4CoeffsA1 0‖ ≤ 6 := by
    simp only [base4CoeffsA1, Matrix.cons_val_zero, norm_mul, hnorm_neg_exp, mul_one]
    unfold base4Alpha1
    have h1 := norm_sub_le (-(1 / 4 : ℂ) * base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I) +
      (1 / 2 : ℂ) * base4c1) ((1 / 4 : ℂ) * starRingEnd ℂ base4c2)
    have h2 := norm_add_le (-(1 / 4 : ℂ) * base4c1 * Complex.exp (-(4 * Real.pi / 3 : ℝ) * Complex.I))
      ((1 / 2 : ℂ) * base4c1)
    simp only [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat,
      hnorm_neg_exp, Complex.norm_conj, mul_one] at h1 h2
    linarith
  have hw2_norm : ‖base4CoeffsA1 1‖ ≤ 4 := by
    simp only [base4CoeffsA1, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul,
      hnorm_neg_exp, mul_one]
    unfold base4Alpha2
    have h1 := norm_add_le (-(1 / 8 : ℂ) * base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I) -
      (1 / 4 : ℂ) * starRingEnd ℂ base4c1) ((3 / 8 : ℂ) * base4c2)
    have h2 := norm_sub_le (-(1 / 8 : ℂ) * base4c2 * Complex.exp (-(8 * Real.pi / 3 : ℝ) * Complex.I))
      ((1 / 4 : ℂ) * starRingEnd ℂ base4c1)
    simp only [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat,
      hnorm_neg_exp, Complex.norm_conj, mul_one] at h1 h2
    linarith
  have hP_bound : ∀ y : ℝ, |radianTrigPoly 2 base4CoeffsA1 y| ≤ 10 := fun y => by
    have h1 := radianTrigPoly_abs_le 2 base4CoeffsA1 y
    rw [Fin.sum_univ_two] at h1
    linarith
  -- Evaluate `P_{4,1}(0) ≥ 3/8` directly from `base4_weak_coboundary_identity 0` and `base4U_ge_half`!
  have hP0_ge : (3 / 8 : ℝ) ≤ radianTrigPoly 2 base4CoeffsA1 0 := by
    have hid0 := base4_weak_coboundary_identity 0
    simp only [mul_zero, sub_self, add_zero, zero_sub] at hid0
    have hU0 : (1 / 2 : ℝ) ≤ base4U (0 - 2 / 9) :=
      base4U_ge_half (by rw [Int.fract_zero]; norm_num)
    simp only [zero_sub] at hU0
    have hsin0 : (Real.sin (3 * Real.pi * -(2 / 9 : ℝ))) ^ 2 = 3 / 4 := by
      rw [show 3 * Real.pi * -(2 / 9 : ℝ) = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg,
        Real.sin_pi_sub, Real.sin_pi_div_three, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hid0, hsin0]
    linarith
  -- Split off `k = 0, 1, 2` (i.e. `k + 1 = 1, 2, 3`) from the `tsum`
  let f : ℕ → ℝ := fun k => q ^ ((k + 1) ^ 2) * radianTrigPoly 2 base4CoeffsA1 ((((k + 1) ^ 2 : ℕ) : ℝ) * x)
  have hf_sum : Summable f := radianGaussMulti_term_summable 2 base4CoeffsA1 hq0.le hq1 x
  have hsplit3 : ∑' k : ℕ, f k = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    have h1 : Summable (fun k => f (k + 1)) := hf_sum.comp_injective (add_left_injective 1)
    have h2 : Summable (fun k => f (k + 2)) := hf_sum.comp_injective (add_left_injective 2)
    rw [hf_sum.tsum_eq_zero_add, h1.tsum_eq_zero_add]
    have h12 : (fun k => f (k + 1 + 1)) = (fun k => f (k + 2)) := by ext k; congr 1
    rw [h12, h2.tsum_eq_zero_add]
    have h23 : (fun k => f (k + 2 + 1)) = (fun k => f (k + 3)) := by ext k; congr 1
    rw [h23]; ring
  -- Tail bounds for `∑' k, f (k + 3)` (`k + 1 ≥ 4`) and `f 2 + ∑' k, f (k + 3)` (`k + 1 ≥ 3`)
  have htail_ge4 : |∑' k : ℕ, f (k + 3)| ≤ 10 * (q ^ 16 / (1 - q)) := by
    have hgeom : Summable (fun k : ℕ => 10 * q ^ 16 * q ^ k) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left (10 * q ^ 16)
    have hle : ∀ k : ℕ, ‖f (k + 3)‖ ≤ 10 * q ^ 16 * q ^ k := by
      intro k
      rw [Real.norm_eq_abs]
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
      have hpow : q ^ ((k + 3 + 1) ^ 2) ≤ q ^ (16 + k) :=
        pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
      rw [pow_add] at hpow
      have h10 := hP_bound ((((k + 3 + 1) ^ 2 : ℕ) : ℝ) * x)
      have hqnn : 0 ≤ q ^ ((k + 3 + 1) ^ 2) := pow_nonneg hq0.le _
      nlinarith
    have hsum3_norm : Summable (fun k : ℕ => ‖f (k + 3)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
    have hnorm := norm_tsum_le_tsum_norm hsum3_norm
    rw [Real.norm_eq_abs] at hnorm
    have hts := Summable.tsum_le_tsum hle hsum3_norm hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at hts
    calc |∑' k : ℕ, f (k + 3)| ≤ ∑' k : ℕ, ‖f (k + 3)‖ := hnorm
      _ ≤ 10 * q ^ 16 * (1 - q)⁻¹ := hts
      _ = 10 * (q ^ 16 / (1 - q)) := by ring
  have htail_ge3 : |f 2 + ∑' k : ℕ, f (k + 3)| ≤ 10 * (q ^ 9 / (1 - q)) := by
    have hf2 : |f 2| ≤ 10 * q ^ 9 := by
      dsimp [f]; rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
      have h10 := hP_bound (9 * x)
      have hq9 : (0 : ℝ) ≤ q ^ 9 := pow_nonneg hq0.le _
      nlinarith
    have h1 := abs_add_le (f 2) (∑' k : ℕ, f (k + 3))
    have hq_num : 10 * q ^ 9 + 10 * (q ^ 16 / (1 - q)) ≤ 10 * (q ^ 9 / (1 - q)) := by
      dsimp [q]; norm_num
    calc |f 2 + ∑' k : ℕ, f (k + 3)| ≤ |f 2| + |∑' k : ℕ, f (k + 3)| := h1
      _ ≤ 10 * q ^ 9 + 10 * (q ^ 16 / (1 - q)) := add_le_add hf2 htail_ge4
      _ ≤ 10 * (q ^ 9 / (1 - q)) := hq_num
  -- Combine `k = 1, 2` with the coboundary `base4LiftG`
  set s := Real.sin (3 * Real.pi * (x - 2 / 9))
  have hk1_ge : 2 * q * ((1 / 2 : ℝ) * s ^ 2) ≤
      2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x) := by
    have hid := base4_weak_coboundary_identity x
    have hU := base4U_ge_half hx0
    have hf0 : f 0 = q * radianTrigPoly 2 base4CoeffsA1 x := by dsimp [f]; simp
    rw [hf0]
    have hstep : 2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x) =
        2 * q * (radianTrigPoly 2 base4CoeffsA1 x + (base4WeakG (4 * x) - base4WeakG x)) := by rw [hf0]; ring
    rw [← hf0, hstep, hid]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have hk2_ge : 0 ≤ 2 * f 1 + 2 * q ^ 4 * (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x)) := by
    have hid := base4_weak_coboundary_identity (4 * x)
    have hU := base4U_ge_half hx1
    have hf1 : f 1 = q ^ 4 * radianTrigPoly 2 base4CoeffsA1 (4 * x) := by dsimp [f]
    have hstep : 2 * f 1 + 2 * q ^ 4 * (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x)) =
        2 * q ^ 4 * (radianTrigPoly 2 base4CoeffsA1 (4 * x) + (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x))) := by
      rw [hf1]; ring
    rw [hstep, hid]
    have hs2 : 0 ≤ (Real.sin (3 * Real.pi * (4 * x - 2 / 9))) ^ 2 := sq_nonneg _
    have hq4 : 0 ≤ 2 * q ^ 4 := by positivity
    nlinarith
  have htotal :
      radianGaussMulti 2 base4CoeffsA1 q x + (base4LiftG (4 * x) - base4LiftG x) =
      (2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x)) +
      (2 * f 1 + 2 * q ^ 4 * (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x))) +
      2 * (f 2 + ∑' k : ℕ, f (k + 3)) := by
    unfold radianGaussMulti base4LiftG
    change 2 * ∑' k : ℕ, f k + _ = _
    rw [hsplit3]
    ring
  rw [htotal]
  -- Split cases on `|s| ≤ 1/500` vs `|s| > 1/500`
  by_cases hs_small : |s| ≤ 1 / 500
  · -- Near `Γ₁`: `P_{4,1}(9 x) ≥ P_{4,1}(0) - 84 |s| ≥ 3/8 - 84/500 > 1/5`
    have hdiff : |radianTrigPoly 2 base4CoeffsA1 (9 * x) - radianTrigPoly 2 base4CoeffsA1 0| ≤ 84 * |s| := by
      -- `9 x = 9 (x - 2/9) + 2`, so `e(9 h x) = e(9 h (x - 2/9))`
      have hsin9 : |Real.sin (9 * Real.pi * (x - 2 / 9))| ≤ 3 * |s| := by
        have h3 : Real.sin (9 * Real.pi * (x - 2 / 9)) = 3 * s - 4 * s ^ 3 := by
          have harg : 9 * Real.pi * (x - 2 / 9) = 3 * (3 * Real.pi * (x - 2 / 9)) := by ring
          rw [harg, Real.sin_three_mul]
        rw [h3]
        have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
        have hfact : 3 * s - 4 * s ^ 3 = s * (3 - 4 * s ^ 2) := by ring
        rw [hfact, abs_mul]
        have hsq : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs1]
        have hsq0 : 0 ≤ s ^ 2 := sq_nonneg s
        have h34 : |3 - 4 * s ^ 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg s]
      have hsin18 : |Real.sin (18 * Real.pi * (x - 2 / 9))| ≤ 6 * |s| := by
        have h2 : Real.sin (18 * Real.pi * (x - 2 / 9)) =
            2 * Real.sin (9 * Real.pi * (x - 2 / 9)) * Real.cos (9 * Real.pi * (x - 2 / 9)) := by
          rw [show 18 * Real.pi * (x - 2 / 9) = 2 * (9 * Real.pi * (x - 2 / 9)) by ring,
            Real.sin_two_mul]
        rw [h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hc1 := Real.abs_cos_le_one (9 * Real.pi * (x - 2 / 9))
        nlinarith [abs_nonneg (Real.sin (9 * Real.pi * (x - 2 / 9)))]
      have hexp_diff : ∀ θ : ℝ, ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
        intro θ
        have hfac : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
            Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.sin θ : ℝ) * Complex.I) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
          unfold Complex.sin
          have hmul : (2 : ℂ) * ((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.I / 2) * Complex.I =
              Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) := by
            have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
            linear_combination
              (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * hI2
          rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = (2 : ℂ) * (θ : ℂ) * Complex.I := by ring
          have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
          rw [h1, h2, Complex.exp_zero]
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hre_diff :
          radianTrigPoly 2 base4CoeffsA1 (9 * x) - radianTrigPoly 2 base4CoeffsA1 0 =
          (base4CoeffsA1 0 * (Complex.exp ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re +
          (base4CoeffsA1 1 * (Complex.exp ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re := by
        unfold radianTrigPoly
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, mul_one, zero_add]
        have he1 : Complex.exp (2 * ↑Real.pi * ((1 : ℕ) : ℝ) * ↑(9 * x) * Complex.I) =
            Complex.exp ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) := by
          have harg : (2 * ↑Real.pi * (((1 : ℕ) : ℝ) : ℂ) * ↑(9 * x) * Complex.I : ℂ) =
              ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) : ℂ) * Complex.I +
              ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        have he2 : Complex.exp (2 * ↑Real.pi * ((1 + 1 : ℕ) : ℝ) * ↑(9 * x) * Complex.I) =
            Complex.exp ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) := by
          have harg : (2 * ↑Real.pi * (((1 + 1 : ℕ) : ℝ) : ℂ) * ↑(9 * x) * Complex.I : ℂ) =
              ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) : ℂ) * Complex.I +
              ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        rw [he1, he2, mul_sub_one, mul_sub_one, Complex.sub_re, Complex.sub_re]
        ring
      rw [hre_diff]
      have ht1 := abs_add_le
        (base4CoeffsA1 0 * (Complex.exp ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re
        (base4CoeffsA1 1 * (Complex.exp ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re
      have ha1 : |(base4CoeffsA1 0 * (Complex.exp ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re| ≤
          ‖base4CoeffsA1 0‖ * (2 * |Real.sin (9 * Real.pi * (x - 2 / 9))|) := by
        calc _ ≤ ‖base4CoeffsA1 0 * (Complex.exp ((2 * (9 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖base4CoeffsA1 0‖ * (2 * |Real.sin (9 * Real.pi * (x - 2 / 9))|) := by
              rw [norm_mul, hexp_diff]
      have ha2 : |(base4CoeffsA1 1 * (Complex.exp ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)).re| ≤
          ‖base4CoeffsA1 1‖ * (2 * |Real.sin (18 * Real.pi * (x - 2 / 9))|) := by
        calc _ ≤ ‖base4CoeffsA1 1 * (Complex.exp ((2 * (18 * Real.pi * (x - 2 / 9)) : ℝ) * Complex.I) - 1)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖base4CoeffsA1 1‖ * (2 * |Real.sin (18 * Real.pi * (x - 2 / 9))|) := by
              rw [norm_mul, hexp_diff]
      nlinarith [norm_nonneg (base4CoeffsA1 0), norm_nonneg (base4CoeffsA1 1), abs_nonneg s]
    have hP9_ge : (1 / 5 : ℝ) ≤ radianTrigPoly 2 base4CoeffsA1 (9 * x) := by
      linarith [(abs_le.mp hdiff).1]
    have hf2_ge : (1 / 5 : ℝ) * q ^ 9 ≤ f 2 := by
      have hf2_eq : f 2 = q ^ 9 * radianTrigPoly 2 base4CoeffsA1 (9 * x) := by dsimp [f]
      rw [hf2_eq]
      have hq9 : 0 ≤ q ^ 9 := by positivity
      nlinarith
    have hk1_nn : 0 ≤ 2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x) :=
      (by positivity : (0 : ℝ) ≤ 2 * q * ((1 / 2 : ℝ) * s ^ 2)).trans hk1_ge
    have hq_eq : q = 1 / 10 := rfl
    have htail_num : 2 * (10 * (q ^ 16 / (1 - q))) ≤ (1 / 5 : ℝ) * q ^ 9 := by
      rw [hq_eq]; norm_num
    have htail_lo : -(10 * (q ^ 16 / (1 - q))) ≤ ∑' k : ℕ, f (k + 3) := (abs_le.mp htail_ge4).1
    have hpart2 : (1 / 5 : ℝ) * q ^ 9 ≤ 2 * (f 2 + ∑' k : ℕ, f (k + 3)) := by
      calc (1 / 5 : ℝ) * q ^ 9 = 2 * ((1 / 5 : ℝ) * q ^ 9) - (1 / 5 : ℝ) * q ^ 9 := by ring
        _ ≤ 2 * f 2 - 2 * (10 * (q ^ 16 / (1 - q))) := sub_le_sub (by linarith) htail_num
        _ ≤ 2 * (f 2 + ∑' k : ℕ, f (k + 3)) := by linarith
    calc (1 / 5 : ℝ) * q ^ 9 = 0 + 0 + (1 / 5 : ℝ) * q ^ 9 := by ring
      _ ≤ (2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x)) +
          (2 * f 1 + 2 * q ^ 4 * (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x))) +
          2 * (f 2 + ∑' k : ℕ, f (k + 3)) := add_le_add (add_le_add hk1_nn hk2_ge) hpart2
  · -- Away from `Γ₁`: `|s| > 1/500`, so `2 q * (1/2) s² = q s² > q / 250000` beats all `k ≥ 3`
    push Not at hs_small
    have hs2 : (1 / 250000 : ℝ) < s ^ 2 := by
      have h1 : (1 / 500 : ℝ) ^ 2 < |s| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      norm_num at h1
      exact h1
    have hq_eq : q = 1 / 10 := rfl
    have hnum : (1 / 5 : ℝ) * q ^ 9 + 2 * (10 * (q ^ 9 / (1 - q))) ≤ q * (1 / 250000 : ℝ) := by
      rw [hq_eq]; norm_num
    have hk1_gt : q * (1 / 250000 : ℝ) ≤ 2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x) := by
      have hmul : q * (1 / 250000 : ℝ) < q * s ^ 2 := mul_lt_mul_of_pos_left hs2 hq0
      have hrew : 2 * q * ((1 / 2 : ℝ) * s ^ 2) = q * s ^ 2 := by ring
      linarith
    have htail_lo : -(2 * (10 * (q ^ 9 / (1 - q)))) ≤ 2 * (f 2 + ∑' k : ℕ, f (k + 3)) := by
      have h := (abs_le.mp htail_ge3).1
      linarith
    calc (1 / 5 : ℝ) * q ^ 9
        ≤ q * (1 / 250000 : ℝ) + 0 + -(2 * (10 * (q ^ 9 / (1 - q)))) := by linarith
      _ ≤ (2 * f 0 + 2 * q * (base4WeakG (4 * x) - base4WeakG x)) +
          (2 * f 1 + 2 * q ^ 4 * (base4WeakG (4 * (4 * x)) - base4WeakG (4 * x))) +
          2 * (f 2 + ∑' k : ℕ, f (k + 3)) := add_le_add (add_le_add hk1_gt hk2_ge) htail_lo

/-- **Certified Base-4 Bandwidth-2 Lift for Interior Digit `a = 2` (by reflection `x ↦ -x`):**
At bandwidth `H = 2 = 4 - 2` and `q = 1 / 10`, the reflected observable `F_{1/10, P_{4,2}}`
with coboundary `x ↦ base4LiftG (-x)` is strictly bounded below by `(1/5) * (1/10)^9 > 0`
on every point `x` whose orbit avoids base-4 digit `2`. -/
theorem base4_bandwidth2_lift_a2 {x : ℝ} (hx : avoidsDigit 4 ⟨2, by decide⟩ x) :
    (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ 9 ≤
      radianGaussMulti 2 base4CoeffsA2 (1 / 10) x + (base4LiftG (-(4 * x)) - base4LiftG (-x)) := by
  have hneg_avoids : avoidsDigit 4 ⟨1, by decide⟩ (-x) := by
    intro n ⟨hlo, hhi⟩
    have h4n : ((4 : ℕ) : ℝ) ^ n * (-x) = -(((4 : ℕ) : ℝ) ^ n * x) := by ring
    rw [h4n] at hlo hhi
    by_cases hint : Int.fract (((4 : ℕ) : ℝ) ^ n * x) = 0
    · rw [Int.fract_neg_eq_zero.mpr hint] at hlo
      norm_num at hlo
    · have hfn : Int.fract (-(((4 : ℕ) : ℝ) ^ n * x)) = 1 - Int.fract (((4 : ℕ) : ℝ) ^ n * x) :=
        Int.fract_neg hint
      rw [hfn] at hlo hhi
      exact hx n ⟨by norm_num at hhi ⊢; linarith, by norm_num at hlo ⊢; linarith⟩
  have hP_refl : ∀ y : ℝ, radianTrigPoly 2 base4CoeffsA2 y = radianTrigPoly 2 base4CoeffsA1 (-y) := by
    intro y
    unfold radianTrigPoly base4CoeffsA2
    apply Finset.sum_congr rfl
    intro h _
    rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      show (2 * ↑Real.pi * ((h.val + 1 : ℕ) : ℝ) * (y : ℂ) * Complex.I) =
        ((2 * Real.pi * ((h.val + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 3; push_cast; ring
  have hF_refl : radianGaussMulti 2 base4CoeffsA2 (1 / 10) x =
      radianGaussMulti 2 base4CoeffsA1 (1 / 10) (-x) := by
    unfold radianGaussMulti
    apply congrArg (2 * ·)
    apply tsum_congr; intro k
    apply congrArg ((1 / 10 : ℝ) ^ ((k + 1) ^ 2) * ·)
    rw [hP_refl, show -((((k + 1) ^ 2 : ℕ) : ℝ) * x) = (((k + 1) ^ 2 : ℕ) : ℝ) * (-x) by ring]
  rw [hF_refl, show -(4 * x) = 4 * (-x) by ring]
  exact base4_bandwidth2_lift_a1 hneg_avoids

end Base4Bandwidth2Lift

/-! ### 5. Universal `1 / (b - 1)` Wiener Ceiling for Every Base `b ≥ 3` and Digit `a` -/

section UniversalWienerCeiling

/-- Periodic point of period dividing `M ≥ 1` in base `b` whose digits all avoid `a : Fin b`. -/
noncomputable def baseBPerPoint (b M : ℕ) (a : Fin b) (w : Fin M → {d : Fin b // d ≠ a}) : ℝ :=
  (∑ j : Fin M, ((w j).val.val : ℝ) * (b : ℝ) ^ j.val) / ((b : ℝ) ^ M - 1)

/-- Uniform `T_b`-invariant probability average over all `(b - 1)^M` periodic words avoiding `a`. -/
noncomputable def baseBPerAvg (b M : ℕ) (a : Fin b) (f : ℝ → ℝ) : ℝ :=
  (∑ w : Fin M → {d : Fin b // d ≠ a}, f (baseBPerPoint b M a w)) / ((b - 1 : ℕ) : ℝ) ^ M

private def baseBRot (b M : ℕ) (hM : 0 < M) (a : Fin b)
    (w : Fin M → {d : Fin b // d ≠ a}) : Fin M → {d : Fin b // d ≠ a} :=
  fun j => w ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM⟩

private theorem baseBRot_bijective (b M : ℕ) (hM : 0 < M) (a : Fin b) :
    Function.Bijective (baseBRot b M hM a) := by
  let inv : (Fin M → {d : Fin b // d ≠ a}) → (Fin M → {d : Fin b // d ≠ a}) :=
    fun w j => w ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro w; funext j; simp only [inv, baseBRot]; congr 1; apply Fin.ext; dsimp only
    have hj := j.isLt
    by_cases hlast : j.val + 1 = M
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < M), show j.val + 1 + M - 1 = j.val + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · intro w; funext j; simp only [inv, baseBRot]; congr 1; apply Fin.ext; dsimp only
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        show M - 1 + 1 = M by omega, Nat.mod_self]
    · rw [show j.val + M - 1 = (j.val - 1) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.val - 1 < M by omega),
        show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

theorem baseBPerPoint_mul_b {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (a : Fin b)
    (w : Fin M → {d : Fin b // d ≠ a}) :
    (b : ℝ) * baseBPerPoint b M a w =
      baseBPerPoint b M a (baseBRot b M hM a w) + ((w ⟨M - 1, by omega⟩).val.val : ℝ) := by
  unfold baseBPerPoint
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hden : (b : ℝ) ^ M - 1 ≠ 0 := by
    have : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ M := pow_le_pow_right₀ hb1.le hM
    linarith
  field_simp [hden]
  rw [Finset.mul_sum]
  have htop : (⟨M - 1, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  have hbot : (⟨0, hM⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ htop, ← Finset.add_sum_erase _ _ hbot]
  have hrot0 : baseBRot b M hM a w ⟨0, hM⟩ = w ⟨M - 1, by omega⟩ := by
    simp only [baseBRot, zero_add]; congr 1; apply Fin.ext
    simp [Nat.mod_eq_of_lt (show M - 1 < M by omega)]
  have hrest :
      ∑ j ∈ Finset.univ.erase ⟨M - 1, by omega⟩, (b : ℝ) * (((w j).val.val : ℝ) * (b : ℝ) ^ j.val) =
      ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, (((baseBRot b M hM a w j).val.val : ℝ) * (b : ℝ) ^ j.val) := by
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        have hne : j ≠ ⟨M - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have : j.val ≠ M - 1 := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_erase]
      exact ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj
      have hne : j ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j hj
      have hne : j ≠ ⟨M - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
      have hlt : j.val < M - 1 := by have : j.val ≠ M - 1 := fun h => hne (Fin.ext h); omega
      have hrot : baseBRot b M hM a w ⟨j.val + 1, by omega⟩ = w j := by
        simp only [baseBRot]; congr 1; apply Fin.ext; dsimp only
        rw [show j.val + 1 + M - 1 = j.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [hrot, pow_succ']; ring
  rw [hrest, hrot0, pow_zero, mul_one]
  have hpowM : (b : ℝ) * (b : ℝ) ^ (M - 1) = (b : ℝ) ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  set d := ((w ⟨M - 1, by omega⟩).val.val : ℝ)
  calc (b : ℝ) * (d * (b : ℝ) ^ (M - 1)) +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, (((baseBRot b M hM a w j).val.val : ℝ) * (b : ℝ) ^ j.val)
      = d * ((b : ℝ) * (b : ℝ) ^ (M - 1)) +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, (((baseBRot b M hM a w j).val.val : ℝ) * (b : ℝ) ^ j.val) := by ring
    _ = d * (b : ℝ) ^ M +
        ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, (((baseBRot b M hM a w j).val.val : ℝ) * (b : ℝ) ^ j.val) := by rw [hpowM]
    _ = _ := by ring

theorem baseBPerPoint_mem_Icc {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (a : Fin b)
    (w : Fin M → {d : Fin b // d ≠ a}) :
    0 ≤ baseBPerPoint b M a w ∧ baseBPerPoint b M a w ≤ 1 := by
  unfold baseBPerPoint
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hden_pos : (0 : ℝ) < (b : ℝ) ^ M - 1 := by
    have : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ M := pow_le_pow_right₀ hb1.le hM; linarith
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hden_pos.le
  · rw [div_le_one hden_pos]
    calc ∑ j : Fin M, ((w j).val.val : ℝ) * (b : ℝ) ^ j.val
        ≤ ∑ j : Fin M, ((b : ℝ) - 1) * (b : ℝ) ^ j.val := by
          apply Finset.sum_le_sum; intro j _
          have hle : ((w j).val.val : ℝ) ≤ (b : ℝ) - 1 := by
            have : (w j).val.val + 1 ≤ b := (w j).val.isLt
            have hR : ((w j).val.val : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
            linarith
          have hbj : (0 : ℝ) ≤ (b : ℝ) ^ j.val := by positivity
          nlinarith
      _ = ((b : ℝ) - 1) * ∑ j ∈ Finset.range M, (b : ℝ) ^ j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ = (b : ℝ) ^ M - 1 := by
          rw [geom_sum_eq (by linarith : (b : ℝ) ≠ 1)]
          field_simp [show (b : ℝ) - 1 ≠ 0 by linarith]

theorem baseBPerPoint_avoidsDigit {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (a : Fin b)
    (w : Fin M → {d : Fin b // d ≠ a}) :
    avoidsDigit b a (baseBPerPoint b M a w) := by
  -- By induction on `n`, `Int.fract (b^n * baseBPerPoint b M a w)` equals `Int.fract (baseBPerPoint b M a (rot^[n] w))`
  have hiter : ∀ n : ℕ, ∃ k : ℤ,
      (b : ℝ) ^ n * baseBPerPoint b M a w =
        baseBPerPoint b M a ((baseBRot b M hM a)^[n] w) + k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨k, hk⟩
      rw [pow_succ', mul_assoc, hk, mul_add, baseBPerPoint_mul_b hb hM a, Function.iterate_succ_apply']
      refine ⟨(((((baseBRot b M hM a)^[n] w) ⟨M - 1, by omega⟩).val.val : ℕ) : ℤ) + (b : ℤ) * k, ?_⟩
      push_cast; ring
  intro n ⟨hlo, hhi⟩
  rcases hiter n with ⟨k, hk⟩
  rw [hk, Int.fract_add_intCast] at hlo hhi
  set w' := (baseBRot b M hM a)^[n] w
  have hmem := baseBPerPoint_mem_Icc hb hM a w'
  by_cases h1 : baseBPerPoint b M a w' = 1
  · rw [h1, Int.fract_one] at hlo
    have hnn : (0 : ℝ) ≤ (a.val : ℝ) / b := by positivity
    linarith
  · have hlt1 : baseBPerPoint b M a w' < 1 := lt_of_le_of_ne hmem.2 h1
    rw [Int.fract_eq_self.mpr ⟨hmem.1, hlt1⟩] at hlo hhi
    have hmul := baseBPerPoint_mul_b hb hM a w'
    have hmem2 := baseBPerPoint_mem_Icc hb hM a (baseBRot b M hM a w')
    set d := w' ⟨M - 1, by omega⟩
    have hd_ne : d.val.val ≠ a.val := fun h => d.property (Fin.ext h)
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hlo' : (a.val : ℝ) < (b : ℝ) * baseBPerPoint b M a w' := by
      rwa [div_lt_iff₀ hbpos, mul_comm] at hlo
    have hhi' : (b : ℝ) * baseBPerPoint b M a w' < ((a.val + 1 : ℕ) : ℝ) := by
      rwa [lt_div_iff₀ hbpos, mul_comm] at hhi
    have hd_lo : (d.val.val : ℝ) ≤ (b : ℝ) * baseBPerPoint b M a w' := by linarith
    have hd_hi : (b : ℝ) * baseBPerPoint b M a w' ≤ (d.val.val : ℝ) + 1 := by linarith
    have h1' : (a.val : ℝ) < (d.val.val : ℝ) + 1 := by linarith
    have h2' : (d.val.val : ℝ) < (a.val : ℝ) + 1 := by push_cast at hhi'; linarith
    have h1N : a.val < d.val.val + 1 := by exact_mod_cast h1'
    have h2N : d.val.val < a.val + 1 := by exact_mod_cast h2'
    omega

theorem baseBPerAvg_coboundary_zero {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (a : Fin b)
    {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x) :
    baseBPerAvg b M a (fun x => g ((b : ℝ) * x) - g x) = 0 := by
  have hperN : ∀ (k : ℕ) (x : ℝ), g (x + k) = g x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hper, ih]
  unfold baseBPerAvg
  rw [Finset.sum_sub_distrib, sub_div, sub_eq_zero]
  congr 1
  have hstep : ∀ w : Fin M → {d : Fin b // d ≠ a},
      g ((b : ℝ) * baseBPerPoint b M a w) = g (baseBPerPoint b M a (baseBRot b M hM a w)) := by
    intro w; rw [baseBPerPoint_mul_b hb hM a, hperN]
  simp_rw [hstep]
  exact Fintype.sum_bijective (baseBRot b M hM a) (baseBRot_bijective b M hM a) _ _ (fun _ => rfl)

/-- For `b ≥ 3`, `a : Fin b`, and `m ≥ 1` with `¬ b ∣ m`,
`‖∑_{d ≠ a} e(m d / b)‖ / (b - 1) = 1 / (b - 1)`. -/
theorem norm_sum_missing_digit_roots {b : ℕ} (hb : 3 ≤ b) (a : Fin b) {m : ℕ} (hndvd : ¬ b ∣ m) :
    ‖(∑ d : {d : Fin b // d ≠ a},
      Complex.exp (2 * Real.pi * (m : ℂ) * (d.val.val : ℂ) / (b : ℂ) * Complex.I)) /
      ((b - 1 : ℕ) : ℂ)‖ = 1 / ((b - 1 : ℕ) : ℝ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * (m : ℂ) / (b : ℂ) * Complex.I)
  have hζ_pow : ∀ d : ℕ, ζ ^ d = Complex.exp (2 * Real.pi * (m : ℂ) * (d : ℂ) / (b : ℂ) * Complex.I) := by
    intro d; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hfull : ∑ d : Fin b, ζ ^ d.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun d => ζ ^ d) b]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hmul : (m : ℂ) = (k : ℂ) * (b : ℂ) := by
        have h2 : (2 * ↑Real.pi * (m : ℂ) / (b : ℂ)) * Complex.I =
            ((k : ℂ) * (2 * ↑Real.pi)) * Complex.I := by linear_combination hk
        have h3 := mul_right_cancel₀ Complex.I_ne_zero h2
        have h4 : (m : ℂ) / (b : ℂ) = (k : ℂ) := by
          have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
          apply mul_left_cancel₀ h2pi; linear_combination h3
        exact (div_eq_iff hbC).mp h4
      have hmulZ : (m : ℤ) = k * (b : ℤ) := by exact_mod_cast hmul
      have hk_nn : 0 ≤ k := by nlinarith
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
      have hnat : m = k.toNat * b := by
        have : (m : ℤ) = ((k.toNat * b : ℕ) : ℤ) := by push_cast; rw [hk_eq]; exact hmulZ
        exact_mod_cast this
      exact hndvd ⟨k.toNat, by rw [mul_comm]; exact hnat⟩
    have hζb : ζ ^ b = 1 := by
      rw [hζ_pow]
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have harg : 2 * ↑Real.pi * (m : ℂ) * (b : ℂ) / (b : ℂ) * Complex.I =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hbC]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ b
    rw [hζb, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hsub : ∑ d : {d : Fin b // d ≠ a},
      Complex.exp (2 * Real.pi * (m : ℂ) * (d.val.val : ℂ) / (b : ℂ) * Complex.I) =
      -ζ ^ a.val := by
    have h1 : ∑ d : {d : Fin b // d ≠ a},
        Complex.exp (2 * Real.pi * (m : ℂ) * (d.val.val : ℂ) / (b : ℂ) * Complex.I) =
        ∑ d ∈ Finset.univ.erase a, ζ ^ d.val := by
      refine Finset.sum_bij (fun d _ => d.val)
        (fun d _ => Finset.mem_erase.mpr ⟨d.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun d hd => ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩)
        (fun d _ => (hζ_pow d.val.val).symm)
    rw [h1]
    have herase := Finset.add_sum_erase Finset.univ (fun d : Fin b => ζ ^ d.val) (Finset.mem_univ a)
    rw [hfull] at herase
    exact eq_neg_of_add_eq_zero_right herase
  rw [hsub, norm_div, norm_neg, hζ_pow]
  have harg : (2 * ↑Real.pi * (m : ℂ) * (a.val : ℂ) / (b : ℂ) * Complex.I) =
      ((2 * Real.pi * (m : ℝ) * (a.val : ℝ) / (b : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I,
    show ((b - 1 : ℕ) : ℂ) = (((b - 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem tendsto_finset_sum_aux {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Asymptotic `1 / (b - 1)` Fourier bound on `baseBPerAvg b M a` for EVERY positive frequency `h ≥ 1`. -/
theorem baseBPerAvg_exp_eventually_le {b : ℕ} (hb : 3 ≤ b) (a : Fin b) :
    ∀ h : ℕ, 1 ≤ h → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ M : ℕ in atTop,
        ‖(∑ w : Fin M → {d : Fin b // d ≠ a},
          Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
          ((b - 1 : ℕ) : ℂ) ^ M‖ ≤ 1 / ((b - 1 : ℕ) : ℝ) + ε := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hh ε hε
    by_cases hdvd : b ∣ h
    · rcases hdvd with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hh
        | succ m' => omega
      have hm_lt : m < b * m := by nlinarith
      filter_upwards [ih m hm_lt hm1 hε, eventually_ge_atTop 1] with M hM hM1
      -- By `T_b`-invariance of `baseBPerAvg`, `e(b * m * x)` has the same sum as `e(m * x)`!
      have heq : (∑ w : Fin M → {d : Fin b // d ≠ a},
          Complex.exp (2 * Real.pi * ((b * m : ℕ) : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) =
          (∑ w : Fin M → {d : Fin b // d ≠ a},
          Complex.exp (2 * Real.pi * (m : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) := by
        have hstep : ∀ w : Fin M → {d : Fin b // d ≠ a},
            Complex.exp (2 * Real.pi * ((b * m : ℕ) : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I) =
            Complex.exp (2 * Real.pi * (m : ℂ) *
              (baseBPerPoint b M a (baseBRot b M hM1 a w) : ℂ) * Complex.I) := by
          intro w
          have hmul := baseBPerPoint_mul_b (by omega : 2 ≤ b) hM1 a w
          have harg : (2 * ↑Real.pi * ((b * m : ℕ) : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I) =
              2 * ↑Real.pi * (m : ℂ) * (baseBPerPoint b M a (baseBRot b M hM1 a w) : ℂ) * Complex.I +
              ((m * (w ⟨M - 1, by omega⟩).val.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
            have hmulC : ((b : ℝ) * baseBPerPoint b M a w : ℂ) =
                (baseBPerPoint b M a (baseBRot b M hM1 a w) : ℂ) +
                ((w ⟨M - 1, by omega⟩).val.val : ℂ) := by exact_mod_cast hmul
            push_cast at hmulC ⊢
            linear_combination 2 * ↑Real.pi * (m : ℂ) * Complex.I * hmulC
          rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        simp_rw [hstep]
        exact Fintype.sum_bijective (baseBRot b M hM1 a) (baseBRot_bijective b M hM1 a) _ _ (fun _ => rfl)
      rw [heq]; exact hM
    · -- `¬ b ∣ h`: factor the sum over `w` as a product over `j : Fin M`, keep ONLY `j = M - 1`!
      have htend : Tendsto (fun M : ℕ =>
          ‖(∑ d : {d : Fin b // d ≠ a},
            Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ (M - 1) /
              ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖)
          atTop (nhds (1 / ((b - 1 : ℕ) : ℝ))) := by
        rw [← norm_sum_missing_digit_roots hb a hdvd]
        have hcont : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
        refine hcont.continuousAt.tendsto.comp ?_
        have hsum_t : Tendsto (fun M : ℕ =>
            ∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ (M - 1) /
                ((b : ℂ) ^ M - 1) * Complex.I))
            atTop (nhds (∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) / (b : ℂ) * Complex.I))) := by
          refine tendsto_finset_sum_aux _ _ _ fun d _ => ?_
          refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
          have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / (b : ℝ) ^ M) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < b)))
          have hratR : Tendsto (fun M : ℕ =>
              2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / ((b : ℝ) * (1 - 1 / (b : ℝ) ^ M)))
              atTop (nhds (2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / (b : ℝ))) := by
            have hden : Tendsto (fun M : ℕ => (b : ℝ) * (1 - 1 / (b : ℝ) ^ M))
                atTop (nhds ((b : ℝ) * (1 - 0))) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
            have hdiv : Tendsto (fun M : ℕ =>
                2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / ((b : ℝ) * (1 - 1 / (b : ℝ) ^ M)))
                atTop (nhds (2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / ((b : ℝ) * (1 - 0)))) :=
              tendsto_const_nhds.div hden (by positivity)
            simpa only [sub_zero, mul_one] using hdiv
          have hratC : Tendsto (fun M : ℕ =>
              ((2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / ((b : ℝ) * (1 - 1 / (b : ℝ) ^ M)) : ℝ) : ℂ) *
                Complex.I)
              atTop (nhds (((2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / (b : ℝ) : ℝ) : ℂ) * Complex.I)) :=
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hratR).mul tendsto_const_nhds
          have hlim_eq : (((2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) / (b : ℝ) : ℝ) : ℂ) * Complex.I) =
              2 * ↑Real.pi * (h : ℂ) * (d.val.val : ℂ) / (b : ℂ) * Complex.I := by push_cast; ring
          rw [hlim_eq] at hratC
          refine hratC.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with M hM1
          have hbpos : (0 : ℝ) < (b : ℝ) ^ M := by positivity
          have hbM_ne : (b : ℂ) ^ M - 1 ≠ 0 := by
            have : (1 : ℝ) < (b : ℝ) ^ M := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < b)) (by omega)
            have hneR : (b : ℝ) ^ M - 1 ≠ 0 := by linarith
            exact_mod_cast hneR
          have h1ne : (1 : ℂ) - 1 / (b : ℂ) ^ M ≠ 0 := by
            have : (1 : ℝ) < (b : ℝ) ^ M := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < b)) (by omega)
            have : 1 / (b : ℝ) ^ M < 1 := (div_lt_one hbpos).mpr this
            have hneR : (1 : ℝ) - 1 / (b : ℝ) ^ M ≠ 0 := by linarith
            intro h0
            apply hneR
            have h0' : (((1 : ℝ) - 1 / (b : ℝ) ^ M : ℝ) : ℂ) = 0 := by push_cast; exact h0
            exact Complex.ofReal_eq_zero.mp h0'
          have hpowM : (b : ℂ) * (b : ℂ) ^ (M - 1) = (b : ℂ) ^ M := by
            rw [← pow_succ', Nat.sub_add_cancel hM1]
          have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
          have hbMC : (b : ℂ) ^ M ≠ 0 := pow_ne_zero M hbC
          push_cast
          field_simp [hbC, hbMC, hbM_ne, h1ne]
          rw [← hpowM]; ring
        exact hsum_t.div_const _
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend ε hε
      filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
      have hM_M₀ : M₀ ≤ M := (le_max_left _ _).trans hM
      have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
      have hclose : ‖(∑ d : {d : Fin b // d ≠ a},
            Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ (M - 1) /
              ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ ≤
          1 / ((b - 1 : ℕ) : ℝ) + ε := by
        have hd := hM₀ M hM_M₀
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      -- Factor the sum over `w` as a product over `j : Fin M` and drop all `j ≠ M - 1` (each `≤ 1`)!
      have hprod :
          (∑ w : Fin M → {d : Fin b // d ≠ a},
            Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
            ((b - 1 : ℕ) : ℂ) ^ M =
          ∏ j : Fin M,
            ((∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Complex.exp_sum]
        congr 1
        unfold baseBPerPoint
        push_cast
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hprod, norm_prod]
      have htop : (⟨M - 1, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ htop]
      have hrest_le1 :
          ∏ j ∈ Finset.univ.erase (⟨M - 1, by omega⟩ : Fin M),
            ‖(∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ ≤ 1 := by
        have hfactor_le1 : ∀ j : Fin M,
            ‖(∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ ≤ 1 := by
          intro j
          rw [norm_div, show ((b - 1 : ℕ) : ℂ) = (((b - 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
            div_le_one (by exact_mod_cast (by omega : 0 < b - 1))]
          calc ‖∑ d : {d : Fin b // d ≠ a},
                Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                  ((b : ℂ) ^ M - 1) * Complex.I)‖
              ≤ ∑ d : {d : Fin b // d ≠ a},
                ‖Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                  ((b : ℂ) ^ M - 1) * Complex.I)‖ := norm_sum_le _ _
            _ = ∑ _d : {d : Fin b // d ≠ a}, (1 : ℝ) := by
                apply Finset.sum_congr rfl; intro d _
                have harg : (2 * ↑Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                    ((b : ℂ) ^ M - 1) * Complex.I) =
                    ((2 * Real.pi * (h : ℝ) * (d.val.val : ℝ) * (b : ℝ) ^ j.val /
                      ((b : ℝ) ^ M - 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
            _ = ((b - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
                  Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul, mul_one]
        -- Elementary induction: product of elements in `[0, 1]` is `≤ 1`
        suffices hgen : ∀ s : Finset (Fin M),
            ∏ j ∈ s, ‖(∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ ≤ 1 from hgen _
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert j s hjs ih =>
          rw [Finset.prod_insert hjs]
          have h1 := hfactor_le1 j
          have hnn : 0 ≤ ∏ i ∈ s, ‖(∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ i.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          nlinarith [norm_nonneg ((∑ d : {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ j.val /
                ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ))]
      have htop_nn : 0 ≤ ‖(∑ d : {d : Fin b // d ≠ a},
            Complex.exp (2 * Real.pi * (h : ℂ) * (d.val.val : ℂ) * (b : ℂ) ^ (M - 1) /
              ((b : ℂ) ^ M - 1) * Complex.I)) / ((b - 1 : ℕ) : ℂ)‖ := norm_nonneg _
      nlinarith

/-- **Universal `1 / (b - 1)` Wiener Ceiling (Theorem 3.3(1)):**
For EVERY base `b ≥ 3`, EVERY digit `a : Fin b`, EVERY finite set `S` of positive frequencies
`h ≥ 1`, complex coefficients `c : ℕ → ℂ`, constant `C : ℝ`, and 1-periodic coboundary `g`
satisfying
`∑_{h ∈ S} Re(c_h e(h x)) + (g (b * x) - g x) ≥ C` for all `x` avoiding base-`b` digit `a`,
we have `C ≤ (∑_{h ∈ S} ‖c_h‖) / (b - 1)`. -/
theorem wiener_ceiling_all_bases {b : ℕ} (hb : 3 ≤ b) (a : Fin b)
    (S : Finset ℕ) (hS : ∀ h ∈ S, 1 ≤ h) (c : ℕ → ℂ)
    (C : ℝ) (g : ℝ → ℝ) (hper : ∀ x, g (x + 1) = g x)
    (hcob : ∀ x : ℝ, avoidsDigit b a x →
      C ≤ ∑ h ∈ S, (c h * Complex.exp (2 * Real.pi * (h : ℝ) * x * Complex.I)).re +
          (g ((b : ℝ) * x) - g x)) :
    C ≤ (∑ h ∈ S, ‖c h‖) / ((b - 1 : ℕ) : ℝ) := by
  by_contra hlt
  push Not at hlt
  set W := ∑ h ∈ S, ‖c h‖
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set δ := C - W / ((b - 1 : ℕ) : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hη : 0 < δ / (2 * (W + 1)) := by positivity
  have hev : ∀ᶠ M : ℕ in atTop,
      1 ≤ M ∧ ∀ h ∈ S,
        ‖(∑ w : Fin M → {d : Fin b // d ≠ a},
          Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
          ((b - 1 : ℕ) : ℂ) ^ M‖ ≤ 1 / ((b - 1 : ℕ) : ℝ) + δ / (2 * (W + 1)) := by
    refine (eventually_ge_atTop 1).and ?_
    exact (Filter.eventually_all_finset S).mpr fun h hh =>
      baseBPerAvg_exp_eventually_le hb a h (hS h hh) hη
  obtain ⟨M, hM1, hM_bound⟩ := hev.exists
  have hcard_sub : Fintype.card {d : Fin b // d ≠ a} = b - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hden_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) ^ M := by
    have : 0 < b - 1 := by omega
    positivity
  have havg_ge : C ≤
      baseBPerAvg b M a (fun x =>
        ∑ h ∈ S, (c h * Complex.exp (2 * Real.pi * (h : ℝ) * x * Complex.I)).re +
        (g ((b : ℝ) * x) - g x)) := by
    unfold baseBPerAvg
    rw [le_div_iff₀ hden_pos]
    calc C * ((b - 1 : ℕ) : ℝ) ^ M
        = ∑ _w : Fin M → {d : Fin b // d ≠ a}, C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_sub, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum fun w _ => hcob _ (baseBPerPoint_avoidsDigit (by omega) hM1 a w)
  have havg_split :
      baseBPerAvg b M a (fun x =>
        ∑ h ∈ S, (c h * Complex.exp (2 * Real.pi * (h : ℝ) * x * Complex.I)).re +
        (g ((b : ℝ) * x) - g x)) =
      ∑ h ∈ S, (c h * ((∑ w : Fin M → {d : Fin b // d ≠ a},
        Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
        ((b - 1 : ℕ) : ℂ) ^ M)).re := by
    have h1 : baseBPerAvg b M a (fun x =>
        ∑ h ∈ S, (c h * Complex.exp (2 * Real.pi * (h : ℝ) * x * Complex.I)).re +
        (g ((b : ℝ) * x) - g x)) =
        baseBPerAvg b M a (fun x =>
          ∑ h ∈ S, (c h * Complex.exp (2 * Real.pi * (h : ℝ) * x * Complex.I)).re) +
        baseBPerAvg b M a (fun x => g ((b : ℝ) * x) - g x) := by
      unfold baseBPerAvg; rw [Finset.sum_add_distrib, add_div]
    rw [h1, baseBPerAvg_coboundary_zero (by omega) hM1 a hper, add_zero]
    unfold baseBPerAvg
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_div_assoc', Finset.mul_sum,
      show (((b - 1 : ℕ) : ℂ) ^ M) = ((((b - 1 : ℕ) : ℝ) ^ M : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.re_sum]
    simp only [Complex.ofReal_natCast]
  rw [havg_split] at havg_ge
  have havg_le :
      ∑ h ∈ S, (c h * ((∑ w : Fin M → {d : Fin b // d ≠ a},
        Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
        ((b - 1 : ℕ) : ℂ) ^ M)).re ≤
      W * (1 / ((b - 1 : ℕ) : ℝ) + δ / (2 * (W + 1))) := by
    calc _ ≤ ∑ h ∈ S, ‖c h * ((∑ w : Fin M → {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
              ((b - 1 : ℕ) : ℂ) ^ M)‖ :=
            Finset.sum_le_sum fun h _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ∑ h ∈ S, ‖c h‖ * ‖(∑ w : Fin M → {d : Fin b // d ≠ a},
              Complex.exp (2 * Real.pi * (h : ℂ) * (baseBPerPoint b M a w : ℂ) * Complex.I)) /
              ((b - 1 : ℕ) : ℂ) ^ M‖ := by
            apply Finset.sum_congr rfl; intro h _; exact norm_mul _ _
      _ ≤ ∑ h ∈ S, ‖c h‖ * (1 / ((b - 1 : ℕ) : ℝ) + δ / (2 * (W + 1))) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hM_bound h hh) (norm_nonneg _)
      _ = W * (1 / ((b - 1 : ℕ) : ℝ) + δ / (2 * (W + 1))) := by rw [← Finset.sum_mul]
  have hW_lt : W / (W + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpart : W * (δ / (2 * (W + 1))) < δ := by
    have hne : W + 1 ≠ 0 := by linarith
    have : W * (δ / (2 * (W + 1))) = (δ / 2) * (W / (W + 1)) := by field_simp [hne]
    rw [this]; nlinarith
  have hmul_eq : W * (1 / ((b - 1 : ℕ) : ℝ) + δ / (2 * (W + 1))) =
      W / ((b - 1 : ℕ) : ℝ) + W * (δ / (2 * (W + 1))) := by ring
  rw [hmul_eq] at havg_le
  dsimp [δ] at hpart
  linarith

end UniversalWienerCeiling

end CantorGauss
