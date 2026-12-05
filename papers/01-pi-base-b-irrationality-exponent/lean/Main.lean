import ResearchRestrictedConclusion
import ResearchDigitChanges
import ResearchPiConvergents
import ResearchPiOrbitLog
import ResearchPaperAnalysis
import ResearchPaperInterpolation

open Filter

namespace PiPower

theorem base_exponent (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi = 1 :=
  PiNormality.RestrictedComparison.pi_power_denominator_exponent b hb

theorem power_bound (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      ((b ^ n : ℕ) : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / (b ^ n : ℕ)| :=
  PiNormality.RestrictedComparison.pi_power_denominator_lower_bound b hb (1 + ε) (by linarith)

theorem smooth_bound (S : Finset ℕ) (hS : ∀ r ∈ S, 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (∃ e : ℕ → ℕ, q = ∏ r ∈ S, r ^ e r) →
      ∀ p : ℤ, (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| :=
  PiNormality.SmoothDenominators.generated_lower_bound
    PiNormality.RestrictedComparison.pi_power_denominator_lower_bound hS (by linarith)

theorem prime_support_bound (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| := by
  filter_upwards [smooth_bound S (fun r hr => (hS r hr).two_le) ε hε,
    eventually_gt_atTop (0 : ℕ)] with q hq hpos
  intro hsub
  apply hq
  refine ⟨q.factorization, (Nat.prod_primeFactors_pow_factorization hpos.ne').trans ?_⟩
  apply Finset.prod_subset hsub
  intro r _ hn
  have hz : q.factorization r = 0 := by
    by_contra hf
    exact hn (by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr hf))
  simp [hz]

/-- Lemma 5.1, including the lower and upper inequalities for the covering power. -/
theorem smooth_covering (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (e : ℕ → ℕ) (J : ℕ) (hJ : 0 < J) :
    let q := ∏ r ∈ S, r ^ e r
    let P := ∏ r ∈ S, r
    let k := (∑ r ∈ S, e r) / J + 1
    ∃ B : ℕ, 1 ≤ B ∧ B ≤ P^J ∧ q ∣ B^k ∧ q ≤ B^k ∧ B^k ≤ q*P^k := by
  obtain ⟨B, hB, hmax, hd, hu, _⟩ :=
    PiNormality.SmoothDenominators.covering (fun r hr => (hS r hr).two_le) e hJ
  exact ⟨B, hB, hmax, hd, Nat.le_of_dvd (pow_pos hB _) hd, hu⟩

/-- Denominators giving an approximation of order 1+δ have a large prime divisor. -/
theorem large_prime_of_approximation (B : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(1 + δ)) →
      ∃ r ∈ q.primeFactors, B < r := by
  let S := (Finset.range (B + 1)).filter Nat.Prime
  have hS : ∀ r ∈ S, Nat.Prime r := fun _ hr => (Finset.mem_filter.mp hr).2
  filter_upwards [prime_support_bound S hS δ hδ] with q hq
  intro p hp
  by_contra! hx
  have hs : q.primeFactors ⊆ S := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hx r hr)),
      Nat.prime_of_mem_primeFactors hr⟩
  have hh := hq hs p
  exact (not_lt_of_ge hp) hh

theorem large_prime_of_good_approximation (B : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(2 : ℝ)) →
      ∃ r ∈ q.primeFactors, B < r := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using large_prime_of_approximation B 1 (by norm_num)

/-- The greatest prime divisor along every sequence in Corollary 1.3. -/
theorem greatest_prime_tendsto {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ᶠ k in atTop,
      |Real.pi - (p k : ℝ) / q k| ≤ (q k : ℝ) ^ (-(1 + δ))) :
    Tendsto (fun k => (q k).maxPrimeFac) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hq.eventually (large_prime_of_approximation B δ hδ), happrox] with k hk ha
  obtain ⟨r, hr, hBr⟩ := hk (p k) ha
  exact hBr.le.trans (Nat.le_maxPrimeFac (Nat.mem_primeFactors.mp hr).2.2
    (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))

theorem convergent_greatest_prime_tendsto :
    Tendsto (fun k => (Real.pi.convergent k).den.maxPrimeFac) atTop atTop := by
  apply greatest_prime_tendsto (p := fun k => (Real.pi.convergent k).num)
    (PiNormality.Convergents.den_tendsto irrational_pi) (δ := 1) (by norm_num)
  exact Eventually.of_forall fun n => by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using PiNormality.Convergents.error_le irrational_pi n

private theorem scaled_bound (b : ℕ) (hb : 2 ≤ b) : ScaledBound Real.pi b := by
  intro v hv
  simpa [Nat.cast_sub (show 1 ≤ b by omega)] using
    PiNormality.SmoothDenominators.scaled_lower_bound
      PiNormality.RestrictedComparison.pi_power_denominator_lower_bound
      hb (c := b - 1) (by omega) hv

theorem pi_no_constant_digit_block (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit Real.pi b (n+j) = fractionalDigit Real.pi b n :=
  no_constant_digit_block hb (scaled_bound b hb) hε

theorem pi_change_density (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => (changeCount Real.pi b n : ℝ) / Real.log n) atTop atTop :=
  change_density hb (scaled_bound b hb)

theorem pi_other_digit_density (b : ℕ) (hb : 2 ≤ b) (d : ℤ) :
    Tendsto (fun n : ℕ => (otherDigitCount Real.pi b d n : ℝ) / Real.log n) atTop atTop :=
  other_digit_density hb (scaled_bound b hb) d

/-- Count either binary digit among the first n fractional digits. -/
theorem pi_binary_digit_density (d : Fin 2) :
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun k => fractionalDigit Real.pi 2 k = d.val).card : ℝ) /
        Real.log n) atTop atTop := by
  have digit (k : ℕ) : fractionalDigit Real.pi 2 k ≠ 1 - (d.val : ℤ) ↔
      fractionalDigit Real.pi 2 k = d.val := by
    have := fractionalDigit_bounds Real.pi (b := 2) (by decide) k
    have := d.isLt
    omega
  simpa only [otherDigitCount, digit] using pi_other_digit_density 2 (by decide) (1 - (d.val : ℤ))

end PiPower
