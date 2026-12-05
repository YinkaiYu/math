import MixedProfile
import BlocksComplexity

open Filter
open scoped BigOperators
namespace PiBlocks

/-- One-sided Ridout estimate, using the full part of the denominator supported
on a chosen finite set of rational primes. -/
def PrimePartBound (x : ℝ) (S : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    (PiNormality.Ridout.primePart S q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q|

theorem pow_le_primePart {b q n : ℕ} (hb : b≠0) (hq : q≠0) (hd : b^n ∣ q) :
    b^n ≤ PiNormality.Ridout.primePart b.primeFactors q := by
  classical
  have hrep : b^n = ∏ l ∈ b.primeFactors, l ^ (b^n).factorization l := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hb]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro l _
    rw [← pow_mul,Nat.factorization_pow,Finsupp.smul_apply]
    simp [mul_comm]
  rw [hrep,PiNormality.Ridout.primePart]
  apply Finset.prod_le_prod
  intro l hl
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hl).pos
    ((Nat.factorization_le_iff_dvd (pow_ne_zero n hb) hq).mpr hd l)

theorem smooth_of_primePart {x : ℝ} {b : ℕ} (hb : 2≤b) (h : PrimePartBound x b.primeFactors) :
    SmoothPartBound x b := by
  intro ε hε
  filter_upwards [h ε hε,Filter.eventually_ge_atTop 1] with q hq hpos
  intro n hd p
  have hle := pow_le_primePart (by omega : b≠0) (by omega : q≠0) hd
  refine lt_of_le_of_lt ?_ (hq p)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.rpow_nonneg (by positivity) _)

end PiBlocks
