import BlocksPi
import BlocksHamming

open Filter
namespace PiBlocks

/-- A mismatch is forced in every sufficiently late multiplicative interval,
uniformly over the whole class of comparison sequences. -/
theorem pi_template_window {b k : ℕ} (hb : 2≤b) (hk : 2≤k) {r : ℝ} (hr : 1<r) :
    ∃ M : ℕ, 0<M ∧ ∀ n≥M, ∀ w, TwoTemplates b k w →
      ∃ m, n ≤ m ∧ ((m+1:ℕ):ℝ) ≤ r*n ∧ PiPower.fractionalDigit Real.pi b m ≠ w m :=
  template_window_of_smooth hb (pi_smooth hb) hk hr

/-- The Hamming distance from all two-template constant-length comparisons
exceeds every fixed multiple of log N, uniformly over the comparison class. -/
theorem pi_uniform_hamming {b k : ℕ} (hb : 2≤b) (hk : 2≤k) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℤ, TwoTemplates b k w →
      B*Real.log N ≤ hamming (PiPower.fractionalDigit Real.pi b) w N :=
  uniform_hamming_of_smooth hb hk (pi_smooth hb) B

theorem pi_uniform_substitution_hamming {b k : ℕ} (hb : 2≤b) (hk : 2≤k) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (σ : Bool → Fin k → Bool) (x : ℕ → Bool) (coding : Bool → ℤ),
      FixedBinary σ x →
      B*Real.log N ≤ hamming (PiPower.fractionalDigit Real.pi b) (coding ∘ x) N := by
  filter_upwards [pi_uniform_hamming hb hk B] with N h
  exact fun _ _ coding hx => h _ (twoTemplates_of_binary_substitution (by omega) b hx coding)

end PiBlocks
