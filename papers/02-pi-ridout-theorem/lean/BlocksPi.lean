import BlocksPrimePart
import MixedConclusion

namespace PiBlocks

theorem pi_smooth {b : ℕ} (hb : 2≤b) : SmoothPartBound Real.pi b :=
  smooth_of_primePart hb (fun _ hε => PiNormality.Ridout.pi_one_sided_ridout
    b.primeFactors (fun _ hl => Nat.prime_of_mem_primeFactors hl) hε)

/-- At every sufficiently large scale, the first fifteen nonoverlapping blocks
after any initial offset bounded by C times their length use at least three words. -/
theorem pi_fifteen {b : ℕ} (hb : 2≤b) (C : ℝ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ i : ℕ, (i:ℝ) ≤ C*t → ∀ u v : ℤ,
    ∃ j < 15, block Real.pi b i t j ≠ u ∧ block Real.pi b i t j ≠ v := by
  obtain ⟨T,hT⟩ := fifteen_blocks hb (pi_smooth hb) ⌈C⌉₊
  refine ⟨T,fun t ht i hi => hT t ht i ?_⟩
  have hh := hi.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg (α:=ℝ) t))
  exact_mod_cast hh

theorem pi_initial_two {b : ℕ} (hb : 2≤b) (δ : ℝ) (hd : 0<δ) (K : ℕ) :
    ∃ k ≥ K, (2-δ)*k < firstRepeat (digit Real.pi hb) k :=
  digit_initial_two hb (pi_smooth hb) δ hd K

theorem pi_complexity_two {b : ℕ} (hb : 2≤b) (δ : ℝ) (hd : 0<δ) (K : ℕ) :
    ∃ k ≥ K, (2-δ)*k < complexity (digit Real.pi hb) k :=
  digit_complexity_two hb (pi_smooth hb) δ hd K

end PiBlocks
