import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Filter

namespace PiNormality.RestrictedExponent

def approximationExponents (b : ℕ) (x : ℝ) : Set ℝ :=
  {ν | ∃ᶠ e : ℕ in atTop, ∃ p : ℤ,
    |x - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-ν)}

noncomputable def exponent (b : ℕ) (x : ℝ) : ℝ :=
  sSup (approximationExponents b x)

theorem one_mem {b : ℕ} (hb : 0 < b) (x : ℝ) : 1 ∈ approximationExponents b x := by
  apply Filter.Frequently.of_forall
  intro e
  let q : ℝ := ((b ^ e : ℕ) : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  let p : ℤ := ⌊x * q⌋
  have hlo : (p : ℝ) ≤ x * q := Int.floor_le _
  have hhi : x * q < (p : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨p, ?_⟩
  change |x - (p : ℝ) / q| ≤ q ^ (-(1 : ℝ))
  have hnonneg := sub_nonneg.mpr ((div_le_iff₀ hq).2 hlo)
  rw [abs_of_nonneg hnonneg, Real.rpow_neg_one, ← one_div]
  rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ hq]
  linarith

theorem eq_one_of_eventual_bound {b : ℕ} (hb : 0 < b) (x : ℝ)
    (h : ∀ ν : ℝ, 1 < ν → ∀ᶠ e : ℕ in atTop, ∀ p : ℤ,
        ((b ^ e : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / (b ^ e : ℕ)|) :
    exponent b x = 1 := by
  have hupper : ∀ ν ∈ approximationExponents b x, ν ≤ 1 := by
    intro ν hν
    by_contra! hlt
    have combined := hν.and_eventually (h ν hlt)
    obtain ⟨_, ⟨p, hp⟩, hstrict⟩ := combined.exists
    exact (not_lt_of_ge hp) (hstrict p)
  have hone := one_mem hb x
  exact le_antisymm (csSup_le ⟨1, hone⟩ hupper)
    (le_csSup ⟨1, fun ν hν => hupper ν hν⟩ hone)

end PiNormality.RestrictedExponent

