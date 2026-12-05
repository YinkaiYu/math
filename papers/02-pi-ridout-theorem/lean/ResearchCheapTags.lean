import ResearchClearedMinor

open OAI.PiExponent

namespace PiNormality.ClearedMinor

/-- The collision estimate already used on the analytic side forces the cheap-tag
count needed by the strengthened arithmetic side. -/
theorem cheap_count_of_collision {K M N : ℕ} {w H c η : ℝ}
    (hw : 0 < w) (hH : w ≤ H) (hK : 2 * K ≤ w)
    (hc1 : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c * η ^ 2 * (M : ℝ) / (H * N)) :
    ((K * (⌊H / w⌋₊ + 1) * N : ℕ) : ℝ) ≤ η * M := by
  have hp : 0 < H := hw.trans_le hH
  have hN : N ≠ 0 := by
    intro hz
    simp [hz] at hrate
    linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hfloor : (⌊H / w⌋₊ : ℝ) ≤ H / w := Nat.floor_le (div_nonneg hp.le hw.le)
  have h1 : 1 ≤ H / w := (le_div_iff₀ hw).mpr (by linarith)
  have h2 : (⌊H / w⌋₊ : ℝ) + 1 ≤ 2 * (H / w) := by linarith
  have h3 : (K : ℝ) * ((⌊H / w⌋₊ : ℝ) + 1) ≤ H := calc
    _ ≤ K * (2 * (H / w)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((2 * K : ℝ) / w) * H := by ring
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hw).mpr hK) hp.le
    _ = H := one_mul _
  have hsum := (le_div_iff₀ (mul_pos hp hn)).mp hrate
  have hsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hcη : c * η ^ 2 ≤ η := (mul_le_of_le_one_left (sq_nonneg _) hc1).trans hsquare
  push_cast
  exact (mul_le_mul_of_nonneg_right h3 hn.le).trans
    ((by linarith : H * (N : ℝ) ≤ c * η ^ 2 * (M : ℝ)).trans
      (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg _)))

/-- The old dimension margin supplies the horizontal size bound. -/
theorem horizontal_of_margin {K : ℕ} {w E ε : ℝ}
    (hw : 0 < w) (hE : 0 ≤ E) (hε : ε ≤ 1 / 2)
    (hmargin : E + 100 * (K : ℝ) / w < ε / 3) : (2 : ℝ) * K ≤ w := by
  have h : 100 * (K : ℝ) / w < 1 := by linarith
  have h' := (div_lt_iff₀ hw).mp h
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  linarith

end PiNormality.ClearedMinor

