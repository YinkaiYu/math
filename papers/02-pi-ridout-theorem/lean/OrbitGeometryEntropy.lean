import OrbitGeometry

open Filter MeasureTheory
open scoped ENNReal
namespace PiOrbitPacking

/-- The logarithm of the number of extra cells across the two scales
dominates every multiple of log(u+3), after allowing for a ball hitting
D+1 cells of the finer grid. Only grid data occur in this hypothesis. -/
def GridEntropyGrowth (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∀ᶠ u : ℕ in atTop, ∀ r : ℝ,
    (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∃ (c f : GridLayer μ) (D : ℕ), c.width≤r ∧
      2*(4*r*(((2:ℝ)^u)^(-ε))) ≤ D*f.width ∧
      Real.log c.cells.card + Real.log (D+1:ℕ) + K*Real.log (u+3:ℕ) ≤ Real.log f.cells.card

private theorem pair_real {μ : Measure ℝ} (c f : GridLayer μ) (D u K : ℕ)
    (h : Real.log c.cells.card + Real.log (D+1:ℕ) + K*Real.log (u+3:ℕ) ≤ Real.log f.cells.card) :
    (c.cells.card:ℝ≥0∞)*3*((D+1:ℕ):ℝ≥0∞)*(f.cells.card:ℝ≥0∞)⁻¹ ≤
    ENNReal.ofReal (3/((u+3:ℕ):ℝ)^K) := by
  have hc : 0<(c.cells.card:ℝ) := by exact_mod_cast c.nonempty.card_pos
  have hf : 0<(f.cells.card:ℝ) := by exact_mod_cast f.nonempty.card_pos
  have hf' : (f.cells.card:ℝ≥0∞)≠0 := by exact_mod_cast f.nonempty.card_pos.ne'
  have hp : 0<((u+3:ℕ):ℝ) := by positivity
  have hd : 0<((D+1:ℕ):ℝ) := by positivity
  have hprod : (c.cells.card:ℝ)*((D+1:ℕ):ℝ)*((u+3:ℕ):ℝ)^K≤f.cells.card := by
    apply (Real.log_le_log_iff (by positivity) hf).mp
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' hd.ne',Real.log_pow]
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_inv]
  apply (le_div_iff₀ (pow_pos hp K)).mpr
  rw [show (c.cells.card:ℝ)*3*((D+1:ℕ):ℝ)*(f.cells.card:ℝ)⁻¹*((u+3:ℕ):ℝ)^K =
    3*((c.cells.card:ℝ)*((D+1:ℕ):ℝ)*((u+3:ℕ):ℝ)^K)/(f.cells.card:ℝ) by ring]
  exact (div_le_iff₀ hf).mpr (mul_le_mul_of_nonneg_left hprod (by norm_num))

/-- A superlogarithmic two-scale entropy gain for equal-mass interval grids
implies summable control of all separated centre sets. -/
theorem thinPacking_of_grid_entropy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hg : GridEntropyGrowth μ) : ThinPacking μ := by
  intro ε hε k
  have ht : Tendsto (fun u : ℕ => (2:ℝ)^u) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hsmall := ((tendsto_rpow_neg_atTop hε).comp ht).eventually_lt_const
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((hg ε hε (k+2)).and hsmall)
  let C : ℝ := 3*((U+3:ℕ):ℝ)^(k+2)
  have hC : 3≤C := by
    have := one_le_pow₀ (show (1:ℝ)≤((U+3:ℕ):ℝ) by exact_mod_cast (show 1≤U+3 by omega)) (n:=k+2)
    dsimp [C]
    linarith
  refine ⟨fun u => ENNReal.ofReal (C/((u+3:ℕ):ℝ)^(k+2)),?_,?_⟩
  · have hs : Summable (fun u : ℕ => 1/((u+3:ℕ):ℝ)^2) :=
      (summable_nat_add_iff 3).mpr ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide))
    have hsum : Summable (fun u : ℕ => C/((u+3:ℕ):ℝ)^2) := by
      simpa only [mul_one_div] using hs.mul_left C
    have eq (u : ℕ) : ((u+3:ℕ):ℝ≥0∞)^k*ENNReal.ofReal (C/((u+3:ℕ):ℝ)^(k+2)) =
        ENNReal.ofReal (C/((u+3:ℕ):ℝ)^2) := by
      rw [← ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_add]
      field_simp
    simpa only [eq] using hsum.tsum_ofReal_ne_top
  · intro u r hr hr' Z hZ
    have hpos : 0<r := lt_of_lt_of_le (by positivity) hr
    by_cases hu : U≤u
    · obtain ⟨layers,hs⟩ := hU u hu
      obtain ⟨c,f,D,hc,hD,hh⟩ := layers r hr hr'
      have hs' : (((2:ℝ)^u)^(-ε)) < 1/4 := hs
      refine (grid_pair_bound c f hpos hc (by nlinarith [mul_lt_mul_of_pos_left hs' hpos]) D hD Z hZ).trans ?_
      refine (pair_real c f D u (k+2) hh).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_right hC (by positivity)
    · apply (measure_mono (Set.subset_univ _)).trans
      rw [measure_univ,←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (by positivity)).mpr
      rw [one_mul]
      have hl : (((u+3:ℕ):ℝ))≤((U+3:ℕ):ℝ) := by exact_mod_cast (show u+3≤U+3 by omega)
      have hpow := pow_le_pow_left₀ (by positivity) hl (k+2)
      dsimp [C]
      linarith [show (0:ℝ)≤((U+3:ℕ):ℝ)^(k+2) by positivity]

end PiOrbitPacking
