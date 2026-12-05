import OrbitGeometryEntropy

open MeasureTheory Filter
namespace PiOrbitPacking

/-- The stage number J is allowed to grow as the fourth root of log Q.
The loss in free-digit entropy is at most b J log(u+3); the fine-cell
width allows log(D+1) of order log(u+3). -/
def StageGridGrowth (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℝ,
    (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∃ (c f : GridLayer μ) (D : ℕ) (J : ℝ), c.width≤r ∧
      2*(4*r*(((2:ℝ)^u)^(-ε))) ≤ D*f.width ∧
      1≤J ∧ J≤b*((u+3:ℕ):ℝ)^(1/4:ℝ) ∧ Real.log (D+1:ℕ)≤b*Real.log (u+3:ℕ) ∧
      a*((u+3:ℕ):ℝ)/J-b*J*Real.log (u+3:ℕ) ≤
        Real.log f.cells.card - Real.log c.cells.card

private theorem absorb_stage_loss (a b : ℝ) (ha : 0<a) (hb : 0<b) (K : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ J : ℝ, 1≤J → J≤b*((u+3:ℕ):ℝ)^(1/4:ℝ) →
      (b+K)*Real.log (u+3:ℕ) ≤ a*((u+3:ℕ):ℝ)/J-b*J*Real.log (u+3:ℕ) := by
  have hbase : Tendsto (fun u : ℕ => ((u+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have ht := (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp hbase
  let C := 4*b*(b+K)+4*b^3
  filter_upwards [ht.eventually_ge_atTop (C/a),ht.eventually_ge_atTop 1] with u hu hu'
  let x := ((u+3:ℕ):ℝ)
  let t := x^(1/4:ℝ)
  change C/a≤t at hu
  change 1≤t at hu'
  have hlarge := (div_le_iff₀ ha).mp hu
  have ht0 : 0≤t := by linarith
  have hx : 0≤x := by positivity
  have hlog : Real.log x≤4*t := by
    have h := Real.log_le_rpow_div hx (show (0:ℝ)<1/4 by norm_num)
    dsimp [t]
    linarith
  have htt : t^4=x := by
    rw [show t^4=x^((1/4:ℝ)*(4:ℕ)) from (Real.rpow_mul_natCast hx _ 4).symm]
    norm_num
  intro J hJ hJ'
  change J≤b*t at hJ'
  have hJ0 : 0<J := by linarith
  change (b+K)*Real.log x ≤ a*x/J-b*J*Real.log x
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ hJ0).mpr
  calc
    ((b+K)*Real.log x+b*J*Real.log x)*J
      ≤ ((b+K)*(4*t)+b*(b*t)*(4*t))*(b*t) := by
        have hl0 : 0≤Real.log x := Real.log_nonneg (by dsimp [x]; exact_mod_cast (show 1≤u+3 by omega))
        gcongr
    _ = (4*b*(b+K))*t^2 + (4*b^3)*t^3 := by ring
    _ ≤ (4*b*(b+K))*t^3 + (4*b^3)*t^3 := by
        gcongr
        decide
    _ = C*t^3 := by ring
    _ ≤ (t*a)*t^3 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = a*x := by rw [←htt]; ring

theorem grid_entropy_of_stages {μ : Measure ℝ} (hg : StageGridGrowth μ) : GridEntropyGrowth μ := by
  intro ε hε K
  obtain ⟨a,b,ha,hb,h⟩ := hg ε hε
  filter_upwards [h,absorb_stage_loss a b ha hb K] with u hp hbig
  intro r hr hr'
  obtain ⟨c,f,D,J,hc,hD,hJ,hJ',hcost,hgain⟩ := hp r hr hr'
  refine ⟨c,f,D,hc,hD,?_⟩
  have h := (hbig J hJ hJ').trans hgain
  linarith

/-- Stagewise free-position entropy suffices uniformly for arbitrary
separated real centres at all scales required by the arithmetic theorem. -/
theorem thinPacking_of_stages {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hg : StageGridGrowth μ) : ThinPacking μ :=
  thinPacking_of_grid_entropy (grid_entropy_of_stages hg)

end PiOrbitPacking
