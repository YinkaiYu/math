import OrbitStageCountScales

open MeasureTheory Filter
open scoped BigOperators
namespace PiOrbitPacking

/-- The local bookkeeping of the equal-grid construction. For one coarse
and one fine layer the finite list of traversed stage segments gives their
exact cumulative log width shrinkage and multiplicative branching count.
The longest allowed digit step or conversion bounds the scale overshoots. -/
def HasStageSlices (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0≤C ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℝ,
    (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∃ (c f : GridLayer μ) (J : ℕ) (S : Fin J → StageSlice),
      1≤J ∧ Real.log 2*(∑ i∈Finset.range J,(i:ℝ)^3) ≤ C*((u+3:ℕ):ℝ) ∧
      c.width≤r ∧ r≤((4*(J+2)+1:ℕ):ℝ)*c.width ∧
      f.width≤4*r*(((2:ℝ)^u)^(-ε)) ∧
      4*r*(((2:ℝ)^u)^(-ε))≤((2*(J+2):ℕ):ℝ)*f.width ∧
      (∀ i, 1≤(S i).stage ∧ (S i).stage≤J ∧ 2≤(S i).base ∧
        (S i).base≤J+2 ∧ (S i).switchCost≤Real.log (2*(J+2):ℕ)) ∧
      Real.log (c.width/f.width) = ∑ i,(S i).shrink ∧
      f.cells.card=c.cells.card*∏ i,(S i).base^(S i).free

private theorem overhead_growth {d : ℝ} (hd : 0≤d) (u J : ℕ)
    (h : (J:ℝ)≤d*((u+3:ℕ):ℝ)^(1/4:ℝ)) :
    Real.log (4*(J+2)+1:ℕ) ≤ (Real.log (4*d+9)/Real.log 3+1)*Real.log (u+3:ℕ) := by
  let x := ((u+3:ℕ):ℝ)
  have hx : 3≤x := by dsimp [x]; exact_mod_cast (show 3≤u+3 by omega)
  have hx1 : 1≤x := by linarith
  have hx0 : 0<x := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4:ℝ)≤1)
  rw [Real.rpow_one] at hpow
  have hj := h.trans (mul_le_mul_of_nonneg_left hpow hd)
  have hd0 : 0<4*d+9 := by linarith
  have hh : ((4*(J+2)+1:ℕ):ℝ) ≤ (4*d+9)*x := by push_cast; nlinarith
  have hl := Real.log_le_log (show 0<((4*(J+2)+1:ℕ):ℝ) by positivity) hh
  rw [Real.log_mul hd0.ne' hx0.ne'] at hl
  have h3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : 0≤Real.log (4*d+9)/Real.log 3 := div_nonneg (Real.log_nonneg (by linarith)) h3.le
  have hlx := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<3) hx) hdiv
  rw [div_mul_cancel₀ _ h3.ne'] at hlx
  change _≤_*Real.log x
  nlinarith

/-- The finite stage description alone implies the analytic entropy
hypotheses. No hypothesis in HasStageSlices mentions entropy lower bounds,
separated centres, or rational approximation. -/
theorem stage_growth_of_slices {μ : Measure ℝ} (hs : HasStageSlices μ) : StageGridGrowth μ := by
  intro ε hε
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,hC,h⟩ := hs ε hε
  let d := (1+16*C/Real.log 2)^(1/4:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  let e := Real.log (4*d+9)/Real.log 3+1
  have he : 0<e := by
    have hn : 0≤Real.log (4*d+9) := Real.log_nonneg (by linarith)
    dsimp [e]
    positivity
  let b := d+3*e
  have ed : d≤b := by dsimp [b]; linarith
  have ee : 3*e≤b := by dsimp [b]; linarith
  refine ⟨ε*Real.log 2/2,b,by positivity,by dsimp [b]; positivity,?_⟩
  filter_upwards [h,dyadic_gap hε] with u hu hgap
  intro r hr hr'
  have hr0 : 0<r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨c,f,J,S,hJ,hprior,hcw,hco,hfw,hfo,hss,hw,hn⟩ := hu r hr hr'
  let D := 4*(J+2)
  let B := Real.log (D+1:ℕ)
  have hJ' := fourth_root_stage hC J u hprior
  change (J:ℝ)≤d*_ at hJ'
  have hB : B≤e*Real.log (u+3:ℕ) := overhead_growth hd u J hJ'
  have hB0 : 0≤B := Real.log_nonneg (by exact_mod_cast (show 1≤D+1 by omega))
  have hlx : 0≤Real.log (u+3:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1≤u+3 by omega))
  refine ⟨c,f,D,(J:ℝ),hcw,?_,by exact_mod_cast hJ,hJ'.trans (mul_le_mul_of_nonneg_right ed (by positivity)),?_,?_⟩
  · dsimp [D]
    push_cast at hfo ⊢
    linarith
  · apply hB.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) hlx
  · have hcr := Real.log_le_log hr0 hco
    rw [Real.log_mul (by positivity) c.width_pos.ne'] at hcr
    have hfr := Real.log_le_log f.width_pos hfw
    have hww : -Real.log f.width - (-Real.log c.width) = ∑ i,(S i).shrink := by
      rwa [Real.log_div c.width_pos.ne' f.width_pos.ne',show Real.log c.width-Real.log f.width =
        -Real.log f.width - (-Real.log c.width) by ring] at hw
    have hj0 : 0≤(J:ℝ) := by positivity
    have hgain := slice_entropy_at_scales Finset.univ S J B (-Real.log r)
      (-Real.log (4*r*(((2:ℝ)^u)^(-ε)))) (-Real.log c.width) (-Real.log f.width)
      hJ hB0 (by simp) (fun i _ => by
        obtain ⟨hp,hp',hb,hb',hc⟩ := hss i
        refine ⟨hp,hp',hb,Real.log_le_log (by positivity) ?_,hc.trans (Real.log_le_log (by positivity) ?_)⟩
        · exact_mod_cast (show (S i).base≤D+1 by dsimp [D]; omega)
        · exact_mod_cast (show 2*(J+2)≤D+1 by dsimp [D]; omega))
      (by change _≤_+Real.log (4*(J+2)+1:ℕ); linarith only [hcr]) (by linarith only [hfr]) hww
    have hcounts := entropy_of_card_product c f Finset.univ S (fun i _ => (hss i).2.2.1) hn
    rw [←hcounts] at hgain
    have ha := div_le_div_of_nonneg_right (hgap r hr0) hj0
    have hcost : 3*(J:ℝ)*B ≤ b*J*Real.log (u+3:ℕ) := calc
      _ ≤ 3*(J:ℝ)*(e*Real.log (u+3:ℕ)) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = (3*e)*J*Real.log (u+3:ℕ) := by ring
      _ ≤ _ := by gcongr
    linarith only [ha,hcost,hgain]

theorem thinPacking_of_slices {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : HasStageSlices μ) : ThinPacking μ :=
  thinPacking_of_stages (stage_growth_of_slices hs)

end PiOrbitPacking
