import OrbitStageCountMission

open MeasureTheory Filter
open scoped BigOperators
open PiOrbitPacking
namespace PiOrbitConstruction

/-- Actual mission cell counts and depths between any pair of global levels,
including cuts in the middle of either endpoint stage. -/
theorem mission_slice_pair (lo hi : ℕ) (hle : lo≤hi) :
    let J := stageAt hi+1
    ∃ S : Fin J → StageSlice,
      (∀ i, 1≤(S i).stage ∧ (S i).stage≤J ∧ 2≤(S i).base ∧
        (S i).base≤J+2 ∧ (S i).switchCost≤Real.log (2*(J+2):ℕ)) ∧
      Real.log ((missionTree.layer lo).width/(missionTree.layer hi).width) = ∑ i,(S i).shrink ∧
      (missionTree.layer hi).cells.card=(missionTree.layer lo).cells.card*∏ i,(S i).base^(S i).free := by
  let J := stageAt hi+1
  let T := missionStages
  have hh : hi<T.level J := by
    change hi<(stageFrame (stageAt hi+1)).level
    unfold stageAt
    exact Nat.find_spec (p:=fun s => hi<(stageFrame (s+1)).level) _
  refine ⟨fun i => T.slices lo hi i,?_,T.log_ratio_of_slices lo hi J hle hh.le,
    T.card_of_slices lo hi J hle hh.le⟩
  intro i
  have h := T.slices_spec lo hi hle i
  have hb := T.base_bounds i
  have hi' : (i:ℕ)<J := i.isLt
  have bs : T.base i≤J+2 := by omega
  dsimp only
  rw [h.1,h.2.1]
  refine ⟨by omega,by omega,hb.1,bs,h.2.2.1.trans (Real.log_le_log ?_ ?_)⟩
  · exact_mod_cast (show 0<2*T.base i by omega)
  · exact_mod_cast (Nat.mul_le_mul_left 2 bs)

/-- Exact cutoff data for the actual tree. -/
def MissionCutBounds : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0≤C ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℝ,
    (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∃ lo hi : ℕ, lo≤hi ∧
      let J := stageAt hi+1
      Real.log 2*(∑ i∈Finset.range J,(i:ℝ)^3) ≤ C*((u+3:ℕ):ℝ) ∧
      (missionTree.layer lo).width≤r ∧ r≤((4*(J+2)+1:ℕ):ℝ)*(missionTree.layer lo).width ∧
      (missionTree.layer hi).width≤4*r*(((2:ℝ)^u)^(-ε)) ∧
      4*r*(((2:ℝ)^u)^(-ε))≤((2*(J+2):ℕ):ℝ)*(missionTree.layer hi).width

theorem mission_slices_of_cuts (hcuts : MissionCutBounds) : HasStageSlices missionTree.measure := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hcuts ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with u hu
  intro r hr hr'
  obtain ⟨lo,hi,hle,hprior,hcw,hco,hfw,hfo⟩ := hu r hr hr'
  obtain ⟨S,hs,hwidth,hcard⟩ := mission_slice_pair lo hi hle
  exact ⟨missionTree.layer lo,missionTree.layer hi,stageAt hi+1,S,by omega,hprior,hcw,hco,hfw,hfo,hs,hwidth,hcard⟩

end PiOrbitConstruction
