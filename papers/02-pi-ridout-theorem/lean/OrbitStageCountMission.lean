import OrbitStageCountDecompose
import OrbitScheduleProgram

open MeasureTheory
open PiOrbitPacking
namespace PiOrbitConstruction

private theorem stage_den_pos (s : ℕ) : 0<(stageFrame s).den := by
  rw [←mission_frame_den]
  exact gridDen_pos _ _

private theorem switch_den (s : ℕ) :
    gridDen missionProgram ((stageFrame s).level+1)=switchedDen (stageBase s) (stageFrame s).den := by
  rw [gridDen,mission_switch,mission_frame_den]
  rfl

private theorem digit_card_step (s h : ℕ) (hh : h<stageM s) :
    gridCount missionProgram ((stageFrame s).level+1+(h+1)) =
    gridCount missionProgram ((stageFrame s).level+1+h)*(if s+1∣h+1 then stageBase s else 1) := by
  rw [←Nat.add_assoc,gridCount,mission_digit _ _ hh]
  unfold digitOp
  split <;> rfl

noncomputable def missionStages : StageLevels missionTree.measure where
  layer := missionTree.layer
  level := fun s => (stageFrame s).level
  base := stageBase
  digits := stageM
  level_zero := rfl
  level_next := stage_level_succ
  base_bounds := base_bounds
  digits_big := fun s => by
    unfold stageM
    exact Nat.le_mul_of_pos_right _ (by omega)
  root_width := by norm_num [missionTree,programTree,gridDen]
  switch_upper := fun s => by
    simp only [missionTree,program_layer_width,switch_den,mission_frame_den]
    have hs := switched_scale (base_bounds s).1 (stage_den_pos s)
    have h₁ : 0<((stageFrame s).den:ℝ) := by exact_mod_cast stage_den_pos s
    have h₂ : 0<(switchedDen (stageBase s) (stageFrame s).den:ℝ) := by
      exact_mod_cast (show 0<switchedDen (stageBase s) (stageFrame s).den by have := stage_den_pos s; omega)
    field_simp
    exact_mod_cast hs.1
  switch_lower := fun s => by
    simp only [missionTree,program_layer_width,switch_den,mission_frame_den]
    have hs := switched_scale (base_bounds s).1 (stage_den_pos s)
    have h₁ : 0<((stageFrame s).den:ℝ) := by exact_mod_cast stage_den_pos s
    have h₂ : 0<(switchedDen (stageBase s) (stageFrame s).den:ℝ) := by
      exact_mod_cast (show 0<switchedDen (stageBase s) (stageFrame s).den by have := stage_den_pos s; omega)
    field_simp
    push_cast
    have hh : (switchedDen (stageBase s) (stageFrame s).den:ℝ) ≤ 2*(stageFrame s).den*stageBase s := by exact_mod_cast hs.2.le
    linarith only [hh, show (2:ℝ)*(stageFrame s).den*stageBase s=2*stageBase s*(stageFrame s).den by ring]
  switch_count := fun s => by
    simp only [missionTree,program_layer_card,gridCount,mission_switch,GridOp.branches,Nat.mul_one]
  digit_width := fun s h hh => by
    simp only [missionTree,program_layer_width,mission_digit_den s (h+1) (by omega),mission_digit_den s h hh.le,Nat.cast_pow]
    rw [←Nat.add_assoc,pow_succ]
    have hb : (stageBase s:ℝ)≠0 := by exact_mod_cast (show stageBase s≠0 by have := base_bounds s; omega)
    field_simp
  digit_count := fun s h hh => by simpa only [missionTree,program_layer_card] using digit_card_step s h hh

end PiOrbitConstruction
