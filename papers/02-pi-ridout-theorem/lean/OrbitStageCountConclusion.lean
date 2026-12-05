import OrbitStageCountCutAssembly
import OrbitCutoff

open MeasureTheory Filter
open PiOrbitPacking PiNormality.Ridout
namespace PiOrbitConstruction

/-- The particular changing-base Cantor probability itself gives summable
mass to every separated family throughout the required range of scales. -/
theorem mission_thin_packing : ThinPacking missionTree.measure :=
  thinPacking_of_slices (mission_slices_of_cuts mission_cuts)

/-- All finite numerator and denominator prime parts, every positive real
epsilon, and all unreduced fractions for this actual Cantor probability. -/
theorem mission_ae_bilateral :
    ∀ᵐ x ∂missionTree.measure, ∀ A B : Finset ℕ,
      (∀ l∈A, Nat.Prime l) → (∀ l∈B, Nat.Prime l) → ∀ ε : ℝ, 0<ε →
      ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p≠0 →
        (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q| := by
  filter_upwards [ae_all mission_thin_packing,program_ae_unit missionProgram mission_free] with x hx hu
  exact hx hu

end PiOrbitConstruction
