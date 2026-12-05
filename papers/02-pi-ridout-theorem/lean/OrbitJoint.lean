import OrbitStageCountConclusion
import OrbitExtremeDigits
import Mathlib.Algebra.AlgebraicCard

open MeasureTheory Filter PiOrbitDynamics PiNormality.Ridout
open scoped Topology
namespace PiOrbitConstruction

def AllFinitePrimeBounds (x : ℝ) : Prop :=
  ∀ A B : Finset ℕ, (∀ l∈A, Nat.Prime l) → (∀ l∈B, Nat.Prime l) → ∀ ε : ℝ, 0<ε →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p≠0 →
      (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q|

def AllInvariantDigitLimits (x : ℝ) : Prop :=
  ∀ (b : ℕ) [NeZero b], 2≤b → ∀ μ : ProbabilityMeasure (ℕ → Fin b),
    (∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun i => empirical (Real.digits x b) (N i)) atTop (𝓝 μ)) ↔
    MeasurePreserving (digitShift (A:=Fin b) 1) (μ:Measure _) (μ:Measure _)

def AllDigitExtremes (x : ℝ) : Prop :=
  ∀ (b : ℕ) [NeZero b], 2≤b → ∀ a : Fin b, ∃ N₀ N₁ : ℕ → ℕ, StrictMono N₀ ∧ StrictMono N₁ ∧
    (∀ i, 0<N₀ i ∧ 0<N₁ i) ∧
    Tendsto (fun i => digitFrequency x a (N₀ i)) atTop (𝓝 0) ∧
    Tendsto (fun i => digitFrequency x a (N₁ i)) atTop (𝓝 1)

/-- The same actual measure and the same full-measure set support both
the simultaneous finite-prime inequalities and every invariant digit limit. -/
theorem ae_joint : ∀ᵐ x ∂missionTree.measure,
    AllFinitePrimeBounds x ∧ AllInvariantDigitLimits x ∧ AllDigitExtremes x := by
  filter_upwards [mission_ae_bilateral,ae_mission_all_weak_limits,ae_mission_extreme_digits] with x h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

/-- There are uncountably many transcendental counterexamples to the
implication from the entire family of inequalities to simple normality. -/
theorem exists_joint_outside_countable (E : Set ℝ) (hE : E.Countable) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, x ∉ E ∧ Transcendental ℚ x ∧
      AllFinitePrimeBounds x ∧ AllInvariantDigitLimits x ∧ AllDigitExtremes x := by
  let S : Set ℝ := (E ∪ {x : ℝ | IsAlgebraic ℚ x}) ∪ ({0,1} : Set ℝ)
  have hs : S.Countable := (hE.union (Algebraic.countable ℚ ℝ)).union (by simp)
  have hev : ∀ᵐ x ∂missionTree.measure, x ∉ S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using missionTree.countable_null hs
  have joint : ∀ᵐ x ∂missionTree.measure, x∈Set.Icc (0:ℝ) 1 ∧ x∉S ∧
      AllFinitePrimeBounds x ∧ AllInvariantDigitLimits x ∧ AllDigitExtremes x := by
    filter_upwards [program_ae_unit missionProgram mission_free,hev,ae_joint] with x hx hn hj
    exact ⟨hx,hn,hj⟩
  obtain ⟨x,⟨h0,h1⟩,hn,hj⟩ := joint.exists
  simp only [S,Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hn
  exact ⟨x,⟨lt_of_le_of_ne h0 (Ne.symm hn.2.1),lt_of_le_of_ne h1 hn.2.2⟩,hn.1.1,hn.1.2,hj⟩

end PiOrbitConstruction
