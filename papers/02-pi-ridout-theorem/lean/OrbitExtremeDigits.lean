import OrbitDynamicsMission

open Filter MeasureTheory
open scoped Topology
namespace PiOrbitConstruction
open PiOrbitDynamics

/-- The fraction of the first N ordinary base-b digits that equal a. -/
noncomputable def digitFrequency (x : ℝ) {b : ℕ} [NeZero b] (a : Fin b) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun i => Real.digits x b i = a)).card : ℝ)/N

private theorem freq_single (x : ℝ) {b : ℕ} [NeZero b] (a : Fin b) (N : ℕ) :
    freq (Real.digits x b) (fun _ : Fin 1 => a) N = digitFrequency x a N := by
  classical
  have hit_one (i : ℕ) : hit (Real.digits x b) (fun _ : Fin 1 => a) i =
      if Real.digits x b i=a then (1:ℝ) else 0 := by
    simp [hit]
  simp [freq,digitFrequency,blockSum,hit_one,Finset.sum_boole]

theorem ae_mission_extreme_digits :
    ∀ᵐ x ∂(programTree missionProgram mission_free).measure, ∀ (b : ℕ) [NeZero b],
      2≤b → ∀ a : Fin b, ∃ N₀ N₁ : ℕ → ℕ, StrictMono N₀ ∧ StrictMono N₁ ∧
      (∀ i, 0 < N₀ i ∧ 0 < N₁ i) ∧
      Tendsto (fun i => digitFrequency x a (N₀ i)) atTop (𝓝 0) ∧
      Tendsto (fun i => digitFrequency x a (N₁ i)) atTop (𝓝 1) := by
  filter_upwards [ae_mission_stationary_cylinders] with x hx
  intro b _ hb a
  classical
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨c,hca⟩ := exists_ne a
  have find (d : Fin b) : ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ i,0<N i) ∧
      Tendsto (fun i => digitFrequency x a (N i)) atTop (𝓝 (if d=a then 1 else 0)) := by
    let pt : ℕ → Fin b := fun _ => d
    let μ := (Measure.dirac pt).toProbabilityMeasure
    have hm : Measurable (digitShift (A:=Fin b) 1) := Measurable.of_eval fun i =>
      measurable_pi_apply (1+i)
    have inv : MeasurePreserving (digitShift (A:=Fin b) 1) (μ:Measure _) (μ:Measure _) := by
      refine ⟨hm,?_⟩
      change (Measure.dirac pt).map _ = Measure.dirac pt
      rw [Measure.map_dirac' hm]
      rfl
    obtain ⟨N,hN,hpos,hlim⟩ := hx b hb μ inv
    refine ⟨N,hN,hpos,?_⟩
    have h := hlim 1 (fun _ : Fin 1 => a)
    have eval : (μ:Measure _).real (PiOrbitDynamics.cylinder (fun _ : Fin 1 => a)) =
        if d=a then 1 else 0 := by
      change (Measure.dirac pt).real _ = _
      by_cases eq : d=a
      · simp [measureReal_def,PiOrbitDynamics.cylinder,pt,eq]
      · simp [measureReal_def,PiOrbitDynamics.cylinder,pt,eq]
    simpa only [eval,freq_single] using h
  obtain ⟨N₀,h₀,h₀p,h₀t⟩ := find c
  obtain ⟨N₁,h₁,h₁p,h₁t⟩ := find a
  exact ⟨N₀,N₁,h₀,h₁,fun i => ⟨h₀p i,h₁p i⟩,by simpa [hca] using h₀t,by simpa using h₁t⟩

end PiOrbitConstruction
