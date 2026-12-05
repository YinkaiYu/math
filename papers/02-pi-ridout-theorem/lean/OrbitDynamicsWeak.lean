import OrbitDynamicsLimits
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Uniform
open MeasureTheory Filter Set
open scoped Topology Classical
namespace PiOrbitDynamics

noncomputable def empirical {A : Type*} [MeasurableSpace A] (x : ℕ → A) (N : ℕ) :
    ProbabilityMeasure (ℕ → A) := by
  classical
  let f (n : ℕ) := digitShift n x
  refine ⟨Measure.map f (Measure.uniformOfFinset (Finset.range (max N 1))),⟨?_⟩⟩
  rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ,Set.preimage_univ,
    Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,Finset.filter_true,Finset.card_range]
  exact ENNReal.div_self (by exact_mod_cast (show max N 1≠0 by omega)) (by simp)

theorem empirical_real {A : Type*} [MeasurableSpace A] (x : ℕ → A) {N : ℕ} (hN : 0<N)
    {s : Set (ℕ → A)} (hs : MeasurableSet s) :
    (empirical x N : Measure _).real s=
      (∑ i∈Finset.range N,if digitShift i x∈s then (1:ℝ) else 0)/N := by
  classical
  change (Measure.map _ (Measure.uniformOfFinset (Finset.range (max N 1)))).real s = _
  rw [max_eq_left hN, measureReal_def,Measure.map_apply (measurable_of_countable _) hs,Measure.uniformOfFinset_apply]
  simp only [Finset.sum_boole,Finset.card_range,ENNReal.toReal_div,ENNReal.toReal_natCast,Set.mem_preimage]

theorem empirical_cylinder {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (x : ℕ → A) {N : ℕ} (hN : 0<N) {r : ℕ} (w : Fin r → A) :
    (empirical x N : Measure _).real (cylinder w)=freq x w N := by
  classical
  rw [empirical_real x hN (cylinder_measurable w)]
  simp only [freq,blockSum,Nat.zero_add,hit,cylinder,Set.mem_ofPred_eq,digitShift]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : ∀ d : Fin r, x (i+d)=w d <;> simp [hc]

private def cylinders (A : Type*) : Set (Set (ℕ → A)) := {s | ∃ (r : ℕ) (w : Fin r → A), s=cylinder w}

private theorem cylinders_pi {A : Type*} : IsPiSystem (cylinders A) := by
  rintro _ ⟨r,w,rfl⟩ _ ⟨q,v,rfl⟩ ⟨x,hx,hx'⟩
  have nest {r q : ℕ} {w : Fin r → A} {v : Fin q → A} (h : r≤q)
      (h1 : x∈cylinder w) (h2 : x∈cylinder v) : cylinder v⊆cylinder w := by
    intro z hz i
    let j : Fin q := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
    exact (hz j).trans ((h2 j).symm.trans (h1 i))
  rcases le_total r q with h|h
  · exact ⟨q,v,Set.inter_eq_self_of_subset_right (nest h hx hx')⟩
  · exact ⟨r,w,Set.inter_eq_self_of_subset_left (nest h hx' hx)⟩

theorem cylinder_clopen {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {r : ℕ} (w : Fin r → A) : IsClopen (cylinder w) := by
  have he : cylinder w = ⋂ i:Fin r,(fun x : ℕ → A => x i.val) ⁻¹' {w i} := by ext x;simp [cylinder]
  rw [he];exact isClopen_iInter_of_finite (fun i => (isClopen_discrete _).preimage (continuous_apply _))

/-- The word marginals determine weak convergence, using the product topology
and the clopen cylinder π-system. -/
theorem weak_of_cylinders {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {μ : ProbabilityMeasure (ℕ → A)}
    {ν : ℕ → ProbabilityMeasure (ℕ → A)}
    (h : ∀ (r : ℕ) (w : Fin r → A), Tendsto (fun i => (ν i:Measure _).real (cylinder w)) atTop
      (𝓝 ((μ:Measure _).real (cylinder w)))) : Tendsto ν atTop (𝓝 μ) := by
  apply cylinders_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨r,w,rfl⟩;exact cylinder_measurable w
  · intro U hU x hx
    obtain ⟨I,B,hB,hin⟩ := isOpen_pi_iff.mp hU x hx
    let n := I.sup id+1
    let w : Fin n → A := fun i => x i.val
    refine ⟨cylinder w,⟨n,w,rfl⟩,(cylinder_clopen w).isOpen.mem_nhds (fun i => rfl),?_⟩
    intro y hy
    apply hin
    intro i hi
    have hl : i<n := by exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_coe.mp hi))
    rw [show y i=x i from hy ⟨i,hl⟩]
    exact (hB i hi).2
  · rintro _ ⟨r,w,rfl⟩
    apply NNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using h r w

theorem continuous_digitShift {A : Type*} [TopologicalSpace A] (n : ℕ) :
    Continuous (digitShift (A:=A) n) := continuous_pi (fun i => continuous_apply (n+i))

/-- Shifting the empirical orbit changes the mass of a measurable event by at
most 1/N, because all interior summands cancel. -/
theorem empirical_shift_error {A : Type*} [MeasurableSpace A] (x : ℕ → A) {N : ℕ} (hN : 0<N)
    {s : Set (ℕ → A)} (hs : MeasurableSet s) :
    |(empirical x N:Measure _).real ((digitShift 1) ⁻¹' s)-(empirical x N:Measure _).real s|≤1/N := by
  classical
  have hm : Measurable (digitShift (A:=A) 1) := Measurable.of_eval (fun i => measurable_pi_apply (1+i))
  rw [empirical_real x hN (hm hs),empirical_real x hN hs,←sub_div,abs_div,abs_of_pos (by exact_mod_cast hN : (0:ℝ)<N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let g (i : ℕ) : ℝ := if digitShift i x∈s then 1 else 0
  have he (i : ℕ) : digitShift 1 (digitShift i x)=digitShift (i+1) x := by
    funext j;simp only [digitShift,Nat.add_assoc]
  change |(∑ i∈Finset.range N,if digitShift 1 (digitShift i x)∈s then (1:ℝ) else 0)-∑ i∈Finset.range N,g i|≤1
  simp only [he]
  change |(∑ i∈Finset.range N,g (i+1))-∑ i∈Finset.range N,g i|≤1
  have h := Finset.sum_range_succ' g N
  rw [Finset.sum_range_succ] at h
  rw [show (∑ i∈Finset.range N,g (i+1))-(∑ i∈Finset.range N,g i)=g N-g 0 by linarith only [h]]
  dsimp [g];split_ifs <;> norm_num

/-- Every genuine increasing-time weak limit of empirical digit-shift measures
is itself shift invariant. -/
theorem stationary_of_empirical_weak {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (x : ℕ → A) {N : ℕ → ℕ} (hN : StrictMono N)
    {μ : ProbabilityMeasure (ℕ → A)} (h : Tendsto (fun i => empirical x (N i)) atTop (𝓝 μ)) :
    MeasurePreserving (digitShift (A:=A) 1) (μ:Measure _) (μ:Measure _) := by
  let S := digitShift (A:=A) 1
  have hS : Measurable S := Measurable.of_eval (fun i => measurable_pi_apply (1+i))
  have cont : Continuous S := continuous_digitShift 1
  have eqmass (r : ℕ) (w : Fin r → A) : (μ:Measure _).real (S ⁻¹' cylinder w)=(μ:Measure _).real (cylinder w) := by
    have hG := cylinder_clopen w
    have e1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (hG.preimage cont)
    have e2 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hG
    have ha := (NNReal.tendsto_coe.mpr e1).sub (NNReal.tendsto_coe.mpr e2)
    have hb : Tendsto (fun i => |(empirical x (N i):Measure _).real (S ⁻¹' cylinder w)-
        (empirical x (N i):Measure _).real (cylinder w)|) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
        ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hN.tendsto_atTop)
      filter_upwards [hN.tendsto_atTop.eventually_gt_atTop 0] with i hi
      exact empirical_shift_error x hi (cylinder_measurable w)
    have e := tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp ha) hb
    simpa [abs_eq_zero,sub_eq_zero,ProbabilityMeasure.measureReal_eq_coe_coeFn] using e
  have hν : Tendsto (fun _ : ℕ => μ.map S) atTop (𝓝 μ) := by
    apply weak_of_cylinders
    intro r w
    have he : (μ.map S:Measure _).real (cylinder w)=(μ:Measure _).real (cylinder w) := by
      rw [ProbabilityMeasure.measureReal_eq_coe_coeFn,ProbabilityMeasure.map_apply μ hS.aemeasurable (cylinder_measurable w),
        ←ProbabilityMeasure.measureReal_eq_coe_coeFn,eqmass]
    simp only [he];exact tendsto_const_nhds
  have he : μ.map S=μ := tendsto_nhds_unique tendsto_const_nhds hν
  exact ⟨hS,congrArg Subtype.val he⟩

end PiOrbitDynamics
