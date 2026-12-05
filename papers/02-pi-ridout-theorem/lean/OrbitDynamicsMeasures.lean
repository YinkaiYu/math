import OrbitDynamicsConcatenation
open MeasureTheory
open scoped BigOperators
namespace PiOrbitDynamics

def digitShift {A : Type*} (s : ℕ) (x : ℕ → A) : ℕ → A := fun i => x (s+i)

def cylinder {A : Type*} {r : ℕ} (w : Fin r → A) : Set (ℕ → A) := {x | ∀ i : Fin r, x i=w i}

theorem cylinder_measurable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} (w : Fin r → A) : MeasurableSet (cylinder w) := by
  have he : cylinder w = ⋂ i:Fin r, (fun x : ℕ → A => x i.val) ⁻¹' {w i} := by ext x;simp [cylinder]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact (measurable_pi_apply i.val) (measurableSet_singleton (w i))

private theorem all_shift_preserving {A : Type*} [MeasurableSpace A] {μ : Measure (ℕ → A)}
    (h : MeasurePreserving (digitShift 1) μ μ) (s : ℕ) : MeasurePreserving (digitShift s) μ μ := by
  induction s with
  | zero =>
    have he : digitShift (A:=A) 0=id := by funext x i;simp [digitShift]
    rw [he];exact MeasurePreserving.id μ
  | succ s ih =>
    have he : digitShift (s+1) = (digitShift 1) ∘ (digitShift (A:=A) s) := by
      funext x i;simp [digitShift,Nat.add_assoc]
    rw [he];exact h.comp ih

private def prefixOf {A : Type*} (L : ℕ) (x : ℕ → A) (i : Fin L) := x i.val

private theorem prefix_measurable {A : Type*} [MeasurableSpace A] (L : ℕ) :
    Measurable (prefixOf (A:=A) L) := Measurable.of_eval (fun (i : Fin L) => measurable_pi_apply i.val)

private noncomputable def wordLaw {A : Type*} [MeasurableSpace A] (μ : Measure (ℕ → A))
    (L : ℕ) (v : Fin L → A) : ℝ := μ.real (prefixOf L ⁻¹' {v})

private theorem wordLaw_total {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (L : ℕ) :
    ∑ v : Fin L → A, wordLaw μ L v=1 := by
  classical
  simpa [wordLaw] using sum_measureReal_preimage_singleton (μ:=μ) (f:=prefixOf L) Finset.univ
    (fun v _ => prefix_measurable L (measurableSet_singleton v))

theorem score_expectation {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (digitShift 1) μ μ)
    {L : ℕ} (hL : 0<L) {r : ℕ} (w : Fin r → A) :
    ∑ v : Fin L → A,wordLaw μ L v*score hL v w = ((L-r:ℕ):ℝ)/L * μ.real (cylinder w) := by
  classical
  have hsmall (i : ℕ) (hi : i<L-r) :
      (∑ v : Fin L → A, wordLaw μ L v*hit (tile hL v) w i)=μ.real (cylinder w) := by
    let E := Finset.univ.filter (fun v : Fin L → A => ∀ d : Fin r,tile hL v (i+d)=w d)
    have he : prefixOf L ⁻¹' (↑E:Set (Fin L → A))=digitShift i ⁻¹' cylinder w := by
      ext x
      simp only [Set.mem_preimage,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,E,cylinder,Set.mem_ofPred_eq,digitShift]
      have hmod (d : Fin r) : (i+d.val)%L=i+d.val := Nat.mod_eq_of_lt (by have := d.isLt;omega)
      simp [tile,prefixOf,hmod]
    have hp := sum_measureReal_preimage_singleton (μ:=μ) (f:=prefixOf L) E
      (fun v _ => prefix_measurable L (measurableSet_singleton v))
    rw [he,measureReal_def,(all_shift_preserving hμ i).measure_preimage (cylinder_measurable w).nullMeasurableSet] at hp
    change _=μ.real (cylinder w)
    rw [←show (∑ v∈E, wordLaw μ L v)=μ.real (cylinder w) from hp]
    simp [E,hit,Finset.sum_filter,mul_ite]
  simp only [score,blockSum,Nat.zero_add,mul_div_assoc',←Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_congr rfl (fun i hi => hsmall i (Finset.mem_range.mp hi)),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Periodic words approximate an arbitrary invariant probability law on every
cylinder of length at most R, simultaneously. -/
theorem periodic_cylinder_density {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (digitShift 1) μ μ)
    (R : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ (x : ℕ → A) (P : ℕ), 0<P ∧ (∀ n, x (n+P)=x n) ∧
      ∀ (r : ℕ) (w : Fin r → A), r≤R → |freq x w P-μ.real (cylinder w)|<ε := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt (max (R:ℝ) (4*R/ε))
  have hRL : R<L := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hL
  have hLp : 0<L := lt_of_le_of_lt (Nat.zero_le _) hRL
  have hLR : (0:ℝ)<L := by exact_mod_cast hLp
  have hδ : (0:ℝ)<ε/4 := by positivity
  obtain ⟨M,f,hM,hsamp⟩ := finite_sampler (wordLaw μ L) (fun _ => ENNReal.toReal_nonneg)
    (wordLaw_total μ L) hδ
  refine ⟨concatenate hLp M f,M*L,Nat.mul_pos hM hLp,concatenate_period hLp M f,fun r w hr => ?_⟩
  let m := μ.real (cylinder w)
  have hm0 : 0≤ m := ENNReal.toReal_nonneg
  have hm1 : m≤1 := by simpa [m] using measureReal_mono (μ:=μ) (Set.subset_univ (cylinder w))
  have hrad : (r:ℝ)/L<ε/4 := by
    have he := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hL)
    have hle : (r:ℝ)≤R := by exact_mod_cast hr
    rw [div_lt_iff₀ hLR];linarith
  have h₁ := concatenate_score hLp hM f w
  have h₂ := hsamp (fun v => score hLp v w) (fun v => score_bounds hLp v w)
  rw [score_expectation μ hμ hLp w] at h₂
  have hclip : (r:ℝ)/L+(L-r:ℕ)/L=1 := by
    rw [Nat.cast_sub (hr.trans hRL.le)];field_simp;ring
  have h₃ : |((L-r:ℕ):ℝ)/L*m-m|≤(r:ℝ)/L := by
    have hnr : (0:ℝ)≤(r:ℝ)/L := by positivity
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hm1 hnr,
      mul_nonneg hnr hm0,congrArg (fun z : ℝ => z*m) hclip]
  change |_-m|≤_ at h₃
  rw [abs_le] at h₁ h₂ h₃
  change |_-m|<_
  change _ ∧ _ at h₂
  dsimp [m] at *
  rw [abs_lt];constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hrad,hε]

end PiOrbitDynamics
