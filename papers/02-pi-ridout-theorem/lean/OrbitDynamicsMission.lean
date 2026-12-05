import OrbitDynamicsWeak
import OrbitScheduleProgram
import OrbitGridProgramDigits
open MeasureTheory Filter
open scoped Topology
namespace PiOrbitConstruction
open PiOrbitDynamics

theorem ae_mission_recurring_digits :
    ∀ᵐ x ∂(programTree missionProgram mission_free).measure,
      ∀ (b : ℕ) [NeZero b], 2≤b → RecurringTemplates (Real.digits x b) := by
  filter_upwards [ae_program_fixed_digits missionProgram mission_free] with x hx
  intro b hb0 hb y P hP hper T
  obtain ⟨s,hTs,hbase,hlen,letters⟩ := schedule_cofinal hb hP (fun i : Fin P => y i.val) T
  subst b
  have py (i : ℕ) : y (i%P)=y i := by
    have hd (a q : ℕ) : y (a+q*P)=y a := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul,← Nat.add_assoc,hper,ih]
    have h := hd (i%P) (i/P)
    rw [Nat.mul_comm (i/P) P,Nat.mod_add_div] at h
    exact h.symm
  refine ⟨s+1,stageK s,0,by omega,?_⟩
  intro i hi hm
  have hlen' : (s+1)^2*(stageK s+P+1)*(s+1)=stageM s := by
    unfold stageM; rw [hlen];ring
  rw [hlen'] at hi
  have hnot : ¬(s+1)∣i+1 := fun h => hm (Nat.mod_eq_zero_of_dvd h)
  have hop := mission_digit s i hi
  rw [digitOp,ite_eq_right hnot] at hop
  have hg := hx ((stageFrame s).level+1+i) (stageBase s) (stageK s+i)
    (base_bounds s).1 (stageLetter s i) hop (mission_digit_den s i hi.le)
  rw [hg,Nat.zero_add]
  apply Fin.ext
  simpa [py] using letters i

/-- One full-measure set of genuine reals works for all integer bases and every
invariant probability law in each base. The same subsequence tests all words. -/
theorem ae_mission_stationary_cylinders :
    ∀ᵐ x ∂(programTree missionProgram mission_free).measure, ∀ (b : ℕ) [NeZero b], 2≤b →
      ∀ (μ : ProbabilityMeasure (ℕ → Fin b)), MeasurePreserving (digitShift (A:=Fin b) 1) (μ:Measure (ℕ → Fin b)) (μ:Measure (ℕ → Fin b)) →
      ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ i,0<N i) ∧ ∀ (r : ℕ) (w : Fin r → Fin b),
        Tendsto (fun i => freq (Real.digits x b) w (N i)) atTop (𝓝 ((μ:Measure _).real (cylinder w))) := by
  filter_upwards [ae_mission_recurring_digits] with x hx
  intro b _ hb μ hμ
  let : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  exact all_stationary_cylinder_limits (A:=Fin b) (Real.digits x b) (hx b hb) (μ:Measure (ℕ→Fin b)) hμ

/-- Weak convergence of the actual probability measures of shifted digit streams. -/
theorem ae_mission_stationary_weak :
    ∀ᵐ x ∂(programTree missionProgram mission_free).measure, ∀ (b : ℕ) [NeZero b], 2≤b →
      ∀ (μ : ProbabilityMeasure (ℕ → Fin b)),
      MeasurePreserving (digitShift (A:=Fin b) 1) (μ:Measure _) (μ:Measure _) →
      ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun i => empirical (Real.digits x b) (N i)) atTop (𝓝 μ) := by
  filter_upwards [ae_mission_stationary_cylinders] with x hx
  intro b _ hb μ hμ
  obtain ⟨N,hN,hp,hh⟩ := hx b hb μ hμ
  refine ⟨N,hN,weak_of_cylinders (fun r w => ?_)⟩
  simpa only [empirical_cylinder _ (hp _) w] using hh r w

/-- In every base the complete set of weak subsequential limits of the actual
digit orbit is exactly the set of invariant probability measures. -/
theorem ae_mission_all_weak_limits :
    ∀ᵐ x ∂(programTree missionProgram mission_free).measure, ∀ (b : ℕ) [NeZero b], 2≤b →
      ∀ μ : ProbabilityMeasure (ℕ → Fin b),
        (∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun i => empirical (Real.digits x b) (N i)) atTop (𝓝 μ)) ↔
        MeasurePreserving (digitShift (A:=Fin b) 1) (μ:Measure _) (μ:Measure _) := by
  filter_upwards [ae_mission_stationary_weak] with x hx
  intro b _ hb μ
  exact ⟨fun ⟨_,hN,hh⟩ => stationary_of_empirical_weak _ hN hh,hx b hb μ⟩

end PiOrbitConstruction
