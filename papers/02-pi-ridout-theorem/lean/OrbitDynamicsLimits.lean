import OrbitDynamicsMeasures
open MeasureTheory Filter
open scoped Topology
namespace PiOrbitDynamics

/-- Every periodic template recurs at unbounded stages in the fixed base. -/
def RecurringTemplates {A : Type*} (x : ℕ → A) : Prop :=
  ∀ (y : ℕ → A) (P : ℕ), 0<P → (∀ n, y (n+P)=y n) → ∀ threshold : ℕ,
    ∃ j k phase : ℕ, threshold<j ∧ CopiedStage x y phase k j (j^2*(k+P+1))

theorem all_stationary_cylinder_limits {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (x : ℕ → A) (hx : RecurringTemplates x)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (digitShift 1) μ μ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ i,0<N i) ∧ ∀ (r : ℕ) (w : Fin r → A),
      Tendsto (fun i => freq x w (N i)) atTop (𝓝 (μ.real (cylinder w))) := by
  classical
  have step (R T : ℕ) : ∃ n : ℕ, T<n ∧ ∀ (r : ℕ) (w : Fin r → A), r≤R →
      |freq x w n-μ.real (cylinder w)|≤2/((R:ℝ)+1) := by
    obtain ⟨y,P,hP,hper,hclose⟩ := periodic_cylinder_density μ hμ R (ε:=1/((R:ℝ)+1)) (by positivity)
    obtain ⟨j,k,phase,hj,hc⟩ := hx y P hP hper (max T ((R+1)^2))
    have hjp : 0<j := Nat.zero_lt_of_lt hj
    have hjT : T<j := lt_of_le_of_lt (le_max_left _ _) hj
    have ht : 0<j^2*(k+P+1) := by positivity
    have hlarge := Nat.le_mul_of_pos_left j ht
    refine ⟨k+j^2*(k+P+1)*j,by omega,fun r w hr => ?_⟩
    have hf := stage_frequency_bound hP hjp hper hc w
    have he := hclose r w hr
    have hrad : ((r:ℝ)+1)/j ≤ 1/((R:ℝ)+1) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hjp) (by positivity)]
      have hh : ((R:ℝ)+1)^2 < j := by exact_mod_cast (lt_of_le_of_lt (le_max_right T _) hj)
      have hrR : (r:ℝ)≤R := by exact_mod_cast hr
      nlinarith [mul_le_mul_of_nonneg_right hrR (show 0≤(R:ℝ)+1 by positivity)]
    have htri := abs_sub_le (freq x w (k+j^2*(k+P+1)*j)) (freq y w P) (μ.real (cylinder w))
    calc
      _ ≤ _ := htri
      _ ≤ 1/((R:ℝ)+1)+1/((R:ℝ)+1) := add_le_add (hf.trans hrad) he.le
      _ = _ := by ring
  choose pick hp hfit using step
  let N : ℕ → ℕ := Nat.rec (pick 0 0) (fun i prev => pick (i+1) prev)
  have hN : StrictMono N := strictMono_nat_of_lt_succ (fun i => hp (i+1) (N i))
  refine ⟨N,hN,fun i => lt_of_lt_of_le (hp 0 0) (hN.monotone (Nat.zero_le i)),fun r w => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun i : ℕ => (2:ℝ)/((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [eventually_ge_atTop r] with i hi
  rw [Real.dist_eq]
  cases i with
  | zero => exact hfit 0 0 r w hi
  | succ i => exact hfit (i+1) (N i) r w hi

end PiOrbitDynamics
