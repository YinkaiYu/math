import ResearchRestrictedConclusion
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.NumberTheory.Real.Irrational

open Filter
open scoped Topology

namespace PiPower

/-- Distance from a real number to its nearest integer. -/
noncomputable def nearestIntegerDistance (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem nearestIntegerDistance_le (x : ℝ) (p : ℤ) :
    nearestIntegerDistance x ≤ |x - (p : ℝ)| :=
  round_le x p

/-- A subexponential lower bound on nearest-integer distance gives a zero
normalized logarithmic limit. -/
theorem orbit_log_tendsto_zero {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (havoid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ) ^ (-(ε * n)) < nearestIntegerDistance ((b : ℝ) ^ n * x)) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * x)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro n
    have hdist : nearestIntegerDistance ((b : ℝ) ^ n * x) ≤ 1 :=
      (abs_sub_round _).trans (by norm_num)
    exact ha.trans_le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) hdist))
      (mul_nonneg (Nat.cast_nonneg n) hlog.le))
  · intro ε hε
    filter_upwards [havoid ε hε, eventually_gt_atTop (0 : ℕ)] with n hdist hn
    have h := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hb') _) hdist
    rw [Real.log_rpow (zero_lt_one.trans hb')] at h
    apply (div_lt_iff₀ (mul_pos (show (0 : ℝ) < n by exact_mod_cast hn) hlog)).mpr
    linarith only [h]

/-- The normalized logarithm of the distance of the base-b orbit of π
to the nearest integer converges to zero. -/
theorem pi_orbit_log_tendsto_zero (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * Real.pi)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by
  apply orbit_log_tendsto_zero hb
  intro ε hε
  filter_upwards [PiNormality.RestrictedComparison.pi_scaled_orbit_distance (H := 1) hb
    (by decide) hε] with n hn
  simpa only [Nat.cast_one, one_mul, nearestIntegerDistance] using
    hn (round ((b : ℝ) ^ n * Real.pi))

/-- The nearest-integer limsup formula for the restricted irrationality exponent of π. -/
theorem pi_exponent_eq_one_add_orbit_limsup (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi =
      1 + limsup (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * Real.pi)) /
        ((n : ℝ) * Real.log b)) atTop := by
  rw [PiNormality.RestrictedComparison.pi_power_denominator_exponent b hb,
    (pi_orbit_log_tendsto_zero b hb).limsup_eq, add_zero]

/-- At a positive height, taking the nearest numerator converts the approximation
inequality exactly into a threshold on the normalized orbit logarithm. -/
private theorem approximation_iff {x : ℝ} (hx : Irrational x) (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : 0 < n) (v : ℝ) :
    (∃ p : ℤ, |x - (p : ℝ) / (b ^ n : ℕ)| ≤ ((b ^ n : ℕ) : ℝ) ^ (-v)) ↔
    v - 1 ≤ - Real.log (nearestIntegerDistance ((b : ℝ)^n * x)) / ((n : ℝ) * Real.log b) := by
  let q : ℝ := (b:ℝ)^n
  have hb' : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq : 0 < q := pow_pos (zero_lt_one.trans hb') _
  have hscale (p : ℤ) : |q*x - (p:ℝ)| = |x - (p:ℝ)/q| * q := by
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
    congr 1
    field_simp
  have hx' : Irrational (q*x) := by
    have := (irrational_natCast_mul_iff (n:=b^n) (x:=x)).2 ⟨by positivity, hx⟩
    simpa [q] using this
  let y := nearestIntegerDistance (q*x)
  have hy : 0 < y := abs_pos.mpr (sub_ne_zero.mpr (hx'.ne_int _))
  have hd : 0 < (n:ℝ)*Real.log b := mul_pos (by exact_mod_cast hn) (Real.log_pos hb')
  have hp : q ^ (-v) * q = q ^ (1-v) := by
    conv_lhs => rhs; rw [← Real.rpow_one q]
    rw [← Real.rpow_add hq]
    congr 1; ring
  push_cast
  change (∃ p : ℤ, |x - (p:ℝ)/q| ≤ q ^ (-v)) ↔ v-1 ≤ -Real.log y / _
  have hm : (∃ p : ℤ, |x - (p:ℝ)/q| ≤ q ^ (-v)) ↔ y ≤ q^(1-v) := by
    rw [← hp]
    constructor
    · rintro ⟨p,hp'⟩
      exact (nearestIntegerDistance_le _ p).trans <| (hscale p).le.trans <| mul_le_mul_of_nonneg_right hp' hq.le
    · intro h
      exact ⟨round (q*x), (le_of_mul_le_mul_right (by
        rw [← hscale]; exact h) hq)⟩
  rw [hm, ← Real.log_le_log_iff hy (Real.rpow_pos_of_pos hq _), Real.log_rpow hq, le_div_iff₀ hd]
  have hlog : Real.log q = n * Real.log b := Real.log_pow ..
  rw [hlog]
  constructor <;> intro h <;> linarith only [h]

/-- Extended-real critical exponent, including the infinite case. -/
noncomputable def extendedExponent (b : ℕ) (x : ℝ) : EReal :=
  sSup ((fun v : ℝ => (v : EReal)) '' PiNormality.RestrictedExponent.approximationExponents b x)

/-- The nearest-integer formula for every irrational real number, including
those whose restricted irrationality exponent is infinite. -/
theorem extendedExponent_eq_one_add_orbit_limsup {x : ℝ} (hx : Irrational x)
    (b : ℕ) (hb : 2 ≤ b) :
    extendedExponent b x =
    1 + limsup (fun n : ℕ => ((-Real.log (nearestIntegerDistance ((b:ℝ)^n*x)) /
      ((n:ℝ)*Real.log b) : ℝ) : EReal)) atTop := by
  let f (n : ℕ) : ℝ := -Real.log (nearestIntegerDistance ((b:ℝ)^n*x)) / ((n:ℝ)*Real.log b)
  let L := limsup (fun n => (f n : EReal)) atTop
  have ha (v : ℝ) : v ∈ PiNormality.RestrictedExponent.approximationExponents b x ↔
      ∃ᶠ n : ℕ in atTop, ((v-1 : ℝ) : EReal) ≤ (f n : EReal) := by
    apply Filter.frequently_congr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [EReal.coe_le_coe_iff]
    exact approximation_iff hx b hb n hn v
  have hadd (v : ℝ) : (1 : EReal) + ((v-1 : ℝ) : EReal) = (v : EReal) := by
    rw [← EReal.coe_one, ← EReal.coe_add]
    congr 1; ring
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v,hv,rfl⟩
    change (v:EReal) ≤ 1 + L
    rw [← hadd v]
    exact add_le_add (le_refl (1:EReal)) (le_limsup_of_frequently_le ((ha v).mp hv))
  · by_contra! h
    obtain ⟨r,hr₁,hr₂⟩ := EReal.exists_rat_btwn_of_lt h
    have hr : (((r:ℝ)-1 : ℝ) : EReal) < L := by
      by_contra! hn
      have h' := add_le_add (le_refl (1:EReal)) hn
      rw [hadd] at h'
      exact hr₂.not_ge h'
    have hf : ∃ᶠ n : ℕ in atTop, ((((r:ℝ)-1 : ℝ) : EReal) ≤ (f n : EReal)) :=
      (frequently_lt_of_lt_limsup (h := hr)).mono (fun _ h' => h'.le)
    exact hr₁.not_ge (le_sSup ⟨(r:ℝ), (ha _).mpr hf,rfl⟩)

/-- In the bounded case the extended supremum agrees with the real-valued exponent. -/
theorem extendedExponent_eq_real {x : ℝ} {b : ℕ} (hb : 0 < b)
    (hbdd : BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = (PiNormality.RestrictedExponent.exponent b x : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a,ha,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ha)
  · by_contra! h
    obtain ⟨r,h₁,h₂⟩ := EReal.exists_rat_btwn_of_lt h
    have hh : PiNormality.RestrictedExponent.exponent b x ≤ (r:ℝ) := by
      apply csSup_le ⟨1, PiNormality.RestrictedExponent.one_mem hb x⟩
      intro a ha
      apply EReal.coe_le_coe_iff.mp
      exact (show (a:EReal) ≤ extendedExponent b x from le_sSup ⟨a,ha,rfl⟩).trans h₁.le
    exact h₂.not_ge (EReal.coe_le_coe_iff.mpr hh)

/-- An unbounded real approximation spectrum has exponent positive infinity. -/
theorem extendedExponent_eq_top {x : ℝ} {b : ℕ}
    (hbdd : ¬ BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = ⊤ := by
  by_contra h
  obtain ⟨r,h₁,_⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr h)
  apply hbdd
  refine ⟨(r:ℝ), ?_⟩
  intro a ha
  exact EReal.coe_le_coe_iff.mp ((show (a:EReal) ≤ extendedExponent b x from
    le_sSup ⟨a,ha,rfl⟩).trans h₁.le)

end PiPower
