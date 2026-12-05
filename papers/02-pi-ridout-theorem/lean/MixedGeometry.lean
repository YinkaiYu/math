import MixedComparison
import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixGeometry

/-! The surjective rational-center matrix for an arbitrary profile. The geometric
input is the public eventual packet-surjectivity theorem for InterpolationDatum. -/

open OAI OAI.PiExponent Filter
noncomputable section
open scoped BigOperators
namespace PiNormality.MixedParameters.Data

variable {b : Profile} {nu Lambda C : ℝ} (d : PiNormality.MixedParameters.Data b nu Lambda C)

def curveCenters : Fin d.K → Fin d.m → ℂ :=
  fun j i => (j.val : ℂ) *
    MatrixArithmetic.rationalCenters (fun i : Fin d.m => d.p i.val)
      (fun i : Fin d.m => d.q i.val) i

theorem curveCenters_injective (i : Fin d.m) :
    Function.Injective (fun j => d.curveCenters j i) := by
  have hp : (d.p i.val : ℂ) ≠ 0 := by exact_mod_cast (d.approximations i.val).2.1
  have hq : (d.q i.val : ℂ) ≠ 0 := by
    exact_mod_cast (show d.q i.val ≠ 0 by have := (d.approximations i.val).1; omega)
  have hr : MatrixArithmetic.rationalCenters (fun i : Fin d.m => d.p i.val)
      (fun i : Fin d.m => d.q i.val) i ≠ 0 := by
    unfold MatrixArithmetic.rationalCenters
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp) hq
  intro j l h
  dsimp only [curveCenters] at h
  have he := (mul_right_cancel₀ hr h : (j.val : ℂ) = (l.val : ℂ))
  apply Fin.ext
  exact_mod_cast he

/-- Geometry underlying the chosen tuple of rational approximations to π. -/
def interpolationDatum : InterpolationDatum where
  m := d.m
  K := d.K
  m_pos := d.m_pos
  w0 := d.w0
  v0 := d.v0
  theta := d.base.theta
  sigma := d.sigma
  w0_pos := d.w0_pos
  v0_pos := d.v0_pos
  theta_pos := d.base.theta_pos
  sigma_pos := d.sigma_pos
  rationalWeight := d.rationalWeight
  x := d.x
  cast_rationalWeight := d.cast_rationalWeight
  x_zero := d.x_zero
  x_one_le := d.x_one_le
  weight_growth := d.weight_growth
  sigma_volume := d.sigma_volume
  sigma_centers := d.sigma_centers
  sigma_theta := d.sigma_theta
  curveCenters := d.curveCenters
  curveCenters_injective := d.curveCenters_injective

end PiNormality.MixedParameters.Data

open PiNormality.MixedParameters
open OAI.PiExponent.AdmissibleBlowupGeometry
open OAI.PiExponent.AdmissibleMatrixInterpolation

namespace PiNormality.MixedComparison

variable {b : Profile} {ν : ℝ} (d : FixedData b ν)

theorem degreeWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.interpolationDatum.curveDegreeWeights i : ℝ) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [InterpolationDatum.curveDegreeWeights_succ,
      PiNormality.MixedParameters.Data.interpolationDatum, d.cast_rationalWeight,
      InterpolationMatrix.columnWeights, Fin.cases_succ,
      logWeights_eq]

theorem jetWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.interpolationDatum.curveJetWeights i : ℝ) =
      InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [InterpolationDatum.curveJetWeights_succ, Rat.cast_div,
      PiNormality.MixedParameters.Data.interpolationDatum, d.cast_rationalWeight,
      InterpolationMatrix.rowWeights, Fin.cases_succ,
      logWeights_eq]

theorem actual_truncation_weight_bound (i : Fin d.m) :
    d.interpolationDatum.curveJetWeights i.succ ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℚ) *
        d.interpolationDatum.curveJetWeights 0 := by
  have hw : 0 < MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact zero_lt_one.trans_le (d.x_one_le _)
  have hF : 1 / (d.base.theta : ℝ) < d.F0 :=
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) d.base.theta_pos).trans d.F0_large
  have hceil := Nat.le_ceil
    (d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i / (d.v0 : ℝ))
  have hbound : MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.v0 : ℝ) := by
    calc
      _ = (1 / (d.base.theta : ℝ)) *
          MatrixArithmetic.logWeights (finiteDenominators d) i := by ring
      _ ≤ d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i :=
        mul_le_mul_of_nonneg_right hF.le hw.le
      _ ≤ _ := (div_le_iff₀ d.v0_pos).mp hceil
  have hcast : (d.interpolationDatum.curveJetWeights i.succ : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.interpolationDatum.curveJetWeights 0 : ℝ) := by
    change ((d.rationalWeight (i.val + 1) / d.base.theta : ℚ) : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) * (d.v0 : ℝ)
    simpa only [Rat.cast_div, d.cast_rationalWeight, logWeights_eq] using hbound
  exact_mod_cast hcast

theorem matrix_degree_of_supportBound (H : ℝ) (P : PiExponentApprox.FramePolynomial d.m)
    (hP : WeightedSliceDegree.SupportBound (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) H P) :
    PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d))) H P := by
  intro a ha
  have h := hP a ha
  have hw : (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) :=
    funext (degreeWeights_eq_matrix d)
  rw [hw] at h
  change Finsupp.weight (σ := Fin (d.m+1))
    (InterpolationMatrix.columnWeights d.w0 (MatrixArithmetic.logWeights (finiteDenominators d))) a ≤ H at h
  rw [Finsupp.weight_eq_sum] at h
  simpa only [PiExponentApprox.monomialWeight, nsmul_eq_mul] using h

theorem actualMatrix_surjective_of_formalPackets {α : Type*} (H : ℚ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.interpolationDatum.curveJetWeights H
        (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (actualMatrix d (H : ℝ)).mulVecLin := by
  apply FormalMatrixBridge.truncatedLogMatrix_surjective_of_formalLog_packets
    d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    d.w0_pos (fun i => ?_) d.interpolationDatum.curveJetWeights d.interpolationDatum.curveJetWeights_pos
    (jetWeights_eq_matrix d)
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)
    (actual_truncation_weight_bound d) P
    (fun a => matrix_degree_of_supportBound d _ _ (hdegree a)) hpacket
  rw [logWeights_eq]
  exact zero_lt_one.trans_le (d.x_one_le _)

theorem actualMatrix_surjective_of_packetMap (n : ℕ)
    (hpacket : Function.Surjective (packetMap d.interpolationDatum n)) :
    Function.Surjective (actualMatrix d ((n : ℝ) * (scale d.interpolationDatum).radius)).mulVecLin := by
  have h := actualMatrix_surjective_of_formalPackets d
    ((n : ℚ) * (scale d.interpolationDatum).radius) (fun P : WeightedPolynomials d.interpolationDatum n => P.val)
    (fun P => by simpa only [Rat.cast_mul, Rat.cast_natCast] using P.property) hpacket
  have hc : (((n : ℚ) * (scale d.interpolationDatum).radius : ℚ) : ℝ) =
      (n : ℝ) * (scale d.interpolationDatum).radius := by push_cast; rfl
  exact hc ▸ h

theorem cofinal_actualMatrix_of_eventual_packets
    (hpacket : ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d.interpolationDatum n))
    (L : ℝ) : ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpacket
  let n := max N (Nat.ceil (L / ((scale d.interpolationDatum).radius : ℝ)))
  have hR : (0 : ℝ) < (scale d.interpolationDatum).radius := by exact_mod_cast (scale d.interpolationDatum).radius_pos
  have hL : L ≤ (n : ℝ) * (scale d.interpolationDatum).radius := by
    apply (div_le_iff₀ hR).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N
      (Nat.ceil (L / ((scale d.interpolationDatum).radius : ℝ)))))
  exact ⟨(n : ℝ) * (scale d.interpolationDatum).radius, hL,
    actualMatrix_surjective_of_packetMap d n (hN n (le_max_left _ _))⟩

theorem cofinal_full_rank (L : ℝ) :
    ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin :=
  cofinal_actualMatrix_of_eventual_packets d
    (OAI.PiExponent.AdmissibleMatrixInterpolation.eventual_packets d.interpolationDatum) L

end PiNormality.MixedComparison
end
