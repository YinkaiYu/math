import MixedParameters
import ResearchPaperAnalysis

/-! Specialization of the public determinant analysis to general rational approximants.
The interpolation geometry and the analytic upper bound do not use local divisibility. -/

open Filter OAI OAI.PiExponent PiNormality.MixedParameters
open scoped Topology
namespace PiNormality.MixedComparison

noncomputable abbrev collisionConstant := PiNormality.RestrictedComparison.collisionConstant

abbrev FixedData (b : Profile) (nu : ℝ) := Data b nu Arithmetic.lcmConstant collisionConstant

noncomputable def finiteNumerators {b : Profile} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℤ :=
  fun i => d.p i.val

noncomputable def finiteDenominators {b : Profile} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℕ :=
  fun i => d.q i.val

theorem finiteDenominators_two_le {b : Profile} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    2 ≤ finiteDenominators d i := (d.approximations i.val).1

theorem logWeights_eq {b : Profile} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    MatrixArithmetic.logWeights (finiteDenominators d) i = d.x (i.val + 1) :=
  (d.x_log i.val).symm

abbrev Row {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H

abbrev Column {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights (finiteDenominators d)) H

noncomputable def actualMatrix {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :
    Matrix (Row d H) (Column d H) ℂ :=
  InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)

noncomputable def actualMinor {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) (finiteDenominators d) selection

noncomputable def actualMean {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta (finiteDenominators d) H

noncomputable def actualRowCount {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights (finiteDenominators d))
    ((d.base.A : ℝ) * H)).card

noncomputable def collisionRate {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  collisionConstant * d.base.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def collisionLimit {b : Profile} {nu : ℝ} (d : FixedData b nu) : ℝ :=
  collisionConstant *
    (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m))

theorem actualMean_bounds {b : Profile} {nu : ℝ} (d : FixedData b nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean d H ∧ actualMean d H ≤ (d.base.theta : ℝ) := by
  exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta (finiteDenominators d)
      (finiteDenominators_two_le d) (Nat.zero_lt_of_lt d.K_pos)
      d.v0_pos d.base.theta_pos hH⟩

theorem tendsto_collisionRate {b : Profile} {nu : ℝ} (d : FixedData b nu) :
    Tendsto (collisionRate d) atTop (𝓝 (collisionLimit d)) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.base.theta := by exact_mod_cast d.base.theta_pos
  have hA : 0 < d.base.A := by exact_mod_cast d.base.A_pos
  have hh := MatrixCounting.tendsto_collisionRatio d.K d.v0 d.base.theta d.base.A
    (finiteDenominators d) hv ht hA (finiteDenominators_two_le d)
    collisionConstant d.base.eta
  have he : collisionConstant * d.base.eta ^ 2 * (d.K : ℝ) *
      (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m) =
        collisionLimit d := by
    unfold collisionLimit
    ring
  rw [he] at hh
  exact hh


variable {b : Profile}

noncomputable def asAnalyticData {nu : ℝ} (d : FixedData b nu) : PiNormality.PaperAnalysis.AnalyticData nu where
  m := d.m
  K := d.K
  w0 := d.w0
  v0 := d.v0
  theta := d.base.theta
  F0 := d.F0
  wstar := d.wstar
  A := d.base.A
  eta := d.base.eta
  p := finiteNumerators d
  q := finiteDenominators d
  K_pos := d.K_pos
  w0_pos := d.w0_pos
  v0_pos := d.v0_pos
  theta_pos := d.base.theta_pos
  F0_pos := d.F0_pos
  wstar_pos := d.wstar_pos
  A_pos := d.base.A_pos
  eta_pos := d.base.eta_pos
  q_two_le := finiteDenominators_two_le d
  wstar_lower := fun i => (logWeights_eq d i).symm ▸ d.wstar_lower i
  approximations := fun i => (d.approximations i.val).2.2

noncomputable def analyticRemainder {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  PiNormality.PaperAnalysis.analyticRemainder (asAnalyticData d) H

theorem actual_minor_analytic_bound {nu : ℝ} (d : FixedData b nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H)
    (hne : (actualMinor d H selection).det ≠ 0) :
    Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
      d.analyticError + analyticRemainder d H +
        max (-collisionRate d H)
          (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H)) :=
  PiNormality.PaperAnalysis.actual_minor_analytic_bound (asAnalyticData d) hnu hH selection hne

theorem tendsto_analyticRemainder {nu : ℝ} (d : FixedData b nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) :=
  PiNormality.PaperAnalysis.tendsto_analyticRemainder (asAnalyticData d)


end PiNormality.MixedComparison
