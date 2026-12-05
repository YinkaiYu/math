import ResearchPaperAnalysis

/-! The finite analytic estimate applied to the parameter record used in
the proof of the power-denominator theorem. -/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedParameters PiNormality.RestrictedComparison

namespace PiNormality.RestrictedAnalysis

variable {b : ℕ}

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

noncomputable def fixedWeights {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℝ :=
  PiNormality.PaperAnalysis.fixedWeights (asAnalyticData d)

abbrev Transverse {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  PiNormality.PaperAnalysis.Transverse (asAnalyticData d) H

noncomputable def beta {nu : ℝ} (d : FixedData b nu) {H : ℝ} (r : Row d H) : Fin d.m →₀ ℕ :=
  PiNormality.PaperAnalysis.beta (asAnalyticData d) r

abbrev RowChoice {nu : ℝ} (d : FixedData b nu) (H : ℝ) (r : Row d H) :=
  PiNormality.PaperAnalysis.RowChoice (asAnalyticData d) H r

abbrev ChoiceFamily {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  PiNormality.PaperAnalysis.ChoiceFamily (asAnalyticData d) H

noncomputable def indexWeight {nu : ℝ} (d : FixedData b nu) {H : ℝ} (a : Transverse d H) : ℝ :=
  PiNormality.PaperAnalysis.indexWeight (asAnalyticData d) a

noncomputable def rowWeight {nu : ℝ} (d : FixedData b nu) {H : ℝ} (r : Row d H) : ℝ :=
  PiNormality.PaperAnalysis.rowWeight (asAnalyticData d) r

noncomputable def choiceScalar {nu : ℝ} (d : FixedData b nu) {H : ℝ}
    (r : Row d H) (t : RowChoice d H r) : ℂ :=
  PiNormality.PaperAnalysis.choiceScalar (asAnalyticData d) r t

noncomputable def choiceMatrix {nu : ℝ} (d : FixedData b nu) {H : ℝ}
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) : Matrix (Row d H) (Row d H) ℂ :=
  PiNormality.PaperAnalysis.choiceMatrix (asAnalyticData d) selection f

theorem fixedWeights_pos {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    0 < fixedWeights d i :=
  PiNormality.PaperAnalysis.fixedWeights_pos (asAnalyticData d) i

theorem fixedWeights_lower {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    d.wstar ≤ fixedWeights d i :=
  PiNormality.PaperAnalysis.fixedWeights_lower (asAnalyticData d) i

theorem rowOrder_le {nu : ℝ} (d : FixedData b nu) {H : ℝ} (r : Row d H) :
    (r.2.1 0 : ℝ) ≤ H / (d.v0 : ℝ) :=
  PiNormality.PaperAnalysis.rowOrder_le (asAnalyticData d) r

theorem indexWeight_nonneg {nu : ℝ} (d : FixedData b nu) {H : ℝ} (a : Transverse d H) :
    0 ≤ indexWeight d a :=
  PiNormality.PaperAnalysis.indexWeight_nonneg (asAnalyticData d) a

theorem indexWeight_le {nu : ℝ} (d : FixedData b nu) {H : ℝ} (a : Transverse d H) :
    indexWeight d a ≤ H :=
  PiNormality.PaperAnalysis.indexWeight_le (asAnalyticData d) a

theorem norm_choiceScalar_le {nu : ℝ} (d : FixedData b nu) (hnu : 0 ≤ nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) :
    ‖choiceScalar d r t‖ ≤ Real.exp
      (-nu * (indexWeight d t.1 - rowWeight d r) + H * d.translationError) :=
  PiNormality.PaperAnalysis.norm_choiceScalar_le (asAnalyticData d) hnu r t

theorem rowWeight_le_indexWeight_of_ne_zero {nu : ℝ} (d : FixedData b nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) (ht : choiceScalar d r t ≠ 0) :
    rowWeight d r ≤ indexWeight d t.1 :=
  PiNormality.PaperAnalysis.rowWeight_le_indexWeight_of_ne_zero (asAnalyticData d) r t ht

theorem actualRowCount_pos {nu : ℝ} (d : FixedData b nu) {H : ℝ} (hH : 0 < H) :
    0 < actualRowCount d H :=
  PiNormality.PaperAnalysis.actualRowCount_pos (asAnalyticData d) hH

theorem sum_rowWeight_eq {nu : ℝ} (d : FixedData b nu) {H : ℝ} (hH : 0 < H) :
    (∑ r : Row d H, rowWeight d r) = (actualRowCount d H : ℝ) * H * actualMean d H :=
  PiNormality.PaperAnalysis.sum_rowWeight_eq (asAnalyticData d) hH

theorem low_transverse_capacity {nu : ℝ} (d : FixedData b nu) (H : ℝ) :
    (((Finset.univ : Finset (Transverse d H)).filter
      (fun A => indexWeight d A ≤ (d.base.A : ℝ) * H)).card : ℝ) ≤ lowIndexCount d H :=
  PiNormality.PaperAnalysis.low_transverse_capacity (asAnalyticData d) H

theorem lowIndexCount_pos {nu : ℝ} (d : FixedData b nu) {H : ℝ} (hH : 0 < H) :
    0 < lowIndexCount d H :=
  PiNormality.PaperAnalysis.lowIndexCount_pos (asAnalyticData d) hH

theorem norm_scalar_product_le {nu : ℝ} (d : FixedData b nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (f : ChoiceFamily d H) :
    ‖∏ r, choiceScalar d r (f r)‖ ≤ Real.exp
      (-nu * ((∑ r, indexWeight d (f r).1) - (actualRowCount d H : ℝ) * H * actualMean d H) +
        (actualRowCount d H : ℝ) * H * d.translationError) :=
  PiNormality.PaperAnalysis.norm_scalar_product_le (asAnalyticData d) hnu hH f

theorem norm_choiceMatrix_le {nu : ℝ} (d : FixedData b nu) {H : ℝ} (hH : 0 < H)
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(choiceMatrix d selection f).det‖ ≤ Real.exp
      (-(Real.log 2 / 4) * (∑ A : Transverse d H,
        (Collision.multiplicity Finset.univ (fun r => (f r).1) A : ℝ) ^ 2) +
        (actualRowCount d H : ℝ) * H *
          (d.holomorphicError + Collision.collisionRemainder (actualRowCount d H) H)) :=
  PiNormality.PaperAnalysis.norm_choiceMatrix_le (asAnalyticData d) hH selection f

theorem norm_actual_summand_le {nu : ℝ} (d : FixedData b nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
    Real.exp ((actualRowCount d H : ℝ) * H *
      (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
        max (-collisionRate d H)
          (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H)))) :=
  PiNormality.PaperAnalysis.norm_actual_summand_le (asAnalyticData d) hnu hH selection f

theorem actual_minor_expansion {nu : ℝ} (d : FixedData b nu) {H : ℝ}
    (selection : Row d H → Column d H) :
    (actualMinor d H selection).det =
      ∑ f : ChoiceFamily d H, (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det :=
  PiNormality.PaperAnalysis.actual_minor_expansion (asAnalyticData d) selection

theorem card_choiceFamily_le {nu : ℝ} (d : FixedData b nu) (H : ℝ) :
    Fintype.card (ChoiceFamily d H) ≤ translationTermCount d.m d.v0 H ^ actualRowCount d H :=
  PiNormality.PaperAnalysis.card_choiceFamily_le (asAnalyticData d) H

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

theorem analyticAggregate (b : ℕ) : AnalyticAggregateStatement b := by
  intro nu hnu d
  refine ⟨analyticRemainder d, tendsto_analyticRemainder d, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  intro selection hne
  exact actual_minor_analytic_bound d (by linarith) hH selection hne

end PiNormality.RestrictedAnalysis
