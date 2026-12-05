import ResearchRestrictedComparison
import OAI.NumberTheory.PiExponent.Analysis.DeterminantAnalyticBound
import OAI.NumberTheory.PiExponent.Analysis.TranslationCountLimit
import OAI.NumberTheory.PiExponent.Approximation.MatrixTranslationBounds

/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant collisionConstant_pos)

namespace PiNormality.PaperAnalysis

/-- Finite input to the analytic estimate. The transverse cutoff and the
fraction used to count colliding rows can be arbitrary positive real numbers.
The logarithmic weight lower bound can in particular be the minimum. -/
structure AnalyticData (nu : ℝ) where
  m : ℕ
  K : ℕ
  w0 : ℚ
  v0 : ℚ
  theta : ℚ
  F0 : ℝ
  wstar : ℝ
  A : ℝ
  eta : ℝ
  p : Fin m → ℤ
  q : Fin m → ℕ
  K_pos : 1 ≤ K
  w0_pos : 0 < (w0:ℝ)
  v0_pos : 0 < (v0:ℝ)
  theta_pos : 0 < (theta:ℝ)
  F0_pos : 0 < F0
  wstar_pos : 0 < wstar
  A_pos : 0 < A
  eta_pos : 0 < eta
  q_two_le : ∀ i, 2 ≤ q i
  wstar_lower : ∀ i, wstar ≤ MatrixArithmetic.logWeights q i
  approximations : ∀ i, |Real.pi - (p i:ℝ)/q i| ≤ (q i:ℝ)^(-nu)

namespace AnalyticData

/-- The normalization of the paper takes the least rounded logarithmic weight. -/
noncomputable def ofApproximations {m : ℕ} [NeZero m] {nu : ℝ}
    (K : ℕ) (w0 v0 theta : ℚ) (F A eta : ℝ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hK : 1 ≤ K) (hw : 0 < (w0:ℝ)) (hv : 0 < (v0:ℝ)) (hθ : 0 < (theta:ℝ))
    (hF : 0<F) (hA : 0<A) (hη : 0<eta) (hq : ∀ i, 2≤q i)
    (happrox : ∀ i, |Real.pi - (p i:ℝ)/q i| ≤ (q i:ℝ)^(-nu)) : AnalyticData nu where
  m := m
  K := K
  w0 := w0
  v0 := v0
  theta := theta
  F0 := F
  wstar := MatrixArithmetic.minimumLogWeight q
  A := A
  eta := eta
  p := p
  q := q
  K_pos := hK
  w0_pos := hw
  v0_pos := hv
  theta_pos := hθ
  F0_pos := hF
  wstar_pos := MatrixArithmetic.minimumLogWeight_pos q hq
  A_pos := hA
  eta_pos := hη
  q_two_le := hq
  wstar_lower := MatrixArithmetic.minimumLogWeight_le q
  approximations := happrox

variable {nu : ℝ} (d : AnalyticData nu)

noncomputable def translationError : ℝ :=
  nu/d.F0 + Real.log 2/d.v0 + (Real.log 4 + Real.log (2*(d.K:ℝ)) + nu)/d.wstar

noncomputable def holomorphicError : ℝ :=
  100*(d.K:ℝ)/d.w0 + Real.log 2/d.v0 + Real.log (200*(d.K:ℝ))/d.wstar

noncomputable def analyticError : ℝ := d.translationError + d.holomorphicError

end AnalyticData

abbrev Row {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.theta
    (MatrixArithmetic.logWeights d.q) H

abbrev Column {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights d.q) H

noncomputable def actualMinor {nu : ℝ} (d : AnalyticData nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.theta d.F0 H
    d.p d.q selection

noncomputable def actualMean {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.theta d.q H

noncomputable def actualRowCount {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights d.q)
    ((d.A : ℝ) * H)).card

noncomputable def collisionRate {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  collisionConstant * d.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def fixedWeights {nu : ℝ} (d : AnalyticData nu) : Fin d.m → ℝ :=
  MatrixArithmetic.logWeights d.q

abbrev Transverse {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  ↥(MatrixTranslation.transverseIndices (fixedWeights d) H)

noncomputable def beta {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) : Fin d.m →₀ ℕ :=
  InterpolationMatrix.exponentVector (fun i => r.2.1 i.succ)

abbrev RowChoice {nu : ℝ} (d : AnalyticData nu) (H : ℝ) (r : Row d H) :=
  RowTranslation.RowChoices (MatrixTranslation.transverseIndices (fixedWeights d) H)
    (beta d r) (r.2.1 0)

abbrev ChoiceFamily {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  ∀ r : Row d H, RowChoice d H r

noncomputable def indexWeight {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights d) (fun i => a.1 i)

noncomputable def rowWeight {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights d) (fun i => beta d r i)

noncomputable def choiceScalar {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (r : Row d H) (t : RowChoice d H r) : ℂ :=
  RowTranslation.rowScalar
    (fun i => (r.1.val : ℂ) *
      (MatrixArithmetic.rationalCenters d.p d.q i - logarithmicPeriod))
    (fun i => RowTranslation.tail
      (MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i) (PowerSeries.log ℂ))
    (beta d r) t.1.1 t.2.1 t.2.2

noncomputable def choiceMatrix {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) : Matrix (Row d H) (Row d H) ℂ :=
  fun r c => PowerSeries.coeff (r.2.1 0 - (f r).2.2)
    ((MatrixTranslation.periodMonomial r.1.val logarithmicPeriod
      ((selection c).1 0) (fun i => (selection c).1 i.succ)).coeff (f r).1.1)

theorem fixedWeights_pos {nu : ℝ} (d : AnalyticData nu) (i : Fin d.m) :
    0 < fixedWeights d i := by
  change 0 < MatrixArithmetic.logWeights d.q i
  exact MatrixArithmetic.ceil_log_weight_pos (d.q_two_le i)

theorem fixedWeights_lower {nu : ℝ} (d : AnalyticData nu) (i : Fin d.m) :
    d.wstar ≤ fixedWeights d i := by
  change d.wstar ≤ MatrixArithmetic.logWeights d.q i
  exact d.wstar_lower i

theorem rowOrder_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) :
    (r.2.1 0 : ℝ) ≤ H / (d.v0 : ℝ) := by
  have hr := InterpolationMatrix.row_weight_lt d.v0_pos d.theta_pos (fixedWeights_pos d) r
  have hs : 0 ≤ (∑ i, fixedWeights d i * (r.2.1 i.succ : ℝ)) / (d.theta : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos d i).le (Nat.cast_nonneg _))
      d.theta_pos.le
  apply (le_div_iff₀ d.v0_pos).mpr
  nlinarith

theorem indexWeight_nonneg {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) :
    0 ≤ indexWeight d a := by
  unfold indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos d i).le (Nat.cast_nonneg _)

theorem indexWeight_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) :
    indexWeight d a ≤ H :=
  (MatrixTranslation.mem_transverseIndices (fixedWeights d) H (fixedWeights_pos d) a.1).mp a.2

theorem norm_choiceScalar_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) :
    ‖choiceScalar d r t‖ ≤ Real.exp
      (-nu * (indexWeight d t.1 - rowWeight d r) + H * d.translationError) := by
  have hK : (1 : ℝ) ≤ d.K := by exact_mod_cast d.K_pos
  have hC : 0 ≤ Real.log (2 * (d.K : ℝ)) + nu :=
    add_nonneg (Real.log_nonneg (by linarith)) hnu
  have hk : ((t.2.2 : ℕ) : ℝ) ≤ H / (d.v0 : ℝ) := by
    apply le_trans _ (rowOrder_le d r)
    exact_mod_cast Nat.le_of_lt_succ t.2.2.isLt
  have hT : ∀ i, 1 ≤ MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i :=
    fun i => MatrixTranslationBounds.truncationOrder_pos d.F0_pos d.v0_pos (fixedWeights_pos d i)
  have hTw : ∀ i, d.F0 * fixedWeights d i ≤
      (d.v0 : ℝ) * MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i :=
    fun _ => MatrixTranslationBounds.truncationOrder_budget d.v0_pos
  have heps := MatrixTranslationBounds.actual_error_exp d.p d.q
    r.1.val d.K nu d.K_pos r.1.isLt.le hnu
    (fun i => le_trans (by decide : 1 ≤ 2) (d.q_two_le i))
    (fun i => d.approximations i)
  have hb := MatrixTranslationBounds.norm_rowScalar_exp_weight_difference
    (fun i => (r.1.val : ℂ) *
      (MatrixArithmetic.rationalCenters d.p d.q i - logarithmicPeriod))
    (MatrixArithmetic.truncationOrders d.q d.F0 d.v0)
    (beta d r) t.1.1 t.2.1 t.2.2 (fixedWeights d)
    (Real.log (2 * (d.K : ℝ)) + nu) nu H d.wstar d.v0 d.F0
    hC hnu d.wstar_pos d.v0_pos d.F0_pos (fixedWeights_lower d) (indexWeight_le d t.1)
    hk hT hTw heps
  simpa only [choiceScalar, indexWeight, rowWeight, AnalyticData.translationError, add_assoc]
    using hb

theorem rowWeight_le_indexWeight_of_ne_zero {nu : ℝ} (d : AnalyticData nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) (ht : choiceScalar d r t ≠ 0) :
    rowWeight d r ≤ indexWeight d t.1 := by
  have h := RowTranslation.rowScalar_ne_zero_le _ _ _ _ _ _ ht
  unfold rowWeight indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h i)
    (fixedWeights_pos d i).le

theorem actualRowCount_pos {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    0 < actualRowCount d H :=
  MatrixArithmetic.actual_row_card_pos (lt_of_lt_of_le Nat.zero_lt_one d.K_pos) d.v0_pos d.theta_pos hH
    (fixedWeights_pos d)

theorem sum_rowWeight_eq {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    (∑ r : Row d H, rowWeight d r) = (actualRowCount d H : ℝ) * H * actualMean d H := by
  have hM : (actualRowCount d H : ℝ) ≠ 0 := by exact_mod_cast (actualRowCount_pos d hH).ne'
  unfold actualMean MatrixArithmetic.meanRowWeight
  change (∑ r : Row d H, rowWeight d r) = (actualRowCount d H : ℝ) * H *
    (MatrixArithmetic.rowWeightedSum d.K d.v0 d.theta d.q H /
      ((actualRowCount d H : ℝ) * H))
  rw [mul_div_cancel₀ _ (mul_ne_zero hM hH.ne')]
  unfold MatrixArithmetic.rowWeightedSum rowWeight MatrixTranslationBounds.weight beta fixedWeights
  simp only [InterpolationMatrix.exponentVector_apply, mul_comm]

theorem low_transverse_capacity {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :
    (((Finset.univ : Finset (Transverse d H)).filter
      (fun A => indexWeight d A ≤ (d.A : ℝ) * H)).card : ℝ) ≤ lowIndexCount d H := by
  classical
  let f : {A : Transverse d H // indexWeight d A ≤ (d.A : ℝ) * H} →
      ↥(MatrixTranslation.transverseIndices (fixedWeights d) ((d.A : ℝ) * H)) :=
    fun A => ⟨A.1.1, (MatrixTranslation.mem_transverseIndices _ _ (fixedWeights_pos d) _).mpr A.2⟩
  have hinj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    simpa only [f] using hh
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype] at hh
  have hc : Fintype.card ↥(MatrixTranslation.transverseIndices (fixedWeights d)
      ((d.A : ℝ) * H)) = lowIndexCount d H := by
    simp only [Fintype.card_coe, MatrixTranslation.card_transverseIndices]
    rfl
  rw [hc] at hh
  exact_mod_cast hh

theorem lowIndexCount_pos {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    0 < lowIndexCount d H := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0, ?_⟩
  apply (mem_realWeightedSimplex (fixedWeights_pos d)).mpr
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  exact mul_nonneg d.A_pos.le hH.le

theorem norm_scalar_product_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (f : ChoiceFamily d H) :
    ‖∏ r, choiceScalar d r (f r)‖ ≤ Real.exp
      (-nu * ((∑ r, indexWeight d (f r).1) - (actualRowCount d H : ℝ) * H * actualMean d H) +
        (actualRowCount d H : ℝ) * H * d.translationError) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) (fun r _ => norm_choiceScalar_le d hnu r (f r))).trans
  rw [← Real.exp_sum]
  apply le_of_eq
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowWeight_eq d hH]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, actualRowCount]
  ring_nf

theorem norm_choiceMatrix_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H)
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(choiceMatrix d selection f).det‖ ≤ Real.exp
      (-(Real.log 2 / 4) * (∑ A : Transverse d H,
        (Collision.multiplicity Finset.univ (fun r => (f r).1) A : ℝ) ^ 2) +
        (actualRowCount d H : ℝ) * H *
          (d.holomorphicError + Collision.collisionRemainder (actualRowCount d H) H)) := by
  have horders : ((∑ r : Row d H, (r.2.1 0 - ((f r).2.2 : ℕ)) : ℕ) : ℝ) ≤
      (Fintype.card (Row d H) : ℝ) * H / (d.v0 : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ r : Row d H, H / (d.v0 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact le_trans (by exact_mod_cast Nat.sub_le (r.2.1 0) ((f r).2.2 : ℕ)) (rowOrder_le d r)
      _ = _ := by simp; ring_nf
  have hb := formal_period_collision_bound (fun r => (f r).1) (fun A : Transverse d H => A.1)
    (fun r => r.1.val) (fun r => r.2.1 0 - ((f r).2.2 : ℕ))
    (fun c => (selection c).1 0) (fun c i => (selection c).1 i.succ) (fixedWeights d)
    (lt_of_lt_of_le Nat.zero_lt_one d.K_pos) hH d.w0_pos d.wstar_pos (fixedWeights_lower d)
    (fun r => r.1.isLt)
    (fun c => InterpolationMatrix.column_weight_le d.w0_pos (fixedWeights_pos d) (selection c)) horders
  convert! hb using 1

theorem norm_actual_summand_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
    Real.exp ((actualRowCount d H : ℝ) * H *
      (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
        max (-collisionRate d H)
          (-nu * ((d.A : ℝ) * (1 - d.eta) - actualMean d H)))) := by
  classical
  by_cases hs : (∏ r, choiceScalar d r (f r)) = 0
  · simp [hs, Real.exp_nonneg]
  have hmono : (actualRowCount d H : ℝ) * H * actualMean d H ≤ ∑ r, indexWeight d (f r).1 := by
    rw [← sum_rowWeight_eq d hH]
    apply Finset.sum_le_sum
    intro r _
    apply rowWeight_le_indexWeight_of_ne_zero d r (f r)
    exact Finset.prod_ne_zero_iff.mp hs r (Finset.mem_univ r)
  have hb := DeterminantAnalyticBound.translated_summand_bound
    (fun r => (f r).1) (fun A : Transverse d H => indexWeight d A)
    (∏ r, choiceScalar d r (f r)) (choiceMatrix d selection f).det
    hH d.A_pos.le d.eta_pos.le hnu collisionConstant_pos.le
    (by exact_mod_cast lowIndexCount_pos d hH)
    (indexWeight_nonneg d) hmono (low_transverse_capacity d H)
    (norm_scalar_product_le d hnu hH f) (norm_choiceMatrix_le d hH selection f)
  convert! hb using 1
  congr 1
  unfold AnalyticData.analyticError collisionRate collisionConstant actualRowCount
  ring_nf

theorem actual_minor_expansion {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (selection : Row d H → Column d H) :
    (actualMinor d H selection).det =
      ∑ f : ChoiceFamily d H, (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det := by
  classical
  have hp : ∀ r c : Row d H,
      (MatrixTranslation.periodMonomial r.1.val logarithmicPeriod
        ((selection c).1 0) (fun i => (selection c).1 i.succ)).support ⊆
        MatrixTranslation.transverseIndices (fixedWeights d) H := by
    intro r c
    apply MatrixTranslation.periodMonomial_support_subset _ _ _ _ _ _ (fixedWeights_pos d)
    have hc := InterpolationMatrix.column_weight_le d.w0_pos (fixedWeights_pos d) (selection c)
    have hz : 0 ≤ (d.w0 : ℝ) * ((selection c).1 0 : ℝ) :=
      mul_nonneg d.w0_pos.le (Nat.cast_nonneg _)
    linarith
  have he := MatrixTranslation.det_matrix_translation
    (MatrixArithmetic.rationalCenters d.p d.q)
    (MatrixArithmetic.truncationOrders d.q d.F0 d.v0)
    (fun r : Row d H => r.1.val) (fun r => r.2.1 0) logarithmicPeriod
    (fun r i => r.2.1 i.succ) (fun c => (selection c).1 0)
    (fun c i => (selection c).1 i.succ) (MatrixTranslation.transverseIndices (fixedWeights d) H) hp
  convert! he using 1

theorem card_choiceFamily_le {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :
    Fintype.card (ChoiceFamily d H) ≤ translationTermCount d.m d.v0 H ^ actualRowCount d H := by
  classical
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _r : Row d H, translationTermCount d.m d.v0 H := by
      apply Finset.prod_le_prod
      intro r _
      exact MatrixTranslation.row_term_count (fixedWeights d) H d.v0
        (fun i => by change 1 ≤ (⌈Real.log (d.q i:ℝ)⌉₊:ℝ)
                     exact_mod_cast (show 1 ≤ ⌈Real.log (d.q i : ℝ)⌉₊ from by
                       have h : 0 < ⌈Real.log (d.q i:ℝ)⌉₊ := by
                         exact_mod_cast MatrixArithmetic.ceil_log_weight_pos (d.q_two_le i)
                       omega))
        (beta d r) (r.2.1 0) (rowOrder_le d r)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, actualRowCount]

noncomputable def analyticRemainder {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  Collision.collisionRemainder (actualRowCount d H) H +
    Real.log (translationTermCount d.m d.v0 H : ℝ) / H

theorem actual_minor_analytic_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H)
    (hne : (actualMinor d H selection).det ≠ 0) :
    Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
      d.analyticError + analyticRemainder d H +
        max (-collisionRate d H)
          (-nu * ((d.A : ℝ) * (1 - d.eta) - actualMean d H)) := by
  have hQ : (0 : ℝ) < translationTermCount d.m d.v0 H := by
    unfold translationTermCount
    positivity
  have hc : (Fintype.card (ChoiceFamily d H) : ℝ) ≤
      (translationTermCount d.m d.v0 H : ℝ) ^ actualRowCount d H := by
    exact_mod_cast card_choiceFamily_le d H
  have hb := DeterminantAnalyticBound.log_norm_sum_le
    (fun f : ChoiceFamily d H => (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det)
    (actualMinor d H selection).det (actualRowCount_pos d hH) hH hQ hc
    (actual_minor_expansion d selection) hne (norm_actual_summand_le d hnu hH selection)
  convert! hb using 1
  unfold analyticRemainder
  ring

theorem tendsto_analyticRemainder {nu : ℝ} (d : AnalyticData nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.theta := by exact_mod_cast d.theta_pos
  have hcount := MatrixCounting.tendsto_rowCount_normalized d.K d.v0 d.theta
    d.q hv ht (d.q_two_le)
  have hlead : 0 < (d.K : ℝ) * (d.theta : ℝ) ^ d.m /
      (((d.m + 1).factorial : ℝ) * (d.v0 : ℝ) *
        ∏ i, MatrixArithmetic.logWeights d.q i) := by
    apply div_pos
    · apply mul_pos
      · exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one d.K_pos
      · exact pow_pos d.theta_pos _
    · apply mul_pos
      · exact mul_pos (by positivity) d.v0_pos
      · exact Finset.prod_pos (fun i _ => fixedWeights_pos d i)
  have hr := tendsto_collisionRemainder_of_normalized_pow
    (M := actualRowCount d) hcount hlead
  have hq := tendsto_log_translationTermCount_div d.m d.v0_pos
  convert! hr.add hq using 1
  norm_num

/-- Lemma 2.2. Positive real transverse cutoffs, including irrational
cutoffs, are allowed. Strict and weak simplex inequalities respectively
index the interpolation rows and the transverse multi-indices. -/
theorem simplex_asymptotics {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A : ℝ} (hK : 0 < K) (hv : 0 < v0) (hθ : 0 < theta)
    (hq : ∀ i, 2 ≤ q i) (hA : 0 < A) :
    Tendsto (fun H : ℝ => MatrixCounting.rowCount K v0 theta q H / H^(m+1)) atTop
      (𝓝 ((K:ℝ)*(theta:ℝ)^m / (((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    Tendsto (fun H : ℝ =>
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) / H^m) atTop
      (𝓝 (A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    ∀ H : ℝ, 0<H → 0 ≤ MatrixArithmetic.meanRowWeight K v0 theta q H ∧
      MatrixArithmetic.meanRowWeight K v0 theta q H ≤ (theta:ℝ) := by
  refine ⟨MatrixCounting.tendsto_rowCount_normalized K v0 theta q hv hθ hq, ?_, ?_⟩
  · have ht : Tendsto (fun H : ℝ => A*H) atTop atTop :=
      Tendsto.const_mul_atTop hA tendsto_id
    have h := ((tendsto_card_realWeightedSimplex_rational (MatrixCounting.rationalLogWeights q)
      (MatrixCounting.rationalLogWeights_pos q hq)).comp ht).mul_const (A^m)
    simp only [MatrixCounting.rationalLogWeights_cast] at h
    have he : 1 / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i) * A^m =
        A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i) := by ring
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall (fun H => by
      simp only [Function.comp_apply,mul_pow]
      field_simp)
  · intro H hH
    exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
      MatrixArithmetic.meanRowWeight_le_theta q hq hK
        (by exact_mod_cast hv) (by exact_mod_cast hθ) hH⟩

/-- The limiting ratio of low-weight labels to rows used when choosing the
dimension. It also applies to arbitrary positive cutoffs and weights before
specializing the volume relation. -/
theorem tendsto_label_ratio {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A w0 : ℝ} (hK : 0<K) (hv : 0<v0) (hθ : 0<theta)
    (hq : ∀ i, 2≤q i) (hA : 0<A) (hw : 0<w0) :
    Tendsto (fun H : ℝ => (K:ℝ)*(1+(⌊H/w0⌋₊:ℝ))*
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) /
      MatrixCounting.rowCount K v0 theta q H) atTop
      (𝓝 (((m:ℝ)+1)*(v0:ℝ)*A^m/(w0*(theta:ℝ)^m))) := by
  obtain ⟨hM,hN,_⟩ := simplex_asymptotics K v0 theta q hK hv hθ hq hA
  have hfloor := tendsto_natFloor_affine_div (inv_pos.mpr hw) 0
  have hfrac : Tendsto (fun H : ℝ => (1+(⌊H/w0⌋₊:ℝ))/H) atTop (𝓝 w0⁻¹) := by
    have hh := (tendsto_inv_atTop_zero (𝕜:=ℝ)).add hfloor
    simpa only [zero_add,add_zero,add_div,one_div,div_eq_mul_inv,mul_comm w0⁻¹,add_mul,one_mul] using hh
  have hP : 0 < ∏ i, MatrixArithmetic.logWeights q i :=
    Finset.prod_pos (fun i _ => MatrixArithmetic.ceil_log_weight_pos (hq i))
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hvR : 0 < (v0:ℝ) := by exact_mod_cast hv
  have hθR : 0 < (theta:ℝ) := by exact_mod_cast hθ
  have hden : 0 < (K:ℝ)*(theta:ℝ)^m /
      (((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i) := by positivity
  have h := ((hfrac.const_mul (K:ℝ)).mul hN).div hM hden.ne'
  have hc : (K:ℝ)*w0⁻¹*(A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i)) /
      ((K:ℝ)*(theta:ℝ)^m/(((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i)) =
      ((m:ℝ)+1)*(v0:ℝ)*A^m/(w0*(theta:ℝ)^m) := by
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [hKR.ne',hP.ne',hθR.ne',hw.ne',hvR.ne',Nat.factorial_ne_zero]
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  simp only [Pi.div_apply,pow_succ]
  field_simp [hH.ne']


/-- The two height limits in the dimension-selection stage. The volume
normalization and horizontal weight are stated explicitly. -/
theorem dimension_ratio_limits {m : ℕ} (K : ℕ) (v0 theta A B : ℚ) (q : Fin m → ℕ)
    (eta w0 : ℝ) (hK : 0<K) (hv : 0<v0) (hθ : 0<theta) (hA : 0<A) (hB : 0<B)
    (hq : ∀ i, 2≤q i) (hW : w0=((B:ℝ)^m)⁻¹)
    (hV : (v0:ℝ)=2*(K:ℝ)*(theta:ℝ)^m*w0) :
    Tendsto (fun H : ℝ => eta^2 * MatrixCounting.rowCount K v0 theta q H /
      (H * MatrixCounting.lowIndexCount A q H)) atTop
      (𝓝 (eta^2/(2*((m:ℝ)+1))*((B:ℝ)/A)^m)) ∧
    Tendsto (fun H : ℝ => (K:ℝ)*(1+(⌊H/w0⌋₊:ℝ))*MatrixCounting.lowIndexCount A q H /
      MatrixCounting.rowCount K v0 theta q H) atTop (𝓝 (2*((m:ℝ)+1)*K*(A:ℝ)^m)) := by
  have hAR : 0 < (A:ℝ) := by exact_mod_cast hA
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hθR : 0 < (theta:ℝ) := by exact_mod_cast hθ
  have hw : 0 < w0 := hW ▸ inv_pos.mpr (pow_pos hBR _)
  constructor
  · have h := MatrixCounting.tendsto_collisionRatio K v0 theta A q hv hθ hA hq 1 eta
    simp only [one_mul] at h
    convert h using 2
    rw [hV,hW,div_pow]
    field_simp [hKR.ne',hθR.ne',hAR.ne',hBR.ne']
  · have h := tendsto_label_ratio K v0 theta q hK hv hθ hq hAR hw
    unfold MatrixCounting.lowIndexCount
    convert h using 2
    rw [hV]
    field_simp [hw.ne',hθR.ne']


/-- Proposition 2.3. The same remainder works for every choice of columns.
All scale and cutoff parameters may be chosen before imposing any
interpolation, collision margin or arithmetic parameter conditions. -/
theorem analytic_upper_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0≤nu) :
    ∃ remainder : ℝ → ℝ, Tendsto remainder atTop (𝓝 0) ∧
      ∀ H : ℝ, 0<H → ∀ selection : Row d H → Column d H,
      (actualMinor d H selection).det ≠ 0 →
      Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H:ℝ)*H) ≤
        (nu/d.F0 + 2*Real.log 2/d.v0 + 100*(d.K:ℝ)/d.w0 +
          (Real.log 4 + Real.log (2*(d.K:ℝ)) + nu + Real.log (200*(d.K:ℝ)))/d.wstar) +
        remainder H + max (-(Real.log 2/4*d.eta^2*(actualRowCount d H:ℝ)/
          (H*(lowIndexCount d H:ℝ)))) (-nu*(d.A*(1-d.eta)-actualMean d H)) := by
  refine ⟨analyticRemainder d, tendsto_analyticRemainder d, ?_⟩
  intro H hH sel hdet
  have h := actual_minor_analytic_bound d hnu hH sel hdet
  convert h using 1
  unfold AnalyticData.analyticError AnalyticData.translationError AnalyticData.holomorphicError
    collisionRate collisionConstant
  ring

/-- A parameter record usable by the dimension-selection and weight-selection
lemmas can have a rational collision fraction. -/
theorem parameters_with_rational_fraction (nu : ℝ) (hnu : 1<nu) :
    ∃ P : Parameters (nu+1), ∃ eta : ℚ, P.eta = (eta:ℝ) := by
  obtain ⟨P⟩ := exists_parameters (nu+1) (by linarith)
  obtain ⟨eta, heta, hη⟩ := exists_rat_btwn P.eta_pos
  have hsmall := mul_pos (by linarith : 0<nu+1) (mul_pos P.A_pos (sub_pos.mpr hη))
  have hg : 0 < (nu+1)*((P.A:ℝ)*(1-(eta:ℝ))-P.theta)-(1-(P.theta:ℝ)) := by
    nlinarith only [P.gap_pos,hsmall]
  exact ⟨{P with eta := eta, eta_pos := heta, eta_lt_one := hη.trans P.eta_lt_one,
                  gap_pos := hg}, eta, rfl⟩

/-- Lemma 4.1. All five parameters, including the positive fraction eta,
can be chosen rational. -/
theorem exists_rational_parameters_with_gap (nu : ℝ) (hnu : 1<nu) :
    ∃ theta A B C eta : ℚ,
      0<(theta:ℝ) ∧ (theta:ℝ)<A ∧ (A:ℝ)<B ∧ (B:ℝ)<1 ∧
      (A:ℝ)^2<theta ∧ (B:ℝ) < min (1/(C:ℝ)) ((C:ℝ)*theta) ∧
      1<(A:ℝ)/theta ∧ (A:ℝ)/theta<C ∧ (C:ℝ)*theta<1 ∧
      0<(eta:ℝ) ∧ (eta:ℝ)<1 ∧
      0<nu*((A:ℝ)*(1-(eta:ℝ))-(theta:ℝ))-(1-(A:ℝ)*(1-(eta:ℝ))) := by
  obtain ⟨P,eta,hη⟩ := parameters_with_rational_fraction nu hnu
  have hAθ := P.A_lt_B.trans P.B_lt_C_theta
  have hAC : (P.C:ℝ)*P.A<1 :=
    (mul_lt_mul_of_pos_left P.A_lt_B P.C_pos).trans P.CB_lt_one
  have hAsq : (P.A:ℝ)^2 < P.theta := calc
    (P.A:ℝ)^2 < (P.A:ℝ)*((P.C:ℝ)*P.theta) := by
      simpa [pow_two] using mul_lt_mul_of_pos_left hAθ P.A_pos
    _ = ((P.C:ℝ)*P.A)*P.theta := by ring
    _ < P.theta := by simpa using mul_lt_mul_of_pos_right hAC P.theta_pos
  refine ⟨P.theta,P.A,P.B,P.C,eta,P.theta_pos,P.theta_lt_A,P.A_lt_B,P.B_lt_one,
    hAsq,lt_min P.B_lt_inv_C P.B_lt_C_theta, (one_lt_div P.theta_pos).mpr P.theta_lt_A,
    (div_lt_iff₀ P.theta_pos).mpr hAθ,P.C_theta_lt_one,hη ▸ P.eta_pos,hη ▸ P.eta_lt_one,?_⟩
  rw [← hη]
  exact RestrictedParameters.shifted_gap P


end PiNormality.PaperAnalysis
