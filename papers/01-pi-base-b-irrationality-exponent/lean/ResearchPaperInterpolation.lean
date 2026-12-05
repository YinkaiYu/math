import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixGeometry

open Filter OAI OAI.PiExponent
open scoped BigOperators

namespace PiNormality.PaperInterpolation

noncomputable section

/-- The space of prescribed packets is indexed by monomials of weight strictly below
the height. The source allows monomials of weight at most the height. -/
private def CoefficientInterpolation {m K : ℕ} (W V : Fin (m + 1) → ℚ) (sourceHeight : ℝ)
    (jetHeight : ℚ) (c : Fin K → Fin m → ℂ) : Prop :=
  Function.Surjective (fun P : {P : PiExponentApprox.FramePolynomial m //
      WeightedSliceDegree.SupportBound (fun i => (W i : ℝ)) sourceHeight P} =>
    fun j => JetGeometry.rationalCoefficientPacket V jetHeight (FormalLogJet.formalJet (c j) P.val))

/-- Surjectivity onto the series quotients by the ideals of monomials of weight
at least H, with the nonnegativity needed to define these ideals included. -/
def Interpolates {m K : ℕ} (W V : Fin (m + 1) → ℚ) (H : ℕ)
    (c : Fin K → Fin m → ℂ) : Prop :=
  ∃ hV : ∀ i, 0 ≤ V i, Function.Surjective
    (fun P : {P : PiExponentApprox.FramePolynomial m //
      WeightedSliceDegree.SupportBound (fun i => (W i : ℝ)) H P} =>
      fun j => Ideal.Quotient.mk (JetGeometry.rationalWeightedIdeal V hV H)
        (FormalLogJet.formalJet (c j) P.val))

private theorem quotient_of_coefficients {m K : ℕ} {W V : Fin (m + 1) → ℚ} {H : ℕ}
    {c : Fin K → Fin m → ℂ} (hV : ∀ i, 0 ≤ V i) (h : CoefficientInterpolation W V H H c) :
    Interpolates W V H c := by
  classical
  refine ⟨hV, ?_⟩
  intro y
  choose f hf using fun j => Ideal.Quotient.mk_surjective (y j)
  obtain ⟨P, hP⟩ := h (fun j => JetGeometry.rationalCoefficientPacket V H (f j))
  refine ⟨P, funext fun j => ?_⟩
  rw [← hf j]
  apply Ideal.Quotient.eq.mpr
  intro a ha
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun hP j) ⟨a, ha⟩

/-- A common height step determined by the two weight vectors. -/
def heightMultiple {k : ℕ} (W V : Fin k → ℚ) : ℕ := by
  classical
  exact if h : (∀ i, 0 < W i) ∧ (∀ i, 0 < V i) then
    (WeightedGeometryScale.chooseScale W V h.1 h.2).radius else 1

private theorem heightMultiple_pos {k : ℕ} (W V : Fin k → ℚ) :
    0 < heightMultiple W V := by
  classical
  unfold heightMultiple
  split
  · exact WeightedGeometryScale.Scale.radius_pos _
  · decide

private theorem at_divisible_heights (d : InterpolationDatum) :
    ∀ᶠ H : ℕ in atTop, heightMultiple d.curveDegreeWeights d.curveJetWeights ∣ H →
      Interpolates d.curveDegreeWeights d.curveJetWeights H d.curveCenters := by
  classical
  let R := (AdmissibleBlowupGeometry.scale d).radius
  have hR : heightMultiple d.curveDegreeWeights d.curveJetWeights = R := by
    have hp := And.intro d.curveDegreeWeights_pos d.curveJetWeights_pos
    unfold heightMultiple
    rw [dite_eq_left hp]
    rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (AdmissibleMatrixInterpolation.eventual_packets d)
  refine eventually_atTop.mpr ⟨R * N, ?_⟩
  intro H hH hdiv
  rw [hR] at hdiv
  obtain ⟨n, rfl⟩ := hdiv
  have hn : N ≤ n := Nat.le_of_mul_le_mul_left hH (AdmissibleBlowupGeometry.scale d).radius_pos
  rw [Nat.mul_comm R n]
  apply quotient_of_coefficients (fun i => (d.curveJetWeights_pos i).le)
  simp only [Nat.cast_mul]
  exact hN n hn

private def fibreWeight {m : ℕ} (w : Fin m → ℚ) (j : ℕ) : ℚ :=
  if h : j < m then w ⟨j, h⟩ else 1

private def weightSequence {m : ℕ} (w : Fin m → ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => fibreWeight w j

/-- The product of the fibre weights with indices strictly before `i`. -/
def previousProduct {m : ℕ} (w : Fin m → ℚ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.range i.val, (fibreWeight w j : ℝ)

/-- The threshold at coordinate i is unaffected by choices at i and beyond. -/
theorem previousProduct_congr {m : ℕ} {w w' : Fin m → ℚ} (i : Fin m)
    (h : ∀ j, j < i → w j = w' j) : previousProduct w i = previousProduct w' i := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji := Finset.mem_range.mp hj
  have hjm := hji.trans i.isLt
  simpa only [fibreWeight, dite_eq_left hjm] using
    congrArg (fun z : ℚ => (z : ℝ)) (h ⟨j, hjm⟩ hji)

private theorem normalized_one_le {m : ℕ} {w : Fin m → ℚ} {D : ℝ}
    (hw : ∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) :
    ∀ j, 1 ≤ (weightSequence w j : ℝ) := by
  intro j
  cases j with
  | zero => simp [weightSequence]
  | succ j =>
    by_cases hj : j < m
    · simpa only [weightSequence, fibreWeight, dite_eq_left hj] using
        (le_max_left 1 (D * previousProduct w ⟨j, hj⟩)).trans (hw ⟨j, hj⟩).le
    · simp [weightSequence, fibreWeight, hj]

private theorem growth_of_successive {m : ℕ} {w : Fin m → ℚ} {D : ℝ}
    (hw : ∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) :
    PiExponentApprox.SeparatedWeightGrowth m D (fun j => (weightSequence w j : ℝ)) := by
  intro i hi him
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hj : j < m := by omega
  have h := (le_max_right 1 (D * previousProduct w ⟨j, hj⟩)).trans_lt (hw ⟨j, hj⟩)
  simpa only [Finset.prod_range_succ', weightSequence, Rat.cast_one, mul_one, previousProduct,
    fibreWeight, dite_eq_left hj] using h

/-- Separated-weight interpolation on the logarithmic curve. The constant and successive
lower thresholds precede the choice of centres. The height step depends only on W and V. -/
theorem separated_weight_interpolation (m K : ℕ) (hm : 1 ≤ m) (_hK : 1 ≤ K)
    (w₀ v₀ θ : ℚ) (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hcentres : (K : ℚ) * θ ^ m < 1)
    (hvolume : (K : ℚ) * (w₀ / v₀) * θ ^ m < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Fin m → ℚ,
      (∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) →
      let W := Fin.cases w₀ w
      let V := Fin.cases v₀ (fun i => w i / θ)
      0 < heightMultiple W V ∧ ∀ c : Fin K → Fin m → ℂ,
        (∀ i, Function.Injective (fun j => c j i)) →
        ∀ᶠ H : ℕ in atTop, heightMultiple W V ∣ H → Interpolates W V H c := by
  obtain ⟨σ, hσ, hσv, hσc, hσθ⟩ := exists_small_rational_sigma m
    ((K : ℝ) * ((w₀ : ℝ) / v₀) * (θ : ℝ) ^ m) ((K : ℝ) * (θ : ℝ) ^ m) θ
    (by exact_mod_cast hvolume) (by exact_mod_cast hcentres) (by exact_mod_cast hθ₁)
  let D := PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m σ) w₀ v₀ θ
  refine ⟨D, PiExponentApprox.weightSeparationFactor_pos _ _ _ _ _
    (interpolationSeparationConstant_pos _ _ hσ), ?_⟩
  intro w hw
  refine ⟨heightMultiple_pos _ _, ?_⟩
  intro c hc
  let d : InterpolationDatum := {
    m := m, K := K, m_pos := hm, w0 := w₀, v0 := v₀, theta := θ, sigma := σ
    w0_pos := by exact_mod_cast hw₀
    v0_pos := by exact_mod_cast hv₀
    theta_pos := by exact_mod_cast hθ
    sigma_pos := hσ
    rationalWeight := weightSequence w
    x := fun j => (weightSequence w j : ℝ)
    cast_rationalWeight := fun _ => rfl
    x_zero := by simp [weightSequence]
    x_one_le := normalized_one_le hw
    weight_growth := growth_of_successive hw
    sigma_volume := hσv, sigma_centers := hσc, sigma_theta := hσθ
    curveCenters := c, curveCenters_injective := hc }
  have hW : d.curveDegreeWeights = Fin.cases w₀ w := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [InterpolationDatum.curveDegreeWeights, d, weightSequence, fibreWeight]
  have hV : d.curveJetWeights = Fin.cases v₀ (fun i => w i / θ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [InterpolationDatum.curveJetWeights, d, weightSequence, fibreWeight]
  simpa only [hW, hV] using at_divisible_heights d

end
end PiNormality.PaperInterpolation
