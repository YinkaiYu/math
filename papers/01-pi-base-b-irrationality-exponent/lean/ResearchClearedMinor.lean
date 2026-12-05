import ResearchClearedRows
import ResearchDeterminant

open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section

abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)

theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [ite_true, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_attach (labels w H) (fun a => ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l)
  · intro i _ hij
    simp [hij]
  · simp

/-- Scaled matrix whose entries are the Gaussian integers in the OAI proof. -/
def clearedMatrix {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ)

def labelCost {m K : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (t : Label K w w0 H) : ℕ := cost n t.2.1.1

def rowOffset {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (ρ : Row K v0 θ w H) : ℕ := cost n (fun i => ρ.2.1 i.succ)

/-- Integer scalar attached to a paper row and label, before embedding into the Gaussian integers. -/
def labelScalar {m K : ℕ} {w0 v0 θ F H : ℝ} (q : Fin m → ℕ)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H) : ℂ :=
  if t.1 = ρ.1 then clearedScalar (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ) (ρ.2.1 0)
    t.2.1.1 t.2.2.val else 0

/-- Gaussian-integer vector indexed by selected columns. -/
def labelVector {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (p : Fin m → ℤ)
    (selection : Row K v0 θ w H → Column w0 w H) (t : Label K w w0 H)
    (σ : Row K v0 θ w H) : ℂ :=
  vectorCoordinate p t.1.val t.2.1.1 t.2.2.val
    ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

/-- Row decomposition with the manuscript's denominator, integer scalar
coefficients, and Gaussian-integer fixed vectors. -/
theorem selectedMinor_row_decomposition {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      labelScalar (F := F) q ρ t ∈ (Int.castRingHom ℂ).range) ∧
    (∀ t σ, labelVector p selection t σ ∈ GaussianInt.toComplex.range) ∧
    (∀ ρ σ, clearedMatrix (F := F) p q selection ρ σ =
      ∑ t, ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) * labelScalar (F := F) q ρ t) *
        labelVector p selection t σ) := by
  refine ⟨?_, fun t σ => vectorCoordinate_integral _ _ _ _ _ _, ?_⟩
  · intro ρ t
    unfold labelScalar
    split
    · apply clearedScalar_integer
      intro i
      exact (Nat.sub_le _ _).trans (label_degree (fun i => ceil_log_weight_pos (hq i)) t.2.1.2 i)
    · exact (Int.castRingHom ℂ).range.zero_mem
  · intro ρ σ
    rw [clearedMatrix, selectedMinor_expansion p b hb n q hqn hq hw0 selection]
    rw [← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [labelScalar, labelVector, rowOffset, labelCost]
    split
    · rename_i ht
      rw [ht]
    · simp

/-- The determinant of the actual cleared minor is an explicit multiple of a power
of b in the Gaussian integers. The exceptional tag count controls the exponent. -/
theorem cleared_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  obtain ⟨hc, hv, hrows⟩ := selectedMinor_row_decomposition (F := F) p b hb n q hqn hq hw0 selection
  let c (ρ : I) (t : J) : GaussianInt := ((hc ρ t).choose : ℤ)
  let v (t : J) (σ : I) : GaussianInt := (hv t σ).choose
  let B : Matrix I I GaussianInt :=
    fun ρ => ∑ t : J, ((b : GaussianInt) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) : GaussianInt.toComplex (c ρ t) = labelScalar (F := F) q ρ t := by
    simpa [c] using (hc ρ t).choose_spec
  have hve (t : J) (σ : I) : GaussianInt.toComplex (v t σ) = labelVector p selection t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : GaussianInt.toComplex (B ρ σ) =
      clearedMatrix (F := F) p q selection ρ σ := by
    simpa only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve] using (hrows ρ σ).symm
  have hmatrix : B.map GaussianInt.toComplex = clearedMatrix (F := F) p q selection :=
    Matrix.ext he
  obtain ⟨z, hz⟩ := PiOrbit.Determinant.capacity_dvd_det (b : GaussianInt) A
    (labelCost n : J → ℕ) (rowOffset n : I → ℕ) c v bad hbad
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change (GaussianInt.toComplex.mapMatrix B).det = _
  rw [← RingHom.map_det]
  change B.det = _ at hz
  rw [hz, map_mul, map_pow, map_natCast]


/-- Logarithmic size of the determinant after scaling rows and columns. -/
theorem scale_log {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (r c : I → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0) :
    Real.log ‖Matrix.det (fun i j => (r i : ℂ) * ((c j : ℂ) * A i j))‖ =
      (∑ i, Real.log (r i)) + (∑ i, Real.log (c i)) + Real.log ‖A.det‖ := by
  classical
  rw [Arithmetic.det_row_column_scale, norm_mul, norm_mul, norm_prod, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hc _)]
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  rw [Real.log_mul (mul_pos hrp hcp).ne' (norm_ne_zero_iff.mpr hA),
    Real.log_mul hrp.ne' hcp.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hc i).ne')]

theorem rowOffset_log {m K : ℕ} {v0 θ H : ℝ} (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) :
    (∑ ρ : Row K v0 θ (logWeights q) H, (rowOffset n ρ : ℝ)) * Real.log b =
      rowCost K v0 θ q H := by
  unfold rowCost rowOffset cost
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro i _
  rw [hqn, Nat.cast_pow, Real.log_pow]
  ring

/-- The row cost cancels against the real logarithm of the extracted denominator powers. -/
theorem selectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A : ℕ) : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H) - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  let J := Row K v0 θ (logWeights q) H
  let M := Fintype.card J
  let B := clearedMatrix (F := F) p q selection
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let R (ρ : J) := rowScale q (fun i => ρ.2.1 i.succ)
  let C (σ : J) := columnScale q (fun i => (selection σ).1 i.succ)
  let V := selectedMinor K w0 v0 θ F H p q selection
  have hqp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hD : 0 < D := denominator_pos _ _ _
  have hR (i : J) : 0 < R i := rowScale_pos hqp _
  have hC (i : J) : 0 < C i := columnScale_pos hqp _
  have hform : B = fun i j => ((D * R i : ℝ) : ℂ) * ((C j : ℂ) * V i j) := by
    ext i j
    dsimp only [B, clearedMatrix, D, R, C, V]
    rw [Complex.ofReal_mul]
  have hB : B.det ≠ 0 := by
    rw [hform, Arithmetic.det_row_column_scale]
    apply mul_ne_zero _ hdet
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (mul_pos hD (hR i)).ne'
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hC i).ne'
  have hlogEq : Real.log ‖B.det‖ =
      (M : ℝ) * Real.log D - rowCost K v0 θ q H + columnCost q selection +
        Real.log ‖V.det‖ := by
    rw [hform, scale_log V _ _ (fun i => mul_pos hD (hR i)) hC hdet]
    simp_rw [Real.log_mul hD.ne' (hR _).ne']
    simp only [R, C, log_rowScale hqp, log_columnScale hqp, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib,
      rowCost, columnCost, M, J]
    ring
  let U := (M - bad.card) * A
  let W := ∑ ρ : J, rowOffset n ρ
  obtain ⟨z, hz⟩ := cleared_det_exists (F := F) p b (by omega) n q hqn hq hw0 selection A bad hbad
  change B.det = (b : ℂ) ^ (U - W) * (z : ℂ) at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, mul_zero] at hz
    exact hB hz
  have hbp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hnormz : (0 : ℝ) < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one
    (Arithmetic.gaussian_norm_one_le z hzn)
  have hpow : ((U - W : ℕ) : ℝ) * Real.log b ≤ Real.log ‖B.det‖ := by
    rw [hz, norm_mul, norm_pow, Complex.norm_natCast, Real.log_mul
      (pow_pos hbp _).ne' hnormz.ne', Real.log_pow]
    have hh := Real.log_nonneg (Arithmetic.gaussian_norm_one_le z hzn)
    linarith
  have hNat : (U : ℝ) - (W : ℝ) ≤ ((U - W : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : U ≤ (U - W) + W)
  have hwc : (W : ℝ) * Real.log b = rowCost K v0 θ q H := by
    simpa only [W, Nat.cast_sum] using rowOffset_log (K := K) (v0 := v0) (θ := θ) (H := H) b n q hqn
  have hReal := mul_le_mul_of_nonneg_right hNat (Real.log_nonneg hb1)
  rw [hlogEq] at hpow
  change (U : ℝ) * _ - (M : ℝ) * _ - _ ≤ _
  linarith


/-- A tag is cheap when its multi-index lies in the smaller simplex. -/
def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) : Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w U)

/-- Every cheap tag injects into the product of the smaller simplex and the
two finite horizontal coordinates. -/
theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) :
    (cheap K w w0 H U).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(cheap K w w0 H U)) : Fin K × ↥(labels w U) × Fin (⌊H / w0⌋₊ + 1) :=
    (t.1.1, ⟨t.1.2.1.1, (Finset.mem_filter.mp t.2).2⟩, t.1.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨⟨j,⟨a,ha⟩,l⟩,hx⟩ ⟨⟨j',⟨a',ha'⟩,l'⟩,hy⟩ hh
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, labels_card, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Threshold in powers of the common base for noncheap tags. -/
theorem cheap_cost {m K : ℕ} {w0 H U wmin : ℝ} (b : ℕ) (hb : 2 ≤ b)
    (n q : Fin m → ℕ) (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (t : Label K (logWeights q) w0 H) (ht : t ∉ cheap K (logWeights q) w0 H U) :
    ⌈(U - H / wmin) / Real.log b⌉₊ ≤ labelCost n t := by
  classical
  let w := logWeights q
  let a := t.2.1.1
  have hw : ∀ i, 0 < w i := fun i => ceil_log_weight_pos (hq i)
  have hhi : ¬ a ∈ labels w U := fun ha => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hgt := lt_of_not_ge (fun hh => hhi ((mem_labels w hw U a).mpr hh))
  have hinc := (mem_labels w hw H a).mp t.2.1.2
  have hn (i : Fin m) : Real.log (q i) = n i * Real.log b := by
    rw [hqn, Nat.cast_pow, Real.log_pow]
  have hcost : (∑ i, (a i : ℝ) * Real.log (q i)) = (labelCost n t : ℝ) * Real.log b := by
    simp only [labelCost, cost, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn]
    dsimp only [a]
    ring
  have hweight := Arithmetic.row_log_cost_lower Finset.univ a q wmin H hmin
    (fun i _ => hwm i) (by simpa [w, logWeights, mul_comm] using hinc)
  have hweight' : (∑ i, w i * (a i : ℝ)) - H / wmin ≤ (labelCost n t : ℝ) * Real.log b := by
    rw [← hcost]
    simpa only [w, logWeights, mul_comm] using hweight
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))).mpr
  linarith

/-- Strengthened arithmetic inequality in the same normalization as the paper.
The single count hypothesis is independent of the selected minor. -/
theorem selectedMinor_normalized_lower_exact {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (TaylorDenominator.logConstant * F * m / v0 + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  let I := Row K v0 θ (logWeights q) H
  let R := Fintype.card I
  let B := cheap K (logWeights q) w0 H (A * H)
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let X := ⌈(A * H - H / wmin) / Real.log (b : ℝ)⌉₊
  let E := TaylorDenominator.logConstant * F * m / v0
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hR : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hB : (B.card : ℝ) ≤ η * R := (by exact_mod_cast cheap_card K (logWeights q) w0 H (A * H) :
    (B.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ)).trans hcount
  have he := selectedMinor_log_lower (F := F) p b hb n q hqn hq hw0 selection X B
    (fun t ht => cheap_cost b hb n q hqn hq hmin hwm t ht) hdet
  have hD : Real.log D ≤ H * E := by
    simpa [D, denominator, truncationOrders, E] using
      TaylorDenominator.log_product_le Finset.univ (logWeights q) F v0 H hF hv0 hH.le (fun i _ => hw i)
  have hC := selected_column_log_cost_le q hq hw0 selection
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hX : A * H - H / wmin ≤ (X : ℝ) * Real.log b :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have hkeep : ((R - B.card : ℕ) : ℝ) ≥ (1 - η) * R := by
    have hdiff : (R : ℝ) - B.card ≤ ((R - B.card : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - B.card) + B.card)
    linarith
  have hkeep' : ((R - B.card : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le _ _
  have hLX := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (R - B.card) : (0 : ℝ) ≤ _)
  have hAX := mul_le_mul_of_nonneg_right hkeep (mul_nonneg hA hH.le)
  have hMX := mul_le_mul_of_nonneg_right hkeep' (div_nonneg hH.le hmin.le)
  have hDX := mul_le_mul_of_nonneg_left hD hR.le
  change (((R - B.card) * X : ℕ) : ℝ) * Real.log b - (R : ℝ) * Real.log D -
    columnCost q selection ≤ _ at he
  rw [Nat.cast_mul] at he
  apply (le_div_iff₀ (mul_pos hR hH)).mpr
  change (-1 + (1 - η) * A - (E + 1 / wmin)) * ((R : ℝ) * H) ≤ _
  change columnCost q selection ≤ (R : ℝ) * H at hC
  ring_nf at he hLX hAX hMX hDX hC ⊢
  linarith only [he, hLX, hAX, hMX, hDX, hC]

/-- The looser error used by the aggregate parameter bounds. -/
theorem selectedMinor_normalized_lower {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  have h := selectedMinor_normalized_lower_exact p b hb n q hqn hq hw0 hK hv0 hθ hH
    hF hA hmin hwm hcount selection hdet
  have hconst : TaylorDenominator.logConstant ≤ Arithmetic.lcmConstant := by
    unfold TaylorDenominator.logConstant Arithmetic.lcmConstant
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at *
    linarith
  have hmain := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hF) (Nat.cast_nonneg m)) hv0.le
  have hsum : 0 ≤ Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i :=
    mul_nonneg Arithmetic.lcmConstant_pos.le (Finset.sum_nonneg (fun i _ =>
      div_nonneg zero_le_one (le_trans hmin.le (hwm i))))
  linarith only [h, hmain, hsum]

end
end PiNormality.ClearedMinor

