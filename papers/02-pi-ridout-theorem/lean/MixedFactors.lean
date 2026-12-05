import ResearchClearedMinor
import Mathlib.RingTheory.Coprime.Lemmas

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows

namespace PiNormality.Ridout

theorem general_entry_expansion {m : ℕ} (q : Fin m → ℕ) (hq0 : ∀ i, 0 < q i)
    (p : Fin m → ℤ) (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      ((∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i)) *
      entry (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ))
        (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((∏ i, (q i : ℂ) ^ (a i - β i)) * clearedScalar T e β s a l) *
        vectorCoordinate p j a l h α := by
  classical
  have hq (i : Fin m) : (q i : ℂ) ≠ 0 := by exact_mod_cast (hq0 i).ne'
  rw [mul_assoc, scale_entry _ _ _ hq]
  have hcenter (i : Fin m) : (q i : ℂ) *
      (2 * Complex.I * (p i : ℂ) / (q i : ℂ)) =
      2 * Complex.I * (p i : ℂ) := by field_simp [hq i]
  simp_rw [hcenter]
  rw [entry_expansion _ _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_labels s L (fun l k =>
    ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, (q i : ℂ) ^ (a i - β i)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k) *
        ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ))) a α))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold clearedScalar vectorCoordinate
    split
    · ring
    · simp
  · intro l k hl
    simp [Nat.choose_eq_zero_of_lt (show h < l by omega)]



theorem mixed_selectedMinor_expansion {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((∏ i, (q i : ℂ) ^ (a i - ρ.2.1 i.succ)) *
        clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l) *
        vectorCoordinate p ρ.1.val a l ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have he := general_entry_expansion q (fun i => by have := hq i; omega) p (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ)
    (fun i => (selection σ).1 i.succ) ρ.1.val (ρ.2.1 0) ((selection σ).1 0)
    ⌊H / w0⌋₊ (column_horizontal_degree hw0 hw (selection σ))
    (labels (logWeights q) H) (labels_column hw0 hw (selection σ))
  rw [← he]
  have hcenters : rationalCenters p q = (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ)) := by
    funext i
    rfl
  simp only [denominator, rowScale, columnScale, selectedMinor, truncatedLogMatrix,
    matrix, Matrix.submatrix_apply, id_eq, Complex.ofReal_prod, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_inv, hcenters]
  ring


open PiNormality.ClearedMinor

theorem split_cofactor {m : ℕ} (b : ℕ) (n q r : Fin m → ℕ) (hqr : ∀ i, q i = b ^ n i * r i)
    (T e β : Fin m → ℕ) (s : ℕ) (a : Fin m →₀ ℕ) (l : ℕ) :
    (∏ i, (q i : ℂ)^(a i-β i)) * clearedScalar T e β s a l =
    (b:ℂ)^(cost n a-cost n β) *
      ((∏ i, (r i : ℂ)^(a i-β i)) * clearedScalar T e β s a l) := by
  simp only [hqr, Nat.cast_mul, Nat.cast_pow, mul_pow, Finset.prod_mul_distrib, clearedScalar]
  split
  · linear_combination (∏ i, (Nat.lcmUpto (T i - 1) : ℂ)^e i) *
      (∏ i, (r i : ℂ)^(a i-β i)) *
      (∏ i, truncatedLog (T i)^(a i-β i)).coeff (s-l) * extract_base b n β a
  · simp

theorem factor_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (n q r : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i * r i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  let cC (ρ : I) (t : J) : ℂ :=
    if t.1 = ρ.1 then (∏ i, (r i : ℂ) ^ (t.2.1.1 i - ρ.2.1 i.succ)) * clearedScalar (truncationOrders q F v0)
      (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ) (ρ.2.1 0)
      t.2.1.1 t.2.2.val else 0
  let vC (t : J) (σ : I) : ℂ := vectorCoordinate p t.1.val t.2.1.1 t.2.2.val
    ((selection σ).1 0) (fun i => (selection σ).1 i.succ)
  have hc (ρ : I) (t : J) : cC ρ t ∈ GaussianInt.toComplex.range := by
    dsimp [cC]
    split
    · apply GaussianInt.toComplex.range.mul_mem
      · apply GaussianInt.toComplex.range.prod_mem
        intro i hi
        exact GaussianInt.toComplex.range.pow_mem (by exact ⟨(r i : GaussianInt), by simp⟩) _
      · apply clearedScalar_integral
        intro i
        exact (Nat.sub_le _ _).trans (label_degree hw t.2.1.2 i)
    · exact GaussianInt.toComplex.range.zero_mem
  have hv (t : J) (σ : I) : vC t σ ∈ GaussianInt.toComplex.range :=
    vectorCoordinate_integral _ _ _ _ _ _
  let c (ρ : I) (t : J) : GaussianInt := (hc ρ t).choose
  let v (t : J) (σ : I) : GaussianInt := (hv t σ).choose
  let B : Matrix I I GaussianInt :=
    fun ρ => ∑ t : J, ((b : GaussianInt) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) : GaussianInt.toComplex (c ρ t) = cC ρ t :=
    (hc ρ t).choose_spec
  have hve (t : J) (σ : I) : GaussianInt.toComplex (v t σ) = vC t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : GaussianInt.toComplex (B ρ σ) =
      clearedMatrix (F := F) p q selection ρ σ := by
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve]
    rw [clearedMatrix, mixed_selectedMinor_expansion p q hq hw0 selection]
    rw [← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [cC, vC, rowOffset, labelCost]
    split
    · rename_i ht
      rw [ht, split_cofactor b n q r hqn]
    · simp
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

noncomputable def extracted {m K : ℕ} {w0 v0 θ H : ℝ} (q : Fin m → ℕ)
    (n : ℕ → Fin m → ℕ) (threshold : ℕ → ℕ)
    (bad : Finset (Label K (logWeights q) w0 H)) (l : ℕ) : ℕ :=
  (Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * threshold l -
    ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset (n l) ρ

/-- One simultaneous product of prime powers divides the actual cleared OAI
minor. Each prime is allowed its own exponent weights and threshold. -/
theorem prime_set_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (hn : ∀ l ∈ S, ∀ i, l^(n l i) ∣ q i) (threshold : ℕ → ℕ)
    (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ l ∈ S, ∀ t ∉ bad, threshold l ≤ labelCost (n l) t) :
    ∃ a : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      (∏ l ∈ S, (l:ℂ) ^ extracted (v0:=v0) (θ:=θ) q n threshold bad l) * (a:ℂ) := by
  classical
  let E := extracted (v0:=v0) (θ:=θ) q n threshold bad
  obtain ⟨z,hz⟩ := factor_det_exists (F:=F) p 1 (fun _ => 0) q q
    (fun i => by simp) hq hw0 selection 0 bad (fun _ _ => Nat.zero_le _)
  simp only [one_pow, one_mul, Nat.cast_one] at hz
  have hdiv (l : ℕ) (hl : l ∈ S) : (l:GaussianInt)^(E l) ∣ z := by
    let r (i : Fin m) := q i / l^(n l i)
    have hr (i : Fin m) : q i = l^(n l i) * r i := (Nat.mul_div_cancel' (hn l hl i)).symm
    obtain ⟨t,ht⟩ := factor_det_exists (F:=F) p l (n l) q r hr hq hw0
      selection (threshold l) bad (hbad l hl)
    refine ⟨t, GaussianInt.toComplex_injective ?_⟩
    simp only [map_mul, map_pow, map_natCast]
    exact hz.symm.trans ht
  have hpair : (S : Set ℕ).Pairwise (fun l k => IsCoprime ((l:GaussianInt)^(E l)) ((k:GaussianInt)^(E k))) := by
    intro l hl k hk hne
    have hZ := (Nat.coprime_primes (hS l hl) (hS k hk)).mpr hne
    apply IsCoprime.pow
    simpa only [map_natCast] using IsCoprime.map hZ.isCoprime (Int.castRingHom GaussianInt)
  obtain ⟨a,ha⟩ := Finset.prod_dvd_of_coprime hpair hdiv
  refine ⟨a, hz.trans ?_⟩
  rw [ha, map_mul, map_prod]
  simp only [map_pow, map_natCast, E]

/-- Transfer a Gaussian integer divisor of the cleared determinant to its logarithmic height. -/
theorem factor_selectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (E : ℕ → ℕ)
    (hfactor : ∃ z : GaussianInt, (clearedMatrix (F:=F) p q selection).det =
      (∏ l ∈ S, (l:ℂ) ^ E l) * (z:ℂ))
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (∑ l ∈ S, (E l : ℝ)*Real.log l)
      - (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H)
      + rowCost K v0 θ q H - columnCost q selection ≤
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
  obtain ⟨z,hz⟩ := hfactor
  change B.det = (∏ l ∈ S, (l:ℂ)^(E l)) * (z:ℂ) at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero,map_zero,mul_zero] at hz
    exact hB hz
  have hnorm := Arithmetic.gaussian_norm_one_le z hzn
  have hpos (l : ℕ) (hl : l ∈ S) : 0 < (l:ℝ) := by exact_mod_cast (hS l hl).pos
  have hprod : 0 < ∏ l ∈ S, (l:ℝ)^(E l) := Finset.prod_pos (fun l hl => pow_pos (hpos l hl) _)
  have heq : Real.log ‖B.det‖ = (∑ l ∈ S, (E l : ℝ)*Real.log l) + Real.log ‖(z:ℂ)‖ := by
    rw [hz, norm_mul, norm_prod]
    simp only [norm_pow, Complex.norm_natCast]
    rw [Real.log_mul hprod.ne' (zero_lt_one.trans_le hnorm).ne', Real.log_prod (fun i hi => (pow_pos (hpos i hi) _).ne')]
    simp only [Real.log_pow]
  have hz0 := Real.log_nonneg hnorm
  rw [hlogEq] at heq
  change (∑ l ∈ S, (E l : ℝ)*Real.log l) - (M:ℝ)*Real.log D + _ - _ ≤ Real.log ‖V.det‖
  linarith

/-- Logarithmic lower bound on the actual, unscaled selected determinant. -/
theorem prime_set_selectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (hn : ∀ l ∈ S, ∀ i, l^(n l i) ∣ q i) (threshold : ℕ → ℕ)
    (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ l ∈ S, ∀ t ∉ bad, threshold l ≤ labelCost (n l) t)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (∑ l ∈ S, (extracted (v0:=v0) (θ:=θ) q n threshold bad l : ℝ)*Real.log l)
      - (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H)
      + rowCost K v0 θ q H - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  exact factor_selectedMinor_log_lower p q hq selection S hS _
    (prime_set_det_exists (F:=F) p q hq hw0 selection S hS n hn threshold bad hbad) hdet

theorem cost_log {m : ℕ} (n a : Fin m → ℕ) (l : ℕ) :
    (cost n a : ℝ) * Real.log l = ∑ i, ((n i : ℝ)*Real.log l)*(a i : ℝ) := by
  simp only [cost,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

noncomputable def betaMass {m : ℕ} (K : ℕ) (v0 θ H : ℝ) (w : Fin m → ℝ) : ℝ :=
  ∑ ρ : Row K v0 θ w H, ∑ i : Fin m, w i * (ρ.2.1 i.succ : ℝ)

theorem tag_threshold {m K : ℕ} {w0 H U : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (l : ℕ) (hl : 2 ≤ l) (n : Fin m → ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hn : ∀ i, u*w i ≤ (n i : ℝ)*Real.log l)
    (t : Label K w w0 H) (ht : t ∉ cheap K w w0 H U) :
    ⌈(u*U)/Real.log l⌉₊ ≤ labelCost n t := by
  classical
  let a := t.2.1.1
  have hgt : U < ∑ i, w i*(a i : ℝ) := lt_of_not_ge (fun h => ht
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_labels w hw U a).mpr h⟩))
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1<l)))).mpr
  change _ ≤ (cost n a : ℝ)*_
  rw [cost_log]
  apply (mul_le_mul_of_nonneg_left hgt.le hu).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg (a i)))

theorem row_valuation_upper {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ}
    (l : ℕ) (n : Fin m → ℕ) (u : ℝ) (hn : ∀ i, (n i : ℝ)*Real.log l ≤ u*w i) :
    (∑ ρ : Row K v0 θ w H, (rowOffset n ρ : ℝ)) * Real.log l ≤
      u * betaMass K v0 θ H w := by
  rw [Finset.sum_mul, betaMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  rw [rowOffset, cost_log, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg (ρ.2.1 i.succ)))

theorem extraction_log_lower_of_capacity {m K : ℕ} {v0 θ H U : ℝ} (q : Fin m → ℕ)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (lo hi : ℕ → ℝ) (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l * logWeights q i)
    (A : ℕ) (capacity : ℕ → ℕ) (hA : ∀ l ∈ S, A ≤ capacity l) :
    (A:ℝ)*U*(∑ l ∈ S, lo l) - betaMass K v0 θ H (logWeights q)*(∑ l ∈ S, hi l) ≤
      ∑ l ∈ S, ((capacity l * ⌈lo l*U/Real.log l⌉₊ -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset (n l) ρ : ℕ):ℝ)*Real.log l := by
  let I := Row K v0 θ (logWeights q) H
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro l hl
  let T := ⌈lo l*U/Real.log l⌉₊
  let F := ∑ ρ : I, rowOffset (n l) ρ
  have he : (A:ℝ)*T - F ≤ ((A*T-F:ℕ):ℝ) := by
    rw [← Nat.cast_mul]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show A*T ≤ (A*T-F)+F by omega)
  have hlog : 0 < Real.log (l:ℝ) := Real.log_pos (by exact_mod_cast (hS l hl).one_lt)
  have hceil : lo l * U ≤ (T:ℝ) * Real.log l := (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have hT := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg A)
  have hF := row_valuation_upper (K:=K) (v0:=v0) (θ:=θ) (H:=H) l (n l) (hi l) (hhi l hl)
  have hF' : (F:ℝ)*Real.log l ≤ hi l*betaMass K v0 θ H (logWeights q) := by
    simpa [F,I,Nat.cast_sum] using hF
  have he' := mul_le_mul_of_nonneg_right he hlog.le
  have hmono : A*T-F ≤ capacity l*T-F := Nat.sub_le_sub_right (Nat.mul_le_mul_right T (hA l hl)) F
  have hmonoR := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hmono) hlog.le
  change (A:ℝ)*U*lo l - _ ≤ ((capacity l*T-F:ℕ):ℝ)*Real.log l
  linarith

theorem extraction_log_lower {m K : ℕ} {w0 v0 θ H U : ℝ} (q : Fin m → ℕ)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (lo hi : ℕ → ℝ) (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l * logWeights q i)
    (bad : Finset (Label K (logWeights q) w0 H)) :
    ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card : ℕ) : ℝ)*U*(∑ l ∈ S, lo l)
      - betaMass K v0 θ H (logWeights q)*(∑ l ∈ S, hi l) ≤
      ∑ l ∈ S, (extracted (v0:=v0) (θ:=θ) q n (fun k => ⌈lo k * U/Real.log k⌉₊) bad l : ℝ)*Real.log l := by
  exact extraction_log_lower_of_capacity (U:=U) q S hS n lo hi hhi _ _ (fun _ _ => le_rfl)

/-- Concrete mixed-prime arithmetic lower bound. The weights lo,hi control the
prime portions of each of the actual denominators, relative to its log weight. -/
theorem mixed_selectedMinor_lower {m K : ℕ} {w0 v0 θ F H U : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (n : ℕ → Fin m → ℕ)
    (hn : ∀ l ∈ S, ∀ i, l^(n l i) ∣ q i) (lo hi : ℕ → ℝ)
    (hlo0 : ∀ l ∈ S, 0 ≤ lo l)
    (hlo : ∀ l ∈ S, ∀ i, lo l * logWeights q i ≤ (n l i : ℝ)*Real.log l)
    (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l * logWeights q i)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    ((Fintype.card (Row K v0 θ (logWeights q) H) -
       (cheap K (logWeights q) w0 H U).card : ℕ) : ℝ)*U*(∑ l ∈ S, lo l)
      - betaMass K v0 θ H (logWeights q)*(∑ l ∈ S, hi l)
      - (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
          Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H)
      + rowCost K v0 θ q H - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  let bad := cheap K (logWeights q) w0 H U
  let X (l : ℕ) := ⌈lo l * U / Real.log l⌉₊
  have hw (i : Fin m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hX (l : ℕ) (hl : l ∈ S) (t : Label K (logWeights q) w0 H) (ht : t ∉ bad) :
      X l ≤ labelCost (n l) t := tag_threshold hw l (hS l hl).two_le (n l) (hlo0 l hl) (hlo l hl) t ht
  have hdet' := prime_set_selectedMinor_log_lower p q hq hw0 selection S hS n hn X bad hX hdet
  have hlower := extraction_log_lower (v0:=v0) (θ:=θ) (U:=U) q S hS n lo hi hhi bad
  dsimp only [X,bad] at hdet' hlower
  linarith only [hdet',hlower]

end PiNormality.Ridout
