import MixedFactors
import ResearchCheapTags

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows PiNormality.ClearedMinor

namespace PiNormality.Ridout

/-- After expansion in the rational centers, the common vector is independent
of j. Its labels are only (s,γ). -/
theorem center_entry_expansion {m : ℕ} (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ)
    (j s h : ℕ) (β α : Fin m → ℕ) (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r G j s β h α = ∑ γ ∈ S,
      (∏ i, ((γ i).choose (β i):ℂ) * ((j:ℂ)*r i)^(γ i-β i)) *
      entry r G 0 s γ h α := by
  classical
  let P := RowTranslation.shift G (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))
  have hsupp : P.support ⊆ S := by
    intro a ha
    apply hS
    intro i
    by_contra! hi
    apply MvPolynomial.mem_support_iff.mp ha
    change RowTranslation.shiftCoefficient G a (exponentVector α) = 0
    rw [RowTranslation.shiftCoefficient_eq]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.choose_eq_zero_of_lt hi]
  have hm (v : ℕ) (d : Fin m → ℕ) : entry r G v s d h α =
      ((1+Polynomial.X)^h * RowTranslation.shiftCoefficient
        (fun i => Polynomial.C ((v:ℂ)*r i) + G i) (exponentVector d) (exponentVector α)).coeff s := by
    simp only [entry,monomialImage,MvPolynomial.coeff_C_mul,RowTranslation.shiftCoefficient,
      RowTranslation.shift_monomial_one,exponentVector_apply]
    simp only [add_comm (MvPolynomial.X _) (MvPolynomial.C _)]
  have hsplit : RowTranslation.shiftCoefficient (fun i => Polynomial.C ((j:ℂ)*r i)+G i)
      (exponentVector β) (exponentVector α) = (RowTranslation.shift (fun i => Polynomial.C ((j:ℂ)*r i)) P).coeff (exponentVector β) := by
    simp only [P,RowTranslation.shift_add,RowTranslation.shiftCoefficient]
  rw [hm,hsplit,RowTranslation.coeff_shift_over _ P _ S hsupp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro γ hγ
  have hscalar : RowTranslation.shiftCoefficient (fun i => Polynomial.C ((j:ℂ)*r i))
      (exponentVector β) γ = Polynomial.C (∏ i, ((γ i).choose (β i):ℂ) * ((j:ℂ)*r i)^(γ i-β i)) := by
    simp only [RowTranslation.shiftCoefficient_eq,exponentVector_apply, map_prod,map_mul,map_natCast,map_pow]
  have hγ' : exponentVector (fun i => γ i) = γ := by ext i; simp [exponentVector_apply]
  rw [hscalar, hm]
  simp only [Nat.cast_zero, zero_mul, map_zero, zero_add, hγ']
  change (((1+Polynomial.X)^h) * (P.coeff γ * Polynomial.C _)).coeff s =
    _ * (((1+Polynomial.X)^h) * P.coeff γ).coeff s
  rw [← mul_assoc,mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul]

noncomputable def numVector {m : ℕ} (T q e : Fin m → ℕ) (p : Fin m → ℤ)
    (s : ℕ) (γ : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) : ℂ :=
  (∏ i, (Nat.lcmUpto (T i - 1) : ℂ)^e i) * entry (fun i => 2*Complex.I*(p i : ℂ))
    (fun i => Polynomial.C (q i : ℂ)*truncatedLog (T i)) 0 s γ h α

theorem center_scale {m : ℕ} (q : Fin m → ℕ) (p : Fin m → ℤ) (hq : ∀ i, q i ≠ 0)
    (T β α : Fin m → ℕ) (j s h : ℕ) :
    ((∏ i, (q i : ℂ)^α i)/(∏ i, (q i : ℂ)^β i)) *
      entry (fun i => 2*Complex.I*(p i:ℂ)/(q i:ℂ)) (fun i => truncatedLog (T i)) j s β h α =
    entry (fun i => 2*Complex.I*(p i:ℂ)) (fun i => Polynomial.C (q i : ℂ)*truncatedLog (T i))
      j s β h α := by
  have hqC (i : Fin m) : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
  rw [scale_entry _ _ _ hqC]
  congr 1
  funext i
  field_simp [hqC]

theorem numVector_integral {m : ℕ} (T q e : Fin m → ℕ) (p : Fin m → ℤ)
    (hq : ∀ i, q i ≠ 0) (s : ℕ) (γ : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) (hα : ∀ i, α i ≤ e i) :
    numVector T q e p s γ h α ∈ GaussianInt.toComplex.range := by
  classical
  let G := GaussianInt.toComplex.range
  let L := Finset.Iic (exponentVector α)
  have hL (a : Fin m →₀ ℕ) (ha : ∀ i, a i ≤ α i) : a ∈ L := Finset.mem_Iic.mpr ha
  have he := general_entry_expansion q (fun i => Nat.pos_of_ne_zero (hq i)) p T e γ α 0 s h h le_rfl L hL
  unfold numVector
  rw [← center_scale q p hq, ← mul_assoc, he]
  apply G.sum_mem
  intro a ha
  apply G.sum_mem
  intro l _
  apply G.mul_mem _ (vectorCoordinate_integral ..)
  apply G.mul_mem _ (clearedScalar_integral _ _ _ _ _ _ (fun i =>
    (Nat.sub_le _ _).trans ((Finset.mem_Iic.mp ha i).trans (hα i))))
  apply G.prod_mem
  intro i _
  exact G.pow_mem (show (q i : ℂ) ∈ G from ⟨(q i : GaussianInt), by simp⟩) _

theorem cleared_center_expansion {m : ℕ} (T q e : Fin m → ℕ) (p : Fin m → ℤ)
    (hq : ∀ i, q i ≠ 0) (j s h : ℕ) (β α : Fin m → ℕ) (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ)^e i) * ((∏ i, (q i : ℂ)^α i)/(∏ i, (q i : ℂ)^β i)) *
      entry (fun i => 2*Complex.I*(p i:ℂ)/(q i:ℂ)) (fun i => truncatedLog (T i)) j s β h α =
    ∑ γ ∈ S, (∏ i, ((γ i).choose (β i):ℂ) * ((j:ℂ)*(2*Complex.I*(p i:ℂ)))^(γ i-β i)) *
      numVector T q e p s γ h α := by
  rw [mul_assoc, center_scale q p hq, center_entry_expansion _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  dsimp only [numVector]
  ring

theorem selectedMinor_center_expansion {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (sel : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    clearedMatrix (F:=F) p q sel ρ σ =
      ∑ γ ∈ labels (logWeights q) H,
        (∏ i, ((γ i).choose (ρ.2.1 i.succ):ℂ) *
          ((ρ.1.val:ℂ)*(2*Complex.I*(p i:ℂ)))^(γ i-ρ.2.1 i.succ)) *
        numVector (truncationOrders q F v0) q (fun i => ⌊H/logWeights q i⌋₊) p
          (ρ.2.1 0) γ ((sel σ).1 0) (fun i => (sel σ).1 i.succ) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have he := cleared_center_expansion (truncationOrders q F v0) q (fun i => ⌊H/logWeights q i⌋₊) p
    (fun i => by have := hq i; omega) ρ.1.val (ρ.2.1 0) ((sel σ).1 0)
    (fun i => ρ.2.1 i.succ) (fun i => (sel σ).1 i.succ)
    (labels (logWeights q) H) (labels_column hw0 hw (sel σ))
  rw [← he]
  have hcenters : rationalCenters p q = (fun i => 2*Complex.I*(p i:ℂ)/(q i:ℂ)) := by
    funext i
    rfl
  simp only [clearedMatrix,denominator,rowScale,columnScale,selectedMinor,truncatedLogMatrix,
    matrix,Matrix.submatrix_apply,id_eq,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_inv,hcenters]
  ring

abbrev NumLabel {m : ℕ} (w : Fin m → ℝ) (v0 H : ℝ) :=
  Fin (⌊H/v0⌋₊+1) × ↥(labels w H)

theorem row_s_le {m K : ℕ} {w : Fin m → ℝ} {v0 θ H : ℝ} (hv : 0<v0) (hθ : 0<θ)
    (hw : ∀ i, 0<w i) (ρ : Row K v0 θ w H) : ρ.2.1 0 ≤ ⌊H/v0⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ hv).mpr
  have hh := row_weight_lt hv hθ hw ρ
  have h0 : 0 ≤ (∑ i, w i * (ρ.2.1 i.succ:ℝ))/θ :=
    div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg (ρ.2.1 i.succ)))) hθ.le
  linarith

noncomputable def numCoeff {m : ℕ} (p : Fin m → ℤ) (j : ℕ) (β : Fin m → ℕ)
    (γ : Fin m →₀ ℕ) : ℂ :=
  ∏ i, ((γ i).choose (β i):ℂ)*((j:ℂ)*(2*Complex.I*(p i:ℂ)))^(γ i-β i)

theorem numCoeff_integral {m : ℕ} (p : Fin m → ℤ) (j : ℕ) (β : Fin m → ℕ) (γ : Fin m →₀ ℕ) :
    numCoeff p j β γ ∈ GaussianInt.toComplex.range := by
  apply GaussianInt.toComplex.range.prod_mem
  intro i hi
  apply GaussianInt.toComplex.range.mul_mem ⟨((γ i).choose (β i):GaussianInt),by simp⟩
  apply GaussianInt.toComplex.range.pow_mem
  exact ⟨(⟨0,2*(j:ℤ)*p i⟩ : GaussianInt),gaussian_center_cast j (p i)⟩

theorem numCoeff_factor {m : ℕ} (b : ℕ) (n : Fin m → ℕ) (p u : Fin m → ℤ)
    (hpu : ∀ i, p i=(b:ℤ)^(n i)*u i) (j : ℕ) (β : Fin m → ℕ) (γ : Fin m →₀ ℕ) :
    numCoeff p j β γ = (b:ℂ)^(cost n γ-cost n β)*numCoeff u j β γ := by
  have hf (i : Fin m) : (j:ℂ)*(2*Complex.I*(p i:ℂ)) =
      (b:ℂ)^(n i)*((j:ℂ)*(2*Complex.I*(u i:ℂ))) := by
    rw [hpu,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    ring
  simp only [numCoeff,hf,mul_pow,Finset.prod_mul_distrib]
  let W : ℂ := ∏ i, ((j:ℂ)*(2*Complex.I*(u i:ℂ)))^(γ i-β i)
  have he := congrArg (fun z : ℂ => z*W) (extract_base b n β γ)
  dsimp only [W] at he
  simp only [mul_pow,Finset.prod_mul_distrib] at he
  linear_combination he

theorem numerator_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p u : Fin m → ℤ) (b : ℕ) (n q : Fin m → ℕ) (hp : ∀ i, p i=(b:ℤ)^(n i)*u i)
    (hq : ∀ i, 2 ≤ q i) (hw0 : 0<w0) (hv : 0<v0) (hθ : 0<θ)
    (sel : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (NumLabel (logWeights q) v0 H))
    (hbad : ∀ t ∉ bad, A ≤ cost n t.2.1) :
    ∃ z : GaussianInt, (clearedMatrix (F:=F) p q sel).det =
      (b:ℂ)^((Fintype.card (Row K v0 θ (logWeights q) H)-bad.card)*A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ) * (z:ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := NumLabel (logWeights q) v0 H
  have hw (i : Fin m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  let srow (ρ : I) : Fin (⌊H/v0⌋₊+1) := ⟨ρ.2.1 0, Nat.lt_succ_of_le (row_s_le hv hθ hw ρ)⟩
  let cc (ρ:I) (t:J) : ℂ := if t.1=srow ρ then numCoeff u ρ.1.val (fun i => ρ.2.1 i.succ) t.2.1 else 0
  let vv (t:J) (σ:I) : ℂ := numVector (truncationOrders q F v0) q
    (fun i => ⌊H/logWeights q i⌋₊) p t.1.val t.2.1 ((sel σ).1 0) (fun i => (sel σ).1 i.succ)
  have hc (ρ:I) (t:J) : cc ρ t ∈ GaussianInt.toComplex.range := by
    dsimp only [cc]
    split
    · exact numCoeff_integral _ _ _ _
    · exact GaussianInt.toComplex.range.zero_mem
  have hvv (t:J) (σ:I) : vv t σ ∈ GaussianInt.toComplex.range :=
    numVector_integral _ _ _ _ (fun i => by have := hq i; omega) _ _ _ _
      (column_coordinate_le_floor hw0 hw (sel σ))
  let c (ρ:I) (t:J) : GaussianInt := (hc ρ t).choose
  let v (t:J) (σ:I) : GaussianInt := (hvv t σ).choose
  let B : Matrix I I GaussianInt := fun ρ => ∑ t : J, ((b:GaussianInt)^(cost n t.2.1-rowOffset n ρ)*c ρ t) • v t
  have hce (ρ:I) (t:J) : GaussianInt.toComplex (c ρ t)=cc ρ t := (hc ρ t).choose_spec
  have hve (t:J) (σ:I) : GaussianInt.toComplex (v t σ)=vv t σ := (hvv t σ).choose_spec
  have he (ρ σ : I) : GaussianInt.toComplex (B ρ σ) = clearedMatrix (F:=F) p q sel ρ σ := by
    simp only [B,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,map_pow,map_natCast,hce,hve]
    rw [selectedMinor_center_expansion p q hq hw0 sel,Fintype.sum_prod_type,Finset.sum_eq_single (srow ρ)]
    · simp only [cc,srow,ite_true,vv,rowOffset]
      change (∑ γ : ↥(labels (logWeights q) H), ((b:ℂ)^(cost n γ.1-cost n (fun i => ρ.2.1 i.succ)) *
          numCoeff u ρ.1.val (fun i => ρ.2.1 i.succ) γ.1) * _) = _
      simp_rw [← numCoeff_factor b n p u hp]
      exact Finset.sum_attach (labels (logWeights q) H) (fun γ => numCoeff p ρ.1.val
        (fun i => ρ.2.1 i.succ) γ * numVector (truncationOrders q F v0) q
        (fun i => ⌊H/logWeights q i⌋₊) p (ρ.2.1 0) γ ((sel σ).1 0) (fun i => (sel σ).1 i.succ))
    · intro a ha hne
      simp [cc,hne]
    · simp
  have hmatrix : B.map GaussianInt.toComplex = clearedMatrix (F:=F) p q sel := Matrix.ext he
  obtain ⟨z,hz⟩ := PiOrbit.Determinant.capacity_dvd_det (b:GaussianInt) A (fun t : J => cost n t.2.1)
    (rowOffset n : I → ℕ) c v bad hbad
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change (GaussianInt.toComplex.mapMatrix B).det = _
  rw [← RingHom.map_det]
  change B.det = _ at hz
  rw [hz,map_mul,map_pow,map_natCast]

noncomputable def numCheap {m : ℕ} (w : Fin m → ℝ) (v0 H U : ℝ) : Finset (NumLabel w v0 H) :=
  Finset.univ.filter (fun t => t.2.1 ∈ labels w U)

theorem numCheap_card {m : ℕ} (w : Fin m → ℝ) (v0 H U : ℝ) :
    (numCheap w v0 H U).card ≤ (⌊H/v0⌋₊+1)*(realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(numCheap w v0 H U)) : Fin (⌊H/v0⌋₊+1) × ↥(labels w U) :=
    (t.1.1,⟨t.1.2.1,(Finset.mem_filter.mp t.2).2⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨s,⟨γ,hγ⟩⟩,h⟩ ⟨⟨s',⟨γ',hγ'⟩⟩,h'⟩ he
    simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    rfl
  simpa [Fintype.card_prod,labels_card] using Fintype.card_le_of_injective f hf

theorem numCheap_count_of_collision {m M : ℕ} (w : Fin m → ℝ) {v0 H U c η : ℝ}
    (hv : 0 < v0) (hH : v0 ≤ H) (hfloor : 2 ≤ v0)
    (hc : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c*η^2*(M:ℝ)/(H*(realWeightedSimplex w U).card)) :
    ((numCheap w v0 H U).card:ℝ) ≤ η*M := by
  have h := cheap_count_of_collision (K:=1) hv hH (by simpa using hfloor) hc hη hη1 hrate
  have hh : ((numCheap w v0 H U).card:ℝ) ≤ (((⌊H/v0⌋₊+1)*(realWeightedSimplex w U).card:ℕ):ℝ) := by
    exact_mod_cast numCheap_card w v0 H U
  exact hh.trans (by simpa only [one_mul] using h)

/-- Simultaneous numerator and denominator factors of the same actual determinant.
Sides are selected independently at each rational prime. -/
theorem twoSided_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0<w0)
    (hv : 0 < v0) (hθ : 0 < θ)
    (sel : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (useNum : ℕ → Bool) (n : ℕ → Fin m → ℕ)
    (hp : ∀ l ∈ S, useNum l=true → ∃ u : Fin m → ℤ, ∀ i, p i=(l:ℤ)^(n l i)*u i)
    (hden : ∀ l ∈ S, useNum l=false → ∃ u : Fin m → ℕ, ∀ i, q i=l^(n l i)*u i)
    (A : ℕ → ℕ) (badN : Finset (NumLabel (logWeights q) v0 H))
    (badD : Finset (Label K (logWeights q) w0 H))
    (hN : ∀ l ∈ S, useNum l=true → ∀ t ∉ badN, A l ≤ cost (n l) t.2.1)
    (hD : ∀ l ∈ S, useNum l=false → ∀ t ∉ badD, A l ≤ labelCost (n l) t) :
    ∃ a : GaussianInt, (clearedMatrix (F:=F) p q sel).det = (∏ l ∈ S, (l:ℂ)^(
      (Fintype.card (Row K v0 θ (logWeights q) H) - (if useNum l then badN.card else badD.card)) * A l -
      ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset (n l) ρ)) * (a:ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let E (l : ℕ) := (Fintype.card I - (if useNum l then badN.card else badD.card))*A l -
    ∑ ρ : I, rowOffset (n l) ρ
  obtain ⟨z,hz⟩ := factor_det_exists (F:=F) p 1 (fun _ => 0) q q
    (fun i => by simp) hq hw0 sel 0 badD (fun _ _ => Nat.zero_le _)
  simp only [one_pow,one_mul,Nat.cast_one] at hz
  have hex (l : ℕ) (hl : l ∈ S) : ∃ k : GaussianInt, (clearedMatrix (F:=F) p q sel).det = (l:ℂ)^E l * (k:ℂ) := by
    cases hs : useNum l with
    | false =>
      obtain ⟨u,hu⟩ := hden l hl hs
      simpa [E,hs,I] using factor_det_exists (F:=F) p l (n l) q u hu hq hw0 sel (A l) badD (hD l hl hs)
    | true =>
      obtain ⟨u,hu⟩ := hp l hl hs
      simpa [E,hs,I] using numerator_det_exists (F:=F) p u l (n l) q hu hq hw0 hv hθ sel (A l) badN (hN l hl hs)
  have hdiv (l : ℕ) (hl : l∈S) : (l:GaussianInt)^E l ∣ z := by
    obtain ⟨k,hk⟩ := hex l hl
    refine ⟨k, GaussianInt.toComplex_injective ?_⟩
    simp only [map_mul,map_pow,map_natCast]
    exact hz.symm.trans hk
  have hpair : (S : Set ℕ).Pairwise (fun l k => IsCoprime ((l:GaussianInt)^(E l)) ((k:GaussianInt)^(E k))) := by
    intro l hl k hk hne
    have hZ := (Nat.coprime_primes (hS l hl) (hS k hk)).mpr hne
    apply IsCoprime.pow
    simpa only [map_natCast] using IsCoprime.map hZ.isCoprime (Int.castRingHom GaussianInt)
  obtain ⟨a,ha⟩ := Finset.prod_dvd_of_coprime hpair hdiv
  refine ⟨a, hz.trans ?_⟩
  rw [ha,map_mul,map_prod]
  simp only [map_pow,map_natCast,E,I]

theorem num_tag_threshold {m : ℕ} {v0 H U : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (l : ℕ) (hl : 2 ≤ l) (n : Fin m → ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hn : ∀ i, u*w i ≤ (n i : ℝ)*Real.log l)
    (t : NumLabel w v0 H) (ht : t ∉ numCheap w v0 H U) :
    ⌈(u*U)/Real.log l⌉₊ ≤ cost n t.2.1 := by
  classical
  let a := t.2.1
  have hgt : U < ∑ i, w i*(a i : ℝ) := lt_of_not_ge (fun h => ht
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_labels w hw U a).mpr h⟩))
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1<l)))).mpr
  rw [cost_log]
  apply (mul_le_mul_of_nonneg_left hgt.le hu).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg (a i)))

/-- Two-sided weighted logarithmic lower bound for the actual, unscaled OAI minor. -/
theorem twoSided_selectedMinor_lower {m K : ℕ} {w0 v0 θ F H U : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hw0 : 0<w0) (hv : 0<v0) (hθ : 0<θ)
    (sel : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (useNum : ℕ → Bool) (n : ℕ → Fin m → ℕ)
    (hp : ∀ l ∈ S, useNum l=true → ∃ u : Fin m → ℤ, ∀ i, p i=(l:ℤ)^(n l i)*u i)
    (hden : ∀ l ∈ S, useNum l=false → ∃ u : Fin m → ℕ, ∀ i, q i=l^(n l i)*u i)
    (lo hi : ℕ → ℝ) (hlo0 : ∀ l ∈ S, 0 ≤ lo l)
    (hlo : ∀ l ∈ S, ∀ i, lo l*logWeights q i ≤ (n l i : ℝ)*Real.log l)
    (hhi : ∀ l ∈ S, ∀ i, (n l i : ℝ)*Real.log l ≤ hi l*logWeights q i)
    (cap : ℕ) (hN : (numCheap (logWeights q) v0 H U).card ≤ cap)
    (hD : (cheap K (logWeights q) w0 H U).card ≤ cap)
    (hdet : (selectedMinor K w0 v0 θ F H p q sel).det ≠ 0) :
    ((Fintype.card (Row K v0 θ (logWeights q) H) - cap : ℕ):ℝ)*U*(∑ l ∈ S, lo l)
      - betaMass K v0 θ H (logWeights q)*(∑ l ∈ S, hi l)
      - (Fintype.card (Row K v0 θ (logWeights q) H):ℝ)*Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H)
      + rowCost K v0 θ q H - columnCost q sel ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q sel).det‖ := by
  let M := Fintype.card (Row K v0 θ (logWeights q) H)
  let N := numCheap (logWeights q) v0 H U
  let D := cheap K (logWeights q) w0 H U
  let A (l : ℕ) := ⌈lo l*U/Real.log l⌉₊
  let remaining (l : ℕ) := M - if useNum l then N.card else D.card
  have hcap (l : ℕ) (_ : l ∈ S) : M-cap ≤ remaining l := by
    dsimp only [remaining]
    split
    · exact Nat.sub_le_sub_left hN M
    · exact Nat.sub_le_sub_left hD M
  have hw (i : Fin m) : 0<logWeights q i := ceil_log_weight_pos (hq i)
  have hnum (l : ℕ) (hl : l∈S) (_ : useNum l=true) (t : NumLabel (logWeights q) v0 H)
      (ht : t ∉ N) : A l ≤ cost (n l) t.2.1 :=
    num_tag_threshold hw l (hS l hl).two_le (n l) (hlo0 l hl) (hlo l hl) t ht
  have hd (l : ℕ) (hl : l∈S) (_ : useNum l=false) (t : Label K (logWeights q) w0 H)
      (ht : t ∉ D) : A l ≤ labelCost (n l) t :=
    tag_threshold hw l (hS l hl).two_le (n l) (hlo0 l hl) (hlo l hl) t ht
  let E (l : ℕ) := remaining l*A l - ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset (n l) ρ
  have hfactor := twoSided_det_exists (F:=F) p q hq hw0 hv hθ sel S hS useNum n hp hden A N D hnum hd
  have hmain := factor_selectedMinor_log_lower p q hq sel S hS E hfactor hdet
  have hgain := extraction_log_lower_of_capacity (K:=K) (v0:=v0) (θ:=θ) (H:=H) (U:=U) q S hS n lo hi hhi (M-cap) remaining hcap
  change _ ≤ ∑ l ∈ S, (E l:ℝ)*Real.log l at hgain
  linarith only [hmain,hgain]


end PiNormality.Ridout
