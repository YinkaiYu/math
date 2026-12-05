import MixedProfile
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace PiOrbitPacking
open PiNormality.Ridout

/-- A measure giving summably small mass to thin neighborhoods of any
separated family in the dyadic scale range of rational cross-products. -/
def ThinPacking (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ k : ℕ, ∃ F : ℕ → ℝ≥0∞,
    (∑' u : ℕ, ((u+3:ℕ):ℝ≥0∞)^k*F u) ≠ ⊤ ∧
    ∀ u : ℕ, ∀ r : ℝ, (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 →
    ∀ Z : Set ℝ, Z.Pairwise (fun a b => r ≤ |a-b|) →
      μ {x | ∃ z∈Z, |x-z| ≤ 4*r*(((2:ℝ)^u)^(-ε))} ≤ F u

private noncomputable def values (S : Finset ℕ) (u : ℕ) : Finset ℕ := by
  classical exact Finset.univ.image (fun a : S → Fin (u+3) => ∏ l : S, (l:ℕ)^(a l:ℕ))

private theorem values_card (S : Finset ℕ) (u : ℕ) : (values S u).card ≤ (u+3)^S.card := by
  classical
  simpa [values,Fintype.card_fun] using Finset.card_image_le (s:=Finset.univ)
    (f:=fun a : S → Fin (u+3) => ∏ l : S,(l:ℕ)^(a l:ℕ))

private theorem part_mem {S : Finset ℕ} (hS : ∀ l∈S, Nat.Prime l) {n u : ℕ}
    (hn : n≤2^(u+2)) : primePart S n ∈ values S u := by
  classical
  have hval (l : S) : n.factorization l<u+3 := by
    have hz := Nat.factorization_le_of_le_pow
      (hn.trans (Nat.pow_le_pow_left (hS l l.property).two_le (u+2)))
    omega
  apply Finset.mem_image.mpr
  refine ⟨fun l => ⟨n.factorization l,hval l⟩,Finset.mem_univ _,?_⟩
  symm
  exact Finset.prod_attach S (fun l => l^n.factorization l) |>.symm

private def centres (Q d e : ℕ) : Set ℝ :=
  {x | ∃ p : ℤ, ∃ q : ℕ, Q≤q ∧ q<2*Q ∧ (d:ℤ)∣p ∧ e∣q ∧ x=(p:ℝ)/q}

private theorem centres_separated (Q d e : ℕ) (hQ : 0<Q) (_hd : 0<d) (_he : 0<e) :
    (centres Q d e).Pairwise (fun x y => (d:ℝ)*e/(4*(Q:ℝ)^2) ≤ |x-y|) := by
  rintro x ⟨p,q,hq,hq',hpd,hqe,rfl⟩ y ⟨a,b,hb,hb',had,hbe,rfl⟩ hxy
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hQ.trans_le hq
  have hb0 : 0<(b:ℝ) := by exact_mod_cast hQ.trans_le hb
  have hQ0 : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hx : (p:ℝ)/q-a/b=((p:ℝ)*b-a*q)/(q*b) := by field_simp
  have hnum : p*(b:ℤ)-a*q ≠ 0 := by
    intro hz
    have hz' : (p:ℝ)*b-a*q=0 := by exact_mod_cast hz
    exact hxy (sub_eq_zero.mp (by rw [hx,hz',zero_div]))
  have hdiv : (d:ℤ)*(e:ℤ) ∣ p*(b:ℤ)-a*q := dvd_sub
    (mul_dvd_mul hpd (by exact_mod_cast hbe)) (mul_dvd_mul had (by exact_mod_cast hqe))
  have hz : d*e ≤ (p*(b:ℤ)-a*q).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnum)
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
  have hz' : (d:ℝ)*e ≤ |(p:ℝ)*b-a*q| := by exact_mod_cast (show ((d*e:ℕ):ℤ) ≤ |p*(b:ℤ)-a*q| by
    rw [←Int.natCast_natAbs]; exact_mod_cast hz)
  have hq'R : (q:ℝ)≤2*Q := by exact_mod_cast hq'.le
  have hb'R : (b:ℝ)≤2*Q := by exact_mod_cast hb'.le
  have hden : (q:ℝ)*b≤4*(Q:ℝ)^2 := by nlinarith only [mul_le_mul hq'R hb'R hb0.le (by positivity)]
  rw [hx,abs_div,abs_of_pos (mul_pos hq0 hb0)]
  exact div_le_div₀ (abs_nonneg _) hz' (mul_pos hq0 hb0) hden

private def shell (A B : Finset ℕ) (ε : ℝ) (u : ℕ) : Set ℝ := {x | ∃ q : ℕ,
  2^u≤q ∧ q<2*2^u ∧ ∃ p : ℤ, p≠0 ∧ p.natAbs≤4*2^u ∧
  |x-(p:ℝ)/q| ≤ (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε))}

private theorem shell_le {A B : Finset ℕ} (hA : ∀ l∈A, Nat.Prime l) (hB : ∀ l∈B, Nat.Prime l)
    {μ : Measure ℝ} {ε : ℝ} (hε : 0<ε) {F : ℕ → ℝ≥0∞} (u : ℕ)
    (pack : ∀ r : ℝ, (1:ℝ)/(4*((2:ℝ)^u)^2) ≤ r → r≤2 → ∀ Z : Set ℝ,
      Z.Pairwise (fun a b => r≤|a-b|) →
      μ {x | ∃ z∈Z, |x-z| ≤ 4*r*(((2:ℝ)^u)^(-ε))} ≤ F u) :
    μ (shell A B ε u) ≤ ((u+3:ℕ):ℝ≥0∞)^(A.card+B.card)*F u := by
  classical
  let Q := 2^u
  have hQ : 0<Q := pow_pos (by decide) _
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  let r := fun d e : ℕ => (d:ℝ)*e/(4*(Q:ℝ)^2)
  let good := fun d e : ℕ => 0<d ∧ 0<e ∧ d≤4*Q ∧ e≤2*Q
  let E := fun d e : ℕ => {x : ℝ | good d e ∧ ∃ z∈centres Q d e, |x-z| ≤ 4*r d e*((Q:ℝ)^(-ε))}
  have bound (d e : ℕ) : μ (E d e) ≤ F u := by
    by_cases hg : good d e
    · obtain ⟨hd,he,hd',he'⟩ := hg
      have hdr : (1:ℝ)≤d := by exact_mod_cast hd
      have her : (1:ℝ)≤e := by exact_mod_cast he
      have h1 : (1:ℝ)/(4*(Q:ℝ)^2) ≤ r d e := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa using mul_le_mul hdr her zero_le_one (Nat.cast_nonneg _)
      have h2 : r d e≤2 := by
        apply (div_le_iff₀ (by positivity : 0<4*(Q:ℝ)^2)).mpr
        have hdR : (d:ℝ)≤4*Q := by exact_mod_cast hd'
        have heR : (e:ℝ)≤2*Q := by exact_mod_cast he'
        nlinarith only [mul_le_mul hdR heR (Nat.cast_nonneg _) (by positivity)]
      have h := pack (r d e) (by simpa [Q] using h1) h2 _ (centres_separated Q d e hQ hd he)
      refine le_trans (measure_mono (t:={x : ℝ | ∃ z∈centres Q d e, |x-z| ≤ 4*r d e*((Q:ℝ)^(-ε))}) (fun _ hx => hx.2)) ?_
      simpa [Q] using h
    · simp [E,hg]
  have cover : shell A B ε u ⊆ ⋃ d∈values A u, ⋃ e∈values B u, E d e := by
    rintro x ⟨q,hq,hq',p,hp,hp',bad⟩
    let d := primePart A p.natAbs
    let e := primePart B q
    have hd : 0<d := Finset.prod_pos fun l hl => pow_pos (hA l hl).pos _
    have he : 0<e := Finset.prod_pos fun l hl => pow_pos (hB l hl).pos _
    have hpd : d∣p.natAbs := primePart_dvd A (by simpa using hp)
    have heq : e∣q := primePart_dvd B (by change Q≤q at hq; omega)
    have hdv := part_mem hA (n:=p.natAbs) (u:=u) (by rw [pow_add]; nlinarith [hp'])
    have hev := part_mem hB (n:=q) (u:=u) (by rw [pow_add]; nlinarith [hq'])
    simp only [Set.mem_iUnion]
    refine ⟨d,hdv,e,hev,⟨hd,he,(Nat.le_of_dvd (by simpa [Int.natAbs_pos] using hp) hpd).trans hp',
      (Nat.le_of_dvd (hQ.trans_le hq) heq).trans hq'.le⟩,(p:ℝ)/q,⟨p,q,hq,hq',Int.natAbs_dvd_natAbs.mp (by simpa using hpd),heq,rfl⟩,?_⟩
    change |x-(p:ℝ)/q| ≤ (d:ℝ)*e*(q:ℝ)^(-(2+ε)) at bad
    have hqR : (Q:ℝ)≤q := by exact_mod_cast hq
    have hpow := Real.rpow_le_rpow_of_nonpos hQR hqR (by linarith : -(2+ε)≤0)
    apply bad.trans ((mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(d:ℝ)*e)).trans ?_)
    rw [show -(2+ε)=(-2:ℝ)+(-ε) by ring,Real.rpow_add hQR,Real.rpow_neg hQR.le,Real.rpow_two]
    dsimp [r]
    field_simp
    exact le_rfl
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _d∈values A u, ∑ _e∈values B u, F u := Finset.sum_le_sum fun d _ =>
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => bound d e)
    _ = (((values A u).card*(values B u).card:ℕ):ℝ≥0∞)*F u := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_left
      exact_mod_cast (Nat.mul_le_mul (values_card A u) (values_card B u)).trans_eq (pow_add _ _ _).symm

private theorem numerator_control {x ε : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) (hε : 0<ε)
    (A B : Finset ℕ) : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p≠0 →
    |x-(p:ℝ)/q| ≤ (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε)) →
    p.natAbs ≤ 2*q := by
  have hv := (tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hv.eventually_lt_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (1:ℕ)] with q hs hq
  intro p hp bad
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hpn : p.natAbs≠0 := by simpa using hp
  have ha : (primePart A p.natAbs:ℝ) ≤ p.natAbs := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hpn) (primePart_dvd A hpn)
  have hb : (primePart B q:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq (primePart_dvd B (by omega))
  have hbd := bad.trans (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.rpow_nonneg hqR.le _))
  have hid : (p.natAbs:ℝ)*q*(q:ℝ)^(-(2+ε)) = ((p.natAbs:ℝ)/q)*(q:ℝ)^(-ε) := by
    rw [show -(2+ε)=(-2:ℝ)+(-ε) by ring,Real.rpow_add hqR,Real.rpow_neg hqR.le,Real.rpow_two]
    field_simp
  rw [hid] at hbd
  have hhalf := hbd.trans (mul_le_mul_of_nonneg_left (le_of_lt (show (q:ℝ)^(-ε)<1/2 from hs))
    (div_nonneg (Nat.cast_nonneg _) hqR.le))
  have tri : |(p:ℝ)/q| ≤ |x-(p:ℝ)/q|+1 := by
    calc
      _ = |x-(x-(p:ℝ)/q)| := by ring_nf
      _ ≤ |x|+|x-(p:ℝ)/q| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  rw [abs_div,abs_of_pos hqR,← Int.cast_abs,←Int.natCast_natAbs] at tri
  simp only [Int.cast_natCast] at tri
  exact_mod_cast (div_le_iff₀ hqR).mp (show (p.natAbs:ℝ)/q≤2 by linarith)

theorem ae_fixed {μ : Measure ℝ} (hp : ThinPacking μ) (A B : Finset ℕ)
    (hA : ∀ l∈A, Nat.Prime l) (hB : ∀ l∈B, Nat.Prime l) {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ x ∂μ, x∈Set.Icc (0:ℝ) 1 → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p≠0 →
      (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q| := by
  obtain ⟨F,hF,hpack⟩ := hp ε hε (A.card+B.card)
  have hsum : (∑' u, μ (shell A B ε u)) ≠ ⊤ :=
    ne_top_of_le_ne_top hF (tsum_le_tsum (fun u => shell_le hA hB hε u (hpack u)))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  intro h01
  obtain ⟨U,hU⟩ := eventually_atTop.mp hx
  filter_upwards [numerator_control h01 hε A B,eventually_ge_atTop (2^U),eventually_ge_atTop (1:ℕ)] with q hnum hq hq0
  intro p hne
  by_contra! bad
  let u := Nat.log 2 q
  have hu : U≤u := Nat.le_log_of_pow_le (by decide) hq
  have hqlo : 2^u≤q := Nat.pow_log_le_self _ (by omega)
  have hqhi : q<2*2^u := by simpa [u,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) q
  exact hU u hu ⟨q,hqlo,hqhi,p,hne,by have := hnum p hne bad; omega,bad⟩

/-- Arithmetic conclusion for a measure with summable separated-neighborhood
bounds. Both prime sets, every positive exponent, and all integer numerators
(including non-reduced fractions) are simultaneous for almost every x. -/
theorem ae_all {μ : Measure ℝ} (hp : ThinPacking μ) :
    ∀ᵐ x ∂μ, x∈Set.Icc (0:ℝ) 1 → ∀ A B : Finset ℕ,
      (∀ l∈A, Nat.Prime l) → (∀ l∈B, Nat.Prime l) → ∀ ε : ℝ, 0<ε →
      ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p≠0 →
        (primePart A p.natAbs:ℝ)*(primePart B q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q| := by
  let P := {S : Finset ℕ // ∀ l∈S, Nat.Prime l}
  have h (A B : P) (n : ℕ) := ae_fixed hp A.val B.val A.property B.property
    (ε:=1/((n:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr (fun A : P => ae_all_iff.mpr
      (fun B : P => ae_all_iff.mpr (fun n : ℕ => h A B n)))] with x hx
  intro h01 A B hA hB ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hh : 1/((n:ℝ)+1)≤ε := by
    have h' := (div_lt_iff₀ hε).mp hn
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  filter_upwards [hx ⟨A,hA⟩ ⟨B,hB⟩ n h01,eventually_ge_atTop (1:ℕ)] with q hq hq0
  intro p hne
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hq0) (by linarith : -(2+ε)≤-(2+1/((n:ℝ)+1)))) (by positivity)) (hq p hne)

end PiOrbitPacking
