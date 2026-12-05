import MixedProfile
import Mathlib

open Filter
open scoped Topology BigOperators
namespace PiNormality.Ridout

theorem primePart_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePart S (a*b) = primePart S a * primePart S b := by
  simp [primePart, Nat.factorization_mul ha hb, pow_add, Finset.prod_mul_distrib]

private theorem bounded_denominator_gap (x : ℝ) (hx : Irrational x) (N : ℕ) :
    ∃ c > (0:ℝ), ∀ d : ℕ, 0<d → d≤N → ∀ a : ℤ, c ≤ |x-(a:ℝ)/d| := by
  induction N with
  | zero => exact ⟨1,by norm_num,fun d hd hn => by omega⟩
  | succ N ih =>
    obtain ⟨c,hc,H⟩ := ih
    let d := N+1
    let z := round ((d:ℝ)*x)
    let v := |x-(z:ℝ)/d|
    have hp : 0 < (d:ℝ) := by exact_mod_cast (Nat.succ_pos N)
    have hv : 0 < v := by
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      simpa using hx.ne_rat ((z:ℚ)/d)
    refine ⟨min c v, lt_min hc hv, ?_⟩
    intro e he hn a
    rcases Nat.lt_or_eq_of_le hn with h | rfl
    · exact (min_le_left ..).trans (H e he (by omega) a)
    · apply (min_le_right c v).trans
      have hr := round_le ((d:ℝ)*x) a
      have hf (b : ℤ) : |x-(b:ℝ)/d| = |(d:ℝ)*x-b|/d := by
        rw [← abs_of_pos hp, ← abs_div]; congr 1
        rw [abs_of_pos hp]; field_simp
      change |x-(z:ℝ)/d| ≤ |x-(a:ℝ)/d|
      rw [hf,hf]
      exact div_le_div_of_nonneg_right hr hp.le

/-- Reduction gives an integer common multiplier and positive reduced denominator. -/
private theorem reduced_data {p : ℤ} {q : ℕ} (hq : 0<q) :
    ∃ (g d : ℕ) (a : ℤ), 0<g ∧ 0<d ∧ a.natAbs.Coprime d ∧
       p=(g:ℤ)*a ∧ q=g*d := by
  let r := Rat.divInt p (q:ℤ)
  obtain ⟨c,hp,hd⟩ := Rat.num_den_mk (q := r) (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) rfl
  have hrd : 0 < (r.den : ℤ) := by exact_mod_cast r.pos
  have hqI : 0 < (q : ℤ) := by exact_mod_cast hq
  have hc : 0 < c := pos_of_mul_pos_left (hd ▸ hqI) hrd.le
  refine ⟨c.toNat,r.den,r.num,by omega,r.pos,r.reduced,?_,?_⟩
  · simpa [Int.toNat_of_nonneg hc.le] using hp
  · exact_mod_cast (by simpa [Int.toNat_of_nonneg hc.le] using hd :
        (q:ℤ)=(c.toNat:ℤ)*(r.den:ℤ))

/-- Extends a reduced two-sided finite-prime estimate to every nonzero numerator.
This transfer works for every irrational real admitting the reduced estimate. -/
theorem all_fractions_of_reduced {x ε : ℝ} (hx : Irrational x) (he : 0<ε)
    (P D : Finset ℕ)
    (hred : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p.natAbs.Coprime q →
      (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q|) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p ≠ 0 →
      (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hred
  obtain ⟨c,hc,H⟩ := bounded_denominator_gap x hx N
  have ht := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpos : 0 < c/(2*(|x|+1)) := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    ht.eventually_lt_const hpos] with q hq hhalf hsmall
  change (q:ℝ)^(-ε)<_ at hhalf hsmall
  have hq0 : 0<q := by omega
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
  intro p hp
  obtain ⟨g,d,a,hg,hd,hcop,hp',hq'⟩ := reduced_data (p:=p) hq0
  have hgR : 0 < (g:ℝ) := by exact_mod_cast hg
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : a ≠ 0 := by rintro rfl; simp_all
  have hpa : p.natAbs=g*a.natAbs := by rw [hp', Int.natAbs_mul]; simp
  have hratio : (p:ℝ)/q=(a:ℝ)/d := by rw [hp',hq']; push_cast; field_simp
  have part_le (S : Finset ℕ) (n : ℕ) (hn : 0<n) : (primePart S n:ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn (primePart_dvd S hn.ne')
  by_cases hNd : N≤d
  · rw [hratio,hpa,hq', primePart_mul _ hg.ne' (Int.natAbs_ne_zero.mpr ha),
      primePart_mul _ hg.ne' hd.ne']
    push_cast
    rw [Real.mul_rpow hgR.le hdR.le]
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
    have heff : (g:ℝ)*(g:ℝ)*(g:ℝ)^(-(2+ε)) ≤ 1 := by
      rw [← sq, ← Real.rpow_two, ← Real.rpow_add hgR,
        show (2:ℝ)+ -(2+ε) = -ε by ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hg1 (neg_nonpos.mpr he.le)
    have hxg : (primePart P g:ℝ)*(primePart D g:ℝ)*(g:ℝ)^(-(2+ε)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul (part_le P _ hg) (part_le D _ hg)
        (by positivity) hgR.le) (Real.rpow_nonneg hgR.le _)).trans heff
    have hh := mul_le_mul_of_nonneg_right hxg (by positivity :
      0 ≤ (primePart P a.natAbs:ℝ)*(primePart D d:ℝ)*(d:ℝ)^(-(2+ε)))
    apply lt_of_le_of_lt _ (hN d hNd a hcop)
    linarith only [hh]
  · have hgap := H d hd (by omega) a
    rw [← hratio] at hgap
    by_contra! hbad
    have hwt := mul_le_mul (part_le P _ (Int.natAbs_pos.mpr hp)) (part_le D _ hq0)
      (by positivity) (by positivity)
    have hbad' := hbad.trans (mul_le_mul_of_nonneg_right hwt (Real.rpow_nonneg hqR.le _))
    have hid : (p.natAbs:ℝ)*q*(q:ℝ)^(-(2+ε)) = |(p:ℝ)/q| * (q:ℝ)^(-ε) := by
      rw [abs_div, abs_of_pos hqR, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, show -(2+ε)=(-2:ℝ)+(-ε) by ring,
        Real.rpow_add hqR,Real.rpow_neg hqR.le,Real.rpow_two]; field_simp
    rw [hid] at hbad'
    have htri : |(p:ℝ)/q| ≤ |x| + |x-(p:ℝ)/q| := by
      simpa only [sub_sub_cancel] using abs_sub x (x-(p:ℝ)/q)
    have hmul := hbad'.trans (mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hqR.le _))
    have small := (lt_div_iff₀ (by positivity : 0<2*(|x|+1))).mp hsmall
    have htail := mul_le_mul_of_nonneg_left hhalf.le (abs_nonneg (x-(p:ℝ)/q))
    nlinarith only [hgap, small, hmul, htail, Real.rpow_nonneg hqR.le (-ε)]

end PiNormality.Ridout
