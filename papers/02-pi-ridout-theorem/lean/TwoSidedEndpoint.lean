import TwoSidedProfile
import TwoSidedMargin
import TwoSidedArithmetic

open Filter OAI OAI.PiExponent PiNormality.MixedParameters PiNormality.MixedComparison
namespace PiNormality.Ridout

/-- The two-sided finite-prime Ridout inequality for π, with independent sets
of numerator and denominator primes. All reduced fractions are allowed. -/
theorem two_sided_of_interpolation
    (geometry : ∀ {b : Profile} {ν : ℝ} (d : FixedData b ν) (L : ℝ),
      ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin)
    (P D : Finset ℕ) (hP : ∀ l∈P, Nat.Prime l)
    (hD : ∀ l∈D, Nat.Prime l) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, p.natAbs.Coprime q →
      (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) < |Real.pi-(p:ℝ)/q| := by
  classical
  by_contra hf
  rw [eventually_atTop] at hf
  push_neg at hf
  obtain ⟨U,_,t,ht,ht2,hseq⟩ := twoSided_profile hε P D hP hD hf
  let S := P∪D
  let useNum := fun l : ℕ => decide (l∈U)
  let s := 2+ε/2
  let ν := s-∑ l∈S,t l
  have hν : 0<ν := by dsimp [ν,s,S]; linarith
  obtain ⟨B⟩ := exists_parameters s (by dsimp [s]; linarith)
  let a := (B.A:ℝ)*(1-B.eta)
  have ha : 0≤a := mul_nonneg B.A_pos.le (sub_nonneg.mpr B.eta_lt_one.le)
  have ha1 : a≤1 := (mul_le_of_le_one_right B.A_pos.le (by linarith only [B.eta_pos])).trans B.A_lt_one.le
  obtain ⟨δ,hδ,hgap,hwidth,hup⟩ := twoSided_margin S t s a B.theta ha ha1
    B.theta_pos.le B.theta_lt_one.le B.gap_pos
  let lo := fun l => max 0 (t l-δ)
  let hi := fun l => t l+δ
  let b := bilateralProfile S useNum lo hi
  have hL0 (l : ℕ) (_ : l∈S) : 0≤lo l := le_max_left _ _
  have cofinal (Q : ℕ) : ∃ p : ℤ, ∃ q : ℕ, Q≤q ∧
      |Real.pi-(p:ℝ)/q| ≤ (q:ℝ)^(-ν) ∧ b.accepts p q := by
    obtain ⟨q,hq,p,_,_,happ,hpr⟩ := hseq δ hδ Q
    refine ⟨p,q,hq,happ,?_⟩
    intro l hl
    simpa only [sideFactor,useNum,decide_eq_true_eq,lo,hi] using hpr l hl
  obtain ⟨d⟩ := exists_data b ν Arithmetic.lcmConstant collisionConstant
    hν Arithmetic.lcmConstant_pos PiNormality.RestrictedComparison.collisionConstant_pos
    B (eventually_NumDimensionMargin B) hgap cofinal
  have hcoef : 0≤ν+b.upper-1 := by
    change 0 ≤ s-(∑ l∈S,t l)+(∑ l∈S,(t l+δ))-1
    dsimp [s]; linarith
  apply incompatible_with_rank_and_row_floor d hν.le hcoef _ _ (geometry d)
  · exact fun _ hx hxθ => twoSided_row_floor d.base (Finset.sum_nonneg hL0) hwidth hx hxθ
  · exact bilateral_minor_lower S (fun l hl => (Finset.mem_union.mp hl).elim (hP l) (hD l))
      useNum lo hi hL0 d

end PiNormality.Ridout
