import BlocksOrbit

open Filter
namespace PiBlocks

/-- One-sided mixed approximation, allowing any power of the base dividing q. -/
def SmoothPartBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, b^n ∣ q → ∀ p : ℤ,
    (b:ℝ)^n * (q:ℝ)^(-(2+ε)) < |x-(p:ℝ)/q|

private theorem incompatible {x : ℝ} {b i t a k l C Q : ℕ} (hb : 2 ≤ b)
    (ht : 5 ≤ t) (htQ : Q ≤ t) (hi : i ≤ C*t) (hk : 1 ≤ k)
    (ha : a+2*(k+l)<15)
    (low : ∀ q : ℕ, Q≤q → ∀ n : ℕ, b^n ∣ q → ∀ p : ℤ,
      (b:ℝ)^n * (q:ℝ)^(-(2+1/(2*((C:ℝ)+15)))) < |x-(p:ℝ)/q|)
    (h : Rule (block x b i t) a k l) : False := by
  let B := b^t
  let r := (B^k-1)*(B^l+1)
  let s := b^(i+a*t)
  let q := s*r
  let ε : ℝ := 1/(2*((C:ℝ)+15))
  let d := k+l
  have bpos : 0<b := by omega
  have hB : t<B := Nat.lt_pow_self (by omega : 1 < b)
  have hB0 : 0<B := by omega
  have hBk : B ≤ B^k := by simpa using (Nat.pow_le_pow_right hB0 hk)
  have hr : B-1 ≤ r := Nat.le_trans (Nat.sub_le_sub_right hBk 1) <| by
    dsimp [r]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hq : r≤q := by dsimp [q]; exact Nat.le_mul_of_pos_left _ (pow_pos bpos _)
  have hqQ : Q≤q := by omega
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hrpos : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hspos : 0 < (s:ℝ) := by exact_mod_cast (pow_pos bpos (i+a*t))
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB0
  have hqR : (q:ℝ)=(s:ℝ)*r := by simp [q]
  have hsR : (s:ℝ)=(b:ℝ)^(i+a*t) := by simp [s]
  have hBd : r ≤ 2*B^d := by
    dsimp [r,d]
    calc
      (B^k-1)*(B^l+1) ≤ B^k*(B^l+B^l) := by
        exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add_left (Nat.one_le_pow _ _ hB0) _)
      _ = 2*B^(k+l) := by rw [pow_add]; ring
  have hsB : s ≤ B^(C+a) := by
    dsimp [s,B]
    rw [←pow_mul]
    apply Nat.pow_le_pow_right bpos
    nlinarith
  have hqB : q ≤ 2*B^(C+15) := by
    calc
      q ≤ B^(C+a)*(2*B^d) := Nat.mul_le_mul hsB hBd
      _ = 2*B^(C+a+d) := by rw [pow_add]; ring
      _ ≤ 2*B^(C+15) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hB0 (by dsimp [d]; omega))
  obtain ⟨p,hp⟩ := block_approx x hb h
  change |x*(q:ℝ)-p| * (B:ℝ)^(d+1) ≤ 2 at hp
  have hp' : |x-(p:ℝ)/q| * (q:ℝ)*(B:ℝ)^(d+1) ≤ 2 := by
    have he : (x-(p:ℝ)/q)*(q:ℝ) = x*q-p := by field_simp
    calc
      _ = |(x-(p:ℝ)/q)*(q:ℝ)| * (B:ℝ)^(d+1) := by rw [abs_mul,abs_of_pos hqpos]
      _ ≤ 2 := by rw [he]; exact hp
  have hm := low q hqQ (i+a*t) (dvd_mul_right s r) p
  rw [←hsR] at hm
  change (s:ℝ)*(q:ℝ)^(-(2+ε))<_ at hm
  have hprod := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm hqpos) (pow_pos hBR (d+1))).trans_le hp'
  have hlog := Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hqpos.ne',
    Real.log_mul hspos.ne' (by positivity),Real.log_rpow hqpos,Real.log_pow] at hlog
  have hqr : Real.log q=Real.log s+Real.log r := by rw [hqR,Real.log_mul hspos.ne' hrpos.ne']
  have lr := Real.log_le_log hrpos (show (r:ℝ)≤2*(B:ℝ)^d by exact_mod_cast hBd)
  have lq := Real.log_le_log hqpos (show (q:ℝ)≤2*(B:ℝ)^(C+15) by exact_mod_cast hqB)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lr lq
  have lB : 5*Real.log 2 ≤ Real.log B := by
    have h5 : (2:ℕ)^5≤B := by
      exact (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right bpos ht)
    have z := Real.log_le_log (show 0<(2:ℝ)^5 by norm_num) (show (2:ℝ)^5≤B by exact_mod_cast h5)
    simpa [Real.log_pow] using z
  have he : 0≤ε := by dsimp [ε]; positivity
  have he2 : ε≤1/2 := by dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α:=ℝ) C]
  have heC : ε*((C:ℝ)+15)=1/2 := by dsimp [ε]; field_simp
  have le := mul_le_mul_of_nonneg_left lq he
  have le2 := mul_le_mul_of_nonneg_right he2 (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  push_cast at hlog le
  nlinarith [congrArg (· * Real.log B) heC]

/-- Every sufficiently wide fifteen-block window near the origin requires
at least three distinct templates, under the stated mixed denominator bound. -/
theorem fifteen_blocks {x : ℝ} {b : ℕ} (hb : 2≤b) (mixed : SmoothPartBound x b)
    (C : ℕ) : ∃ T : ℕ, ∀ t ≥ T, ∀ i ≤ C*t, ∀ u v : ℤ,
    ∃ j < 15, block x b i t j ≠ u ∧ block x b i t j ≠ v := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (mixed (1/(2*((C:ℝ)+15))) (by positivity))
  refine ⟨max Q 5, fun t ht i hi u v => ?_⟩
  by_contra! h
  obtain ⟨a,k,l,hm,ha,hr⟩ := fifteen_certificate (block x b i t) u v (fun j hj => by
    by_cases he : block x b i t j = u
    · exact Or.inl he
    · exact Or.inr (h j hj he))
  exact incompatible hb (by omega) (by omega) hi (pair_bounds hm).1 ha hQ hr

end PiBlocks
