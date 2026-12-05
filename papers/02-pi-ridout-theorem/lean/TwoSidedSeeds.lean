import MixedProfile

open Filter
open scoped Topology BigOperators
namespace PiNormality.Ridout

def localOrder (P D : Finset ℕ) (p q l : ℕ) : ℕ :=
  (if l∈P then p.factorization l else 0) + (if l∈D then q.factorization l else 0)

private def numPrimes (P D : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact P.filter (fun l => l∉D ∨ ¬l ∣ q)

theorem localOrder_eq {P D : Finset ℕ} {p q l : ℕ} (hP : ∀ l∈P, Nat.Prime l)
    (hc : p.Coprime q) (hl : l∈P∪D) :
    localOrder P D p q l =
      if l∈numPrimes P D q then p.factorization l else q.factorization l := by
  classical
  by_cases hp : l∈P <;> by_cases hd : l∈D
  · by_cases hdv : l ∣ q
    · have hnp : ¬ l ∣ p := by
        intro hh
        have := Nat.dvd_gcd hh hdv
        rw [hc.gcd_eq_one] at this
        exact (hP l hp).not_dvd_one this
      simp [localOrder,numPrimes,hp,hd,hdv,Nat.factorization_eq_zero_of_not_dvd hnp]
    · simp [localOrder,numPrimes,hp,hd,hdv,Nat.factorization_eq_zero_of_not_dvd hdv]
  · simp [localOrder,numPrimes,hp,hd]
  · simp [localOrder,numPrimes,hp,hd]
  · simp [hp,hd] at hl

/-- The prime-power product can be expressed using a single valuation for
each prime of the union, including non-disjoint sets of primes. -/
theorem local_mass (P D : Finset ℕ) (hP : ∀ l∈P, Nat.Prime l)
    (hD : ∀ l∈D, Nat.Prime l) (p q : ℕ) :
    (∑ l∈P∪D, (localOrder P D p q l:ℝ)*Real.log l) =
      Real.log (primePart P p) + Real.log (primePart D q) := by
  classical
  have piece (S : Finset ℕ) (hS : ∀ l∈S, Nat.Prime l) (z : ℕ) :
      Real.log (primePart S z)=∑ l∈S, (z.factorization l:ℝ)*Real.log l := by
    unfold primePart
    push_cast
    rw [Real.log_prod (fun l hl => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS l hl).ne_zero))]
    simp_rw [Real.log_pow]
  have part (S : Finset ℕ) (hs : S⊆P∪D) (z : ℕ) :
      (∑ l∈P∪D, ((if l∈S then z.factorization l else 0 : ℕ):ℝ)*Real.log l) =
      ∑ l∈S, (z.factorization l:ℝ)*Real.log l := by
    simp only [apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero,ite_mul,zero_mul,←Finset.sum_filter]
    congr 1
    ext l
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun hl => hs hl
  simp only [localOrder,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [part P Finset.subset_union_left p,part D Finset.subset_union_right q,piece P hP,piece D hD]

/-- On counterexamples to the reduced two-sided bound, the numerator size is
uniformly at most eight times the denominator, after a finite threshold. -/
theorem bad_num_bound {P D : Finset ℕ} {ε : ℝ} (he : 0<ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ p : ℤ, p.natAbs.Coprime q →
      |Real.pi-(p:ℝ)/q| ≤ (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) →
      p≠0 ∧ (p.natAbs:ℝ) ≤ 8*q := by
  have hv := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨max N 2,fun q hq p hcop bad => ?_⟩
  have hq' : 2≤q := by omega
  have hqR : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hp0 : p≠0 := by rintro rfl; simp at hcop; omega
  have hpn : p.natAbs≠0 := by simpa using hp0
  have ha : (primePart P p.natAbs:ℝ) ≤ p.natAbs := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hpn) (primePart_dvd P hpn)
  have hb : (primePart D q:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (show 0<q by omega) (primePart_dvd D (by omega))
  have hab := mul_le_mul ha hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbd := bad.trans (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hqR.le _))
  have hid : (p.natAbs:ℝ)*q*(q:ℝ)^(-(2+ε)) = ((p.natAbs:ℝ)/q)*(q:ℝ)^(-ε) := by
    rw [show -(2+ε)=(-2:ℝ)+(-ε) by ring,Real.rpow_add hqR,Real.rpow_neg hqR.le,Real.rpow_two]
    field_simp
  rw [hid] at hbd
  have small : (q:ℝ)^(-ε) < 1/2 := hN q (by omega)
  have hhalf := hbd.trans (mul_le_mul_of_nonneg_left small.le (div_nonneg (Nat.cast_nonneg _) hqR.le))
  have htri : |(p:ℝ)/q| ≤ |Real.pi-(p:ℝ)/q|+Real.pi := by
    calc
      _ = |Real.pi - (Real.pi - (p:ℝ)/q)| := by ring_nf
      _ ≤ |Real.pi|+|Real.pi-(p:ℝ)/q| := abs_sub _ _
      _ = _ := by rw [abs_of_pos Real.pi_pos]; ring
  rw [abs_div,abs_of_pos hqR,← Int.cast_abs,←Int.natCast_natAbs] at htri
  simp only [Int.cast_natCast] at htri
  exact ⟨hp0,(div_le_iff₀ hqR).mp (by linarith [Real.pi_lt_four])⟩

/-- Infinite pigeonhole on the finite number of possible orientations.
This fixes numerator/denominator disjointness for all subsequent precision levels. -/
theorem cofinal_orientation {P D : Finset ℕ} {ε : ℝ} (he : 0<ε)
    (hP : ∀ l∈P, Nat.Prime l)
    (bad : ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, p.natAbs.Coprime q ∧
      |Real.pi-(p:ℝ)/q| ≤ (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε))) :
    ∃ U ⊆ P, ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, 8≤q ∧ p≠0 ∧ (p.natAbs:ℝ) ≤ 8*q ∧
      |Real.pi-(p:ℝ)/q| ≤ (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε)) ∧
      ∀ l∈P∪D, localOrder P D p.natAbs q l =
        if l∈U then p.natAbs.factorization l else q.factorization l := by
  classical
  obtain ⟨N,hN⟩ := bad_num_bound (P:=P) (D:=D) he
  choose q hq p hcop hbad using fun j => bad (max (max N 8) j)
  have hFreq : ∃ᶠ j : ℕ in atTop, ∃ U∈P.powerset, U=numPrimes P D (q j) :=
    (Eventually.of_forall (fun j => ⟨numPrimes P D (q j),Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩)).frequently
  obtain ⟨U,hU,h⟩ := (frequently_exists_finset _).mp hFreq
  refine ⟨U,Finset.mem_powerset.mp hU,fun Q => ?_⟩
  obtain ⟨j,hj,hQ⟩ := (h.and_eventually (eventually_ge_atTop Q)).exists
  have hb := hN (q j) (by have := hq j; omega) (p j) (hcop j) (hbad j)
  refine ⟨q j,by have := hq j; omega,p j,by have := hq j; omega,hb.1,hb.2,hbad j,?_⟩
  simpa [hj] using fun l hl => localOrder_eq hP (hcop j) hl

end PiNormality.Ridout
