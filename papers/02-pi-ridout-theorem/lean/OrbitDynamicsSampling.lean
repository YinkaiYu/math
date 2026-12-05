import OrbitDynamics

open Filter
open scoped Topology
namespace PiOrbitDynamics

/-- Equal-weight finite sampling approximates the expectation of every [0,1]-valued
test simultaneously, for any probability mass function on a finite space. -/
theorem finite_sampler {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ a, 0≤p a) (hs : ∑ a,p a = 1) {ε : ℝ} (hε : 0<ε) :
    ∃ (M : ℕ) (sample : ℕ → A), 0<M ∧ ∀ g : A → ℝ, (∀ a, 0≤g a ∧ g a≤1) →
      |(∑ i∈Finset.range M,g (sample i))/(M:ℝ) - ∑ a,p a*g a|≤ε := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card A:ℝ)/ε)
  let c (a : A) := ⌊(N:ℝ)*p a⌋₊+1
  let M := ∑ a,c a
  have hM : 0<M := Finset.sum_pos (fun a _ => Nat.succ_pos _) Finset.univ_nonempty
  let e : Fin M ≃ (Σ a, Fin (c a)) := Fintype.equivOfCardEq (by simp [M,Fintype.card_sigma])
  let sample (i : ℕ) := (e ⟨i%M,Nat.mod_lt i hM⟩).1
  have sample_sum (g : A → ℝ) : (∑ i∈Finset.range M,g (sample i))=∑ a,(c a:ℝ)*g a := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hh := e.sum_comp (fun a => g a.1)
    simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    simpa [sample,Nat.mod_eq_of_lt] using hh
  have hc (a : A) : (N:ℝ)*p a≤c a ∧ (c a:ℝ)≤N*p a+1 := by
    dsimp [c];push_cast
    exact ⟨(Nat.lt_floor_add_one _).le,by linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hp a))]⟩
  have hcN : (N:ℝ)≤M := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => (hc a).1)
    simpa [M,← Finset.mul_sum,hs] using hh
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  refine ⟨M,sample,hM,fun g hg => ?_⟩
  let z := ∑ a,p a*g a
  have hz0 : 0≤z := Finset.sum_nonneg (fun a _ => mul_nonneg (hp _) (hg _).1)
  have hz1 : z≤1 := by
    rw [←hs]
    exact Finset.sum_le_sum (fun a _ => mul_le_of_le_one_right (hp _) (hg _).2)
  have hab (a : A) : |((c a:ℝ)-N*p a)*(g a-z)|≤1 := by
    have hbounds := hc a
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤(c a:ℝ)-N*p a)]
    have hh : |g a-z|≤1 := abs_le.mpr ⟨by linarith [(hg a).1],by linarith [(hg a).2]⟩
    nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0≤(c a:ℝ)-N*p a)]
  have hsum := (Finset.abs_sum_le_sum_abs (fun a => ((c a:ℝ)-N*p a)*(g a-z)) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hab a))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  have he : (∑ a,((c a:ℝ)-N*p a)*(g a-z))=(∑ a,(c a:ℝ)*g a)-(M:ℝ)*z := by
    have hsum' (a : A) : ((c a:ℝ)-N*p a)*(g a-z)=(c a:ℝ)*g a-(c a:ℝ)*z-N*(p a*g a)+(N*z)*p a := by ring
    simp only [hsum',Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hs,mul_one]
    dsimp [M,z];push_cast;ring
  rw [he] at hsum
  rw [sample_sum]
  change |_/(M:ℝ)-z|≤_
  rw [div_sub' hM'.ne',abs_div,abs_of_pos hM',div_le_iff₀ hM']
  exact hsum.trans ((div_lt_iff₀ hε).mp hN).le |>.trans (by nlinarith [mul_le_mul_of_nonneg_right hcN hε.le])

end PiOrbitDynamics
