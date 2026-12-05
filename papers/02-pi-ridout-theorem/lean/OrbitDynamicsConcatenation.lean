import OrbitDynamicsSampling
namespace PiOrbitDynamics

def tile {A : Type*} {L : ℕ} (hL : 0<L) (v : Fin L → A) (n : ℕ) : A :=
  v ⟨n%L,Nat.mod_lt _ hL⟩

noncomputable def score {A : Type*} {L : ℕ} (hL : 0<L) (v : Fin L → A)
    {r : ℕ} (w : Fin r → A) : ℝ := blockSum (hit (tile hL v) w) 0 (L-r)/L

theorem score_bounds {A : Type*} {L : ℕ} (hL : 0<L) (v : Fin L → A)
    {r : ℕ} (w : Fin r → A) : 0 ≤ score hL v w ∧ score hL v w≤1 := by
  have b := bounds_sum (bounds_hit (tile hL v) w) 0 (L-r)
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  exact ⟨div_nonneg b.1 hp.le,(div_le_one hp).mpr (b.2.trans (by exact_mod_cast Nat.sub_le L r))⟩

def concatenate {A : Type*} {L : ℕ} (hL : 0<L) (M : ℕ) (sample : ℕ → Fin L → A) (n : ℕ) : A :=
  tile hL (sample ((n/L)%M)) n

theorem concatenate_period {A : Type*} {L : ℕ} (hL : 0<L) (M : ℕ) (sample : ℕ → Fin L → A)
    (n : ℕ) : concatenate hL M sample (n+M*L)=concatenate hL M sample n := by
  simp [concatenate,tile,Nat.add_mul_div_right _ _ hL]

theorem concatenate_score {A : Type*} {L M : ℕ} (hL : 0<L) (hM : 0<M)
    (sample : ℕ → Fin L → A) {r : ℕ} (w : Fin r → A) :
    |freq (concatenate hL M sample) w (M*L) -
      (∑ q ∈ Finset.range M, score hL (sample q) w)/(M:ℝ)|≤(r:ℝ)/L := by
  classical
  let X := concatenate hL M sample
  let S (q : ℕ) := blockSum (hit (tile hL (sample q)) w) 0 (L-r)
  have hblock (q : ℕ) (hq : q<M) :
      |blockSum (hit X w) (q*L) L - S q| ≤ r := by
    have hgood : blockSum (hit X w) (q*L) (L-r) = S q := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      have he (d : Fin r) : X (q*L+i+d)=tile hL (sample q) (0+i+d) := by
        have hd : i+d.val<L := by have := d.isLt;omega
        have heq : (q*L+(i+d.val))/L=q := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hL,Nat.div_eq_of_lt hd,Nat.zero_add]
        simp only [X,concatenate,tile,Nat.zero_add,Nat.add_assoc,heq,Nat.mod_eq_of_lt hq,Nat.mul_add_mod_self_right]
      simp only [hit,he]
    have hsplit : blockSum (hit X w) (q*L) L=blockSum (hit X w) (q*L) (L-r)+
        blockSum (hit X w) (q*L+(L-r)) (L-(L-r)) := by
      conv_lhs => rhs;rw [show L=(L-r)+(L-(L-r)) by omega]
      rw [split_sum]
    rw [hsplit,hgood,add_sub_cancel_left,abs_of_nonneg (bounds_sum (bounds_hit X w) _ _).1]
    exact (bounds_sum (bounds_hit X w) _ _).2.trans (by exact_mod_cast (show L-(L-r)≤r by omega))
  have hs (q : ℕ) (hq : q≤M) :
      |blockSum (hit X w) 0 (q*L) - ∑ i∈Finset.range q,S i| ≤ (q:ℝ)*r := by
    induction q with
    | zero => simp [blockSum]
    | succ q ih =>
      rw [Nat.succ_mul,split_sum,Nat.zero_add,Finset.sum_range_succ]
      have h := hblock q hq
      have h' := ih (by omega)
      rw [abs_le] at h h' ⊢
      push_cast;constructor <;> linarith
  have h := hs M le_rfl
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  change |blockSum (hit X w) 0 (M*L)/((M*L:ℕ):ℝ) -
    (∑ q∈Finset.range M,S q/(L:ℝ))/(M:ℝ)|≤_
  rw [← Finset.sum_div,div_div]
  push_cast;rw [mul_comm (L:ℝ),← sub_div,abs_div,abs_of_pos (mul_pos hMR hLR),div_le_div_iff₀ (mul_pos hMR hLR) hLR]
  nlinarith [mul_le_mul_of_nonneg_right h hLR.le]

end PiOrbitDynamics
