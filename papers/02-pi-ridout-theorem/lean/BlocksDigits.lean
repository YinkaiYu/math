import BlocksInitial
import BlocksFifteen

open Filter
namespace PiBlocks

private noncomputable def pref (x : ℝ) (b n : ℕ) : ℤ := ⌊x * (b:ℝ)^n⌋

private theorem digit_range (x : ℝ) {b : ℕ} (hb : 2≤b) (n : ℕ) :
    let d := pref x b (n+1) - (b:ℤ)*pref x b n
    0 ≤ d ∧ d < b := by
  intro d
  have hbR : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (x*(b:ℝ)^n)) hbR.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x*(b:ℝ)^n)) hbR
  have h0 : (b:ℤ)*pref x b n ≤ pref x b (n+1) := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [pref]
    rw [pow_succ]
    linarith only [hlo]
  have h1 : pref x b (n+1) < (b:ℤ)*pref x b n + b := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [pref]
    rw [pow_succ]
    linarith only [hhi]
  dsimp [d]
  omega

/-- The n-th base-b fractional digit, starting at n=0, in its finite alphabet. -/
noncomputable def digit (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : Fin b :=
  ⟨(pref x b (n+1) - (b:ℤ)*pref x b n).toNat, by
    obtain ⟨h0,h1⟩ := digit_range x hb n
    omega⟩

private theorem digit_cast (x : ℝ) {b : ℕ} (hb : 2≤b) (n : ℕ) :
    ((digit x hb n).val:ℤ) = pref x b (n+1) - (b:ℤ)*pref x b n :=
  Int.toNat_of_nonneg (digit_range x hb n).1

private theorem pref_diff (x : ℝ) {b : ℕ} (hb : 2≤b) (n m k : ℕ)
    (hm : Match (digit x hb) n m k) :
    pref x b (n+k) - pref x b (m+k) = (pref x b n-pref x b m)*(b:ℤ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (fun z : Fin b => (z.val:ℤ)) (hm k (by omega))
    simp only [digit_cast] at h
    have h' := ih fun t ht => hm t (by omega)
    rw [show n+(k+1)=n+k+1 by omega,show m+(k+1)=m+k+1 by omega,pow_succ]
    linear_combination h+(b:ℤ)*h'

private theorem match_approx {b t : ℕ} (hb : 2 ≤ b) (ht : 0 < t) (x : ℝ) (n k : ℕ)
    (h : Match (digit x hb) n (n+t) k) :
    ∃ p : ℤ, |x - (p:ℝ)/(((b^t-1 : ℕ):ℝ)*(b:ℝ)^n)| ≤ 1/(((b^t-1 : ℕ):ℝ)*(b:ℝ)^(n+k)) := by
  let p := pref x b (n+t) - pref x b n
  refine ⟨p, ?_⟩
  have hh := pref_diff x hb (n+t) n k (fun j hj => (h j hj).symm)
  change _ = p * _ at hh
  have hnat : 2 ≤ b^t := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ t by omega)
    simpa using hb.trans (by simpa using hh : b ≤ b^t)
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  let C := b^t-1
  have hc : 1 ≤ C := by dsimp [C]; omega
  have hcR : 0 < (C:ℝ) := by exact_mod_cast hc
  have hinc : (C:ℝ) = (b:ℝ)^t - 1 := by
    dsimp [C]
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hf1 := Int.floor_le (x*(b:ℝ)^(n+t+k))
  have hf2 := Int.floor_le (x*(b:ℝ)^(n+k))
  have hf3 := Int.lt_floor_add_one (x*(b:ℝ)^(n+t+k))
  have hf4 := Int.lt_floor_add_one (x*(b:ℝ)^(n+k))
  change (pref x b (n+t+k):ℝ) ≤ _ at hf1
  change (pref x b (n+k):ℝ) ≤ _ at hf2
  change _ < (pref x b (n+t+k):ℝ) + 1 at hf3
  change _ < (pref x b (n+k):ℝ) + 1 at hf4
  have hreal : (pref x b (n+t+k):ℝ) - pref x b (n+k) = (p:ℝ)*(b:ℝ)^k := by
    exact_mod_cast hh
  have hraw : |(x - (p:ℝ)/((C:ℝ)*(b:ℝ)^n)) * ((C:ℝ)*(b:ℝ)^(n+k))| ≤ 1 := by
    have hid : (x - (p:ℝ)/((C:ℝ)*(b:ℝ)^n)) * ((C:ℝ)*(b:ℝ)^(n+k)) =
        x*(b:ℝ)^(n+t+k) - x*(b:ℝ)^(n+k) - (p:ℝ)*(b:ℝ)^k := by
      rw [show n+t+k=n+k+t by omega, pow_add (b:ℝ) (n+k) t, pow_add (b:ℝ) n k]
      field_simp
      rw [hinc]
      ring
    rw [hid, ← hreal, abs_le]
    constructor <;> linarith
  have hpow : 0 < (b:ℝ)^(n+k) := pow_pos hb0 _
  change |x - (p:ℝ)/((C:ℝ)*(b:ℝ)^n)| ≤ _
  apply (le_div_iff₀ (mul_pos hcR hpow)).mpr
  simpa only [abs_mul, abs_of_pos (mul_pos hcR hpow)] using hraw

theorem roughly_separated {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (mixed : SmoothPartBound x b)
    {ε : ℝ} (hε : 0<ε) : ∃ N : ℕ, ∀ n t k : ℕ, 0<t → N ≤ n+t →
    Match (digit x hb) n (n+t) k → (k:ℝ) ≤ t + ε*(n+t) := by
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (mixed ε hε)
  refine ⟨2*Q+2, fun n t k ht hnt hm => ?_⟩
  have hbR : 1 < (b:ℝ) := by exact_mod_cast (by omega : 1<b)
  have hb0 := zero_lt_one.trans hbR
  have hc : 2 ≤ b^t := by
    have h := Nat.pow_le_pow_right (by omega : 0<b) (by omega : 1≤t)
    rw [pow_one] at h
    exact hb.trans h
  let C := b^t-1
  let q := C*b^n
  have hC : 0 < C := by dsimp [C]; omega
  have hq : 0 < q := Nat.mul_pos hC (pow_pos (by omega) _)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hle : Q ≤ q := by
    have hpow (a : ℕ) : a < b^a := Nat.lt_pow_self (by omega : 1<b)
    by_cases h : Q≤n
    · have hdiv : b^n ≤ q := by dsimp [q]; simpa using Nat.mul_le_mul_right (b^n) hC
      exact h.trans ((hpow n).le.trans hdiv)
    · have hdiv : C ≤ q := by dsimp [q]; simpa using Nat.mul_le_mul_left C (Nat.one_le_pow n b (by omega))
      have hq' : Q ≤ C := by dsimp [C]; have h := hpow t; omega
      exact hq'.trans hdiv
  obtain ⟨p,hp⟩ := match_approx hb ht x n k hm
  have hbound := hQ q hle n (dvd_mul_left _ _) p
  have hqcast : (q:ℝ) = (C:ℝ)*(b:ℝ)^n := by simp [q]
  rw [← hqcast] at hp
  have hupper : |x-(p:ℝ)/q| ≤ 1/((q:ℝ)*(b:ℝ)^k) := by
    convert hp using 1
    rw [hqcast,pow_add]
    ring
  have hmain := hbound.trans_le hupper
  have hlog := Real.log_lt_log (mul_pos (pow_pos hb0 _) (Real.rpow_pos_of_pos hqR _)) hmain
  rw [Real.log_mul (pow_pos hb0 _).ne' (Real.rpow_pos_of_pos hqR _).ne', Real.log_pow,
    Real.log_rpow hqR, one_div, Real.log_inv, Real.log_mul hqR.ne' (pow_pos hb0 _).ne', Real.log_pow] at hlog
  have hqb : (q:ℝ) ≤ (b:ℝ)^(n+t) := by
    rw [hqcast,pow_add,mul_comm ((b:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le (b^t) 1)) (pow_nonneg hb0.le _)
  have hlogq := Real.log_le_log hqR hqb
  rw [Real.log_pow, Nat.cast_add] at hlogq
  have hlogq' := mul_le_mul_of_nonneg_left hlogq (show 0 ≤ 1+ε by linarith)
  apply (mul_le_mul_iff_left₀ (Real.log_pos hbR)).mp
  nlinarith only [hlog.le,hlogq']

theorem separated_digits {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (mixed : SmoothPartBound x b) :
    Separated (digit x hb) := by
  intro ε hε
  let η := min (ε/16) (1/4)
  have he : 0<η := by dsimp [η]; positivity
  have he1 : η≤ε/16 := min_le_left _ _
  have he2 : η≤1/4 := min_le_right _ _
  obtain ⟨N,hN⟩ := roughly_separated hb mixed he
  obtain ⟨K,hK⟩ := exists_nat_gt (4*N/ε)
  refine ⟨K,fun k hk i j L hij hj _ hm => ?_⟩
  have hsmall := (div_lt_iff₀ hε).mp (hK.trans_le (show (K:ℝ)≤k by exact_mod_cast hk))
  have hen := mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg (α:=ℝ) N)
  have hek := mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α:=ℝ) k)
  have hjR : (j:ℝ)≤4*k := by exact_mod_cast hj
  have hej := mul_le_mul_of_nonneg_left hjR he.le
  by_cases hL : L<N
  · have hLR : (L:ℝ)≤N := by exact_mod_cast hL.le
    linarith [Nat.cast_nonneg (α:=ℝ) (j-i), Nat.cast_nonneg (α:=ℝ) N]
  have hm' : Match (digit x hb) (i+N) (i+N+(j-i)) (L-N) := by
    intro d hd
    have hz := hm (N+d) (by omega)
    convert hz using 1 <;> congr 1 <;> omega
  have h := hN (i+N) (j-i) (L-N) (by omega) (by omega) hm'
  rw [Nat.cast_sub (by omega : N≤L),Nat.cast_add,Nat.cast_sub hij.le] at h
  rw [Nat.cast_sub hij.le]
  linarith

/-- Explicit, arbitrarily large scales at which the actual digit sequence
has (2-δ)k distinct initial k-words, under the mixed bound. -/
theorem digit_initial_two {x : ℝ} {b : ℕ} (hb : 2≤b) (mixed : SmoothPartBound x b)
    (δ : ℝ) (hd : 0<δ) (K : ℕ) :
    ∃ k ≥ K, (2-δ)*k < firstRepeat (digit x hb) k :=
  initial_two (separated_digits hb mixed) δ hd K

end PiBlocks
