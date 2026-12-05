import SparseWordComplexity
import Mathlib.Analysis.Real.OfDigits

namespace PiBlocks.Kempner

/-- Binary digit 1 precisely at one-based positions 2, 4, 8, ... . -/
noncomputable def word (n : ℕ) : Fin 2 := by
  classical exact if ∃ m : ℕ, 0 < m ∧ n + 1 = 2^m then 1 else 0

private theorem no_power_between {n k : ℕ} (lo : 2^k < n) (hi : n < 2^(k+1)) :
    ¬∃ m : ℕ, 0 < m ∧ n = 2^m := by
  rintro ⟨m, _, rfl⟩
  by_cases h : m ≤ k
  · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) h)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1 ≤ m))) hi

private theorem single {n k : ℕ} (lo : 2^k < n+1) (hi : n+1 < 2^(k+2)) :
    word n = if n+1 = 2^(k+1) then 1 else 0 := by
  classical
  unfold word
  by_cases eq : n+1 = 2^(k+1)
  · simp [eq]
  · rcases lt_or_gt_of_ne eq with h|h
    · simp [eq,no_power_between lo h]
    · simp [eq,no_power_between (k:=k+1) h hi]

private theorem scale_bound (k n : ℕ) (lo : 2*2^k ≤ n+1) (hi : n+1 < 4*2^k) :
    2*firstRepeat word n ≤ 3*(n+1) := by
  let a : ℕ := 2^k
  have ha : 0 < a := by dsimp [a]; positivity
  change 2*a ≤ n+1 at lo
  change n+1 < 4*a at hi
  have p1 : 2^(k+1) = 2*a := by dsimp [a]; ring
  have p2 : 2^(k+2) = 4*a := by dsimp [a]; ring
  have p3 : 2^(k+3) = 8*a := by dsimp [a]; ring
  by_cases small : n < 3*a
  · have hm : Match word a (3*a) n := by
      intro h hh
      rw [single (k:=k) (by change a < a+h+1; omega) (by rw [p2]; omega),
        single (k:=k+1) (by rw [p1]; omega) (by rw [show k+1+2=k+3 by omega,p3]; omega)]
      rw [p1, show k+1+1=k+2 by omega,p2]
      split_ifs <;> first | rfl | omega
    have hj := first_le (by omega : a<3*a) hm
    omega
  · have hm : Match word (4*a) (4*a+1) n := by
      intro h hh
      have wzero (u : ℕ) (h1 : 4*a<u+1) (h2 : u+1<8*a) : word u=0 := by
        classical
        exact ite_eq_right (no_power_between (k:=k+2) (p2 ▸ h1)
          (by rw [show k+2+1=k+3 by omega,p3]; exact h2))
      rw [wzero _ (by omega) (by omega), wzero _ (by omega) (by omega)]
    have hj := first_le (by omega : 4*a<4*a+1) hm
    omega

/-- A finite-length upper bound on the first repeat in the Kempner word. -/
theorem firstRepeat_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * firstRepeat word n ≤ 3 * (n+1) := by
  generalize hh : Nat.log 2 (n+1) = j
  have hp := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  have hz := Nat.log_pos (by decide : 1 < 2) (by omega : 2≤n+1)
  rw [hh] at hp hl hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  apply scale_bound k
  · simpa [pow_succ,Nat.mul_comm] using hp
  · simpa only [pow_succ, show ∀ x : ℕ, x*2*2=4*x by intro x; omega] using hl

theorem eventually_firstRepeat_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (firstRepeat word n : ℝ) ≤ (3/2+ε)*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((3/2 : ℝ)/ε)
  refine ⟨N+1, fun n hn => ?_⟩
  have h : (3/2 : ℝ) < (n:ℝ)*ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast (show N≤n by omega)))
  have bound := firstRepeat_bound (n:=n) (by omega)
  have : 2*(firstRepeat word n:ℝ) ≤ 3*((n:ℝ)+1) := by exact_mod_cast bound
  linarith

/-- The original Kmošek–Shallit normalization, with the first exponent equal to 2. -/
noncomputable def number : ℝ := ∑' m : ℕ, ((2 : ℝ) ^ (2^(m+1) : ℕ))⁻¹

theorem ofDigits_word_eq : Real.ofDigits word = number := by
  classical
  let idx := fun m : ℕ => 2^(m+1)-1
  have pos (m : ℕ) : 0 < 2^(m+1) := by positivity
  have val (m : ℕ) : idx m + 1 = 2^(m+1) := by dsimp [idx]; have := pos m; omega
  have inj : Function.Injective idx := by
    intro m n eq
    have h : (2:ℕ)^(m+1)=2^(n+1) := by rw [←val,←val,eq]
    have := Nat.pow_right_injective (by decide : 2≤2) h
    omega
  have support : Function.support (Real.ofDigitsTerm word) ⊆ Set.range idx := by
    intro n hn
    by_contra h
    have none : ¬∃ m : ℕ, 0<m ∧ n+1=2^m := by
      rintro ⟨m,hm,hv⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      exact h ⟨j,by dsimp [idx]; omega⟩
    exact hn (by simp [Real.ofDigitsTerm,word,none])
  unfold number Real.ofDigits
  rw [← inj.tsum_eq support]
  apply tsum_congr
  intro m
  have hw : word (idx m) = 1 := by
    classical
    change (if ∃ j : ℕ, 0<j ∧ idx m+1=2^j then (1 : Fin 2) else 0) = 1
    exact ite_eq_left ⟨m+1,by omega,val m⟩
  simp [Real.ofDigitsTerm,hw,val]

private noncomputable def tail (n : ℕ) : ℝ := Real.ofDigits (fun i => word (i+n))

private theorem tail_lt_one (n : ℕ) : tail n < 1 := by
  classical
  let j := 2^(n+1)-n
  have jl := Nat.lt_two_pow_self (n:=n+1)
  have jval : j+n=2^(n+1) := by dsimp [j]; omega
  have zero : word (j+n)=0 := by
    exact ite_eq_right (no_power_between (k:=n+1) (by omega) (by rw [pow_succ (n:= n+1)]; omega))
  change Real.ofDigits (fun i => word (i+n)) < 1
  rw [←Real.ofDigits_const_last_eq_one 1]
  unfold Real.ofDigits
  refine Summable.tsum_lt_tsum (i:=j) ?_ ?_ Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro i
    simp only [Real.ofDigitsTerm]
    gcongr
    norm_cast
    exact Nat.le_of_lt_succ (word (i+n)).isLt
  · simp [Real.ofDigitsTerm,zero]

private noncomputable def numerator : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*numerator n + (word n).val

private theorem tail_step (n : ℕ) : 2*tail n = (word n).val + tail (n+1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => word (i+n)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, Nat.cast_ofNat] at h
  have heq : (fun i : ℕ => word (i+1+n)) = fun i => word (i+(n+1)) := by
    funext i
    congr 1
    omega
  rw [heq] at h
  change tail n = _ + _ * tail (n+1) at h
  linarith

private theorem scaled (n : ℕ) : number * 2^n = numerator n + tail n := by
  induction n with
  | zero => simp [numerator,tail,ofDigits_word_eq]
  | succ n ih =>
    rw [pow_succ,←mul_assoc,ih]
    simp only [numerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [tail_step n]

/-- The support word used by the finite combinatorial proof is exactly the
ordinary binary expansion of the defining series. -/
theorem number_digits : Real.digits number 2 = word := by
  funext n
  have h0 := Real.ofDigits_nonneg (fun i => word (i+(n+1)))
  change 0 ≤ tail (n+1) at h0
  have h1 := tail_lt_one (n+1)
  have floorEq : ⌊number*2^(n+1)⌋₊=numerator (n+1) := by
    rw [scaled]
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩
  apply Fin.ext
  change (Fin.ofNat 2 ⌊number*(2:ℝ)^(n+1)⌋₊).val = (word n).val
  rw [Fin.val_ofNat,floorEq]
  simp [numerator,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (word n).isLt]

theorem eventually_firstRepeat_number (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (firstRepeat (Real.digits number 2) n : ℝ) ≤ (3/2+ε)*n := by
  rw [number_digits]
  exact eventually_firstRepeat_le ε hε

/-- The total number of length-n blocks of the binary expansion is also
bounded away from the coefficient 2. -/
theorem number_complexity_bound {n : ℕ} (hn : 2≤n) :
    3 * complexity (Real.digits number 2) n ≤ 5*n+3 := by
  classical
  rw [number_digits]
  let enc := fun d : Fin 2 => decide (d ≠ 0)
  have he : Function.Injective enc := by decide +revert
  let w := fun i => enc (word i)
  have power (i : ℕ) (h : w i=true) : ∃ e : ℕ, i+1=2^e := by
    by_contra none
    have hz : ¬∃ m : ℕ, 0<m ∧ i+1=2^m := fun ⟨m,_,hm⟩ => none ⟨m,hm⟩
    simp [w,enc,word,hz] at h
  have orig := sparse_power_complexity w power hn
  let f := fun i : ℕ => (fun t : Fin n => word (i+t))
  let g := fun i : ℕ => (fun t : Fin n => w (i+t))
  let map : Set.range f → Set.range g := fun v => ⟨fun t => enc (v.val t),by
    obtain ⟨i,hi⟩ := v.property
    exact ⟨i,by rw [←hi]⟩⟩
  have inj : Function.Injective map := by
    intro u v h
    apply Subtype.ext
    funext t
    exact he (congrArg (fun z : Set.range g => z.val t) h)
  exact (Nat.mul_le_mul_left 3 (Nat.card_le_card_of_injective map inj)).trans orig

end PiBlocks.Kempner
