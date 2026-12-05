import BlocksWindows

open Filter
open scoped Topology
namespace PiBlocks

/-- Hamming distance between two infinite words, restricted to their first N digits. -/
def hamming (s d : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => s j ≠ d j)).card

theorem hamming_mono (s d : ℕ → ℤ) : Monotone (hamming s d) := by
  intro i j hij
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hij)

theorem hamming_succ {s d : ℕ → ℤ} {t : ℕ} (h : s t ≠ d t) :
    hamming s d (t+1) = hamming s d t + 1 := by
  simp [hamming, Finset.range_add_one, Finset.filter_insert, h]

/-- If every multiplicative interval contains a discrepancy, N is bounded
exponentially in the number of discrepancies before N. -/
private theorem count_geometric {s d : ℕ → ℤ} {M : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hit : ∀ n ≥ M, ∃ t : ℕ, n ≤ t ∧ ((t + 1 : ℕ) : ℝ) ≤ r * n ∧ s t ≠ d t) (N : ℕ) :
    (N : ℝ) ≤ M * r ^ (hamming s d N + 1) := by
  classical
  let step (n : ℕ) : ℕ := if h : M ≤ n then (hit n h).choose + 1 else M
  have hstep (n : ℕ) (hn : M ≤ n) :
      n < step n ∧ (step n : ℝ) ≤ r * n ∧ s (step n - 1) ≠ d (step n - 1) := by
    simp only [step, dite_eq_left hn, Nat.add_sub_cancel]
    have ht := (hit n hn).choose_spec
    exact ⟨by omega, ht.2.1, ht.2.2⟩
  let a : ℕ → ℕ := Nat.rec M (fun _ prev => step prev)
  have ha (j : ℕ) : a (j+1) = step (a j) := rfl
  have hMa : ∀ j, M ≤ a j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hstep (a j) ih).1.le
  have hlen : ∀ j : ℕ, (Nat.cast (R := ℝ) (a j)) ≤ (M : ℝ) * r ^ j := by
    intro j
    induction j with
    | zero => simp [a]
    | succ j ih =>
      calc
        _ ≤ r * Nat.cast (R := ℝ) (a j) := (hstep (a j) (hMa j)).2.1
        _ ≤ r * (M * r ^ j) := mul_le_mul_of_nonneg_left ih hr
        _ = _ := by rw [pow_succ]; ring
  have hcnt : ∀ j, j ≤ hamming s d (a j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hh := hstep (a j) (hMa j)
      have hlt : a j < a (j+1) := hh.1
      have hfinal : s (a (j+1)-1) ≠ d (a (j+1)-1) := hh.2.2
      have hc := hamming_succ hfinal
      rw [show a (j+1) - 1 + 1 = a (j+1) by omega] at hc
      have hcomp := hamming_mono s d (show a j ≤ a (j+1) - 1 by omega)
      omega
  let K := hamming s d N
  have hlt : N < a (K+1) := by
    by_contra! hh
    have hc := (hcnt (K+1)).trans (hamming_mono s d hh)
    change K + 1 ≤ K at hc
    omega
  exact (show (N : ℝ) ≤ a (K+1) by exact_mod_cast hlt.le).trans (hlen (K+1))


/-- A fixed point of a k-uniform substitution on a binary alphabet. The
entry j of the image of a letter is indexed by Fin k. -/
def FixedBinary {k : ℕ} (σ : Bool → Fin k → Bool) (x : ℕ → Bool) : Prop :=
  ∀ n : ℕ, ∀ j : Fin k, x (n*k+j) = σ (x n) j

private theorem substituted_word {k : ℕ} (hk : 0<k) {σ : Bool → Fin k → Bool}
    {x : ℕ → Bool} (hx : FixedBinary σ x) (j : ℕ) {m n : ℕ} (he : x m=x n) :
    ∀ r < k^j, x (m*k^j+r) = x (n*k^j+r) := by
  induction j with
  | zero =>
    intro r hr
    have h0 : r=0 := by simpa using hr
    simpa [h0] using he
  | succ j ih =>
    intro r hr
    let h := r/k
    let d : Fin k := ⟨r%k,Nat.mod_lt _ hk⟩
    have hd : h<k^j := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [pow_succ] using hr)
    have eq (m : ℕ) : m*k^(j+1)+r=(m*k^j+h)*k+d := by
      have hd' : h*k+d=r := by simpa [h,d,Nat.mul_comm] using Nat.div_add_mod r k
      rw [pow_succ,Nat.add_mul,←Nat.mul_assoc, Nat.add_assoc,hd']
    rw [eq,eq,hx,hx,ih h hd]

/-- An arbitrary one-letter coding of a fixed binary k-uniform substitution
has at most two aligned templates at every scale k^j. -/
theorem twoTemplates_of_binary_substitution {k : ℕ} (hk : 0<k) (b : ℕ)
    {σ : Bool → Fin k → Bool} {x : ℕ → Bool} (hx : FixedBinary σ x)
    (coding : Bool → ℤ) : TwoTemplates b k (coding ∘ x) := by
  classical
  intro j
  let val := fun m : ℕ => wordValue b (coding ∘ x) (m*k^j) (k^j)
  have eq (m n : ℕ) (h : x m=x n) : val m=val n := by
    have part (t : ℕ) (ht : t≤k^j) :
        wordValue b (coding ∘ x) (m*k^j) t=wordValue b (coding ∘ x) (n*k^j) t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [wordValue,wordValue,ih (by omega)]
        simp only [Function.comp_apply,substituted_word hk hx j h t (by omega : t<k^j)]
    exact part _ le_rfl
  let rep := fun d : Bool => if h : ∃ n, x n=d then val h.choose else 0
  have hr (m : ℕ) : val m=rep (x m) := by
    have h : ∃ n, x n=x m := ⟨m,rfl⟩
    simp only [rep,dite_eq_left h]
    exact eq _ _ h.choose_spec.symm
  refine ⟨rep false,rep true,fun m => ?_⟩
  change val m=rep false ∨ val m=rep true
  have hm := hr m
  cases h : x m <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

/-- The threshold is uniform over all comparison sequences, even when the
comparison sequence itself is chosen anew at each N. -/
theorem uniform_hamming_of_smooth {b k : ℕ} (hb : 2≤b) (hk : 2≤k)
    (mixed : SmoothPartBound Real.pi b) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℤ, TwoTemplates b k w →
      B*Real.log N ≤ hamming (PiPower.fractionalDigit Real.pi b) w N := by
  let C := max 1 B
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  let r := Real.exp (1/(2*C))
  have hr : 1<r := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨M,hM,hwindow⟩ := template_window_of_smooth hb mixed hk hr
  have hloglim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hloglim.eventually_ge_atTop (2*Real.log (M:ℝ)+1/C),
    eventually_ge_atTop (2:ℕ)] with N hlarge hN
  intro w hw
  let K := hamming (PiPower.fractionalDigit Real.pi b) w N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hln : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have h := Real.log_le_log hn (count_geometric (zero_lt_one.trans hr).le
    (fun n hn => hwindow n hn w hw) N)
  rw [Real.log_mul hM'.ne' (pow_pos (zero_lt_one.trans hr) _).ne',Real.log_pow,
    show Real.log r=1/(2*C) from Real.log_exp _] at h
  change Real.log (N:ℝ) ≤ Real.log (M:ℝ)+((K+1:ℕ):ℝ)*(1/(2*C)) at h
  push_cast at h
  change 2*Real.log (M:ℝ)+1/C ≤ Real.log (N:ℝ) at hlarge
  have hleft := mul_le_mul_of_nonneg_left hlarge hC.le
  have hright := mul_le_mul_of_nonneg_left h (mul_pos (by norm_num : (0:ℝ)<2) hC).le
  have hc : C*(1/C)=1 := by field_simp
  have hc' : (2*C)*((K+1:ℝ)*(1/(2*C)))=(K:ℝ)+1 := by field_simp
  rw [mul_add,hc] at hleft
  rw [mul_add,hc'] at hright
  have hB := mul_le_mul_of_nonneg_right (le_max_right 1 B) hln.le
  change B*Real.log (N:ℝ) ≤ C*Real.log (N:ℝ) at hB
  change B*Real.log (N:ℝ) ≤ (K:ℝ)
  linarith

end PiBlocks
