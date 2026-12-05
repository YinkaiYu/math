import BlocksComplexity

namespace PiBlocks

/-- Every binary word whose 1s are confined to powers of two (numbering
positions from 1) has at most (5n+3)/3 factors of length n for n ≥ 2.
The choice of which powers actually carry 1s is unrestricted. -/
theorem sparse_power_complexity (w : ℕ → Bool)
    (hw : ∀ i, w i = true → ∃ e : ℕ, i+1=2^e) {n : ℕ} (hn : 2≤n) :
    3 * complexity w n ≤ 5*n+3 := by
  classical
  obtain ⟨e,he⟩ : ∃ e : ℕ, Nat.log 2 n = e+1 := by
    have h : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    exact ⟨Nat.log 2 n - 1,by omega⟩
  let A := 2^e
  have h₂ : 2*A ≤ n := by simpa [A,he,pow_succ,Nat.mul_comm] using Nat.pow_log_le_self 2 (by omega : n≠0)
  have h₄ : n < 4*A := by
    have h := Nat.lt_pow_succ_log_self (b:=2) (x:=n) (by decide)
    rw [he,pow_succ,pow_succ] at h
    dsimp [A]; omega
  let f (i : ℕ) := fun t : Fin n => w (i+t)
  let single (o : Option (Fin n)) := fun t : Fin n => decide (o = some t)
  let lo := max A (4*A-n)
  let cover := Finset.univ.image single ∪ (Finset.range A).image f ∪ (Finset.Ico lo (2*A)).image f
  have mem (i : ℕ) : f i ∈ cover := by
    by_cases two : ∃ s t : Fin n, s<t ∧ f i s=true ∧ f i t=true
    · obtain ⟨s,t,hst,hs,ht⟩ := two
      by_cases hi : i<A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
      obtain ⟨k,hk⟩ := hw (i+s) hs
      obtain ⟨l,hl⟩ := hw (i+t) ht
      have hst' : s.val < t.val := hst
      have hkl : k<l := by
        by_contra! h
        have h' := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have hsk : 2*(2^k) ≤ 2^l := by
        simpa [pow_succ,Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤l)
      have hek : e<k := by
        by_contra! h
        have h' : 2^k≤A := Nat.pow_le_pow_right (by decide) h
        omega
      have hak : 2*A≤2^k := by
        simpa [A,pow_succ,Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0<2) (by omega : e+1≤k)
      have hke : k=e+1 := by
        by_contra h
        have h' := Nat.pow_le_pow_right (by decide : 0<2) (by omega : e+2≤k)
        rw [pow_succ,pow_succ] at h'
        change n < 4*2^e at h₄
        omega
      have hka : 2^k = 2*A := by simp [hke,A,pow_succ,Nat.mul_comm]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr
        ⟨max_le (by omega) (by omega),by omega⟩))
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      by_cases lone : ∃ s, f i s=true
      · obtain ⟨s,hs⟩ := lone
        refine Finset.mem_image.mpr ⟨some s,Finset.mem_univ _,?_⟩
        funext t
        by_cases h : s=t
        · subst t; simp [single,hs]
        · have ht : f i t=false := by
            cases ht : f i t with
            | false => rfl
            | true =>
              rcases lt_or_gt_of_ne h with h'|h'
              · exact False.elim (two ⟨s,t,h',hs,ht⟩)
              · exact False.elim (two ⟨t,s,h',ht,hs⟩)
          simp [single,h,ht]
      · refine Finset.mem_image.mpr ⟨none,Finset.mem_univ _,?_⟩
        funext t
        have ht : f i t=false := by cases hh : f i t <;> simp_all
        simp [single,ht]
  have bound : complexity w n ≤ cover.card := by
    let g : Set.range f → (↑cover : Set (Fin n → Bool)) := fun v =>
      ⟨v.val,by obtain ⟨i,hi⟩ := v.property; rw [←hi]; exact mem i⟩
    have hg : Function.Injective g := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : (↑cover : Set (Fin n → Bool)) => z.val) h)
    simpa [complexity,f] using Nat.card_le_card_of_injective g hg
  have hcard : cover.card ≤ (n+1) + A + (2*A-lo) := by
    dsimp only [cover]
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add
      · simpa using (Finset.card_image_le (f:=single) (s:=Finset.univ))
      · simpa using (Finset.card_image_le (f:=f) (s:=Finset.range A))
    · simpa using (Finset.card_image_le (f:=f) (s:=Finset.Ico lo (2*A)))
  dsimp [lo] at hcard
  omega

end PiBlocks
