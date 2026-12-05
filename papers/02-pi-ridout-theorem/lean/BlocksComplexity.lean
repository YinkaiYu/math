import BlocksDigits

namespace PiBlocks

/-- The usual total factor complexity p(k), the number of different k-words
which occur anywhere in the sequence. -/
noncomputable def complexity {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : ℕ :=
  Nat.card (Set.range (fun i : ℕ => (fun t : Fin k => w (i+t))))

theorem first_le_complexity {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    firstRepeat w k ≤ complexity w k := by
  let f : Fin (firstRepeat w k) → Set.range (fun i : ℕ => (fun t : Fin k => w (i+t))) :=
    fun i => ⟨fun t => w (i+t),i.val,rfl⟩
  have inj : Function.Injective f := by
    intro i j eq
    have he := congrArg Subtype.val eq
    have hm (t : ℕ) (ht : t<k) : w (i.val+t)=w (j.val+t) := congrFun he ⟨t,ht⟩
    by_contra ne
    have hn : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h|h
    · exact (Nat.not_le_of_lt j.isLt) (first_le h hm)
    · exact (Nat.not_le_of_lt i.isLt) (first_le h (fun t ht => (hm t ht).symm))
  simpa [complexity] using Nat.card_le_card_of_injective f inj

theorem digit_complexity_two {x : ℝ} {b : ℕ} (hb : 2≤b) (mixed : SmoothPartBound x b)
    (δ : ℝ) (hd : 0<δ) (K : ℕ) :
    ∃ k ≥ K, (2-δ)*k < complexity (digit x hb) k := by
  obtain ⟨k,hk,hc⟩ := digit_initial_two hb mixed δ hd K
  exact ⟨k,hk,hc.trans_le (by exact_mod_cast first_le_complexity (digit x hb) k)⟩

end PiBlocks
