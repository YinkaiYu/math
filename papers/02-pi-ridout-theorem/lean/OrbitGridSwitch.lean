import Mathlib

namespace PiOrbitConstruction

/-- A switch of base chooses one whole new cell in each old cell.
Integer grid labels are allowed on the whole real line. -/
def switchedDen (b d : ℕ) := b^(Nat.clog b (2*d))

theorem switched_scale {b d : ℕ} (hb : 2≤b) (hd : 0<d) :
    2*d ≤ switchedDen b d ∧ switchedDen b d < 2*d*b := by
  have hp := Nat.clog_pos (by omega : 1<b) (by omega : 1<2*d)
  have he : Nat.clog b (2*d) = (Nat.clog b (2*d)).pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
  refine ⟨Nat.le_pow_clog (by omega) _,?_⟩
  unfold switchedDen
  conv_lhs => rw [he,pow_succ]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self b (by omega)) (by omega)

noncomputable def switchedLabel (d h : ℕ) (i : ℤ) : ℤ := ⌈(i:ℝ)*h/d⌉

noncomputable def cell (d : ℕ) (i : ℤ) : Set ℝ := Set.Icc ((i:ℝ)/d) (((i:ℝ)+1)/d)

theorem switch_subset {d h : ℕ} (hd : 0<d) (hh : 2*d≤h) (i : ℤ) :
    cell h (switchedLabel d h i) ⊆ cell d i := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have hq : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hb : 2*(d:ℝ)≤h := by exact_mod_cast hh
  have lhs := Int.le_ceil ((i:ℝ)*h/d)
  have rhs := Int.ceil_lt_add_one ((i:ℝ)*h/d)
  apply Set.Icc_subset_Icc
  · rw [div_le_div_iff₀ hp hq]
    exact (div_le_iff₀ hp).mp lhs
  · rw [div_le_div_iff₀ hq hp]
    have ht := (lt_div_iff₀ hp).mp (show (switchedLabel d h i:ℝ)-1<(i:ℝ)*h/d by
      unfold switchedLabel; linarith)
    nlinarith

/-- Strict ordering follows from disjoint cell interiors. -/
theorem switch_strictMono {d h : ℕ} (hd : 0<d) (hh : 2*d≤h) :
    StrictMono (switchedLabel d h) := by
  intro i j hij
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have hq : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hj : (i:ℝ)+1≤j := by exact_mod_cast (by omega : i+1≤j)
  have right := (switch_subset hd hh i (Set.right_mem_Icc.mpr
    (div_le_div_of_nonneg_right (by linarith) hq.le))).2
  have left := (switch_subset hd hh j (Set.left_mem_Icc.mpr
    (div_le_div_of_nonneg_right (by linarith) hq.le))).1
  have hij' := right.trans ((div_le_div_of_nonneg_right hj hp.le).trans left)
  change ((switchedLabel d h i:ℝ)+1)/h ≤ (switchedLabel d h j:ℝ)/h at hij'
  have := (div_le_div_iff_of_pos_right hq).mp hij'
  exact_mod_cast (show (switchedLabel d h i:ℝ)<switchedLabel d h j by linarith)

def childLabel (b : ℕ) (i : ℤ) (a : Fin b) : ℤ := i*b + a.val

theorem digit_subset {b d : ℕ} (hb : 0<b) (hd : 0<d) (i : ℤ) (a : Fin b) :
    cell (d*b) (childLabel b i a) ⊆ cell d i := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have hq : (0:ℝ)<b := by exact_mod_cast hb
  have hl : 0≤(a.val:ℝ) := Nat.cast_nonneg _
  have hu : (a.val:ℝ)+1≤b := by exact_mod_cast a.isLt
  unfold cell childLabel
  push_cast
  apply Set.Icc_subset_Icc
  · rw [div_le_div_iff₀ hp (mul_pos hp hq)]
    nlinarith [mul_nonneg hp.le hl]
  · rw [div_le_div_iff₀ (mul_pos hp hq) hp]
    nlinarith [mul_le_mul_of_nonneg_left hu hp.le]

theorem child_injective {b : ℕ} (hb : 0<b) : Function.Injective
    (fun p : ℤ × Fin b => childLabel b p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ eq
  change i*(b:ℤ)+a.val=j*b+c.val at eq
  have hb' : 0<(b:ℤ) := by exact_mod_cast hb
  have ha : (a.val:ℤ)<b := by exact_mod_cast a.isLt
  have hc : (c.val:ℤ)<b := by exact_mod_cast c.isLt
  have ha0 : 0≤(a.val:ℤ) := by positivity
  have hc0 : 0≤(c.val:ℤ) := by positivity
  have ij : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · nlinarith [mul_le_mul_of_nonneg_right (show i+1≤j by omega) hb'.le]
    · exact h
    · have hji : j + 1 ≤ i := by omega
      nlinarith [mul_le_mul_of_nonneg_right hji hb'.le]
  subst j
  have ac : a.val=c.val := by exact_mod_cast (add_left_cancel eq)
  exact Prod.ext rfl (Fin.ext ac)

end PiOrbitConstruction
