import OrbitGridProgram
import Mathlib.Analysis.Real.OfDigits

open MeasureTheory Set
namespace PiOrbitConstruction

variable (prog : ℕ → GridOp)

theorem gridLabel_fixed_mod {n b : ℕ} {hb : 2≤b} {a : Fin b}
    (hop : prog n = .fixed b hb a) (j : ℕ) :
    gridLabel prog (n+1) j % (b:ℤ) = a.val := by
  have step (v : GridOp) (d : ℕ) (i : ℤ) (z : Fin v.branches) (h : v=.fixed b hb a) :
      v.nextLabel d i z % (b:ℤ) = a.val := by
    subst v
    change (i*(b:ℤ)+a.val)%(b:ℤ)=a.val
    rw [Int.add_emod,Int.mul_emod_left,Int.zero_add,Int.emod_emod]
    exact Int.emod_eq_of_lt (by exact_mod_cast (Nat.zero_le a.val)) (by exact_mod_cast a.isLt)
  exact step (prog n) _ _ _ hop

variable (hfree : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (prog n).branches)

/-- Uniformly over every stage, a fixed digit instruction gives exactly that
digit of the usual fractional expansion of a typical point of the program. -/
theorem ae_program_fixed_digits :
    ∀ᵐ x ∂(programTree prog hfree).measure, ∀ (n b k : ℕ) [NeZero b]
      (hb : 2≤b) (a : Fin b), prog n = .fixed b hb a → gridDen prog n = b^k →
      Real.digits x b k = a := by
  filter_upwards [(programTree prog hfree).ae_all_layers,program_ae_unit prog hfree] with x good hx
  intro n b k _ hb a op den
  have den' : gridDen prog (n+1)=b^(k+1) := by
    simp only [gridDen,op,GridOp.nextDen,den,pow_succ]
  have h := good (n+1)
  change ⌊x / ((gridDen prog (n+1):ℝ)⁻¹)⌋ ∈
    (Finset.range (gridCount prog (n+1))).image (gridLabel prog (n+1)) at h
  rw [div_inv_eq_mul,den',Nat.cast_pow] at h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  have hm := gridLabel_fixed_mod prog op j
  rw [hj,←Int.natCast_floor_eq_floor (mul_nonneg hx.1 (by positivity))] at hm
  apply Fin.ext
  change (Fin.ofNat b ⌊x*(b:ℝ)^(k+1)⌋₊).val = a.val
  rw [Fin.val_ofNat]
  exact_mod_cast hm

end PiOrbitConstruction
