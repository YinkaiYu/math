import OrbitPacking
import Mathlib.Analysis.PSeries

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace PiOrbitPacking

/-- Equal-width aligned intervals. Their uniform mass bound is stated for the
half-open cells, giving unambiguous ownership of endpoints. -/
structure GridLayer (μ : Measure ℝ) where
  width : ℝ
  width_pos : 0 < width
  cells : Finset ℤ
  nonempty : cells.Nonempty
  full : ∀ᵐ x ∂μ, ⌊x/width⌋ ∈ cells
  mass : ∀ i : ℤ, μ {x : ℝ | ⌊x/width⌋ = i} ≤ (cells.card : ℝ≥0∞)⁻¹

private theorem floor_strip {x a w : ℝ} (hw : 0<w) :
    a + (⌊(x-a)/w⌋ : ℤ)*w ≤ x ∧ x < a+((⌊(x-a)/w⌋ : ℤ)+1)*w := by
  have h₁ := (le_div_iff₀ hw).mp (Int.floor_le ((x-a)/w))
  have h₂ := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one ((x-a)/w))
  constructor <;> linarith

private theorem fine_ball {μ : Measure ℝ} (g : GridLayer μ) {δ : ℝ} (z : ℝ)
    (D : ℕ) (hD : 2*δ≤D*g.width) :
    μ {x : ℝ | |x-z|≤δ} ≤ ((D+1:ℕ):ℝ≥0∞)*(g.cells.card:ℝ≥0∞)⁻¹ := by
  let j := ⌊(z-δ)/g.width⌋
  have incl : {x : ℝ | |x-z|≤δ} ⊆ ⋃ i ∈ Finset.Icc j (j+D), {x : ℝ | ⌊x/g.width⌋=i} := by
    intro x hx
    have h := abs_le.mp (show |x-z|≤δ from hx)
    have h1 : j≤⌊x/g.width⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) g.width_pos.le)
    have hs := Int.lt_floor_add_one ((z-δ)/g.width)
    have hs' := (div_lt_iff₀ g.width_pos).mp hs
    have h2 : ⌊x/g.width⌋≤j+D := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      apply (div_lt_iff₀ g.width_pos).mpr
      push_cast
      change z-δ < ((j:ℝ)+1)*g.width at hs'
      linarith only [h.2,hD,hs', show ((j:ℝ)+(D:ℝ)+1)*g.width =
        ((j:ℝ)+1)*g.width+D*g.width by ring]
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,rfl⟩⟩
  apply (measure_mono incl).trans
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Icc j (j+D), (g.cells.card:ℝ≥0∞)⁻¹ :=
      Finset.sum_le_sum fun i _ => g.mass i
    _ = _ := by simp [Int.card_Icc,nsmul_eq_mul,show j+(D:ℤ)+1-j=((D+1:ℕ):ℤ) by push_cast; ring]

/-- At one pair of layers, each coarse cell sees at most three separated
centres, and each fine neighbourhood occupies at most D+1 grid cells. -/
theorem grid_pair_bound {μ : Measure ℝ} (c f : GridLayer μ) {r δ : ℝ}
    (hr : 0<r) (hc : c.width≤r) (hδ : δ≤r) (D : ℕ) (hD : 2*δ≤D*f.width)
    (Z : Set ℝ) (hZ : Z.Pairwise (fun a b => r≤|a-b|)) :
    μ {x : ℝ | ∃ z∈Z, |x-z|≤δ} ≤
      (c.cells.card:ℝ≥0∞)*3*((D+1:ℕ):ℝ≥0∞)*(f.cells.card:ℝ≥0∞)⁻¹ := by
  classical
  let slot (i : ℤ) (z : ℝ) := ⌊(z-i*c.width)/r⌋
  let rep (i j : ℤ) := if h : ∃ z∈Z, slot i z=j then h.choose else 0
  have same (i : ℤ) {z : ℝ} (hz : z∈Z) : rep i (slot i z)=z := by
    have h : ∃ a∈Z, slot i a=slot i z := ⟨z,hz,rfl⟩
    dsimp only [rep]
    rw [dite_eq_left h]
    by_contra hne
    have hh := hZ h.choose_spec.1 hz hne
    have ha := floor_strip (x:=h.choose) (a:=i*c.width) hr
    have hb := floor_strip (x:=z) (a:=i*c.width) hr
    change _ + ((slot i h.choose:ℤ):ℝ)*r ≤ _ ∧ _ < _ + (((slot i h.choose:ℤ):ℝ)+1)*r at ha
    change _ + ((slot i z:ℤ):ℝ)*r ≤ _ ∧ _ < _ + (((slot i z:ℤ):ℝ)+1)*r at hb
    rw [h.choose_spec.2] at ha
    have : |h.choose-z|<r := abs_lt.mpr (by constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2])
    linarith
  let J := Finset.Icc (-1:ℤ) 1
  have incl : {x : ℝ | ∃ z∈Z, |x-z|≤δ} ≤ᵐ[μ]
      ⋃ i∈c.cells, ⋃ j∈J, {x : ℝ | |x-rep i j|≤δ} := by
    filter_upwards [c.full] with x hx
    rintro ⟨z,hz,hd⟩
    let i := ⌊x/c.width⌋
    have hs := floor_strip (x:=x) (a:=0) c.width_pos
    simp only [sub_zero,zero_add] at hs
    change (i:ℝ)*c.width ≤ x ∧ x < ((i:ℝ)+1)*c.width at hs
    have hd' := abs_le.mp hd
    have h1 : (-1:ℤ) ≤ slot i z := by
      apply Int.le_floor.mpr
      apply (le_div_iff₀ hr).mpr
      push_cast
      linarith [hs.1]
    have h2 : slot i z≤1 := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      apply (div_lt_iff₀ hr).mpr
      push_cast
      nlinarith [hs.2]
    simp only [Set.mem_iUnion]
    exact ⟨i,hx,slot i z,Finset.mem_Icc.mpr ⟨h1,h2⟩,by change |x-rep i (slot i z)|≤δ; rwa [same i hz]⟩
  apply (measure_mono_ae incl).trans
  apply (measure_biUnion_finset_le _ _).trans
  let W := ((D+1:ℕ):ℝ≥0∞)*(f.cells.card:ℝ≥0∞)⁻¹
  calc
    _ ≤ ∑ _i∈c.cells, ∑ _j∈J, W := Finset.sum_le_sum fun i _ =>
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => fine_ball f (rep i j) D hD)
    _ = _ := by
      have hJ : J.card=3 := by decide
      simp [hJ,nsmul_eq_mul,W,mul_assoc]

end PiOrbitPacking
