import OrbitGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PiOrbitPacking

/-- Equal branching and grid alignment are encoded by the order of the ranks
inside a level. Every child rank divided by the branching count is its parent. -/
structure UniformGridTree where
  count : ℕ → ℕ
  branch : ℕ → ℕ
  width : ℕ → ℝ
  label : ℕ → ℕ → ℤ
  count_pos : ∀ n, 0 < count n
  branch_pos : ∀ n, 0 < branch n
  width_pos : ∀ n, 0 < width n
  count_succ : ∀ n, count (n+1) = count n * branch n
  injective : ∀ n, Set.InjOn (label n) (Set.Iio (count n))
  nest : ∀ n j, j < count (n+1) →
    (label n (j/branch n):ℝ)*width n ≤ (label (n+1) j:ℝ)*width (n+1) ∧
    ((label (n+1) j:ℝ)+1)*width (n+1) ≤ ((label n (j/branch n):ℝ)+1)*width n
  grows : Tendsto count atTop atTop

namespace UniformGridTree
variable (T : UniformGridTree)

private noncomputable def source : Measure ℝ := volume.restrict (Ico 0 1)
private theorem in_source : ∀ᵐ u ∂source, u ∈ Ico (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

private noncomputable def rank (n : ℕ) (u : ℝ) : ℕ := ⌊u*T.count n⌋₊
private noncomputable def token (n : ℕ) (u : ℝ) : ℤ := T.label n (T.rank n u)
private noncomputable def leftEnd (n : ℕ) (u : ℝ) : ℝ := T.token n u * T.width n
private noncomputable def rightEnd (n : ℕ) (u : ℝ) : ℝ := ((T.token n u:ℝ)+1) * T.width n

private theorem valid {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (n : ℕ) : T.rank n u < T.count n := by
  apply (Nat.floor_lt (mul_nonneg hu.1 (Nat.cast_nonneg _))).mpr
  simpa using mul_lt_mul_of_pos_right hu.2 (show (0:ℝ)<T.count n by exact_mod_cast T.count_pos n)

private theorem ancestor (u : ℝ) (n : ℕ) : T.rank (n+1) u / T.branch n = T.rank n u := by
  unfold rank
  rw [T.count_succ,Nat.cast_mul,show u*((T.count n:ℝ)*T.branch n)=T.branch n*(u*T.count n) by ring]
  exact Nat.cast_mul_floor_div_cancel (T.branch_pos n).ne' _

private theorem bounds {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    Monotone (fun n => T.leftEnd n u) ∧ Antitone (fun n => T.rightEnd n u) := by
  have h (n : ℕ) := T.nest n (T.rank (n+1) u) (T.valid hu _)
  simp only [T.ancestor] at h
  exact ⟨monotone_nat_of_le_succ fun n => (h n).1, antitone_nat_of_succ_le fun n => (h n).2⟩

private theorem measurable_token (n : ℕ) : Measurable (T.token n) :=
  (measurable_of_countable _).comp ((measurable_id.mul_const _).nat_floor)

/-- Image of a Lebesgue-distributed rank parameter on the unit interval. -/
noncomputable def point (u : ℝ) : ℝ := ⨆ n, T.leftEnd n u

theorem measurable_point : Measurable T.point := by
  apply Measurable.iSup
  intro n
  exact ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (T.measurable_token n)).mul_const _

theorem point_closed {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (n : ℕ) :
    (T.label n ⌊u*T.count n⌋₊:ℝ)*T.width n ≤ T.point u ∧
    T.point u ≤ ((T.label n ⌊u*T.count n⌋₊:ℝ)+1)*T.width n := by
  have sides (k : ℕ) : T.leftEnd k u ≤ T.rightEnd k u := by
    dsimp only [leftEnd,rightEnd]
    nlinarith only [T.width_pos k]
  obtain ⟨hl,hr⟩ := T.bounds hu
  have all (i j : ℕ) : T.leftEnd i u ≤ T.rightEnd j u := by
    rcases le_total i j with h|h
    · exact (hl h).trans (sides j)
    · exact (sides i).trans (hr h)
  exact ⟨le_ciSup ⟨T.rightEnd 0 u,by rintro _ ⟨k,rfl⟩; exact all k 0⟩ n, ciSup_le (fun k => all k n)⟩

noncomputable def measure : Measure ℝ := Measure.map T.point source

instance : IsProbabilityMeasure T.measure where
  measure_univ := by simp [measure,Measure.map_apply T.measurable_point,source,Real.volume_Ico]

private theorem rank_mass (n j : ℕ) :
    source {u | T.rank n u = j} ≤ (T.count n : ℝ≥0∞)⁻¹ := by
  have hc : 0<(T.count n:ℝ) := by exact_mod_cast T.count_pos n
  unfold source
  rw [Measure.restrict_apply' measurableSet_Ico]
  calc
    _ ≤ volume (Ico ((j:ℝ)/T.count n) (((j:ℝ)+1)/T.count n)) := by
      apply measure_mono
      rintro u ⟨hx,hu⟩
      have h := (Nat.floor_eq_iff (mul_nonneg hu.1 hc.le)).mp hx
      exact ⟨(div_le_iff₀ hc).mpr h.1, (lt_div_iff₀ hc).mpr h.2⟩
    _ = _ := by
      rw [Real.volume_Ico, show ((j:ℝ)+1)/T.count n-j/T.count n=(T.count n:ℝ)⁻¹ by ring,
        ENNReal.ofReal_inv_of_pos hc]
      simp

private theorem token_mass (n : ℕ) (i : ℤ) :
    source {u | T.token n u = i} ≤ (T.count n : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ j < T.count n, T.label n j = i
  · obtain ⟨j,hj,rfl⟩ := h
    apply (measure_mono_ae (t:={u | T.rank n u = j}) ?_).trans (T.rank_mass n j)
    filter_upwards [in_source] with u hu hit
    exact T.injective n (T.valid hu n) hj hit
  · have no : ∀ᵐ u ∂source, T.token n u ≠ i := by
      filter_upwards [in_source] with u hu eq
      exact h ⟨_,T.valid hu n,eq⟩
    have hz : source {u | T.token n u = i} = 0 := by simpa using ae_iff.mp no
    simp [hz]

private theorem nearby {x : ℝ} {w : ℝ} {i : ℤ} (hw : 0<w)
    (lo : (i:ℝ)*w≤x) (hi : x≤((i:ℝ)+1)*w) :
    i=⌊x/w⌋ ∨ i=⌊x/w⌋-1 := by
  have h1 : i ≤ ⌊x/w⌋ := Int.le_floor.mpr ((le_div_iff₀ hw).mpr lo)
  have h2 : ⌊x/w⌋ ≤ i+1 := by
    have hh := (Int.floor_le (x/w)).trans ((div_le_iff₀ hw).mpr hi)
    exact_mod_cast hh
  omega

theorem singleton_zero (x : ℝ) : T.measure {x}=0 := by
  have bound (n : ℕ) : T.measure {x} ≤ (T.count n:ℝ≥0∞)⁻¹+(T.count n:ℝ≥0∞)⁻¹ := by
    let i := ⌊x/T.width n⌋
    rw [measure,Measure.map_apply T.measurable_point (measurableSet_singleton _)]
    calc
      _ ≤ source ({u | T.token n u=i} ∪ {u | T.token n u=i-1}) := by
        apply measure_mono_ae
        filter_upwards [in_source] with u hu hit
        have eq : T.point u=x := hit
        have h := T.point_closed hu n
        rw [eq] at h
        exact nearby (T.width_pos n) h.1 h.2
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (T.token_mass n i) (T.token_mass n (i-1)))
  have conv := ENNReal.tendsto_inv_nat_nhds_zero.comp T.grows
  exact le_antisymm (by simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (conv.add conv) bound) zero_le

/-- Countable unions of grid boundaries can be discarded simultaneously. -/
instance : NullSingletonClass T.measure := ⟨T.singleton_zero⟩

theorem countable_null {s : Set ℝ} (hs : s.Countable) : T.measure s = 0 :=
  hs.measure_zero _

theorem ae_parameter_rank (n : ℕ) : ∀ᵐ u ∂source,
    ⌊T.point u / T.width n⌋ = T.label n ⌊u*T.count n⌋₊ := by
  have away (i : ℤ) : ∀ᵐ u ∂source, T.point u ≠ (i:ℝ)*T.width n := by
    apply ae_iff.mpr
    have h := T.singleton_zero ((i:ℝ)*T.width n)
    rw [measure,Measure.map_apply T.measurable_point (measurableSet_singleton _)] at h
    simpa only [not_not,Set.preimage_singleton] using h
  filter_upwards [ae_all_iff.mpr away,in_source] with u good hu
  let i := T.label n ⌊u*T.count n⌋₊
  obtain ⟨hl,hr⟩ := T.point_closed hu n
  change (i:ℝ)*T.width n ≤ T.point u at hl
  change T.point u ≤ ((i:ℝ)+1)*T.width n at hr
  have ne : T.point u ≠ ((i:ℝ)+1)*T.width n := by simpa using good (i+1)
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ (T.width_pos n)).mpr hl,
    (div_lt_iff₀ (T.width_pos n)).mpr (lt_of_le_of_ne hr ne)⟩

/-- The finite retained cells, in their physical grid numbering. -/
def cells (n : ℕ) : Finset ℤ := (Finset.range (T.count n)).image (T.label n)

private theorem card_cells (n : ℕ) : (T.cells n).card = T.count n := by
  rw [cells,Finset.card_image_of_injOn,Finset.card_range]
  simpa using T.injective n

noncomputable def layer (n : ℕ) : GridLayer T.measure where
  width := T.width n
  width_pos := T.width_pos n
  cells := T.cells n
  nonempty := by
    rw [←Finset.card_pos,T.card_cells]
    exact T.count_pos n
  full := by
    apply (ae_map_iff T.measurable_point.aemeasurable ?_).mpr
    · filter_upwards [T.ae_parameter_rank n,in_source] with u hr hu
      rw [hr]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (T.valid hu n),rfl⟩
    · exact (measurable_id.div_const _).floor ((T.cells n).finite_toSet.measurableSet)
  mass := by
    intro i
    have measurable_cell : MeasurableSet {x : ℝ | ⌊x/T.width n⌋=i} :=
      measurableSet_eq_fun (measurable_id.div_const _).floor measurable_const
    rw [T.card_cells,measure,Measure.map_apply T.measurable_point measurable_cell]
    apply (measure_mono_ae (t:={u | T.token n u = i}) ?_).trans (T.token_mass n i)
    filter_upwards [T.ae_parameter_rank n] with u hu hx
    exact hu.symm.trans hx

@[simp] theorem layer_width (n : ℕ) : (T.layer n).width = T.width n := rfl
@[simp] theorem layer_card (n : ℕ) : (T.layer n).cells.card = T.count n := T.card_cells n
@[simp] theorem layer_cells (n : ℕ) : (T.layer n).cells = T.cells n := rfl

/-- All levels simultaneously have full coverage, including when the cell
width changes by a nonintegral ratio between stages. -/
theorem ae_all_layers : ∀ᵐ x ∂T.measure, ∀ n, ⌊x/T.width n⌋ ∈ T.cells n :=
  ae_all_iff.mpr fun n => (T.layer n).full

/-- Transfer any measurable property of the point on every unit-interval
parameter to the resulting Borel probability. -/
theorem ae_of_paths {P : ℝ → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ u ∈ Ico (0:ℝ) 1, P (T.point u)) : ∀ᵐ x ∂T.measure, P x :=
  (ae_map_iff T.measurable_point.aemeasurable hm).mpr (in_source.mono h)

/-- A root covering contained in [a,b] confines the entire probability to [a,b]. -/
theorem ae_mem_interval {a b : ℝ}
    (h : ∀ j < T.count 0, a ≤ (T.label 0 j:ℝ)*T.width 0 ∧
      ((T.label 0 j:ℝ)+1)*T.width 0 ≤ b) : ∀ᵐ x ∂T.measure, x ∈ Icc a b := by
  apply T.ae_of_paths measurableSet_Icc
  intro u hu
  obtain ⟨hl,hr⟩ := T.point_closed hu 0
  obtain ⟨h₁,h₂⟩ := h _ (T.valid hu 0)
  exact ⟨h₁.trans hl,hr.trans h₂⟩

end UniformGridTree
end PiOrbitPacking
