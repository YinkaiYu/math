/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Module: `PotentialGame.lean`

Self-contained `(c, β)`-potential game framework on `ℝ` (`neon_r4` §2, `neon_r7` §1.1):
1. Closed/open 1D balls, legal Bob plays, countable-family Alice moves (`ℕ → Option OpenBall1D`),
   and fixed-root (`PotentialWinningOn`), fixed-parameter (`PotentialWinningAt`), and
   all-parameter (`PotentialWinning`) winning predicates.
2. Countable intersection stability (`potentialWinningOn_iInter`, `potentialWinning_iInter`,
   `neon_r4` Lemma 2.1) with exact geometric parameter splitting `β_j = 2^{-(j+1)/c} β`.
3. Dyadic-block tree pruning (`dyadic_pruning_step`, `dyadic_cantor_tree`) maintaining the
   accumulated potential invariant `Φ_k(J) ≤ (1/12) ρ_k^c` with at least `2^{m-1}` surviving
   children per node.
4. Compact-cover finite-tree-mass lower bound on Mathlib's `MeasureTheory.dimH` proving
   `ENNReal.ofReal (1 - 1 / m) ≤ dimH (S ∩ Set.Icc u v)` for fixed-root `(c, 2^{-m})`-winning
   sets, and `dimH (S ∩ Set.Icc u v) = 1` for every `c`-potential winning set (`0 < c < 1`).
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.HausdorffDimension

open scoped BigOperators ENNReal NNReal Classical
open Filter Topology MeasureTheory

namespace BBPBarriers

/-- Helper: a finite sum of summable real-valued sequences is summable. -/
private theorem summable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Section 1: Core `(c, β)`-Potential Game Definitions -/

/-- A 1D closed interval `[center - radius, center + radius]` of positive radius. -/
structure ClosedBall1D where
  center : ℝ
  radius : ℝ
  hpos : 0 < radius

/-- Underlying closed interval of a `ClosedBall1D`. -/
def ClosedBall1D.toSet (B : ClosedBall1D) : Set ℝ :=
  Set.Icc (B.center - B.radius) (B.center + B.radius)

/-- Closed ball representation of a nontrivial interval `[u, v]` (`u < v`). -/
noncomputable def ballOfIcc {u v : ℝ} (huv : u < v) : ClosedBall1D where
  center := (u + v) / 2
  radius := (v - u) / 2
  hpos := by linarith

theorem ballOfIcc_toSet {u v : ℝ} (huv : u < v) : (ballOfIcc huv).toSet = Set.Icc u v := by
  unfold ballOfIcc ClosedBall1D.toSet
  congr 1 <;> ring

/-- A 1D open interval `(center - radius, center + radius)` of positive radius. -/
structure OpenBall1D where
  center : ℝ
  radius : ℝ
  hpos : 0 < radius

/-- Underlying open interval of an `OpenBall1D`. -/
def OpenBall1D.toSet (A : OpenBall1D) : Set ℝ :=
  Set.Ioo (A.center - A.radius) (A.center + A.radius)

/-- Open set associated to an optional deleted interval. -/
def optBallSet : Option OpenBall1D → Set ℝ
  | none => ∅
  | some A => A.toSet

/-- `c`-potential contribution `rad(A)^c` of an optional deleted interval. -/
noncomputable def optBallPow (c : ℝ) : Option OpenBall1D → ℝ
  | none => 0
  | some A => A.radius ^ c

theorem optBallPow_nonneg (c : ℝ) (o : Option OpenBall1D) : 0 ≤ optBallPow c o := by
  cases o with
  | none => simp [optBallPow]
  | some A => exact Real.rpow_nonneg A.hpos.le c

/-- A legal play of Bob in the `(c, β)`-potential game. -/
structure BobPlay (β : ℝ) where
  B : ℕ → ClosedBall1D
  hsub : ∀ k : ℕ, (B (k + 1)).toSet ⊆ (B k).toSet
  hratio : ∀ k : ℕ, β * (B k).radius ≤ (B (k + 1)).radius
  htend : Tendsto (fun k : ℕ => (B k).radius) atTop (𝓝 0)

/-- Nested closed intervals have monotone-decreasing radii. -/
theorem closedBall_radius_le_of_subset {B₁ B₂ : ClosedBall1D} (h : B₁.toSet ⊆ B₂.toSet) :
    B₁.radius ≤ B₂.radius := by
  have hl : B₁.center - B₁.radius ∈ B₂.toSet :=
    h ⟨le_rfl, by linarith [B₁.hpos]⟩
  have hr : B₁.center + B₁.radius ∈ B₂.toSet :=
    h ⟨by linarith [B₁.hpos], le_rfl⟩
  linarith [hl.1, hr.2]

theorem BobPlay.antitone_toSet {β : ℝ} (play : BobPlay β) :
    Antitone (fun k => (play.B k).toSet) :=
  antitone_nat_of_succ_le play.hsub

theorem BobPlay.antitone_radius {β : ℝ} (play : BobPlay β) :
    Antitone (fun k => (play.B k).radius) :=
  antitone_nat_of_succ_le (fun k => closedBall_radius_le_of_subset (play.hsub k))

/-- Any Bob play for `β` is automatically legal for every `0 < β' ≤ β`. -/
def BobPlay.weaken {β β' : ℝ} (h : β' ≤ β) (play : BobPlay β) : BobPlay β' where
  B := play.B
  hsub := play.hsub
  hratio := fun k => le_trans (mul_le_mul_of_nonneg_right h (play.B k).hpos.le) (play.hratio k)
  htend := play.htend

/-- Extend any valid finite prefix `hist : Fin (k + 1) → ClosedBall1D` to an infinite `BobPlay β`. -/
noncomputable def extendPrefix {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hist : Fin (k + 1) → ClosedBall1D)
    (hsub : ∀ i (hi : i < k), (hist ⟨i + 1, by omega⟩).toSet ⊆ (hist ⟨i, by omega⟩).toSet)
    (hratio : ∀ i (hi : i < k), β * (hist ⟨i, by omega⟩).radius ≤ (hist ⟨i + 1, by omega⟩).radius) :
    BobPlay β where
  B n :=
    if h : n ≤ k then hist ⟨n, by omega⟩
    else ⟨(hist ⟨k, by omega⟩).center, β ^ (n - k) * (hist ⟨k, by omega⟩).radius,
      mul_pos (pow_pos hβ0 _) (hist ⟨k, by omega⟩).hpos⟩
  hsub n := by
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      simp only [h1, h0, ↓reduceDIte]
      exact hsub n (by omega)
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, le_refl, ↓reduceDIte]
        intro x hx
        simp only [ClosedBall1D.toSet, Set.mem_Icc] at hx ⊢
        have hrad : β ^ (n + 1 - n) * (hist ⟨n, by omega⟩).radius ≤ (hist ⟨n, by omega⟩).radius := by
          rw [show n + 1 - n = 1 by omega, pow_one]
          nlinarith [(hist ⟨n, by omega⟩).hpos]
        constructor <;> linarith
      · simp only [h1, h0, ↓reduceDIte]
        intro x hx
        simp only [ClosedBall1D.toSet, Set.mem_Icc] at hx ⊢
        have hrad : β ^ (n + 1 - k) * (hist ⟨k, by omega⟩).radius ≤
            β ^ (n - k) * (hist ⟨k, by omega⟩).radius := by
          rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
          have : 0 < β ^ (n - k) * (hist ⟨k, by omega⟩).radius :=
            mul_pos (pow_pos hβ0 _) (hist ⟨k, by omega⟩).hpos
          nlinarith
        constructor <;> linarith
  hratio n := by
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      simp only [h1, h0, ↓reduceDIte]
      exact hratio n (by omega)
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, le_refl, ↓reduceDIte, show n + 1 - n = 1 by omega, pow_one, le_refl]
      · simp only [h1, h0, ↓reduceDIte, show n + 1 - k = (n - k) + 1 by omega, pow_succ']
        linarith
  htend := by
    have hpow : Tendsto (fun n : ℕ => β ^ (n - k) * (hist ⟨k, by omega⟩).radius) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp (tendsto_sub_atTop_nat k)
      simpa using h0.mul_const (hist ⟨k, by omega⟩).radius
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    simp only [not_le.mpr hn, ↓reduceDIte]

/-- A move `M : ℕ → Option OpenBall1D` obeys the `(c, β)`-potential budget at radius `ρ`. -/
def IsLegalMove (c β ρ : ℝ) (M : ℕ → Option OpenBall1D) : Prop :=
  Summable (fun n => optBallPow c (M n)) ∧ (∑' n, optBallPow c (M n)) ≤ (β * ρ) ^ c

/-- Alice has a winning strategy in the `(c, β)`-potential game for `S` starting from a fixed
initial ball `B₀`. -/
def PotentialWinningOn (c β : ℝ) (B₀ : ClosedBall1D) (S : Set ℝ) : Prop :=
  ∃ strat : ∀ k : ℕ, (Fin (k + 1) → ClosedBall1D) → (ℕ → Option OpenBall1D),
    (∀ (play : BobPlay β), play.B 0 = B₀ → ∀ k : ℕ,
      IsLegalMove c β (play.B k).radius (strat k (fun i => play.B i.val))) ∧
    (∀ (play : BobPlay β), play.B 0 = B₀ → ∀ x : ℝ, (∀ k : ℕ, x ∈ (play.B k).toSet) →
      x ∈ S ∨ ∃ k n : ℕ, x ∈ optBallSet (strat k (fun i => play.B i.val) n))

/-- Alice has a winning strategy in the `(c, β)`-potential game for `S` from every initial ball. -/
def PotentialWinningAt (c β : ℝ) (S : Set ℝ) : Prop :=
  ∀ B₀ : ClosedBall1D, PotentialWinningOn c β B₀ S

/-- `S` is `c`-potential winning: Alice wins the `(c, β)`-potential game for every `β ∈ (0, 1/4)`. -/
def PotentialWinning (c : ℝ) (S : Set ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 / 4 → PotentialWinningAt c β S

theorem PotentialWinningOn.mono {c β : ℝ} {B₀ : ClosedBall1D} {S T : Set ℝ}
    (hST : S ⊆ T) (hS : PotentialWinningOn c β B₀ S) : PotentialWinningOn c β B₀ T := by
  obtain ⟨strat, hleg, hwin⟩ := hS
  exact ⟨strat, hleg, fun play h0 x hx => (hwin play h0 x hx).imp_left (fun h => hST h)⟩

theorem PotentialWinning.mono {c : ℝ} {S T : Set ℝ} (hST : S ⊆ T) (hS : PotentialWinning c S) :
    PotentialWinning c T :=
  fun β h0 h1 B₀ => (hS β h0 h1 B₀).mono hST

/-! ### Section 2: Countable Intersection Stability (`neon_r4` Lemma 2.1) -/

/-- Helper: `∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1`. -/
theorem tsum_half_succ : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hmul := h.mul_left (1 / 2 : ℝ)
  have heq : (fun j : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) = fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) := by
    ext j; rw [pow_succ']
  rw [heq] at hmul
  rw [hmul.tsum_eq]
  norm_num

/-- **Fixed-Root Countable Intersection Stability:** if `S_j` is `(c, 2^{-(j+1)/c} β)`-winning on
`B₀` for every `j : ℕ`, then `⋂ j, S_j` is `(c, β)`-winning on `B₀`. -/
theorem potentialWinningOn_iInter {c β : ℝ} (hc : 0 < c) (hβ0 : 0 < β) {B₀ : ClosedBall1D}
    {S : ℕ → Set ℝ}
    (hS : ∀ j : ℕ, PotentialWinningOn c ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) * β) B₀ (S j)) :
    PotentialWinningOn c β B₀ (⋂ j : ℕ, S j) := by
  let βj : ℕ → ℝ := fun j => (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) * β
  have hβj_le : ∀ j : ℕ, βj j ≤ β := fun j => by
    dsimp only [βj]
    have hpow_le : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hc.le)
    nlinarith
  have hβj_pow : ∀ j : ℕ, ∀ ρ : ℝ, 0 < ρ →
      (βj j * ρ) ^ c = (1 / 2 : ℝ) ^ (j + 1) * (β * ρ) ^ c := by
    intro j ρ hρ
    dsimp only [βj]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) := Real.rpow_pos_of_pos (by norm_num) _
    rw [mul_assoc, Real.mul_rpow h2pos.le (mul_nonneg hβ0.le hρ.le), ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hc.ne', Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  choose strat hleg hwin using hS
  refine ⟨fun k hist n => strat (Nat.unpair n).1 k hist (Nat.unpair n).2, ?_, ?_⟩
  · intro play h0 k
    have hleg_j : ∀ j : ℕ, IsLegalMove c (βj j) (play.B k).radius
        (strat j k (fun i => play.B i.val)) :=
      fun j => hleg j (play.weaken (hβj_le j)) h0 k
    have hsum_j : ∀ j : ℕ, Summable (fun m => optBallPow c (strat j k (fun i => play.B i.val) m)) :=
      fun j => (hleg_j j).1
    have hbd_j : ∀ j : ℕ, (∑' m, optBallPow c (strat j k (fun i => play.B i.val) m)) ≤
        (1 / 2 : ℝ) ^ (j + 1) * (β * (play.B k).radius) ^ c := fun j => by
      rw [← hβj_pow j (play.B k).radius (play.B k).hpos]
      exact (hleg_j j).2
    have houter_summ : Summable (fun j : ℕ =>
        ∑' m, optBallPow c (strat j k (fun i => play.B i.val) m)) := by
      have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (β * (play.B k).radius) ^ c) := by
        have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
        have h' := h.mul_right ((β * (play.B k).radius) ^ c)
        refine h'.congr (fun j => ?_); rw [pow_succ']
      exact Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun m => optBallPow_nonneg c _)) hbd_j hgeom
    have hprod_summ : Summable (fun p : ℕ × ℕ =>
        optBallPow c (strat p.1 k (fun i => play.B i.val) p.2)) := by
      rw [summable_prod_of_nonneg (fun p => optBallPow_nonneg c _)]
      exact ⟨hsum_j, houter_summ⟩
    have hnat_summ : Summable (fun n : ℕ =>
        optBallPow c (strat (Nat.unpair n).1 k (fun i => play.B i.val) (Nat.unpair n).2)) :=
      hprod_summ.comp_injective Nat.pairEquiv.symm.injective
    refine ⟨hnat_summ, ?_⟩
    have htsum_eq : (∑' n : ℕ,
        optBallPow c (strat (Nat.unpair n).1 k (fun i => play.B i.val) (Nat.unpair n).2)) =
        ∑' j : ℕ, ∑' m : ℕ, optBallPow c (strat j k (fun i => play.B i.val) m) := by
      rw [← hprod_summ.tsum_prod]
      exact Equiv.tsum_eq Nat.pairEquiv.symm (fun p : ℕ × ℕ =>
        optBallPow c (strat p.1 k (fun i => play.B i.val) p.2))
    rw [htsum_eq]
    have hgeom_summ : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (β * (play.B k).radius) ^ c) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      refine (h.mul_right ((β * (play.B k).radius) ^ c)).congr (fun j => ?_); rw [pow_succ']
    calc (∑' j : ℕ, ∑' m : ℕ, optBallPow c (strat j k (fun i => play.B i.val) m))
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (β * (play.B k).radius) ^ c :=
          houter_summ.tsum_le_tsum hbd_j hgeom_summ
      _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) * (β * (play.B k).radius) ^ c := tsum_mul_right
      _ = (β * (play.B k).radius) ^ c := by rw [tsum_half_succ, one_mul]
  · intro play h0 x hx
    by_cases hhit : ∃ k n : ℕ,
        x ∈ optBallSet (strat (Nat.unpair n).1 k (fun i => play.B i.val) (Nat.unpair n).2)
    · exact Or.inr hhit
    · left
      rw [Set.mem_iInter]
      intro j
      rcases hwin j (play.weaken (hβj_le j)) h0 x hx with hmem | ⟨k, m, hm⟩
      · exact hmem
      · exfalso
        apply hhit
        refine ⟨k, Nat.pair j m, ?_⟩
        simpa [BobPlay.weaken, Nat.unpair_pair] using hm

/-- **Countable Intersection Stability (`neon_r4` Lemma 2.1):**
a countable intersection of `c`-potential winning sets is `c`-potential winning. -/
theorem potentialWinning_iInter {c : ℝ} (hc : 0 < c) {S : ℕ → Set ℝ}
    (hS : ∀ j : ℕ, PotentialWinning c (S j)) : PotentialWinning c (⋂ j : ℕ, S j) := by
  intro β hβ0 hβ1 B₀
  apply potentialWinningOn_iInter hc hβ0
  intro j
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow1 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / c) ≤ 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hc.le)
  exact hS j _ (mul_pos hpow0 hβ0) (by nlinarith) B₀

/-- Indexed countable intersection over any `Countable` type `ι`. -/
theorem potentialWinning_iInter_countable {c : ℝ} (hc : 0 < c) {ι : Type*} [Countable ι]
    {S : ι → Set ℝ} (hS : ∀ i : ι, PotentialWinning c (S i)) :
    PotentialWinning c (⋂ i : ι, S i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have heq : (⋂ i : ι, S i) = ⋂ n : ℕ, S (f n) := by
      ext x
      simp only [Set.mem_iInter]
      exact ⟨fun h n => h (f n), fun h i => by obtain ⟨n, rfl⟩ := hf i; exact h n⟩
    rw [heq]
    exact potentialWinning_iInter hc (fun n => hS (f n))
  · have heq : (⋂ i : ι, S i) = Set.univ := by
      ext x; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro i; exact absurd ⟨i⟩ hne
    rw [heq]
    intro β hβ0 _ B₀
    refine ⟨fun _ _ _ => none, fun play _ k => ?_, fun _ _ _ _ => Or.inl trivial⟩
    refine ⟨summable_zero, ?_⟩
    simp only [optBallPow, tsum_zero]
    exact Real.rpow_nonneg (mul_nonneg hβ0.le (play.B k).hpos.le) c

/-! ### Section 3: Dyadic-Block Tree Pruning (`neon_r4` Lemma 2.2) -/

/-- Level-`k` cell `idx` in `[u, v]` with branching base `B`:
`[u + L * idx / B^k, u + L * (idx + 1) / B^k]`. -/
noncomputable def dyadicCell {u v : ℝ} (huv : u < v) {B : ℕ} (hB : 0 < B) (k idx : ℕ) :
    ClosedBall1D where
  center := u + (v - u) * ((idx : ℝ) + 1 / 2) / (B : ℝ) ^ k
  radius := (v - u) / (2 * (B : ℝ) ^ k)
  hpos := div_pos (by linarith) (mul_pos (by norm_num) (pow_pos (by exact_mod_cast hB) k))

theorem dyadicCell_toSet {u v : ℝ} (huv : u < v) {B : ℕ} (hB : 0 < B) (k idx : ℕ) :
    (dyadicCell huv hB k idx).toSet =
      Set.Icc (u + (v - u) * (idx : ℝ) / (B : ℝ) ^ k)
        (u + (v - u) * ((idx : ℝ) + 1) / (B : ℝ) ^ k) := by
  unfold dyadicCell ClosedBall1D.toSet
  congr 1 <;> ring

theorem dyadicCell_zero {u v : ℝ} (huv : u < v) {B : ℕ} (hB : 0 < B) :
    dyadicCell huv hB 0 0 = ballOfIcc huv := by
  unfold dyadicCell ballOfIcc
  simp only [Nat.cast_zero, zero_add, pow_zero, div_one, mul_one]
  congr 1; ring

theorem dyadicCell_child_subset {u v : ℝ} (huv : u < v) {B : ℕ} (hB : 0 < B)
    (k idx r : ℕ) (hr : r < B) :
    (dyadicCell huv hB (k + 1) (B * idx + r)).toSet ⊆ (dyadicCell huv hB k idx).toSet := by
  rw [dyadicCell_toSet, dyadicCell_toSet]
  intro x hx
  have hL : 0 < v - u := by linarith
  have hBk : (0 : ℝ) < (B : ℝ) ^ k := pow_pos (by exact_mod_cast hB) k
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr_le : (r : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hr
  have hlo : u + (v - u) * (idx : ℝ) / (B : ℝ) ^ k ≤
      u + (v - u) * ((B * idx + r : ℕ) : ℝ) / (B : ℝ) ^ (k + 1) := by
    rw [pow_succ, add_le_add_iff_left, div_le_div_iff₀ hBk (mul_pos hBk hBpos)]
    push_cast
    have h1 : (B : ℝ) * (idx : ℝ) ≤ (B : ℝ) * (idx : ℝ) + (r : ℝ) := by linarith
    have h2 : (v - u) * (idx : ℝ) * ((B : ℝ) ^ k * (B : ℝ)) =
        (v - u) * ((B : ℝ) * (idx : ℝ)) * (B : ℝ) ^ k := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL.le) hBk.le
  have hhi : u + (v - u) * (((B * idx + r : ℕ) : ℝ) + 1) / (B : ℝ) ^ (k + 1) ≤
      u + (v - u) * ((idx : ℝ) + 1) / (B : ℝ) ^ k := by
    rw [pow_succ, add_le_add_iff_left, div_le_div_iff₀ (mul_pos hBk hBpos) hBk]
    push_cast
    have h1 : (B : ℝ) * (idx : ℝ) + (r : ℝ) + 1 ≤ (B : ℝ) * ((idx : ℝ) + 1) := by linarith
    have h2 : (v - u) * ((idx : ℝ) + 1) * ((B : ℝ) ^ k * (B : ℝ)) =
        (v - u) * ((B : ℝ) * ((idx : ℝ) + 1)) * (B : ℝ) ^ k := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL.le) hBk.le
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Helper: an open interval `A` of radius `r` meets at most `2` grid cells of width `w ≥ 2r`,
and in general meets at most `3 * (2r / w)` grid cells when `2r > w`. -/
theorem openBall_hits_cells_card_le {a w : ℝ} (hw : 0 < w) (A : OpenBall1D) (N : ℕ) :
    ((Finset.range N).filter (fun i : ℕ =>
      (A.toSet ∩ Set.Icc (a + w * (i : ℝ)) (a + w * ((i : ℝ) + 1))).Nonempty)).card ≤
      if 2 * A.radius ≤ w then 2 else Nat.floor (2 * A.radius / w) + 2 := by
  set S := (Finset.range N).filter (fun i : ℕ =>
    (A.toSet ∩ Set.Icc (a + w * (i : ℝ)) (a + w * ((i : ℝ) + 1))).Nonempty)
  -- Every `i ∈ S` satisfies `(A.center - A.radius - a) / w - 1 < i < (A.center + A.radius - a) / w`.
  have hmem : ∀ i ∈ S,
      (A.center - A.radius - a) / w - 1 < (i : ℝ) ∧
      (i : ℝ) < (A.center + A.radius - a) / w := by
    intro i hi
    obtain ⟨x, hxA, hxI⟩ := (Finset.mem_filter.mp hi).2
    simp only [OpenBall1D.toSet, Set.mem_Ioo] at hxA
    simp only [Set.mem_Icc] at hxI
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hw]; linarith
    · rw [lt_div_iff₀ hw]; linarith
  by_cases hS : S.Nonempty
  · set i_min := S.min' hS
    set i_max := S.max' hS
    have hmin_mem : i_min ∈ S := S.min'_mem hS
    have hmax_mem : i_max ∈ S := S.max'_mem hS
    have hsub : S ⊆ Finset.Icc i_min i_max := fun i hi =>
      Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hcard_le : S.card ≤ i_max - i_min + 1 := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      have hle : i_min ≤ i_max := S.min'_le i_max hmax_mem
      omega
    have hdiff_lt : ((i_max - i_min : ℕ) : ℝ) < 2 * A.radius / w + 1 := by
      have hle : i_min ≤ i_max := S.min'_le i_max hmax_mem
      rw [Nat.cast_sub hle]
      have h1 := (hmem i_min hmin_mem).1
      have h2 := (hmem i_max hmax_mem).2
      have hsub_eq : (A.center + A.radius - a) / w - ((A.center - A.radius - a) / w - 1) =
          2 * A.radius / w + 1 := by field_simp; ring
      linarith
    split_ifs with hsmall
    · have hlt2 : ((i_max - i_min : ℕ) : ℝ) < 2 := by
        have : 2 * A.radius / w ≤ 1 := (div_le_one hw).mpr hsmall
        linarith
      have hlt2N : i_max - i_min < 2 := by exact_mod_cast hlt2
      omega
    · have hfl : i_max - i_min ≤ Nat.floor (2 * A.radius / w) + 1 := by
        have hlt_fl : ((i_max - i_min : ℕ) : ℝ) < (Nat.floor (2 * A.radius / w) : ℝ) + 2 := by
          have := Nat.lt_floor_add_one (2 * A.radius / w)
          linarith
        have hltN : i_max - i_min < Nat.floor (2 * A.radius / w) + 2 := by exact_mod_cast hlt_fl
        omega
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Convenient real-valued bound from `openBall_hits_cells_card_le`:
- if `2 * A.radius ≤ w`, hit count `≤ 2`;
- if `w < 2 * A.radius`, hit count `≤ 3 * (2 * A.radius / w)`. -/
theorem openBall_hits_cells_real_le {a w : ℝ} (hw : 0 < w) (A : OpenBall1D) (N : ℕ) :
    (((Finset.range N).filter (fun i : ℕ =>
      (A.toSet ∩ Set.Icc (a + w * (i : ℝ)) (a + w * ((i : ℝ) + 1))).Nonempty)).card : ℝ) ≤
      if 2 * A.radius ≤ w then 2 else 3 * (2 * A.radius / w) := by
  have h := openBall_hits_cells_card_le (a := a) hw A N
  split_ifs with hsmall
  · simp only [hsmall, ↓reduceIte] at h; exact_mod_cast h
  · simp only [hsmall, ↓reduceIte] at h
    have hR : (((Finset.range N).filter (fun i : ℕ =>
        (A.toSet ∩ Set.Icc (a + w * (i : ℝ)) (a + w * ((i : ℝ) + 1))).Nonempty)).card : ℝ) ≤
        (Nat.floor (2 * A.radius / w) : ℝ) + 2 := by exact_mod_cast h
    have hfl : (Nat.floor (2 * A.radius / w) : ℝ) ≤ 2 * A.radius / w :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) A.hpos.le) hw.le)
    have hgt1 : 1 < 2 * A.radius / w := (one_lt_div hw).mpr (not_le.mp hsmall)
    linarith

/-- Accumulated potential `Φ_k(J)` on a cell `J` from a finite list of previous legal moves
`moves : Fin k → (ℕ → Option OpenBall1D)`. -/
noncomputable def cellPotential (c : ℝ) {k : ℕ} (moves : Fin k → (ℕ → Option OpenBall1D))
    (J : ClosedBall1D) : ℝ :=
  ∑ j : Fin k, ∑' n : ℕ,
    match moves j n with
    | none => 0
    | some A =>
        if (A.toSet ∩ J.toSet).Nonempty ∧ A.radius ≤ J.radius then A.radius ^ c else 0

private theorem cellPotential_term_summable (c : ℝ) {M : ℕ → Option OpenBall1D}
    (hsumm : Summable (fun n => optBallPow c (M n))) (J : ClosedBall1D) :
    Summable (fun n : ℕ =>
      match M n with
      | none => (0 : ℝ)
      | some A => if (A.toSet ∩ J.toSet).Nonempty ∧ A.radius ≤ J.radius then A.radius ^ c else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsumm
  · cases M n with
    | none => exact le_rfl
    | some A => dsimp only; split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl]
  · cases M n with
    | none => simp [optBallPow]
    | some A =>
        dsimp only [optBallPow]
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg A.hpos.le c]

/-- **Core Dyadic-Block Tree-Pruning Step (`neon_r4` Lemma 2.2):**
With `B = 2^m`, `M = 2^{m-1}`, `β = 1/B`, `η = 1/12`, `0 < c < 1`, and
`2 B^c + 24 ≤ (1/4) B`, every surviving depth-`k` cell `J` with `Φ_k(J) ≤ η ρ_k^c` and
new legal move `M_k` (`∑' n, rad^c ≤ (β ρ_k)^c = ρ_{k+1}^c`) has at least `M = B / 2`
depth-`(k+1)` children `J'` that simultaneously:
1. avoid every `A` from `moves` or `M_k` with `A.radius > ρ_{k+1}`, and
2. satisfy `Φ_{k+1}(J') ≤ η ρ_{k+1}^c`. -/
theorem dyadic_pruning_step {u v c : ℝ} (huv : u < v) (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (hm : 2 ≤ m) (hBcond : 2 * ((2 ^ m : ℕ) : ℝ) ^ c + 24 ≤ (1 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ))
    {k idx : ℕ} (moves : Fin k → (ℕ → Option OpenBall1D))
    (hmoves_summ : ∀ j : Fin k, Summable (fun n => optBallPow c (moves j n)))
    (hJ_phi : cellPotential c moves (dyadicCell huv (by positivity : 0 < 2 ^ m) k idx) ≤
      (1 / 12 : ℝ) * (dyadicCell huv (by positivity : 0 < 2 ^ m) k idx).radius ^ c)
    (Mk : ℕ → Option OpenBall1D)
    (hMk : IsLegalMove c (1 / ((2 ^ m : ℕ) : ℝ))
      (dyadicCell huv (by positivity : 0 < 2 ^ m) k idx).radius Mk) :
    let B : ℕ := 2 ^ m
    let hB : 0 < B := by positivity
    let J := dyadicCell huv hB k idx
    let child : ℕ → ClosedBall1D := fun r => dyadicCell huv hB (k + 1) (B * idx + r)
    let moves' : Fin (k + 1) → (ℕ → Option OpenBall1D) := Fin.snoc moves Mk
    2 ^ (m - 1) ≤ ((Finset.range B).filter (fun r =>
      (∀ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A →
        (child r).radius < A.radius → A.radius ≤ J.radius → ¬(A.toSet ∩ (child r).toSet).Nonempty) ∧
      cellPotential c moves' (child r) ≤ (1 / 12 : ℝ) * (child r).radius ^ c)).card := by
  intro B hB J child moves'
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set ρk : ℝ := J.radius
  set ρ1 : ℝ := (v - u) / (2 * (B : ℝ) ^ (k + 1))
  have hρ1_eq : ∀ r : ℕ, (child r).radius = ρ1 := fun _ => rfl
  have hρ1_pos : 0 < ρ1 := div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hBpos (k + 1)))
  have hρ1_beta : (1 / (B : ℝ)) * ρk = ρ1 := by
    dsimp only [ρk, ρ1, J, dyadicCell]; rw [pow_succ]; ring
  have hρk_eq : ρk = (B : ℝ) * ρ1 := by
    rw [← hρ1_beta]; field_simp
  have hwidth : ∀ r : ℕ, (child r).toSet =
      Set.Icc ((u + (v - u) * (idx : ℝ) / (B : ℝ) ^ k) + (2 * ρ1) * (r : ℝ))
        ((u + (v - u) * (idx : ℝ) / (B : ℝ) ^ k) + (2 * ρ1) * ((r : ℝ) + 1)) := by
    intro r
    dsimp only [child]
    rw [dyadicCell_toSet]
    dsimp only [ρ1]
    have hBk : (B : ℝ) ^ k ≠ 0 := pow_ne_zero k hBpos.ne'
    have hBk1 : (B : ℝ) ^ (k + 1) = (B : ℝ) ^ k * (B : ℝ) := pow_succ (B : ℝ) k
    congr 1 <;> [ (push_cast; rw [hBk1]; field_simp; ring); (push_cast; rw [hBk1]; field_simp; ring) ]
  set a₀ : ℝ := u + (v - u) * (idx : ℝ) / (B : ℝ) ^ k
  set TypeA := (Finset.range B).filter (fun r =>
    ∃ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A ∧
      ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty)
  set TypeB := (Finset.range B).filter (fun r =>
    (1 / 12 : ℝ) * ρ1 ^ c < cellPotential c moves' (child r))
  -- Step 1: Bound `TypeA.card ≤ (1/4) * B`:
  have hTypeA : (TypeA.card : ℝ) ≤ (1 / 4 : ℝ) * (B : ℝ) := by
    let hitA : Fin k → ℕ → ℕ → ℝ := fun j n r =>
      match moves j n with
      | none => 0
      | some A =>
          if ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty then 1 else 0
    have hhitA_nonneg : ∀ (j : Fin k) (n r : ℕ), 0 ≤ hitA j n r := by
      intro j n r
      dsimp only [hitA]
      cases moves j n with
      | none => exact le_rfl
      | some A => dsimp only; split_ifs <;> norm_num
    have hhitA_summ : ∀ (j : Fin k) (r : ℕ), Summable (fun n => hitA j n r) := by
      intro j r
      refine Summable.of_nonneg_of_le (fun n => hhitA_nonneg j n r) (fun n => ?_)
        ((hmoves_summ j).mul_left (ρ1 ^ c)⁻¹)
      dsimp only [hitA, optBallPow]
      cases moves j n with
      | none => simp
      | some A =>
          dsimp only
          split_ifs with h
          · have hle : ρ1 ^ c ≤ A.radius ^ c := Real.rpow_le_rpow hρ1_pos.le h.1.le hc0.le
            have hp : 0 < ρ1 ^ c := Real.rpow_pos_of_pos hρ1_pos c
            rw [inv_mul_eq_div, one_le_div hp]; exact hle
          · exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hρ1_pos.le c))
              (Real.rpow_nonneg A.hpos.le c)
    have h1_le : ∀ r ∈ TypeA, (1 : ℝ) ≤ ∑ j : Fin k, ∑' n : ℕ, hitA j n r := by
      intro r hr
      obtain ⟨j, n, A, hmn, hgt, hle, hne⟩ := (Finset.mem_filter.mp hr).2
      have hterm : (1 : ℝ) = hitA j n r := by
        dsimp only [hitA]; rw [hmn]; simp only [hgt, hle, hne, and_self, ↓reduceIte]
      calc (1 : ℝ) = hitA j n r := hterm
        _ ≤ ∑' m : ℕ, hitA j m r := (hhitA_summ j r).le_tsum n (fun m _ => hhitA_nonneg j m r)
        _ ≤ ∑ j' : Fin k, ∑' m : ℕ, hitA j' m r :=
            Finset.single_le_sum (f := fun j' : Fin k => ∑' m : ℕ, hitA j' m r)
              (fun j' _ => tsum_nonneg (fun m => hhitA_nonneg j' m r)) (Finset.mem_univ j)
    have hsum_A : (TypeA.card : ℝ) ≤ ∑ j : Fin k, ∑' n : ℕ, ∑ r ∈ Finset.range B, hitA j n r := by
      calc (TypeA.card : ℝ) = ∑ _r ∈ TypeA, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ TypeA, ∑ j : Fin k, ∑' n : ℕ, hitA j n r := Finset.sum_le_sum h1_le
        _ ≤ ∑ r ∈ Finset.range B, ∑ j : Fin k, ∑' n : ℕ, hitA j n r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ =>
              Finset.sum_nonneg (fun j _ => tsum_nonneg (fun n => hhitA_nonneg j n r)))
        _ = ∑ j : Fin k, ∑ r ∈ Finset.range B, ∑' n : ℕ, hitA j n r := Finset.sum_comm
        _ = ∑ j : Fin k, ∑' n : ℕ, ∑ r ∈ Finset.range B, hitA j n r := by
            apply Finset.sum_congr rfl; intro j _
            rw [← Summable.tsum_finsetSum (fun r _ => hhitA_summ j r)]
    have hinner_bd : ∀ (j : Fin k) (n : ℕ),
        (∑ r ∈ Finset.range B, hitA j n r) ≤
          (3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c) *
            match moves j n with
            | none => 0
            | some A => if (A.toSet ∩ J.toSet).Nonempty ∧ A.radius ≤ ρk then A.radius ^ c else 0 := by
      intro j n
      dsimp only [hitA]
      cases hmn : moves j n with
      | none => simp
      | some A =>
          dsimp only
          by_cases hcond : ρ1 < A.radius ∧ A.radius ≤ ρk
          · by_cases hhitJ : (A.toSet ∩ J.toSet).Nonempty
            · rw [show (if (A.toSet ∩ J.toSet).Nonempty ∧ A.radius ≤ ρk then A.radius ^ c else 0) =
                  A.radius ^ c by simp [hhitJ, hcond.2]]
              have hcard_eq : (∑ r ∈ Finset.range B,
                  if ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty then (1 : ℝ) else 0) =
                  (((Finset.range B).filter (fun r : ℕ =>
                    (A.toSet ∩ Set.Icc (a₀ + (2 * ρ1) * (r : ℝ)) (a₀ + (2 * ρ1) * ((r : ℝ) + 1))).Nonempty)).card : ℝ) := by
                rw [Finset.card_filter, Nat.cast_sum]
                apply Finset.sum_congr rfl; intro r _
                rw [hwidth r]; simp only [hcond.1, hcond.2, true_and]
                split_ifs <;> simp
              rw [hcard_eq]
              have hle := openBall_hits_cells_real_le (a := a₀) (by linarith : 0 < 2 * ρ1) A B
              have hnot : ¬(2 * A.radius ≤ 2 * ρ1) := by linarith [hcond.1]
              simp only [hnot, ↓reduceIte] at hle
              have hratio_le : A.radius / ρ1 ≤ (B : ℝ) := by
                rw [div_le_iff₀ hρ1_pos]; linarith [hcond.2, hρk_eq]
              have hpow_le : (A.radius / ρ1) ^ (1 - c) ≤ (B : ℝ) ^ (1 - c) :=
                Real.rpow_le_rpow (div_nonneg A.hpos.le hρ1_pos.le) hratio_le (by linarith)
              have hdecomp : A.radius / ρ1 = (A.radius / ρ1) ^ (1 - c) * (A.radius / ρ1) ^ c := by
                rw [← Real.rpow_add (div_pos A.hpos hρ1_pos), sub_add_cancel, Real.rpow_one]
              calc _ ≤ 3 * (2 * A.radius / (2 * ρ1)) := hle
                _ = 3 * (A.radius / ρ1) := by ring
                _ = 3 * ((A.radius / ρ1) ^ (1 - c) * (A.radius / ρ1) ^ c) := by congr 1
                _ ≤ 3 * ((B : ℝ) ^ (1 - c) * (A.radius / ρ1) ^ c) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hpow_le
                        (Real.rpow_nonneg (div_nonneg A.hpos.le hρ1_pos.le) c)) (by norm_num)
                _ = (3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c) * A.radius ^ c := by
                    rw [Real.div_rpow A.hpos.le hρ1_pos.le]; ring
            · have hzero : ∀ r ∈ Finset.range B,
                  ¬(A.toSet ∩ (child r).toSet).Nonempty := fun r hr hne =>
                hhitJ (hne.mono (Set.inter_subset_inter_right _
                  (dyadicCell_child_subset huv hB k idx r (Finset.mem_range.mp hr))))
              have hsum0 : (∑ r ∈ Finset.range B,
                  if ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty
                  then (1 : ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro r hr
                simp only [hzero r hr, and_false, ↓reduceIte]
              rw [hsum0]
              exact mul_nonneg (by positivity)
                (by split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl])
          · have hsum0 : (∑ r ∈ Finset.range B,
                if ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty
                then (1 : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r _
              have hnot : ¬(ρ1 < A.radius ∧ A.radius ≤ ρk ∧ (A.toSet ∩ (child r).toSet).Nonempty) :=
                fun h => hcond ⟨h.1, h.2.1⟩
              simp only [hnot, ↓reduceIte]
            rw [hsum0]
            exact mul_nonneg (by positivity)
              (by split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl])
    have hA_phi : (TypeA.card : ℝ) ≤ (3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c) * cellPotential c moves J := by
      refine hsum_A.trans ?_
      unfold cellPotential
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [← tsum_mul_left]
      exact (summable_finset_sum_real (Finset.range B) (fun r _ => hhitA_summ j r)).tsum_le_tsum
        (fun n => hinner_bd j n)
        ((cellPotential_term_summable c (hmoves_summ j) J).mul_left _)
    have hpow_comb : (B : ℝ) ^ (1 - c) * (B : ℝ) ^ c = (B : ℝ) := by
      rw [← Real.rpow_add hBpos, sub_add_cancel, Real.rpow_one]
    have hρk_pow : ρk ^ c = (B : ℝ) ^ c * ρ1 ^ c := by
      rw [hρk_eq, Real.mul_rpow hBpos.le hρ1_pos.le]
    have hconst_nn : 0 ≤ 3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c := by positivity
    calc (TypeA.card : ℝ) ≤ (3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c) * cellPotential c moves J := hA_phi
      _ ≤ (3 * (B : ℝ) ^ (1 - c) / ρ1 ^ c) * ((1 / 12 : ℝ) * ρk ^ c) :=
          mul_le_mul_of_nonneg_left hJ_phi hconst_nn
      _ = (1 / 4 : ℝ) * ((B : ℝ) ^ (1 - c) * (B : ℝ) ^ c) := by
          rw [hρk_pow]
          have : ρ1 ^ c ≠ 0 := (Real.rpow_pos_of_pos hρ1_pos c).ne'
          field_simp; ring
      _ = (1 / 4 : ℝ) * (B : ℝ) := by rw [hpow_comb]
  -- Step 2: Bound `TypeB.card ≤ (1/4) * B` via Markov's inequality on `∑ r, Φ_{k+1}(child r)`:
  have hTypeB : (TypeB.card : ℝ) ≤ (1 / 4 : ℝ) * (B : ℝ) := by
    have hsum_child : ∑ r ∈ Finset.range B, cellPotential c moves' (child r) ≤
        2 * (cellPotential c moves J + ρ1 ^ c) := by
      have hsplit_phi : ∀ r : ℕ, cellPotential c moves' (child r) =
          cellPotential c moves (child r) +
          ∑' n : ℕ, match Mk n with
            | none => (0 : ℝ)
            | some A => if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ ρ1 then A.radius ^ c else 0 := by
        intro r
        unfold cellPotential
        rw [Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro j _
          simp only [moves', Fin.snoc_castSucc]
        · simp only [moves', Fin.snoc_last, hρ1_eq r]
      simp_rw [hsplit_phi, Finset.sum_add_distrib]
      -- Bound old moves contribution `≤ 2 * Φ_k(J)`:
      have hold : ∑ r ∈ Finset.range B, cellPotential c moves (child r) ≤ 2 * cellPotential c moves J := by
        unfold cellPotential
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        rw [← Summable.tsum_finsetSum (fun r _ => cellPotential_term_summable c (hmoves_summ j) (child r)),
          ← tsum_mul_left]
        refine (summable_finset_sum_real (Finset.range B)
          (fun r _ => cellPotential_term_summable c (hmoves_summ j) (child r))).tsum_le_tsum ?_
          ((cellPotential_term_summable c (hmoves_summ j) J).mul_left 2)
        intro n
        cases hmn : moves j n with
        | none => simp
        | some A =>
            dsimp only
            by_cases hrad : A.radius ≤ ρ1
            · have hradk : A.radius ≤ ρk := hrad.trans (by
                have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
                nlinarith [hρk_eq, hρ1_pos])
              by_cases hhitJ : (A.toSet ∩ J.toSet).Nonempty
              · rw [show (if (A.toSet ∩ J.toSet).Nonempty ∧ A.radius ≤ J.radius then A.radius ^ c else 0) =
                    A.radius ^ c by simp [hhitJ, show A.radius ≤ J.radius from hradk]]
                have hpull : ∑ r ∈ Finset.range B,
                    (if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ (child r).radius then A.radius ^ c else 0) =
                    (((Finset.range B).filter (fun r : ℕ =>
                      (A.toSet ∩ Set.Icc (a₀ + (2 * ρ1) * (r : ℝ)) (a₀ + (2 * ρ1) * ((r : ℝ) + 1))).Nonempty)).card : ℝ) *
                      A.radius ^ c := by
                  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro r _
                  rw [hwidth r, hρ1_eq r]
                  simp only [hrad, and_true]
                  split_ifs <;> ring
                rw [hpull]
                have hle := openBall_hits_cells_real_le (a := a₀) (by linarith : 0 < 2 * ρ1) A B
                have h2le : 2 * A.radius ≤ 2 * ρ1 := by linarith
                simp only [h2le, ↓reduceIte] at hle
                exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg A.hpos.le c)
              · have hzero : ∀ r ∈ Finset.range B, ¬(A.toSet ∩ (child r).toSet).Nonempty :=
                  fun r hr hne => hhitJ (hne.mono (Set.inter_subset_inter_right _
                    (dyadicCell_child_subset huv hB k idx r (Finset.mem_range.mp hr))))
                have hs0 : ∑ r ∈ Finset.range B,
                    (if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ (child r).radius then A.radius ^ c else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro r hr
                  simp only [hzero r hr, false_and, ↓reduceIte]
                rw [hs0]
                exact mul_nonneg (by norm_num)
                  (by split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl])
            · have hs0 : ∑ r ∈ Finset.range B,
                  (if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ (child r).radius then A.radius ^ c else 0) = 0 := by
                apply Finset.sum_eq_zero; intro r _
                rw [hρ1_eq r]; simp only [hrad, and_false, ↓reduceIte]
              rw [hs0]
              exact mul_nonneg (by norm_num)
                (by split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl])
      -- Bound new move `Mk` contribution `≤ 2 * ρ1^c`:
      have hnew : ∑ r ∈ Finset.range B, ∑' n : ℕ,
          (match Mk n with
           | none => (0 : ℝ)
           | some A => if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ ρ1 then A.radius ^ c else 0) ≤
          2 * ρ1 ^ c := by
        rw [← Summable.tsum_finsetSum (fun r _ => by
          have := cellPotential_term_summable c hMk.1 (child r)
          simpa [hρ1_eq r] using this)]
        have hle_tsum : (∑' n : ℕ, ∑ r ∈ Finset.range B,
            match Mk n with
            | none => (0 : ℝ)
            | some A => if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ ρ1 then A.radius ^ c else 0) ≤
            ∑' n : ℕ, 2 * optBallPow c (Mk n) := by
          refine (summable_finset_sum_real (Finset.range B) (fun r _ => by
            have := cellPotential_term_summable c hMk.1 (child r)
            simpa [hρ1_eq r] using this)).tsum_le_tsum (fun n => ?_) (hMk.1.mul_left 2)
          cases hmn : Mk n with
          | none => simp [optBallPow]
          | some A =>
              simp only [optBallPow]
              by_cases hrad : A.radius ≤ ρ1
              · have hpull : ∑ r ∈ Finset.range B,
                    (if (A.toSet ∩ (child r).toSet).Nonempty ∧ A.radius ≤ ρ1 then A.radius ^ c else 0) =
                    (((Finset.range B).filter (fun r : ℕ =>
                      (A.toSet ∩ Set.Icc (a₀ + (2 * ρ1) * (r : ℝ)) (a₀ + (2 * ρ1) * ((r : ℝ) + 1))).Nonempty)).card : ℝ) *
                      A.radius ^ c := by
                  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro r _
                  rw [hwidth r]; simp only [hrad, and_true]; split_ifs <;> ring
                rw [hpull]
                have hle := openBall_hits_cells_real_le (a := a₀) (by linarith : 0 < 2 * ρ1) A B
                have h2le : 2 * A.radius ≤ 2 * ρ1 := by linarith
                simp only [h2le, ↓reduceIte] at hle
                exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg A.hpos.le c)
              · simp only [hrad, and_false, ↓reduceIte, Finset.sum_const_zero]
                exact mul_nonneg (by norm_num) (Real.rpow_nonneg A.hpos.le c)
        refine hle_tsum.trans ?_
        rw [tsum_mul_left]
        have hMk2 := hMk.2
        rw [hρ1_beta] at hMk2
        linarith
      linarith
    have hmarkov : (TypeB.card : ℝ) * ((1 / 12 : ℝ) * ρ1 ^ c) ≤
        ∑ r ∈ Finset.range B, cellPotential c moves' (child r) := by
      calc (TypeB.card : ℝ) * ((1 / 12 : ℝ) * ρ1 ^ c)
          = ∑ _r ∈ TypeB, ((1 / 12 : ℝ) * ρ1 ^ c) := by simp
        _ ≤ ∑ r ∈ TypeB, cellPotential c moves' (child r) :=
            Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
        _ ≤ ∑ r ∈ Finset.range B, cellPotential c moves' (child r) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ =>
              Finset.sum_nonneg (fun j _ => tsum_nonneg (fun n => by
                cases moves' j n with
                | none => exact le_rfl
                | some A => dsimp only; split_ifs <;> [exact Real.rpow_nonneg A.hpos.le c; exact le_rfl])))
    have hρk_pow : ρk ^ c = (B : ℝ) ^ c * ρ1 ^ c := by
      rw [hρk_eq, Real.mul_rpow hBpos.le hρ1_pos.le]
    have htot : (TypeB.card : ℝ) * ((1 / 12 : ℝ) * ρ1 ^ c) ≤
        ((1 / 6 : ℝ) * (B : ℝ) ^ c + 2) * ρ1 ^ c := by
      calc _ ≤ 2 * (cellPotential c moves J + ρ1 ^ c) := hmarkov.trans hsum_child
        _ ≤ 2 * ((1 / 12 : ℝ) * ρk ^ c + ρ1 ^ c) := by linarith [hJ_phi]
        _ = ((1 / 6 : ℝ) * (B : ℝ) ^ c + 2) * ρ1 ^ c := by rw [hρk_pow]; ring
    have hρ1c_pos : 0 < ρ1 ^ c := Real.rpow_pos_of_pos hρ1_pos c
    have hdiv : (TypeB.card : ℝ) ≤ 2 * (B : ℝ) ^ c + 24 := by
      nlinarith
    exact hdiv.trans hBcond
  -- Step 3: Complement of `TypeA ∪ TypeB` inside `Finset.range B` has size ≥ `B / 2 = 2^{m-1}`:
  set Good := (Finset.range B).filter (fun r =>
    (∀ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A →
      (child r).radius < A.radius → A.radius ≤ J.radius → ¬(A.toSet ∩ (child r).toSet).Nonempty) ∧
    cellPotential c moves' (child r) ≤ (1 / 12 : ℝ) * (child r).radius ^ c)
  have hcover : Finset.range B ⊆ Good ∪ (TypeA ∪ TypeB) := by
    intro r hr
    by_cases hA : r ∈ TypeA
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hA)
    · by_cases hB' : r ∈ TypeB
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hB')
      · apply Finset.mem_union_left
        simp only [Good, Finset.mem_filter]
        refine ⟨hr, ?_, ?_⟩
        · intro j n A hmn hgt hle hne
          exact hA (Finset.mem_filter.mpr ⟨hr, j, n, A, hmn, hgt, hle, hne⟩)
        · exact not_lt.mp (fun hlt => hB' (Finset.mem_filter.mpr ⟨hr, hlt⟩))
  have hcard_sum : B ≤ Good.card + TypeA.card + TypeB.card := by
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_range] at h1
    have h2 := Finset.card_union_le Good (TypeA ∪ TypeB)
    have h3 := Finset.card_union_le TypeA TypeB
    omega
  have hcardR : (B : ℝ) ≤ (Good.card : ℝ) + (TypeA.card : ℝ) + (TypeB.card : ℝ) := by
    exact_mod_cast hcard_sum
  have hGoodR : (1 / 2 : ℝ) * (B : ℝ) ≤ (Good.card : ℝ) := by linarith
  have hB2 : (2 : ℕ) * 2 ^ (m - 1) = B := by
    dsimp only [B]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hB2R : (2 ^ (m - 1) : ℝ) = (1 / 2 : ℝ) * (B : ℝ) := by
    have : (2 : ℝ) * (2 ^ (m - 1) : ℝ) = (B : ℝ) := by exact_mod_cast hB2
    linarith
  have hGood_ge : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ (Good.card : ℝ) := by
    push_cast; linarith
  exact_mod_cast hGood_ge

/-! ### Section 4: Pruned Dyadic Cantor Tree & Compact-Cover `dimH` Lower Bound -/

/-- A uniform `M`-branching subtree of `B`-adic cells inside `[u, v]`. -/
structure DyadicSubtree (u v : ℝ) (huv : u < v) (B M : ℕ) (hB : 0 < B) where
  idx : ∀ k : ℕ, (Fin k → Fin M) → ℕ
  idx_zero : ∀ w, idx 0 w = 0
  idx_child : ∀ k (w : Fin k → Fin M) (i : Fin M),
    ∃ r < B, idx (k + 1) (Fin.snoc w i) = B * idx k w + r
  idx_inj : ∀ k (w : Fin k → Fin M), Function.Injective (fun i : Fin M => idx (k + 1) (Fin.snoc w i))

/-- Prefix of a sequence `f : ℕ → Fin M` of length `k`. -/
def seqPrefix {M : ℕ} (f : ℕ → Fin M) (k : ℕ) : Fin k → Fin M := fun i => f i.val

theorem seqPrefix_succ {M : ℕ} (f : ℕ → Fin M) (k : ℕ) :
    seqPrefix f (k + 1) = Fin.snoc (seqPrefix f k) (f k) := by
  ext i
  by_cases h : i.val < k
  · have hi : i = Fin.castSucc ⟨i.val, h⟩ := by ext; rfl
    rw [hi, Fin.snoc_castSucc]; rfl
  · have hi : i = Fin.last k := by ext; simp; omega
    rw [hi, Fin.snoc_last]; rfl

theorem DyadicSubtree.idx_global_inj {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 0 < B}
    (T : DyadicSubtree u v huv B M hB) (k : ℕ) : Function.Injective (T.idx k) := by
  induction k with
  | zero =>
      intro w₁ w₂ _; ext i; exact Fin.elim0 i
  | succ k ih =>
      intro w₁ w₂ heq
      have h1 : w₁ = Fin.snoc (Fin.init w₁) (w₁ (Fin.last k)) := (Fin.snoc_init_self w₁).symm
      have h2 : w₂ = Fin.snoc (Fin.init w₂) (w₂ (Fin.last k)) := (Fin.snoc_init_self w₂).symm
      rw [h1, h2] at heq ⊢
      obtain ⟨r₁, hr₁, hq₁⟩ := T.idx_child k (Fin.init w₁) (w₁ (Fin.last k))
      obtain ⟨r₂, hr₂, hq₂⟩ := T.idx_child k (Fin.init w₂) (w₂ (Fin.last k))
      rw [hq₁, hq₂] at heq
      have hdiv : T.idx k (Fin.init w₁) = T.idx k (Fin.init w₂) := by
        have h1d : (B * T.idx k (Fin.init w₁) + r₁) / B = T.idx k (Fin.init w₁) := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hr₁, add_zero]
        have h2d : (B * T.idx k (Fin.init w₂) + r₂) / B = T.idx k (Fin.init w₂) := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hr₂, add_zero]
        rw [← h1d, ← h2d, heq]
      have hinit : Fin.init w₁ = Fin.init w₂ := ih hdiv
      rw [hinit] at heq hq₁ ⊢
      have hlast : w₁ (Fin.last k) = w₂ (Fin.last k) := T.idx_inj k (Fin.init w₂) (by
        dsimp only; rw [hq₁, hq₂]; exact heq)
      rw [hlast]

theorem DyadicSubtree.cell_subset_succ {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 0 < B}
    (T : DyadicSubtree u v huv B M hB) (f : ℕ → Fin M) (k : ℕ) :
    (dyadicCell huv hB (k + 1) (T.idx (k + 1) (seqPrefix f (k + 1)))).toSet ⊆
      (dyadicCell huv hB k (T.idx k (seqPrefix f k))).toSet := by
  rw [seqPrefix_succ]
  obtain ⟨r, hr, hq⟩ := T.idx_child k (seqPrefix f k) (f k)
  rw [hq]
  exact dyadicCell_child_subset huv hB k (T.idx k (seqPrefix f k)) r hr

/-- Left endpoint of the level-`k` cell along a branch `f : ℕ → Fin M`. -/
noncomputable def DyadicSubtree.branchLeft {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 0 < B}
    (T : DyadicSubtree u v huv B M hB) (f : ℕ → Fin M) (k : ℕ) : ℝ :=
  u + (v - u) * (T.idx k (seqPrefix f k) : ℝ) / (B : ℝ) ^ k

/-- Canonical limit point `embed f ∈ ⋂ k, cell(k, T.idx k (prefix f k)) ⊆ [u, v]`. -/
noncomputable def DyadicSubtree.embed {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 0 < B}
    (T : DyadicSubtree u v huv B M hB) (f : ℕ → Fin M) : ℝ :=
  ⨆ k : ℕ, T.branchLeft f k

theorem DyadicSubtree.embed_mem_cell {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 0 < B}
    (T : DyadicSubtree u v huv B M hB) (f : ℕ → Fin M) (k : ℕ) :
    T.embed f ∈ (dyadicCell huv hB k (T.idx k (seqPrefix f k))).toSet := by
  have hanti : Antitone (fun n => (dyadicCell huv hB n (T.idx n (seqPrefix f n))).toSet) :=
    antitone_nat_of_succ_le (fun n => T.cell_subset_succ f n)
  have hmono : Monotone (T.branchLeft f) := monotone_nat_of_le_succ (fun n => by
    have hsub := T.cell_subset_succ f n
    rw [dyadicCell_toSet, dyadicCell_toSet] at hsub
    have hmem : T.branchLeft f (n + 1) ∈
        Set.Icc (T.branchLeft f (n + 1))
          (u + (v - u) * ((T.idx (n + 1) (seqPrefix f (n + 1)) : ℝ) + 1) / (B : ℝ) ^ (n + 1)) := by
      refine ⟨le_rfl, ?_⟩
      dsimp only [DyadicSubtree.branchLeft]
      have hL : 0 < v - u := by linarith
      have hBp : (0 : ℝ) < (B : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hB) (n + 1)
      rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hBp]
      nlinarith
    exact (hsub hmem).1)
  have hle_right : ∀ n : ℕ, T.branchLeft f n ≤
      u + (v - u) * ((T.idx k (seqPrefix f k) : ℝ) + 1) / (B : ℝ) ^ k := by
    intro n
    rcases le_total n k with hnk | hkn
    · calc T.branchLeft f n ≤ T.branchLeft f k := hmono hnk
        _ ≤ u + (v - u) * ((T.idx k (seqPrefix f k) : ℝ) + 1) / (B : ℝ) ^ k := by
            dsimp only [DyadicSubtree.branchLeft]
            have hL : 0 < v - u := by linarith
            have hBp : (0 : ℝ) < (B : ℝ) ^ k := pow_pos (by exact_mod_cast hB) k
            rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hBp]; nlinarith
    · have hsub := hanti hkn
      dsimp only at hsub
      rw [dyadicCell_toSet, dyadicCell_toSet] at hsub
      have hmem : T.branchLeft f n ∈ Set.Icc (T.branchLeft f n)
          (u + (v - u) * ((T.idx n (seqPrefix f n) : ℝ) + 1) / (B : ℝ) ^ n) := by
        refine ⟨le_rfl, ?_⟩
        dsimp only [DyadicSubtree.branchLeft]
        have hL : 0 < v - u := by linarith
        have hBp : (0 : ℝ) < (B : ℝ) ^ n := pow_pos (by exact_mod_cast hB) n
        rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hBp]; nlinarith
      exact (hsub hmem).2
  rw [dyadicCell_toSet]
  refine ⟨le_ciSup ⟨_, Set.forall_mem_range.mpr hle_right⟩ k, ciSup_le hle_right⟩

theorem DyadicSubtree.continuous_embed {u v : ℝ} {huv : u < v} {B M : ℕ} {hB : 2 ≤ B}
    (T : DyadicSubtree u v huv B M (by omega)) : Continuous T.embed := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hzero : Tendsto (fun k : ℕ => (v - u) / (B : ℝ) ^ k) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))
      ((div_lt_one (by positivity)).mpr hB1)).const_mul (v - u)
    rw [mul_zero] at h
    refine h.congr (fun k => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
  have hwidth : (v - u) / (B : ℝ) ^ k < ε := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by linarith) (pow_pos (by positivity) k))] at h
    exact h
  -- Product-topology neighborhood fixing coordinates `< k`:
  have hmem_nhds : {g : ℕ → Fin M | ∀ i : Fin k, g i.val = f i.val} ∈ 𝓝 f := by
    have heq : {g : ℕ → Fin M | ∀ i : Fin k, g i.val = f i.val} =
        ⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun g : ℕ → Fin M => g i.val) ⁻¹' {f i.val} := by
      ext g; simp
    rw [heq]
    refine (Filter.biInter_finset_mem (Finset.univ : Finset (Fin k))).mpr (fun i _ => ?_)
    exact (continuous_apply i.val).continuousAt.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds rfl)
  refine Filter.mem_of_superset hmem_nhds (fun g hg => ?_)
  have hpref : seqPrefix g k = seqPrefix f k := by funext i; exact hg i
  have hf_mem := T.embed_mem_cell f k
  have hg_mem := T.embed_mem_cell g k
  rw [hpref] at hg_mem
  rw [dyadicCell_toSet] at hf_mem hg_mem
  change dist (T.embed g) (T.embed f) < ε
  rw [Real.dist_eq, abs_lt]
  have hspan : (u + (v - u) * ((T.idx k (seqPrefix f k) : ℝ) + 1) / (B : ℝ) ^ k) -
      (u + (v - u) * (T.idx k (seqPrefix f k) : ℝ) / (B : ℝ) ^ k) = (v - u) / (B : ℝ) ^ k := by
    ring
  constructor <;> linarith [hf_mem.1, hf_mem.2, hg_mem.1, hg_mem.2]

/-- **Inductive Tree Construction:** a `(c, 2^{-m})`-winning strategy on `[u, v]` produces a
`2^{m-1}`-branching dyadic subtree whose embedded compact Cantor set lies entirely inside
`S ∩ [u, v]`. -/
theorem dyadic_cantor_tree {u v c : ℝ} (huv : u < v) (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hBcond : 2 * ((2 ^ m : ℕ) : ℝ) ^ c + 24 ≤ (1 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ))
    {S : Set ℝ} (hwin : PotentialWinningOn c (1 / ((2 ^ m : ℕ) : ℝ)) (ballOfIcc huv) S) :
    ∃ T : DyadicSubtree u v huv (2 ^ m) (2 ^ (m - 1)) (by positivity),
      Set.range T.embed ⊆ S ∩ Set.Icc u v := by
  set B : ℕ := 2 ^ m
  set M : ℕ := 2 ^ (m - 1)
  have hB : 0 < B := by positivity
  have hB2 : 2 ≤ B := by
    dsimp only [B]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  set β : ℝ := 1 / (B : ℝ)
  have hβ0 : 0 < β := div_pos zero_lt_one (by exact_mod_cast hB)
  have hβ1 : β < 1 := (div_lt_one (by exact_mod_cast hB)).mpr (by exact_mod_cast (by omega : 1 < B))
  obtain ⟨strat, hstrat_leg, hstrat_win⟩ := hwin
  -- Helper: given a valid cell-index chain `chain : Fin (k + 1) → ℕ` with `chain 0 = 0` and
  -- each `chain (i+1) = B * chain i + r_i` (`r_i < B`), its balls form a legal prefix of `BobPlay β`.
  let ballChain : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → (Fin (k + 1) → ClosedBall1D) :=
    fun chain i => dyadicCell huv hB i.val (chain i)
  have hchain_legal : ∀ {k : ℕ} (chain : Fin (k + 1) → ℕ),
      chain 0 = 0 →
      (∀ i (hi : i < k), ∃ r < B, chain ⟨i + 1, by omega⟩ = B * chain ⟨i, by omega⟩ + r) →
      IsLegalMove c β (dyadicCell huv hB k (chain (Fin.last k))).radius
        (strat k (ballChain chain)) := by
    intro k chain hc0' hstep
    let play := extendPrefix hβ0 hβ1 (ballChain chain)
      (fun i hi => by
        obtain ⟨r, hr, hq⟩ := hstep i hi
        dsimp only [ballChain]
        rw [hq]
        exact dyadicCell_child_subset huv hB i (chain ⟨i, by omega⟩) r hr)
      (fun i hi => by
        dsimp only [ballChain, dyadicCell, β]
        rw [pow_succ]; apply le_of_eq; ring)
    have hplay0 : play.B 0 = ballOfIcc huv := by
      dsimp only [play, extendPrefix]
      simp only [Nat.zero_le, ↓reduceDIte, ballChain]
      change dyadicCell huv hB 0 (chain 0) = ballOfIcc huv
      rw [hc0', dyadicCell_zero]
    have hpref : (fun i : Fin (k + 1) => play.B i.val) = ballChain chain := by
      ext i
      dsimp only [play, extendPrefix]
      have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      simp only [hi, ↓reduceDIte]
    have hleg := hstrat_leg play hplay0 k
    rw [hpref] at hleg
    have hBk : play.B k = dyadicCell huv hB k (chain (Fin.last k)) := by
      dsimp only [play, extendPrefix]
      simp only [le_refl, ↓reduceDIte, ballChain]; rfl
    rw [hBk] at hleg
    exact hleg
  -- Package inductive state at depth `k`: `idx : (Fin k → Fin M) → ℕ` plus invariants!
  let State : ℕ → Type := fun k =>
    { data : (∀ j ≤ k, (Fin j → Fin M) → ℕ) //
      (∀ w, data 0 (Nat.zero_le k) w = 0) ∧
      (∀ j (hj : j + 1 ≤ k) (w : Fin j → Fin M) (i : Fin M),
        ∃ r < B, data (j + 1) hj (Fin.snoc w i) = B * data j (by omega) w + r) ∧
      (∀ j (hj : j + 1 ≤ k) (w : Fin j → Fin M),
        Function.Injective (fun i : Fin M => data (j + 1) hj (Fin.snoc w i))) ∧
      (∀ (w : Fin k → Fin M),
        let chain : Fin (k + 1) → ℕ := fun i => data i.val (Nat.lt_succ_iff.mp i.isLt) (fun t => w ⟨t.val, by omega⟩)
        let moves : Fin k → (ℕ → Option OpenBall1D) := fun j =>
          strat j.val (fun i : Fin (j.val + 1) => ballChain chain ⟨i.val, by omega⟩)
        (∀ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A →
          (dyadicCell huv hB k (data k le_rfl w)).radius < A.radius →
          ¬(A.toSet ∩ (dyadicCell huv hB k (data k le_rfl w)).toSet).Nonempty) ∧
        cellPotential c moves (dyadicCell huv hB k (data k le_rfl w)) ≤
          (1 / 12 : ℝ) * (dyadicCell huv hB k (data k le_rfl w)).radius ^ c) }
  -- Base state `k = 0`:
  have hstate0 : State 0 := by
    refine ⟨fun j _ _ => 0, fun _ => rfl, fun j hj => by omega, fun j hj => by omega, fun w => ?_⟩
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    unfold cellPotential
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (dyadicCell huv hB 0 0).hpos.le c)
  -- Step `State k → State (k + 1)` extending `data` identically on `j ≤ k`:
  have hstep_state : ∀ k : ℕ, ∀ s : State k,
      ∃ s' : State (k + 1), ∀ j (hj : j ≤ k), s'.1 j (by omega) = s.1 j hj := by
    intro k ⟨data, h0, hchild, hinj, hinv⟩
    -- For every `w : Fin k → Fin M`, apply `dyadic_pruning_step` to pick `M` distinct surviving children!
    have hchoose_w : ∀ w : Fin k → Fin M,
        ∃ f : Fin M → ℕ,
          Function.Injective f ∧
          (∀ i : Fin M, f i < B) ∧
          (let chain : Fin (k + 1) → ℕ := fun t => data t.val (Nat.lt_succ_iff.mp t.isLt) (fun q => w ⟨q.val, by omega⟩)
           let moves : Fin k → (ℕ → Option OpenBall1D) := fun j =>
             strat j.val (fun t : Fin (j.val + 1) => ballChain chain ⟨t.val, by omega⟩)
           let Mk := strat k (ballChain chain)
           let moves' : Fin (k + 1) → (ℕ → Option OpenBall1D) := Fin.snoc moves Mk
           ∀ i : Fin M,
             let J' := dyadicCell huv hB (k + 1) (B * data k le_rfl w + f i)
             (∀ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A →
               J'.radius < A.radius → A.radius ≤ (dyadicCell huv hB k (data k le_rfl w)).radius →
               ¬(A.toSet ∩ J'.toSet).Nonempty) ∧
             cellPotential c moves' J' ≤ (1 / 12 : ℝ) * J'.radius ^ c) := by
      intro w
      let chain : Fin (k + 1) → ℕ := fun t => data t.val (Nat.lt_succ_iff.mp t.isLt) (fun q => w ⟨q.val, by omega⟩)
      let moves : Fin k → (ℕ → Option OpenBall1D) := fun j =>
        strat j.val (fun t : Fin (j.val + 1) => ballChain chain ⟨t.val, by omega⟩)
      have hchain_step : ∀ i (hi : i < k), ∃ r < B, chain ⟨i + 1, by omega⟩ = B * chain ⟨i, by omega⟩ + r := by
        intro i hi
        dsimp only [chain]
        have hsnoc : (fun q : Fin (i + 1) => w ⟨q.val, by omega⟩) =
            Fin.snoc (fun q : Fin i => w ⟨q.val, by omega⟩) (w ⟨i, hi⟩) := by
          ext q
          by_cases hq : q.val < i
          · have : q = Fin.castSucc ⟨q.val, hq⟩ := by ext; rfl
            rw [this, Fin.snoc_castSucc]; rfl
          · have : q = Fin.last i := by ext; simp; omega
            rw [this, Fin.snoc_last]; rfl
        rw [hsnoc]
        exact hchild i (by omega) _ _
      have hMk : IsLegalMove c β (dyadicCell huv hB k (data k le_rfl w)).radius (strat k (ballChain chain)) := by
        have h := hchain_legal chain (h0 _) hchain_step
        have hlast : chain (Fin.last k) = data k le_rfl w := by
          dsimp only [chain]; congr 1
        rw [hlast] at h
        exact h
      have hmoves_summ : ∀ j : Fin k, Summable (fun n => optBallPow c (moves j n)) := by
        intro j
        let chainj : Fin (j.val + 1) → ℕ := fun t => chain ⟨t.val, by omega⟩
        have hlegj := hchain_legal chainj (h0 _) (fun i hi => hchain_step i (by omega))
        exact hlegj.1
      have hpr := dyadic_pruning_step huv hc0 hc1 hm hBcond moves hmoves_summ (hinv w).2
        (strat k (ballChain chain)) hMk
      set Good := (Finset.range B).filter (fun r =>
        (∀ (j : Fin k) (n : ℕ) (A : OpenBall1D), moves j n = some A →
          (dyadicCell huv hB (k + 1) (B * data k le_rfl w + r)).radius < A.radius →
          A.radius ≤ (dyadicCell huv hB k (data k le_rfl w)).radius →
          ¬(A.toSet ∩ (dyadicCell huv hB (k + 1) (B * data k le_rfl w + r)).toSet).Nonempty) ∧
        cellPotential c (Fin.snoc moves (strat k (ballChain chain)))
          (dyadicCell huv hB (k + 1) (B * data k le_rfl w + r)) ≤
          (1 / 12 : ℝ) * (dyadicCell huv hB (k + 1) (B * data k le_rfl w + r)).radius ^ c)
      have hcard : M ≤ Good.card := hpr
      let e : Fin Good.card ≃ Good := Good.equivFin.symm
      refine ⟨fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).val, ?_, ?_, ?_⟩
      · intro i₁ i₂ heq
        have hsub : e ⟨i₁.val, lt_of_lt_of_le i₁.isLt hcard⟩ = e ⟨i₂.val, lt_of_lt_of_le i₂.isLt hcard⟩ :=
          Subtype.ext heq
        have hfin := e.injective hsub
        exact Fin.ext (Fin.mk.inj hfin)
      · intro i
        exact Finset.mem_range.mp (Finset.mem_filter.mp (e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).2).1
      · dsimp only
        intro i
        exact (Finset.mem_filter.mp (e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).2).2
    choose f hf_inj hf_lt hf_good using hchoose_w
    let data' : ∀ j ≤ k + 1, (Fin j → Fin M) → ℕ := fun j hj w =>
      if hjk : j ≤ k then data j hjk w
      else
        have hjeq : j = k + 1 := by omega
        B * data k le_rfl (fun q : Fin k => w ⟨q.val, by omega⟩) + f (fun q : Fin k => w ⟨q.val, by omega⟩) (w ⟨k, by omega⟩)
    refine ⟨⟨data', ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w; dsimp only [data']; simp only [Nat.zero_le, ↓reduceDIte]; exact h0 w
    · intro j hj w i
      by_cases hjk : j + 1 ≤ k
      · dsimp only [data']; simp only [hjk, show j ≤ k by omega, ↓reduceDIte]
        exact hchild j hjk w i
      · have hjeq : j = k := by omega
        subst hjeq
        dsimp only [data']
        simp only [Nat.not_succ_le_self, le_refl, ↓reduceDIte]
        have hinit : (fun q : Fin j => (Fin.snoc (α := fun _ => Fin M) w i) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = w := by
          funext q
          exact Fin.snoc_castSucc (α := fun _ => Fin M) i w q
        have hlast : (Fin.snoc (α := fun _ => Fin M) w i) ⟨j, Nat.lt_succ_self j⟩ = i :=
          Fin.snoc_last (α := fun _ => Fin M) i w
        rw [hinit, hlast]
        exact ⟨f w i, hf_lt w i, rfl⟩
    · intro j hj w i₁ i₂ heq
      by_cases hjk : j + 1 ≤ k
      · dsimp only [data'] at heq; simp only [hjk, ↓reduceDIte] at heq
        exact hinj j hjk w heq
      · have hjeq : j = k := by omega
        subst hjeq
        dsimp only [data'] at heq
        simp only [Nat.not_succ_le_self, ↓reduceDIte] at heq
        have hinit : ∀ i : Fin M, (fun q : Fin j => (Fin.snoc (α := fun _ => Fin M) w i) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = w := fun i => by
          funext q
          exact Fin.snoc_castSucc (α := fun _ => Fin M) i w q
        have hlast : ∀ i : Fin M, (Fin.snoc (α := fun _ => Fin M) w i) ⟨j, Nat.lt_succ_self j⟩ = i := fun i =>
          Fin.snoc_last (α := fun _ => Fin M) i w
        rw [hinit i₁, hinit i₂, hlast i₁, hlast i₂] at heq
        exact hf_inj w (Nat.add_left_cancel heq)
    · intro w
      set w0 : Fin k → Fin M := fun q => w ⟨q.val, by omega⟩
      set i0 : Fin M := w ⟨k, by omega⟩
      have hd_top : data' (k + 1) le_rfl w = B * data k le_rfl w0 + f w0 i0 := by
        dsimp only [data', w0, i0]; simp only [Nat.not_succ_le_self, ↓reduceDIte]
      have hgood := hf_good w0 i0
      let chain0 : Fin (k + 1) → ℕ := fun t => data t.val (Nat.lt_succ_iff.mp t.isLt) (fun q => w0 ⟨q.val, by omega⟩)
      let moves0 : Fin k → (ℕ → Option OpenBall1D) := fun j =>
        strat j.val (fun t : Fin (j.val + 1) => ballChain chain0 ⟨t.val, by omega⟩)
      let chain' : Fin (k + 1 + 1) → ℕ := fun t => data' t.val (Nat.lt_succ_iff.mp t.isLt) (fun q => w ⟨q.val, by omega⟩)
      let moves' : Fin (k + 1) → (ℕ → Option OpenBall1D) := fun j =>
        strat j.val (fun t : Fin (j.val + 1) => ballChain chain' ⟨t.val, by omega⟩)
      have hmoves'_eq : moves' = Fin.snoc moves0 (strat k (ballChain chain0)) := by
        funext j
        by_cases hjk : j.val < k
        · have hj : j = Fin.castSucc ⟨j.val, hjk⟩ := by ext; rfl
          rw [hj, Fin.snoc_castSucc]
          dsimp only [moves', moves0]
          congr 1
          funext t
          dsimp only [ballChain, chain', chain0, data', w0]
          have htk : t.val ≤ k := by omega
          simp only [htk, ↓reduceDIte]
        · have hj : j = Fin.last k := by ext; simp; omega
          rw [hj, Fin.snoc_last]
          dsimp only [moves']
          congr 1
          funext t
          dsimp only [ballChain, chain', chain0, data', w0]
          have htk : t.val ≤ k := Nat.lt_succ_iff.mp t.isLt
          simp only [htk, ↓reduceDIte]
      change (∀ (j : Fin (k + 1)) (n : ℕ) (A : OpenBall1D), moves' j n = some A →
          (dyadicCell huv hB (k + 1) (data' (k + 1) le_rfl w)).radius < A.radius →
          ¬(A.toSet ∩ (dyadicCell huv hB (k + 1) (data' (k + 1) le_rfl w)).toSet).Nonempty) ∧
        cellPotential c moves' (dyadicCell huv hB (k + 1) (data' (k + 1) le_rfl w)) ≤
          (1 / 12 : ℝ) * (dyadicCell huv hB (k + 1) (data' (k + 1) le_rfl w)).radius ^ c
      rw [hd_top, hmoves'_eq]
      refine ⟨?_, hgood.2⟩
      intro j n A hmn hgt
      by_cases hjk : j.val < k
      · have hj : j = Fin.castSucc ⟨j.val, hjk⟩ := by ext; rfl
        rw [hj, Fin.snoc_castSucc] at hmn
        by_cases hle : A.radius ≤ (dyadicCell huv hB k (data k le_rfl w0)).radius
        · exact hgood.1 ⟨j.val, hjk⟩ n A hmn hgt hle
        · have havoid_par := (hinv w0).1 ⟨j.val, hjk⟩ n A hmn (not_le.mp hle)
          intro hne
          exact havoid_par (hne.mono (Set.inter_subset_inter_right _
            (dyadicCell_child_subset huv hB k (data k le_rfl w0) (f w0 i0) (hf_lt w0 i0))))
      · -- At `j = k`, every `A` in `Mk = strat k (ballChain chain0)` has `A.radius ≤ ρ_{k+1}`!
        have hj : j = Fin.last k := by ext; simp; omega
        rw [hj, Fin.snoc_last] at hmn
        -- Check `A.radius^c ≤ (β * ρ_k)^c = ρ_{k+1}^c`, contradicting `ρ_{k+1} < A.radius`!
        have hchain_step : ∀ i (hi : i < k), ∃ r < B, chain0 ⟨i + 1, by omega⟩ = B * chain0 ⟨i, by omega⟩ + r := by
          intro i hi
          dsimp only [chain0]
          have hsnoc : (fun q : Fin (i + 1) => w0 ⟨q.val, by omega⟩) =
              Fin.snoc (fun q : Fin i => w0 ⟨q.val, by omega⟩) (w0 ⟨i, hi⟩) := by
            ext q
            by_cases hq : q.val < i
            · have : q = Fin.castSucc ⟨q.val, hq⟩ := by ext; rfl
              rw [this, Fin.snoc_castSucc]; rfl
            · have : q = Fin.last i := by ext; simp; omega
              rw [this, Fin.snoc_last]; rfl
          rw [hsnoc]
          exact hchild i (by omega) _ _
        have hMk := hchain_legal chain0 (h0 _) hchain_step
        have hle_pow : A.radius ^ c ≤ (β * (dyadicCell huv hB k (chain0 (Fin.last k))).radius) ^ c := by
          have hterm : A.radius ^ c = optBallPow c (strat k (ballChain chain0) n) := by
            rw [hmn]; rfl
          rw [hterm]
          exact (hMk.1.le_tsum n (fun m _ => optBallPow_nonneg c _)).trans hMk.2
        have hrad_eq : β * (dyadicCell huv hB k (chain0 (Fin.last k))).radius =
            (dyadicCell huv hB (k + 1) (B * data k le_rfl w0 + f w0 i0)).radius := by
          dsimp only [β, dyadicCell]; rw [pow_succ]; ring
        rw [hrad_eq] at hle_pow
        have hgt_pow : (dyadicCell huv hB (k + 1) (B * data k le_rfl w0 + f w0 i0)).radius ^ c <
            A.radius ^ c := Real.rpow_lt_rpow (dyadicCell huv hB _ _).hpos.le hgt hc0
        linarith
    · intro j hj; ext w; dsimp only [data']; simp only [hj, ↓reduceDIte]
  -- Build the infinite sequence of consistent states via `Nat.rec`:
  choose next hnext_eq using hstep_state
  let states : ∀ k : ℕ, State k := fun k => Nat.rec hstate0 next k
  have hstates_compat : ∀ k j (hj : j ≤ k), (states k).1 j hj = (states j).1 j le_rfl := by
    intro k
    induction k with
    | zero =>
        intro j hj
        have hjeq : j = 0 := by omega
        subst hjeq; rfl
    | succ k ih =>
        intro j hj
        by_cases hjk : j ≤ k
        · change (next k (states k)).1 j hj = (states j).1 j le_rfl
          rw [hnext_eq k (states k) j hjk, ih j hjk]
        · have hjeq : j = k + 1 := by omega
          subst hjeq; rfl
  let T : DyadicSubtree u v huv B M hB :=
    { idx := fun k w => (states k).1 k le_rfl w
      idx_zero := fun w => (states 0).2.1 w
      idx_child := fun k w i => by
        have hc := (states (k + 1)).2.2.1 k le_rfl w i
        rw [hstates_compat (k + 1) k (Nat.le_succ k)] at hc
        exact hc
      idx_inj := fun k w => (states (k + 1)).2.2.2.1 k le_rfl w }
  refine ⟨T, ?_⟩
  rintro x ⟨f, rfl⟩
  have hmem_Icc : T.embed f ∈ Set.Icc u v := by
    have h0 := T.embed_mem_cell f 0
    rw [T.idx_zero, dyadicCell_zero, ballOfIcc_toSet] at h0
    exact h0
  refine ⟨?_, hmem_Icc⟩
  -- Build the infinite `BobPlay β` along branch `f`:
  let play : BobPlay β :=
    { B := fun k => dyadicCell huv hB k (T.idx k (seqPrefix f k))
      hsub := fun k => T.cell_subset_succ f k
      hratio := fun k => by dsimp only [dyadicCell, β]; rw [pow_succ]; apply le_of_eq; ring
      htend := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul ((v - u) / 2)
        rw [mul_zero] at h0
        refine h0.congr (fun k => ?_)
        dsimp only [dyadicCell, β]; rw [one_div, inv_pow]; ring }
  have hplay0 : play.B 0 = ballOfIcc huv := by
    dsimp only [play]; rw [T.idx_zero, dyadicCell_zero]
  rcases hstrat_win play hplay0 (T.embed f) (fun k => T.embed_mem_cell f k) with hmem | ⟨j, n, hhit⟩
  · exact hmem
  · -- Contradiction: `A` has `A.radius > 0`, so `ρ_k < A.radius` for large `k > j`, yet `T.embed f ∈ A ∩ cell_k`!
    cases hmn : strat j (fun i : Fin (j + 1) => play.B i.val) n with
    | none => rw [hmn] at hhit; exact False.elim hhit
    | some A =>
        rw [hmn] at hhit
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp play.htend) A.radius A.hpos
        set k := max K (j + 1)
        have hρk_lt : (play.B k).radius < A.radius := by
          have h := hK k (le_max_left _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos (play.B k).hpos] at h
          exact h
        have havoid := ((states k).2.2.2.2 (seqPrefix f k)).1 ⟨j, by omega⟩ n A
        -- Show `moves` in `states k` equals `strat j (fun i => play.B i.val)`:
        have hmoves_eq :
            strat j (fun i : Fin (j + 1) =>
              dyadicCell huv hB i.val ((states k).1 i.val (by omega)
                (fun t => seqPrefix f k ⟨t.val, by omega⟩))) n = some A := by
          convert hmn using 2
          ext i
          dsimp only [play]
          congr 1
          rw [hstates_compat k i.val (by omega)]
          rfl
        have hnot := havoid hmoves_eq hρk_lt
        exact False.elim (hnot ⟨T.embed f, hhit, T.embed_mem_cell f k⟩)

/-- **Compact-Cover Finite-Tree-Mass Hausdorff Dimension Lower Bound (`neon_r4` Lemma 2.2):**
For `m ≥ 2`, `B = 2^m`, `M = 2^{m-1}`, any `DyadicSubtree u v huv B M` has compact range
`K = Set.range T.embed` with `μH[1 - 1/m] K ≠ 0`, hence
`ENNReal.ofReal (1 - 1 / m) ≤ dimH (Set.range T.embed)`. -/
theorem dyadic_tree_dimH_ge {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 2 ≤ m)
    (T : DyadicSubtree u v huv (2 ^ m) (2 ^ (m - 1)) (by positivity)) :
    ENNReal.ofReal (1 - 1 / (m : ℝ)) ≤ dimH (Set.range T.embed) := by
  let B : ℕ := 2 ^ m
  let M : ℕ := 2 ^ (m - 1)
  have hB : 0 < B := by positivity
  have hB2 : 2 ≤ B := by
    dsimp only [B]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 0 < M := by positivity
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set L : ℝ := v - u
  have hLpos : 0 < L := by linarith
  set dR : ℝ := 1 - 1 / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd0 : 0 < dR := by
    dsimp only [dR]; rw [sub_pos, div_lt_one hmpos]; exact_mod_cast (by omega : 1 < m)
  have hd1 : dR ≤ 1 := by dsimp only [dR]; linarith [div_nonneg zero_le_one hmpos.le]
  let d : ℝ≥0 := ⟨dR, hd0.le⟩
  have hBd : (B : ℝ) ^ dR = (M : ℝ) := by
    have h1 : dR = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      dsimp only [dR]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_div, div_self hmpos.ne']
    have hB2p : (B : ℝ) = (2 : ℝ) ^ (m : ℝ) := by dsimp only [B]; rw [Real.rpow_natCast]; push_cast; rfl
    have hM2p : (M : ℝ) = (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) := by
      dsimp only [M]; rw [Real.rpow_natCast]; push_cast; rfl
    rw [hB2p, hM2p, ← Real.rpow_mul (by norm_num), h1, mul_div_cancel₀ _ hmpos.ne']
  have hK_compact : IsCompact (Set.range T.embed) :=
    isCompact_range (T.continuous_embed (hB := hB2))
  -- Prove `μH[dR] (Set.range T.embed) ≠ 0` directly from `hausdorffMeasure_apply`:
  have hmeas_ne : μH[dR] (Set.range T.embed) ≠ 0 := by
    set C0 : ℝ := 2 * (2 * (B : ℝ) / L) ^ dR
    have hC0_pos : 0 < C0 := by positivity
    set c_low : ℝ := 1 / (2 * C0)
    have hc_low_pos : 0 < c_low := by positivity
    set r₀ : ℝ := L / (4 * (B : ℝ))
    have hr₀_pos : 0 < r₀ := by positivity
    -- Show `ENNReal.ofReal c_low ≤ μH[dR] (Set.range T.embed)`:
    have hle_meas : ENNReal.ofReal c_low ≤ μH[dR] (Set.range T.embed) := by
      rw [Measure.hausdorffMeasure_apply]
      refine le_iSup_of_le (ENNReal.ofReal r₀) (le_iSup_of_le (ENNReal.ofReal_pos.mpr hr₀_pos) ?_)
      refine le_iInf (fun t => le_iInf (fun hcov => le_iInf (fun hdiam => ?_)))
      -- Choose `η₀ > 0` so fattened open cover has radius `< L / (2 B)` and `∑ (2 η_n)^dR ≤ 1 / (4 (B/L)^dR)`:
      set η₀ : ℝ := min r₀ ((1 / 2 : ℝ) * (1 / (4 * ((B : ℝ) / L) ^ dR)) ^ (1 / dR))
      have hη₀_pos : 0 < η₀ := lt_min hr₀_pos (by positivity)
      let η : ℕ → ℝ := fun n => η₀ * (1 / 2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / dR)
      have hη_pos : ∀ n : ℕ, 0 < η n := fun n => mul_pos hη₀_pos (Real.rpow_pos_of_pos (by norm_num) _)
      have hη_le_r₀ : ∀ n : ℕ, η n ≤ r₀ := fun n => by
        dsimp only [η]
        have hp : (1 / 2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / dR) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
        have h1 : η₀ ≤ r₀ := min_le_left _ _
        nlinarith
      have hη_pow : ∀ n : ℕ, (2 * η n) ^ dR ≤ (1 / (4 * ((B : ℝ) / L) ^ dR)) * (1 / 2 : ℝ) ^ (n + 1) := by
        intro n
        dsimp only [η]
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
          div_mul_cancel₀ _ hd0.ne', Real.rpow_natCast]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h2η : 2 * η₀ ≤ (1 / (4 * ((B : ℝ) / L) ^ dR)) ^ (1 / dR) := by
          have := min_le_right r₀ ((1 / 2 : ℝ) * (1 / (4 * ((B : ℝ) / L) ^ dR)) ^ (1 / dR)); linarith
        calc (2 * η₀) ^ dR ≤ ((1 / (4 * ((B : ℝ) / L) ^ dR)) ^ (1 / dR)) ^ dR :=
              Real.rpow_le_rpow (by positivity) h2η hd0.le
          _ = 1 / (4 * ((B : ℝ) / L) ^ dR) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd0.ne', Real.rpow_one]
      -- Fatten each nonempty `t n` to an open interval `U n`:
      let U : ℕ → Set ℝ := fun n =>
        if h : (t n).Nonempty then
          Set.Ioo (h.some - ((Metric.ediam (t n)).toReal + η n))
                  (h.some + ((Metric.ediam (t n)).toReal + η n))
        else ∅
      have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n => by
        dsimp only [U]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_empty]
      have ht_sub_U : ∀ n : ℕ, t n ⊆ U n := fun n x hx => by
        have hne : (t n).Nonempty := ⟨x, hx⟩
        dsimp only [U]
        simp only [hne, ↓reduceDIte, Set.mem_Ioo]
        have hed : edist x hne.some ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hx hne.some_mem
        have hfin : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
        have hdist : dist x hne.some ≤ (Metric.ediam (t n)).toReal := by
          rw [edist_dist] at hed
          exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hed
        rw [Real.dist_eq, abs_le] at hdist
        have := hη_pos n
        constructor <;> linarith
      have hcov_U : Set.range T.embed ⊆ ⋃ n : ℕ, U n :=
        hcov.trans (Set.iUnion_mono ht_sub_U)
      obtain ⟨F, hF_cov⟩ := hK_compact.elim_finite_subcover U hU_open hcov_U
      -- Filter `F` to nonempty `t n`:
      set F' := F.filter (fun n => (t n).Nonempty)
      have hF'_cov : Set.range T.embed ⊆ ⋃ n ∈ F', U n := by
        intro x hx
        obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
        have hne : (t n).Nonempty := by
          by_contra h
          dsimp only [U] at hxn; simp only [h, ↓reduceDIte] at hxn; exact hxn
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnF, hne⟩, hxn⟩
      -- For each `n ∈ F'`, assign the scale `kn n` with `L / B^(kn+1) ≤ w_n < L / B^kn`:
      let wlen : ℕ → ℝ := fun n => 2 * ((Metric.ediam (t n)).toReal + η n)
      have hwlen_pos : ∀ n : ℕ, 0 < wlen n := fun n => by
        dsimp only [wlen]; linarith [ENNReal.toReal_nonneg (a := Metric.ediam (t n)), hη_pos n]
      have hwlen_lt_L : ∀ n : ℕ, wlen n < L := fun n => by
        dsimp only [wlen]
        have h1 : (Metric.ediam (t n)).toReal ≤ r₀ := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam n)
          rwa [ENNReal.toReal_ofReal hr₀_pos.le] at this
        have h2 := hη_le_r₀ n
        have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        have hrL : 4 * r₀ ≤ L / 2 := by
          dsimp only [r₀]
          rw [show 4 * (L / (4 * (B : ℝ))) = L / (B : ℝ) by field_simp]
          exact div_le_div_of_nonneg_left hLpos.le (by norm_num) hB2R
        linarith
      have hscale_ex : ∀ n : ℕ, ∃ k : ℕ, L / (B : ℝ) ^ (k + 1) ≤ wlen n ∧ wlen n < L / (B : ℝ) ^ k := by
        intro n
        have hzero : Tendsto (fun k : ℕ => L / (B : ℝ) ^ k) atTop (𝓝 0) := by
          have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))
            ((div_lt_one hBpos).mpr (by exact_mod_cast (by omega : 1 < B)))).const_mul L
          rw [mul_zero] at h
          refine h.congr (fun k => ?_); rw [one_div, inv_pow, div_eq_mul_inv]
        obtain ⟨k_big, hk_big⟩ := (Metric.tendsto_atTop.mp hzero) (wlen n) (hwlen_pos n)
        have hle_big : L / (B : ℝ) ^ k_big ≤ wlen n := by
          have h := hk_big k_big le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hLpos (pow_pos hBpos k_big))] at h
          exact h.le
        classical
        have hex : ∃ k : ℕ, L / (B : ℝ) ^ k ≤ wlen n := ⟨k_big, hle_big⟩
        set k1 := Nat.find hex
        have hk1_le : L / (B : ℝ) ^ k1 ≤ wlen n := Nat.find_spec hex
        have hk1_pos : 0 < k1 := by
          by_contra h0
          have hk0 : k1 = 0 := by omega
          rw [hk0, pow_zero, div_one] at hk1_le
          linarith [hwlen_lt_L n]
        refine ⟨k1 - 1, ?_, ?_⟩
        · rw [Nat.sub_add_cancel hk1_pos]; exact hk1_le
        · exact not_le.mp (Nat.find_min hex (by omega : k1 - 1 < k1))
      choose kn hkn_lo hkn_hi using hscale_ex
      -- Pick common depth `N := F'.sup kn`:
      set N : ℕ := F'.sup kn
      -- For every finite branch `w : Fin N → Fin M`, extend to an infinite branch `extW w : ℕ → Fin M`:
      let i0 : Fin M := ⟨0, hM⟩
      let extW : (Fin N → Fin M) → (ℕ → Fin M) := fun w t =>
        if h : t < N then w ⟨t, h⟩ else i0
      -- Every `w : Fin N → Fin M` lands in some `U n` (`n ∈ F'`):
      have hall_hit : ∀ w : Fin N → Fin M, ∃ n ∈ F', T.embed (extW w) ∈ U n := fun w =>
        let ⟨n, hn, hU⟩ := Set.mem_iUnion₂.mp (hF'_cov ⟨extW w, rfl⟩)
        ⟨n, hn, hU⟩
      -- Count how many `w : Fin N → Fin M` land in `U n` for each `n ∈ F'`:
      have hcount_n : ∀ n ∈ F',
          ((Finset.univ.filter (fun w : Fin N → Fin M => T.embed (extW w) ∈ U n)).card : ℝ) ≤
            2 * (M : ℝ) ^ (N - kn n) := by
        intro n hnF'
        have hne : (t n).Nonempty := (Finset.mem_filter.mp hnF').2
        have hknN : kn n ≤ N := Finset.le_sup hnF'
        -- Project `w` to its prefix `proj w : Fin (kn n) → Fin M`:
        let proj : (Fin N → Fin M) → (Fin (kn n) → Fin M) := fun w i => w ⟨i.val, by omega⟩
        set HitW := Finset.univ.filter (fun w : Fin N → Fin M => T.embed (extW w) ∈ U n)
        set HitP := Finset.univ.filter (fun p : Fin (kn n) → Fin M =>
          (U n ∩ (dyadicCell huv hB (kn n) (T.idx (kn n) p)).toSet).Nonempty)
        -- Every `w ∈ HitW` has `proj w ∈ HitP`:
        have hproj_mem : ∀ w ∈ HitW, proj w ∈ HitP := by
          intro w hw
          have hUw : T.embed (extW w) ∈ U n := (Finset.mem_filter.mp hw).2
          have hcell := T.embed_mem_cell (extW w) (kn n)
          have hpeq : seqPrefix (extW w) (kn n) = proj w := by
            ext i; dsimp only [seqPrefix, extW, proj]
            have hi : i.val < N := by omega
            simp only [hi, ↓reduceDIte]
          rw [hpeq] at hcell
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.embed (extW w), hUw, hcell⟩
        -- Bound `HitP.card ≤ 2` via `openBall_hits_cells_card_le` + `T.idx_global_inj`:
        have hHitP_le : HitP.card ≤ 2 := by
          let A : OpenBall1D :=
            ⟨hne.some, (Metric.ediam (t n)).toReal + η n,
              add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (hη_pos n)⟩
          have hUA : U n = A.toSet := by
            dsimp only [U, A, OpenBall1D.toSet]; simp only [hne, ↓reduceDIte]
          set CellSet := (Finset.range (B ^ kn n)).filter (fun idx : ℕ =>
            (A.toSet ∩ Set.Icc (u + (L / (B : ℝ) ^ kn n) * (idx : ℝ))
              (u + (L / (B : ℝ) ^ kn n) * ((idx : ℝ) + 1))).Nonempty)
          have hT_lt : ∀ p : Fin (kn n) → Fin M, T.idx (kn n) p < B ^ kn n := by
            intro p
            generalize kn n = q at p ⊢
            induction q with
            | zero => rw [T.idx_zero, pow_zero]; omega
            | succ q ihq =>
                have hp : p = Fin.snoc (Fin.init p) (p (Fin.last q)) := (Fin.snoc_init_self p).symm
                rw [hp]
                obtain ⟨r, hr, hq⟩ := T.idx_child q (Fin.init p) (p (Fin.last q))
                rw [hq, pow_succ']
                have hlt := ihq (Fin.init p)
                have hBdef : B = 2 ^ m := rfl
                rw [hBdef] at hlt ⊢
                nlinarith
          have himg_sub : HitP.image (T.idx (kn n)) ⊆ CellSet := by
            intro idx hidx
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hidx
            have hne' := (Finset.mem_filter.mp hp).2
            rw [hUA, dyadicCell_toSet] at hne'
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hT_lt p), ?_⟩
            have hIcc : Set.Icc (u + (L / (B : ℝ) ^ kn n) * (T.idx (kn n) p : ℝ))
                (u + (L / (B : ℝ) ^ kn n) * ((T.idx (kn n) p : ℝ) + 1)) =
                Set.Icc (u + (v - u) * (T.idx (kn n) p : ℝ) / (B : ℝ) ^ kn n)
                  (u + (v - u) * ((T.idx (kn n) p : ℝ) + 1) / (B : ℝ) ^ kn n) := by
              congr 1 <;> (dsimp only [L]; ring)
            rw [hIcc]
            exact hne'
          have hcard1 : HitP.card = (HitP.image (T.idx (kn n))).card :=
            (Finset.card_image_of_injective HitP (T.idx_global_inj (kn n))).symm
          have hcard2 := Finset.card_le_card himg_sub
          have hcard3 : CellSet.card ≤ 2 := by
            have h := openBall_hits_cells_card_le (a := u) (w := L / (B : ℝ) ^ kn n)
              (div_pos hLpos (pow_pos hBpos (kn n))) A (B ^ kn n)
            have h2A : 2 * A.radius ≤ L / (B : ℝ) ^ kn n := by
              dsimp only [A]; exact (hkn_hi n).le
            simp only [h2A, ↓reduceIte] at h
            exact h
          omega
        -- Each fiber `{w | proj w = p}` has size `M ^ (N - kn n)`:
        have hfiber_card : ∀ p : Fin (kn n) → Fin M,
            (Finset.univ.filter (fun w : Fin N → Fin M => proj w = p)).card = M ^ (N - kn n) := by
          intro p
          let e : (Fin (N - kn n) → Fin M) ↪ (Fin N → Fin M) :=
            ⟨fun tail i => if h : i.val < kn n then p ⟨i.val, h⟩ else tail ⟨i.val - kn n, by omega⟩,
             fun t₁ t₂ heq => by
              funext j
              have hj := congrFun heq ⟨kn n + j.val, by omega⟩
              dsimp only at hj
              split_ifs at hj with hlt
              · omega
              · have hfin : (⟨kn n + j.val - kn n, by omega⟩ : Fin (N - kn n)) = j := by
                  ext; exact Nat.add_sub_cancel_left (kn n) j.val
                simpa [hfin] using hj⟩
          have hset : Finset.univ.filter (fun w : Fin N → Fin M => proj w = p) =
              Finset.univ.map e := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hwp
              refine ⟨fun j => w ⟨kn n + j.val, by omega⟩, ?_⟩
              funext i
              change (if h : i.val < kn n then p ⟨i.val, h⟩ else w ⟨kn n + (i.val - kn n), by omega⟩) = w i
              split_ifs with h
              · exact (congrFun hwp ⟨i.val, h⟩).symm
              · congr 1; ext; dsimp; omega
            · rintro ⟨tail, rfl⟩
              funext i
              change (if h : i.val < kn n then p ⟨i.val, h⟩ else tail ⟨i.val - kn n, by omega⟩) = p i
              split_ifs with h
              · rfl
              · exact absurd i.isLt h
          rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have htot_card : HitW.card ≤ HitP.card * M ^ (N - kn n) := by
          calc HitW.card ≤ (HitP.biUnion (fun p => Finset.univ.filter (fun w => proj w = p))).card :=
                Finset.card_le_card (fun w hw => Finset.mem_biUnion.mpr
                  ⟨proj w, hproj_mem w hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
            _ ≤ ∑ p ∈ HitP, (Finset.univ.filter (fun w => proj w = p)).card := Finset.card_biUnion_le
            _ = ∑ _p ∈ HitP, M ^ (N - kn n) := Finset.sum_congr rfl (fun p _ => hfiber_card p)
            _ = HitP.card * M ^ (N - kn n) := by simp
        have hnat : HitW.card ≤ 2 * M ^ (N - kn n) := htot_card.trans (Nat.mul_le_mul_right _ hHitP_le)
        exact_mod_cast hnat
      -- Sum counts over `F'` and divide by `M^N`:
      have hsum_counts : (M : ℝ) ^ N ≤ ∑ n ∈ F', 2 * (M : ℝ) ^ (N - kn n) := by
        have hcard_univ : (Finset.univ : Finset (Fin N → Fin M)).card = M ^ N := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have hsub : (Finset.univ : Finset (Fin N → Fin M)) ⊆
            F'.biUnion (fun n => Finset.univ.filter (fun w : Fin N → Fin M => T.embed (extW w) ∈ U n)) := by
          intro w _
          obtain ⟨n, hn, hUw⟩ := hall_hit w
          exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUw⟩⟩
        have h1 : M ^ N ≤ ∑ n ∈ F', (Finset.univ.filter (fun w : Fin N → Fin M => T.embed (extW w) ∈ U n)).card := by
          rw [← hcard_univ]
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h1R : (M : ℝ) ^ N ≤ ∑ n ∈ F',
            ((Finset.univ.filter (fun w : Fin N → Fin M => T.embed (extW w) ∈ U n)).card : ℝ) := by
          exact_mod_cast h1
        exact h1R.trans (Finset.sum_le_sum hcount_n)
      have h1_le_w : (1 : ℝ) ≤ ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (wlen n) ^ dR := by
        have hMN_pos : (0 : ℝ) < (M : ℝ) ^ N := pow_pos hMpos N
        rw [← div_self hMN_pos.ne']
        calc (M : ℝ) ^ N / (M : ℝ) ^ N
            ≤ (∑ n ∈ F', 2 * (M : ℝ) ^ (N - kn n)) / (M : ℝ) ^ N :=
              div_le_div_of_nonneg_right hsum_counts hMN_pos.le
          _ = ∑ n ∈ F', 2 * ((M : ℝ) ^ (N - kn n) / (M : ℝ) ^ N) := by
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _; ring
          _ ≤ ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (wlen n) ^ dR := by
              apply Finset.sum_le_sum; intro n hnF'
              have hknN : kn n ≤ N := Finset.le_sup hnF'
              have hMratio : (M : ℝ) ^ (N - kn n) / (M : ℝ) ^ N = ((M : ℝ) ^ kn n)⁻¹ := by
                have : (M : ℝ) ^ N = (M : ℝ) ^ (N - kn n) * (M : ℝ) ^ kn n := by
                  rw [← pow_add, Nat.sub_add_cancel hknN]
                rw [this]
                have h1 : (M : ℝ) ^ (N - kn n) ≠ 0 := (pow_pos hMpos _).ne'
                have h2 : (M : ℝ) ^ kn n ≠ 0 := (pow_pos hMpos _).ne'
                field_simp
              rw [hMratio]
              have hinv_eq : ((M : ℝ) ^ kn n)⁻¹ = (((B : ℝ) ^ kn n)⁻¹) ^ dR := by
                rw [← hBd, ← Real.rpow_natCast ((B : ℝ) ^ dR), ← Real.rpow_mul hBpos.le,
                  mul_comm dR, Real.rpow_mul hBpos.le, Real.rpow_natCast, Real.inv_rpow (by positivity)]
              have hbase : ((B : ℝ) ^ kn n)⁻¹ ≤ ((B : ℝ) / L) * wlen n := by
                have hlo := hkn_lo n
                rw [pow_succ] at hlo
                have hBk : (0 : ℝ) < (B : ℝ) ^ kn n := pow_pos hBpos (kn n)
                rw [div_le_iff₀ (mul_pos hBk hBpos)] at hlo
                rw [inv_eq_one_div, div_le_iff₀ hBk]
                have hmul : 1 ≤ ((B : ℝ) / L) * wlen n * (B : ℝ) ^ kn n := by
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hLpos]
                  linarith
                exact hmul
              have hpow_le : (((B : ℝ) ^ kn n)⁻¹) ^ dR ≤ ((B : ℝ) / L) ^ dR * (wlen n) ^ dR := by
                rw [← Real.mul_rpow (by positivity) (hwlen_pos n).le]
                exact Real.rpow_le_rpow (by positivity) hbase hd0.le
              rw [hinv_eq]
              nlinarith
      -- Split `(wlen n)^dR ≤ (2 * ediam(t n).toReal)^dR + (2 * η n)^dR`:
      have hsplit_w : ∀ n ∈ F', (wlen n) ^ dR ≤
          (2 : ℝ) ^ dR * (Metric.ediam (t n)).toReal ^ dR + (2 * η n) ^ dR := by
        intro n _
        dsimp only [wlen]
        rw [mul_add]
        have hdiam_nn : 0 ≤ (Metric.ediam (t n)).toReal := ENNReal.toReal_nonneg
        have hsub := Real.rpow_add_le_add_rpow
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdiam_nn)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hη_pos n).le) hd0.le hd1
        rw [Real.mul_rpow (by norm_num) hdiam_nn] at hsub
        exact hsub
      have hη_sum : ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (2 * η n) ^ dR ≤ 1 / 2 := by
        calc ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (2 * η n) ^ dR
            ≤ ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * ((1 / (4 * ((B : ℝ) / L) ^ dR)) * (1 / 2 : ℝ) ^ (n + 1)) :=
              Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hη_pow n) (by positivity))
          _ = (1 / 2 : ℝ) * ∑ n ∈ F', (1 / 2 : ℝ) ^ (n + 1) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
              have : ((B : ℝ) / L) ^ dR ≠ 0 := (Real.rpow_pos_of_pos (div_pos hBpos hLpos) dR).ne'
              field_simp; ring
          _ ≤ (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              have hgs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
                have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
                refine h.congr (fun n => ?_); rw [pow_succ']
              exact hgs.sum_le_tsum F' (fun n _ => by positivity)
          _ = 1 / 2 := by rw [tsum_half_succ, mul_one]
      have hdiam_real_ge : c_low ≤ ∑ n ∈ F', (Metric.ediam (t n)).toReal ^ dR := by
        have hcomb : (1 : ℝ) ≤
            C0 * (∑ n ∈ F', (Metric.ediam (t n)).toReal ^ dR) +
              ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (2 * η n) ^ dR := by
          refine h1_le_w.trans ?_
          have hterm : ∑ n ∈ F', 2 * ((B : ℝ) / L) ^ dR * (wlen n) ^ dR ≤
              ∑ n ∈ F', (2 * ((B : ℝ) / L) ^ dR * ((2 : ℝ) ^ dR * (Metric.ediam (t n)).toReal ^ dR) +
                2 * ((B : ℝ) / L) ^ dR * (2 * η n) ^ dR) :=
            Finset.sum_le_sum (fun n hn => by
              have h := mul_le_mul_of_nonneg_left (hsplit_w n hn) (by positivity : 0 ≤ 2 * ((B : ℝ) / L) ^ dR)
              linarith)
          refine hterm.trans ?_
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          refine add_le_add (le_of_eq ?_) le_rfl
          apply Finset.sum_congr rfl; intro n _
          dsimp only [C0]
          rw [show 2 * (B : ℝ) / L = 2 * ((B : ℝ) / L) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
          ring
        dsimp only [c_low]
        rw [div_le_iff₀ (by positivity)]
        linarith
      -- Lift the real sum lower bound into `ℝ≥0∞`:
      calc ENNReal.ofReal c_low
          ≤ ENNReal.ofReal (∑ n ∈ F', (Metric.ediam (t n)).toReal ^ dR) :=
            ENNReal.ofReal_le_ofReal hdiam_real_ge
        _ = ∑ n ∈ F', ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ dR) :=
            ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg ENNReal.toReal_nonneg dR)
        _ = ∑ n ∈ F', ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ dR := by
            apply Finset.sum_congr rfl; intro n hnF'
            have hne : (t n).Nonempty := (Finset.mem_filter.mp hnF').2
            have hfin : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
            rw [ciSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd0.le,
              ENNReal.ofReal_toReal hfin]
        _ ≤ ∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ dR := sum_le_tsum F'
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_low_pos) hle_meas)
  have hd_le := le_dimH_of_hausdorffMeasure_ne_zero (d := d) hmeas_ne
  have hd_eq : ENNReal.ofReal (1 - 1 / (m : ℝ)) = (d : ℝ≥0∞) := by
    rw [show (1 - 1 / (m : ℝ)) = dR from rfl, ENNReal.ofReal_eq_coe_nnreal hd0.le]
    congr 1
  rw [hd_eq]
  exact hd_le

/-- Fixed-root `(c, 2^{-m})`-winning sets on `[u, v]` have `dimH ≥ 1 - 1/m`. -/
theorem potentialWinningOn_dimH_Icc_ge {u v c : ℝ} (huv : u < v) (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hBcond : 2 * ((2 ^ m : ℕ) : ℝ) ^ c + 24 ≤ (1 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ))
    {S : Set ℝ} (hwin : PotentialWinningOn c (1 / ((2 ^ m : ℕ) : ℝ)) (ballOfIcc huv) S) :
    ENNReal.ofReal (1 - 1 / (m : ℝ)) ≤ dimH (S ∩ Set.Icc u v) := by
  obtain ⟨T, hsub⟩ := dyadic_cantor_tree huv hc0 hc1 hm hBcond hwin
  exact (dyadic_tree_dimH_ge huv hm T).trans (dimH_mono hsub)

/-- **Full Hausdorff Dimension 1 Theorem (`neon_r4` Lemma 2.2 / `neon_r7` §1.1):**
Every `c`-potential winning set `S ⊆ ℝ` (`0 < c < 1`) satisfies `dimH (S ∩ [u, v]) = 1`
on every nontrivial closed interval `[u, v]`. -/
theorem potentialWinning_dimH_Icc_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {S : Set ℝ} (hS : PotentialWinning c S) {u v : ℝ} (huv : u < v) :
    dimH (S ∩ Set.Icc u v) = 1 := by
  apply le_antisymm
  · exact (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  · -- Show `ENNReal.ofReal (1 - 1 / m) ≤ dimH (S ∩ Icc u v)` for all large `m`, then let `m → ∞`:
    have hev : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal (1 - 1 / (m : ℝ)) ≤ dimH (S ∩ Set.Icc u v) := by
      have h1 : Tendsto (fun m : ℕ => 2 * (2 : ℝ) ^ (-(1 - c) * (m : ℝ)) + 24 * (1 / 2 : ℝ) ^ m)
          atTop (𝓝 0) := by
        have ht1 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-(1 - c))) ^ m) atTop (𝓝 0) := by
          apply tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          rw [← Real.rpow_zero (2 : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have ht1' : Tendsto (fun m : ℕ => 2 * (2 : ℝ) ^ (-(1 - c) * (m : ℝ))) atTop (𝓝 0) := by
          have h := ht1.const_mul 2
          rw [mul_zero] at h
          refine h.congr (fun m => ?_)
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - c))), ← Real.rpow_mul (by norm_num)]
        have ht2 : Tendsto (fun m : ℕ => 24 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 24
        simpa using ht1'.add ht2
      have hlt := (Metric.tendsto_atTop.mp h1) (1 / 4 : ℝ) (by norm_num)
      obtain ⟨M₀, hM₀⟩ := hlt
      filter_upwards [Filter.eventually_ge_atTop (max M₀ 3)] with m hm
      have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
      have hM : M₀ ≤ m := le_trans (le_max_left _ _) hm
      have hsmall : 2 * (2 : ℝ) ^ (-(1 - c) * (m : ℝ)) + 24 * (1 / 2 : ℝ) ^ m < 1 / 4 := by
        have h := hM₀ m hM
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      have hBcond : 2 * ((2 ^ m : ℕ) : ℝ) ^ c + 24 ≤ (1 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsmall.le h2m_pos.le
        have hpow_c : ((2 ^ m : ℕ) : ℝ) ^ c = (2 : ℝ) ^ (-(1 - c) * (m : ℝ)) * (2 : ℝ) ^ m := by
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hhalf : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        rw [hpow_c]
        have hexp : (2 * (2 : ℝ) ^ (-(1 - c) * (m : ℝ)) + 24 * (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m =
            2 * ((2 : ℝ) ^ (-(1 - c) * (m : ℝ)) * (2 : ℝ) ^ m) + 24 * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
        rw [hexp, hhalf, mul_one] at hmul
        push_cast; linarith
      have hβ0 : (0 : ℝ) < 1 / ((2 ^ m : ℕ) : ℝ) := by positivity
      have hβ1 : 1 / ((2 ^ m : ℕ) : ℝ) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : 8 ≤ 2 ^ m := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
        have : (8 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact potentialWinningOn_dimH_Icc_ge huv hc0 hc1 (by omega) hBcond
        (hS _ hβ0 hβ1 (ballOfIcc huv))
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (1 - 1 / (m : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => 1 - 1 / (m : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
      simpa only [Function.comp_def, ENNReal.ofReal_one] using h2
    exact le_of_tendsto htend hev

end BBPBarriers
