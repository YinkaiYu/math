/-
Paper 3: BBP, Euler--Beta Interpolation, and Simultaneous All-Base Normality Barriers
Module: `BarrierAllBase.lean`

Simultaneous All-Base Hausdorff-Dimension-1 Diophantine Barrier (`neon_r4` §2, `neon_r7` Lem 1.1
& Thm 1.3), importing `BBPZeroRelation`, `AllBandAndDisk`, and `PotentialGame`:
1. `potentialWinning_compl_countable` and `potentialWinning_transcendental` (`ℝ \ ℚ̄` via
   Mathlib's `Algebraic.countable`).
2. `BadlyApprox` (`Bad`) is `c`-potential winning for every `c > 0` (`neon_r4` Lem 2.3).
3. `smoothPart`, coprime-fraction separation `u v ∣ (p q' - p' q)`, and EVERY Two-Sided Ridout
   set `RidoutSet P D ε` is `c`-potential winning for every `c > 0` (`neon_r4` Lem 2.4).
4. Base-`b` non-dense sets `nonDenseWordSet b M` (omitting `0^{M-1} 1`) and `nonDenseBase b`
   are `c`-potential winning with exact fixed-`M` budget Eq. (1.1) (`neon_r7` Lem 1.1(2)).
5. Main theorems:
   - `allBaseBarrier_potentialWinning` & `allBaseBarrier_dimH_eq_one`:
     `dimH (AllBaseBarrier ∩ Set.Icc u v) = 1` for every nontrivial `[u, v] ⊂ ℝ`.
   - `uniform_allBase_wordLength_budget` & `allBaseUniformBarrier_dimH_ge`:
     for every `m ≥ 12`, `ENNReal.ofReal (1 - 1 / m) ≤ dimH (AllBaseUniformBarrier m ∩ Set.Icc 0 1)`
     with every point simultaneously transcendental, in `Bad`, satisfying every Two-Sided Ridout
     inequality, and omitting the single deterministic word `0^{M_b - 1} 1` in every base `b ≥ 2`.
-/
import AllBandAndDisk
import BBPZeroRelation
import PotentialGame
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators ENNReal NNReal Classical
open Filter Topology MeasureTheory

namespace BBPBarriers

/-! ### Section 1: Countable Complements and Transcendental Numbers (`neon_r4` Lemma 2.3a) -/

/-- Helper: `(p.natAbs : ℝ) = |(p : ℝ)|` for every `p : ℤ`. -/
private theorem natAbs_cast_real (p : ℤ) : (p.natAbs : ℝ) = |(p : ℝ)| := by
  have hsq : (p.natAbs : ℝ) ^ 2 = |(p : ℝ)| ^ 2 := by
    rw [sq_abs]; simp
  nlinarith [Nat.cast_nonneg (α := ℝ) p.natAbs, abs_nonneg (p : ℝ)]

/-- The complement of any countable range `Set.range e` is `c`-potential winning for every `c > 0`. -/
theorem potentialWinning_compl_range {c : ℝ} (hc : 0 < c) (e : ℕ → ℝ) :
    PotentialWinning c (Set.range e)ᶜ := by
  intro β hβ0 _ B₀
  refine ⟨fun k hist n =>
    if n = 0 then some ⟨e k, (1 / 2 : ℝ) * β * (hist (Fin.last k)).radius,
      mul_pos (mul_pos (by norm_num) hβ0) (hist (Fin.last k)).hpos⟩
    else none, ?_, ?_⟩
  · intro play _ k
    dsimp only
    simp only [Fin.val_last]
    have hsupp : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) →
        optBallPow c (if n = 0 then some ⟨e k, (1 / 2 : ℝ) * β * (play.B k).radius,
          mul_pos (mul_pos (by norm_num) hβ0) (play.B k).hpos⟩ else none) = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
      simp only [hn0, ↓reduceIte, optBallPow]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_singleton]
    simp only [↓reduceIte, optBallPow]
    have hle : (1 / 2 : ℝ) * β * (play.B k).radius ≤ β * (play.B k).radius := by
      have : 0 < β * (play.B k).radius := mul_pos hβ0 (play.B k).hpos; linarith
    exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by norm_num) hβ0.le) (play.B k).hpos.le) hle hc.le
  · intro play _ x _
    by_cases hmem : x ∈ Set.range e
    · right
      obtain ⟨k, rfl⟩ := hmem
      refine ⟨k, 0, ?_⟩
      simp only [↓reduceIte, optBallSet, OpenBall1D.toSet, Set.mem_Ioo, Fin.val_last]
      have hpos : 0 < (1 / 2 : ℝ) * β * (play.B k).radius :=
        mul_pos (mul_pos (by norm_num) hβ0) (play.B k).hpos
      constructor <;> linarith
    · exact Or.inl hmem

/-- The complement of any `Set.Countable` set `E ⊆ ℝ` is `c`-potential winning for every `c > 0`. -/
theorem potentialWinning_compl_countable {c : ℝ} (hc : 0 < c) {E : Set ℝ} (hE : E.Countable) :
    PotentialWinning c Eᶜ := by
  by_cases hne : E.Nonempty
  · obtain ⟨e, he⟩ := hE.exists_eq_range hne
    rw [he]
    exact potentialWinning_compl_range hc e
  · have hE0 : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hE0, Set.compl_empty]
    exact (potentialWinning_compl_range hc (fun _ => (0 : ℝ))).mono (Set.subset_univ _)

/-- The set of transcendental real numbers `{x : ℝ | ¬IsAlgebraic ℚ x}` is `c`-potential winning. -/
theorem potentialWinning_transcendental {c : ℝ} (hc : 0 < c) :
    PotentialWinning c {x : ℝ | ¬IsAlgebraic ℚ x} := by
  change PotentialWinning c ({x : ℝ | IsAlgebraic ℚ x})ᶜ
  exact potentialWinning_compl_countable hc (Algebraic.countable (R := ℚ) (A := ℝ))

/-- The set of irrational real numbers `(Set.range ((↑) : ℚ → ℝ))ᶜ` is `c`-potential winning. -/
theorem potentialWinning_irrational {c : ℝ} (hc : 0 < c) :
    PotentialWinning c (Set.range ((↑) : ℚ → ℝ))ᶜ :=
  potentialWinning_compl_countable hc (Set.countable_range _)

/-! ### Section 2: Badly Approximable Numbers `BadlyApprox` (`neon_r4` Lemma 2.3b) -/

/-- The set `Bad` of badly approximable real numbers. -/
def BadlyApprox : Set ℝ :=
  {x : ℝ | ∃ κ > 0, ∀ (p : ℤ) (q : ℕ), 0 < q → κ / (q : ℝ) ^ 2 ≤ |x - (p : ℝ) / (q : ℝ)|}

/-- `BadlyApprox` is `c`-potential winning for every `c > 0` (`neon_r4` Lemma 2.3). -/
theorem potentialWinning_badlyApprox {c : ℝ} (hc : 0 < c) : PotentialWinning c BadlyApprox := by
  intro β hβ0 hβ1 B₀
  set R : ℝ := β⁻¹
  have hR4 : 4 < R := by
    dsimp only [R]; rw [lt_inv_comm₀ (by norm_num) hβ0]; linarith
  have hRpos : 0 < R := by linarith
  have hRβ : R * β = 1 := inv_mul_cancel₀ hβ0.ne'
  let Q : ℕ → ℝ := fun n => R ^ ((n : ℝ) / 2)
  have hQ_pos : ∀ n : ℕ, 0 < Q n := fun n => Real.rpow_pos_of_pos hRpos _
  have hQ_sq : ∀ n : ℕ, Q n ^ 2 = R ^ n := fun n => by
    dsimp only [Q]
    rw [← Real.rpow_natCast (R ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hRpos.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  have hQ_succ_sq : ∀ n : ℕ, Q (n + 1) ^ 2 = R * Q n ^ 2 := fun n => by
    rw [hQ_sq, hQ_sq, pow_succ']
  -- Choose `n₀ ≥ 1` with `1 / (8 * R * Q n₀ ^ 2) < B₀.radius`:
  have hthresh_zero : Tendsto (fun n : ℕ => 1 / (8 * R * Q n ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le (by linarith : β < 1)).const_mul (1 / (8 * R))
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [hQ_sq, show R ^ n = (β ^ n)⁻¹ by dsimp only [R]; rw [inv_pow]]
    field_simp
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hthresh_zero) B₀.radius B₀.hpos
  set n₀ : ℕ := max N0 1
  have hn₀_thresh : 1 / (8 * R * Q n₀ ^ 2) < B₀.radius := by
    have h := hN0 n₀ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  set κ : ℝ := 1 / (8 * R ^ 3)
  have hκ_pos : 0 < κ := by positivity
  -- Finite Turn-0 box `S₀` covering all pairs `(p, q)` with `1 ≤ q < Q n₀` near `B₀`:
  set Qmax : ℕ := Nat.ceil (Q n₀)
  set Pmax : ℕ := Nat.ceil ((|B₀.center| + B₀.radius + 1) * (Qmax : ℝ)) + 1
  set S₀ : Finset (ℤ × ℕ) := Finset.Icc (-(Pmax : ℤ)) Pmax ×ˢ Finset.Icc 1 Qmax
  set denom₀ : ℝ := max 1 ((S₀.card : ℝ) ^ (1 / c))
  have hdenom₀_pos : 0 < denom₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set κ' : ℝ := min (min κ 1) (β * B₀.radius / denom₀)
  have hκ'_pos : 0 < κ' := lt_min (lt_min hκ_pos zero_lt_one) (div_pos (mul_pos hβ0 B₀.hpos) hdenom₀_pos)
  have hκ'_le_κ : κ' ≤ κ := (min_le_left _ _).trans (min_le_left _ _)
  have hκ'_le_1 : κ' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ'_bud : (S₀.card : ℝ) * κ' ^ c ≤ (β * B₀.radius) ^ c := by
    have h1 : κ' ≤ β * B₀.radius / denom₀ := min_le_right _ _
    have h2 : κ' ^ c ≤ (β * B₀.radius) ^ c / denom₀ ^ c := by
      rw [← Real.div_rpow (mul_nonneg hβ0.le B₀.hpos.le) hdenom₀_pos.le]
      exact Real.rpow_le_rpow hκ'_pos.le h1 hc.le
    by_cases hcard : S₀.card = 0
    · rw [hcard]; simp; exact Real.rpow_nonneg (mul_nonneg hβ0.le B₀.hpos.le) c
    · have hcpos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      have hd_ge : (S₀.card : ℝ) ≤ denom₀ ^ c := by
        have hle : (S₀.card : ℝ) ^ (1 / c) ≤ denom₀ := le_max_right _ _
        calc (S₀.card : ℝ) = ((S₀.card : ℝ) ^ (1 / c)) ^ c := by
              rw [← Real.rpow_mul hcpos.le, one_div_mul_cancel hc.ne', Real.rpow_one]
          _ ≤ denom₀ ^ c := Real.rpow_le_rpow (by positivity) hle hc.le
      calc (S₀.card : ℝ) * κ' ^ c ≤ (S₀.card : ℝ) * ((β * B₀.radius) ^ c / denom₀ ^ c) :=
            mul_le_mul_of_nonneg_left h2 hcpos.le
        _ ≤ denom₀ ^ c * ((β * B₀.radius) ^ c / denom₀ ^ c) :=
            mul_le_mul_of_nonneg_right hd_ge
              (div_nonneg (Real.rpow_nonneg (mul_nonneg hβ0.le B₀.hpos.le) c) (Real.rpow_nonneg hdenom₀_pos.le c))
        _ = (β * B₀.radius) ^ c := by
            have : denom₀ ^ c ≠ 0 := (Real.rpow_pos_of_pos hdenom₀_pos c).ne'
            field_simp
  -- Helper predicate for turn `k ≥ 1`: scale `n ≥ n₀` is active on `(ρ_prev, ρ_cur)`.
  let activeScale : ℝ → ℝ → ℕ → Prop := fun ρ_prev ρ_cur n =>
    n₀ ≤ n ∧ ρ_cur ≤ 1 / (8 * R * Q n ^ 2) ∧ 1 / (8 * R * Q n ^ 2) < ρ_prev
  let hitRat : ClosedBall1D → ℕ → (ℤ × ℕ) → Prop := fun B n pq =>
    0 < pq.2 ∧ Nat.Coprime pq.1.natAbs pq.2 ∧ Q n ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < Q (n + 1) ∧
    (Set.Ioo ((pq.1 : ℝ) / (pq.2 : ℝ) - κ / (pq.2 : ℝ) ^ 2)
      ((pq.1 : ℝ) / (pq.2 : ℝ) + κ / (pq.2 : ℝ) ^ 2) ∩ B.toSet).Nonempty
  classical
  let e₀ : Fin S₀.card ≃ S₀ := S₀.equivFin.symm
  let strat : ∀ k : ℕ, (Fin (k + 1) → ClosedBall1D) → (ℕ → Option OpenBall1D) := fun k hist n =>
    match k with
    | 0 =>
        if h : n < S₀.card then
          let pq := (e₀ ⟨n, h⟩).val
          have hq : 0 < pq.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (e₀ ⟨n, h⟩).2).2).1
          some ⟨(pq.1 : ℝ) / (pq.2 : ℝ), κ' / (pq.2 : ℝ) ^ 2,
            div_pos hκ'_pos (pow_pos (Nat.cast_pos.mpr hq) 2)⟩
        else none
    | k' + 1 =>
        if n = 0 then
          let B_prev := hist ⟨k', by omega⟩
          let B_cur := hist (Fin.last (k' + 1))
          if hex : ∃ m : ℕ, activeScale B_prev.radius B_cur.radius m ∧ ∃ pq : ℤ × ℕ, hitRat B_cur m pq then
            let pq := (Classical.choose_spec hex).2.choose
            have hq : 0 < pq.2 := (Classical.choose_spec (Classical.choose_spec hex).2).1
            some ⟨(pq.1 : ℝ) / (pq.2 : ℝ), κ / (pq.2 : ℝ) ^ 2,
              div_pos hκ_pos (pow_pos (Nat.cast_pos.mpr hq) 2)⟩
          else none
        else none
  refine ⟨strat, ?_, ?_⟩
  · -- Legality of `strat`:
    intro play h0 k
    cases k with
    | zero =>
        have hsupp : ∀ n : ℕ, n ∉ Finset.range S₀.card →
            optBallPow c (strat 0 (fun i => play.B i.val) n) = 0 := by
          intro n hn
          have hge : ¬(n < S₀.card) := by simpa using hn
          simp only [strat, hge, ↓reduceDIte, optBallPow]
        refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
        rw [tsum_eq_sum hsupp]
        have hB0 : (play.B 0).radius = B₀.radius := by rw [h0]
        rw [hB0]
        calc ∑ n ∈ Finset.range S₀.card, optBallPow c (strat 0 (fun i => play.B i.val) n)
            ≤ ∑ _n ∈ Finset.range S₀.card, κ' ^ c := by
              apply Finset.sum_le_sum; intro n hn
              have hlt : n < S₀.card := Finset.mem_range.mp hn
              simp only [strat, hlt, ↓reduceDIte, optBallPow]
              have hq1 : 1 ≤ (e₀ ⟨n, hlt⟩).val.2 :=
                (Finset.mem_Icc.mp (Finset.mem_product.mp (e₀ ⟨n, hlt⟩).2).2).1
              have hq1R : (1 : ℝ) ≤ ((e₀ ⟨n, hlt⟩).val.2 : ℝ) ^ 2 :=
                one_le_pow₀ (by exact_mod_cast hq1)
              have hle : κ' / ((e₀ ⟨n, hlt⟩).val.2 : ℝ) ^ 2 ≤ κ' := div_le_self hκ'_pos.le hq1R
              exact Real.rpow_le_rpow (by positivity) hle hc.le
          _ = (S₀.card : ℝ) * κ' ^ c := by simp
          _ ≤ (β * B₀.radius) ^ c := hκ'_bud
    | succ k' =>
        have hsupp : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) →
            optBallPow c (strat (k' + 1) (fun i => play.B i.val) n) = 0 := by
          intro n hn
          have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
          simp only [strat, hn0, ↓reduceIte, optBallPow]
        refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
        rw [tsum_eq_sum hsupp, Finset.sum_singleton]
        simp only [strat, ↓reduceIte, Fin.val_last]
        split_ifs with hex
        · simp only [optBallPow]
          set m := hex.choose
          have hm := (Classical.choose_spec hex).1
          set pq := (Classical.choose_spec hex).2.choose
          have hpq := Classical.choose_spec (Classical.choose_spec hex).2
          have hq_ge : Q m ^ 2 ≤ (pq.2 : ℝ) ^ 2 := pow_le_pow_left₀ (hQ_pos m).le hpq.2.2.1 2
          have hrad_le : κ / (pq.2 : ℝ) ^ 2 ≤ β * (play.B (k' + 1)).radius := by
            have h1 : κ / (pq.2 : ℝ) ^ 2 ≤ 1 / (8 * R ^ 3 * Q m ^ 2) := by
              dsimp only [κ]
              rw [div_div]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                (mul_le_mul_of_nonneg_left hq_ge (by positivity))
            have h2 : 1 / (8 * R ^ 2 * Q m ^ 2) < (play.B (k' + 1)).radius := by
              have hrat := play.hratio k'
              have hprev : 1 / (8 * R * Q m ^ 2) < (play.B k').radius := hm.2.2
              have hmul : β * (1 / (8 * R * Q m ^ 2)) < β * (play.B k').radius :=
                mul_lt_mul_of_pos_left hprev hβ0
              have heq : β * (1 / (8 * R * Q m ^ 2)) = 1 / (8 * R ^ 2 * Q m ^ 2) := by
                dsimp only [R]; field_simp
              linarith
            have h3 : 1 / (8 * R ^ 3 * Q m ^ 2) = β * (1 / (8 * R ^ 2 * Q m ^ 2)) := by
              dsimp only [R]; field_simp
            nlinarith
          exact Real.rpow_le_rpow (by positivity) hrad_le hc.le
        · simp only [optBallPow]; exact Real.rpow_nonneg (mul_nonneg hβ0.le (play.B (k' + 1)).hpos.le) c
  · -- Winning condition:
    intro play h0 x hx
    by_cases hhit : ∃ k n : ℕ, x ∈ optBallSet (strat k (fun i => play.B i.val) n)
    · exact Or.inr hhit
    · left
      refine ⟨κ', hκ'_pos, ?_⟩
      intro p q hq
      -- Reduce `(p, q)` to coprime `(p₁, q₁)` with `q₁ ≤ q`:
      set d : ℕ := Nat.gcd p.natAbs q
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq
      have hdp : (d : ℤ) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left p.natAbs q)
      have hdq : d ∣ q := Nat.gcd_dvd_right p.natAbs q
      set p₁ : ℤ := p / (d : ℤ)
      set q₁ : ℕ := q / d
      have hq₁_pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
      have hq₁_le : q₁ ≤ q := Nat.div_le_self q d
      have hfrac_eq : (p : ℝ) / (q : ℝ) = (p₁ : ℝ) / (q₁ : ℝ) := by
        have hp_eq : p = (d : ℤ) * p₁ := (Int.mul_ediv_cancel' hdp).symm
        have hq_eq : q = d * q₁ := (Nat.mul_div_cancel' hdq).symm
        rw [hp_eq, hq_eq]; push_cast
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        field_simp
      have hcop : Nat.Coprime p₁.natAbs q₁ := by
        have hp_abs : p₁.natAbs = p.natAbs / d := by
          have := Int.natAbs_ediv_of_dvd hdp; simpa using this
        rw [hp_abs]
        exact Nat.coprime_div_gcd_div_gcd hd_pos
      have hle_q : κ' / (q : ℝ) ^ 2 ≤ κ' / (q₁ : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hκ'_pos.le (pow_pos (Nat.cast_pos.mpr hq₁_pos) 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq₁_le) 2)
      rw [hfrac_eq]
      refine hle_q.trans ?_
      by_cases hsmall : (q₁ : ℝ) < Q n₀
      · -- Small denominator: handled at Turn 0 (`S₀`)!
        have hq₁_le_max : q₁ ≤ Qmax := Nat.le_ceil _ |>.trans' (by exact_mod_cast hsmall.le) |> fun _ =>
          Nat.le_of_lt_succ (by
            have : (q₁ : ℝ) < (Qmax : ℝ) + 1 := lt_of_lt_of_le hsmall ((Nat.le_ceil _).trans (by linarith))
            exact_mod_cast this)
        by_cases hnear : |(p₁ : ℝ) / (q₁ : ℝ) - B₀.center| ≤ B₀.radius + 1
        · have hp₁_bd : p₁.natAbs ≤ Pmax := by
            have h1 : |(p₁ : ℝ)| ≤ (|B₀.center| + B₀.radius + 1) * (q₁ : ℝ) := by
              have hq1p : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pos
              have hdiv : |(p₁ : ℝ) / (q₁ : ℝ)| ≤ |B₀.center| + B₀.radius + 1 := by
                have := abs_sub_abs_le_abs_sub ((p₁ : ℝ) / (q₁ : ℝ)) B₀.center; linarith
              rw [abs_div, abs_of_pos hq1p, div_le_iff₀ hq1p] at hdiv; exact hdiv
            have h2 : (p₁.natAbs : ℝ) ≤ (|B₀.center| + B₀.radius + 1) * (Qmax : ℝ) := by
              have hqR : (q₁ : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hq₁_le_max
              rw [natAbs_cast_real]
              exact h1.trans (mul_le_mul_of_nonneg_left hqR
                (add_nonneg (add_nonneg (abs_nonneg _) B₀.hpos.le) zero_le_one))
            have h3 : (p₁.natAbs : ℝ) < (Pmax : ℝ) := by
              dsimp only [Pmax]; push_cast; linarith [Nat.le_ceil ((|B₀.center| + B₀.radius + 1) * (Qmax : ℝ))]
            exact le_of_lt (by exact_mod_cast h3)
          have hmemS : (p₁, q₁) ∈ S₀ := by
            simp only [S₀, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, ⟨hq₁_pos, hq₁_le_max⟩⟩
          set idx := e₀.symm ⟨(p₁, q₁), hmemS⟩
          have hnot0 : x ∉ optBallSet (strat 0 (fun i => play.B i.val) idx.val) :=
            fun h => hhit ⟨0, idx.val, h⟩
          simp only [strat, idx.isLt, ↓reduceDIte, optBallSet, OpenBall1D.toSet, Set.mem_Ioo] at hnot0
          have heq_e0 : (e₀ ⟨idx.val, idx.isLt⟩).val = (p₁, q₁) := by
            have : (⟨idx.val, idx.isLt⟩ : Fin S₀.card) = idx := rfl
            rw [this, Equiv.apply_symm_apply]
          rw [heq_e0] at hnot0
          by_contra hlt
          push Not at hlt
          rw [abs_lt] at hlt
          exact hnot0 ⟨by linarith, by linarith⟩
        · have hxB0 : x ∈ B₀.toSet := by rw [← h0]; exact hx 0
          have hx_dist : |x - B₀.center| ≤ B₀.radius := by
            rw [abs_le]; constructor <;> linarith [hxB0.1, hxB0.2]
          have hfar : 1 < |x - (p₁ : ℝ) / (q₁ : ℝ)| := by
            have hgt : B₀.radius + 1 < |(p₁ : ℝ) / (q₁ : ℝ) - B₀.center| := not_le.mp hnear
            have htri2 := abs_sub_abs_le_abs_sub ((p₁ : ℝ) / (q₁ : ℝ) - B₀.center) (x - B₀.center)
            have hsub : ((p₁ : ℝ) / (q₁ : ℝ) - B₀.center) - (x - B₀.center) = (p₁ : ℝ) / (q₁ : ℝ) - x := by ring
            rw [hsub, abs_sub_comm ((p₁ : ℝ) / (q₁ : ℝ)) x] at htri2
            linarith
          have hκ_le : κ' / (q₁ : ℝ) ^ 2 ≤ 1 := by
            have hq1R : (1 : ℝ) ≤ (q₁ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq₁_pos)
            exact (div_le_self hκ'_pos.le hq1R).trans hκ'_le_1
          linarith
      · -- Large denominator `Q n₀ ≤ q₁`: find unique scale `m ≥ n₀` with `Q m ≤ q₁ < Q (m + 1)`:
        have hq₁_ge : Q n₀ ≤ (q₁ : ℝ) := not_lt.mp hsmall
        have hQ_unbdd : ∃ m : ℕ, (q₁ : ℝ) < Q m := by
          have hzero : Tendsto (fun m : ℕ => (q₁ : ℝ) * (1 / R) ^ m) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / R)
              ((div_lt_one hRpos).mpr (by linarith))).const_mul (q₁ : ℝ)
          obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hzero) 1 zero_lt_one
          have h1 := hm m le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
          refine ⟨2 * m, ?_⟩
          have hQ2m : Q (2 * m) = R ^ m := by
            dsimp only [Q]; push_cast
            rw [mul_div_cancel_left₀ _ (by norm_num), Real.rpow_natCast]
          rw [hQ2m]
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hRpos m)] at h1
          exact h1
        set m1 := Nat.find hQ_unbdd
        have hm1_gt : (q₁ : ℝ) < Q m1 := Nat.find_spec hQ_unbdd
        have hm1_gt_n0 : n₀ < m1 := by
          by_contra hle
          have hQle : Q m1 ≤ Q n₀ := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hle)) (by norm_num))
          linarith
        set m := m1 - 1
        have hm_ge : n₀ ≤ m := by omega
        have hm_lo : Q m ≤ (q₁ : ℝ) := not_lt.mp (Nat.find_min hQ_unbdd (by omega : m < m1))
        have hm_hi : (q₁ : ℝ) < Q (m + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m1)]; exact hm1_gt
        -- Find the first turn `k ≥ 1` where `(play.B k).radius ≤ 1 / (8 * R * Q m ^ 2)`:
        have hturn_ex : ∃ k : ℕ, (play.B k).radius ≤ 1 / (8 * R * Q m ^ 2) := by
          obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp play.htend) (1 / (8 * R * Q m ^ 2)) (by positivity)
          have h := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (play.B k).hpos] at h
          exact ⟨k, h.le⟩
        set k := Nat.find hturn_ex
        have hk_le : (play.B k).radius ≤ 1 / (8 * R * Q m ^ 2) := Nat.find_spec hturn_ex
        have hk_pos : 0 < k := by
          by_contra h0k
          have hk0 : k = 0 := by omega
          rw [hk0, h0] at hk_le
          have hQm_ge : Q n₀ ^ 2 ≤ Q m ^ 2 := by
            rw [hQ_sq, hQ_sq]; exact pow_le_pow_right₀ (by linarith) hm_ge
          have hth_le : 1 / (8 * R * Q m ^ 2) ≤ 1 / (8 * R * Q n₀ ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
          linarith
        have hk_prev : 1 / (8 * R * Q m ^ 2) < (play.B (k - 1)).radius :=
          not_le.mp (Nat.find_min hturn_ex (by omega : k - 1 < k))
        -- Suppose for contradiction `|x - p₁/q₁| < κ / q₁^2`:
        by_contra hlt
        push Not at hlt
        have hlt_κ : |x - (p₁ : ℝ) / (q₁ : ℝ)| < κ / (q₁ : ℝ) ^ 2 :=
          hlt.trans_le (div_le_div_of_nonneg_right hκ'_le_κ (by positivity))
        have hhit_p1 : hitRat (play.B k) m (p₁, q₁) := by
          refine ⟨hq₁_pos, hcop, hm_lo, hm_hi, x, ?_, hx k⟩
          rw [Set.mem_Ioo]
          have := abs_lt.mp hlt_κ
          constructor <;> linarith
        -- Show `m` is the UNIQUE active scale at turn `k = (k - 1) + 1`, and `(p₁, q₁)` is the UNIQUE
        -- hitting coprime rational at scale `m`, so `strat k` deleted `I(p₁, q₁)`!
        set k' := k - 1
        have hk_eq : k = k' + 1 := by omega
        have hex : ∃ m' : ℕ, activeScale (play.B k').radius (play.B (k' + 1)).radius m' ∧
            ∃ pq : ℤ × ℕ, hitRat (play.B (k' + 1)) m' pq :=
          ⟨m, ⟨hm_ge, hk_eq ▸ hk_le, hk_prev⟩, (p₁, q₁), hk_eq ▸ hhit_p1⟩
        have hnotk : x ∉ optBallSet (strat (k' + 1) (fun i => play.B i.val) 0) :=
          fun h => hhit ⟨k' + 1, 0, h⟩
        simp only [strat, ↓reduceIte, Fin.val_last, hex, ↓reduceDIte, optBallSet, OpenBall1D.toSet] at hnotk
        set m' := hex.choose
        have hm'_act := (Classical.choose_spec hex).1
        set pq' := (Classical.choose_spec hex).2.choose
        have hpq' := Classical.choose_spec (Classical.choose_spec hex).2
        -- First prove `m' = m`:
        have hm'_eq : m' = m := by
          have huniq : ∀ a b : ℕ, activeScale (play.B k').radius (play.B (k' + 1)).radius a →
              activeScale (play.B k').radius (play.B (k' + 1)).radius b → a < b → False := by
            intro a b ha hb hab
            have hle_sq : R * Q a ^ 2 ≤ Q b ^ 2 := by
              rw [← hQ_succ_sq, hQ_sq, hQ_sq]; exact pow_le_pow_right₀ (by linarith) hab
            have hrat := play.hratio k'
            have h1 : (play.B (k' + 1)).radius ≤ 1 / (8 * R ^ 2 * Q a ^ 2) := by
              refine hb.2.1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
              have := mul_le_mul_of_nonneg_left hle_sq (by positivity : 0 ≤ 8 * R)
              linarith
            have h2 : β * (1 / (8 * R * Q a ^ 2)) < β * (play.B k').radius :=
              mul_lt_mul_of_pos_left ha.2.2 hβ0
            have h3 : β * (1 / (8 * R * Q a ^ 2)) = 1 / (8 * R ^ 2 * Q a ^ 2) := by
              dsimp only [R]; field_simp
            linarith
          rcases lt_trichotomy m' m with hlt' | heq' | hgt'
          · exact False.elim (huniq m' m hm'_act ⟨hm_ge, hk_eq ▸ hk_le, hk_prev⟩ hlt')
          · exact heq'
          · exact False.elim (huniq m m' ⟨hm_ge, hk_eq ▸ hk_le, hk_prev⟩ hm'_act hgt')
        -- Now prove `(p₁ : ℝ) / q₁ = (pq'.1 : ℝ) / pq'.2` (and hence `pq' = (p₁, q₁)` by coprimality):
        have hfrac_same : (p₁ : ℝ) / (q₁ : ℝ) = (pq'.1 : ℝ) / (pq'.2 : ℝ) := by
          by_contra hne
          have hsep : 1 / ((q₁ : ℝ) * (pq'.2 : ℝ)) ≤ |(p₁ : ℝ) / (q₁ : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ)| := by
            have hnum_ne : p₁ * (pq'.2 : ℤ) - (q₁ : ℤ) * pq'.1 ≠ 0 := by
              intro h0
              apply hne
              have hq1R : (q₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq₁_pos).ne'
              have hq2R : (pq'.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpq'.1).ne'
              have h0R : (p₁ : ℝ) * (pq'.2 : ℝ) - (q₁ : ℝ) * (pq'.1 : ℝ) = 0 := by exact_mod_cast h0
              rw [div_eq_div_iff hq1R hq2R]; linarith
            have hge1 : (1 : ℝ) ≤ |(p₁ : ℝ) * (pq'.2 : ℝ) - (q₁ : ℝ) * (pq'.1 : ℝ)| := by
              have : (1 : ℤ) ≤ |p₁ * (pq'.2 : ℤ) - (q₁ : ℤ) * pq'.1| := Int.one_le_abs hnum_ne
              exact_mod_cast this
            have hq1p : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pos
            have hq2p : (0 : ℝ) < (pq'.2 : ℝ) := Nat.cast_pos.mpr hpq'.1
            rw [div_sub_div _ _ hq1p.ne' hq2p.ne', abs_div, abs_of_pos (mul_pos hq1p hq2p)]
            exact div_le_div_of_nonneg_right hge1 (mul_pos hq1p hq2p).le
          have hsep_big : 8 * (play.B (k' + 1)).radius < |(p₁ : ℝ) / (q₁ : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ)| := by
            have hq2_hi : (pq'.2 : ℝ) < Q (m + 1) := hm'_eq ▸ hpq'.2.2.2.1
            have hprod_lt : (q₁ : ℝ) * (pq'.2 : ℝ) < R * Q m ^ 2 := by
              rw [← hQ_succ_sq]
              calc (q₁ : ℝ) * (pq'.2 : ℝ) < Q (m + 1) * Q (m + 1) :=
                    mul_lt_mul hm_hi hq2_hi.le (Nat.cast_pos.mpr hpq'.1) (hQ_pos _).le
                _ = Q (m + 1) ^ 2 := (sq _).symm
            have h1 : 1 / (R * Q m ^ 2) < 1 / ((q₁ : ℝ) * (pq'.2 : ℝ)) :=
              div_lt_div_of_pos_left zero_lt_one (mul_pos (Nat.cast_pos.mpr hq₁_pos) (Nat.cast_pos.mpr hpq'.1)) hprod_lt
            have h2 : 8 * (play.B (k' + 1)).radius ≤ 1 / (R * Q m ^ 2) := by
              have hle' : (play.B (k' + 1)).radius ≤ 1 / (8 * R * Q m ^ 2) := hk_eq ▸ hk_le
              calc 8 * (play.B (k' + 1)).radius ≤ 8 * (1 / (8 * R * Q m ^ 2)) := by linarith
                _ = 1 / (R * Q m ^ 2) := by ring
            linarith
          obtain ⟨y, hyI, hyB⟩ := hpq'.2.2.2.2
          have hxB : x ∈ (play.B (k' + 1)).toSet := hk_eq ▸ hx k
          have hxy : |x - y| ≤ 2 * (play.B (k' + 1)).radius := by
            rw [abs_le]; constructor <;> linarith [hxB.1, hxB.2, hyB.1, hyB.2]
          have hy_dist : |y - (pq'.1 : ℝ) / (pq'.2 : ℝ)| < κ / (pq'.2 : ℝ) ^ 2 := by
            rw [abs_lt]; constructor <;> linarith [hyI.1, hyI.2]
          have hκ_small : ∀ qx : ℕ, Q m ≤ (qx : ℝ) → κ / (qx : ℝ) ^ 2 < (play.B (k' + 1)).radius := by
            intro qx hqx
            have hq2 : Q m ^ 2 ≤ (qx : ℝ) ^ 2 := pow_le_pow_left₀ (hQ_pos m).le hqx 2
            have h1 : κ / (qx : ℝ) ^ 2 ≤ 1 / (8 * R ^ 3 * Q m ^ 2) := by
              dsimp only [κ]; rw [div_div]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                (mul_le_mul_of_nonneg_left hq2 (by positivity))
            have h2 : 1 / (8 * R ^ 2 * Q m ^ 2) < (play.B (k' + 1)).radius := by
              have hrat := play.hratio k'
              have hmul := mul_lt_mul_of_pos_left hk_prev hβ0
              have heq : β * (1 / (8 * R * Q m ^ 2)) = 1 / (8 * R ^ 2 * Q m ^ 2) := by
                dsimp only [R]; field_simp
              linarith
            have h3 : 1 / (8 * R ^ 3 * Q m ^ 2) < 1 / (8 * R ^ 2 * Q m ^ 2) := by
              apply div_lt_div_of_pos_left zero_lt_one (by positivity)
              have hR23 : R ^ 2 < R ^ 3 := by
                rw [pow_succ R 2]; exact lt_mul_of_one_lt_right (pow_pos hRpos 2) (by linarith)
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hR23 (by norm_num)) (pow_pos (hQ_pos m) 2)
            linarith
          have htri : |(p₁ : ℝ) / (q₁ : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ)| ≤
              |x - (p₁ : ℝ) / (q₁ : ℝ)| + |x - y| + |y - (pq'.1 : ℝ) / (pq'.2 : ℝ)| := by
            have h1 := abs_add_le ((p₁ : ℝ) / (q₁ : ℝ) - x) (x - (pq'.1 : ℝ) / (pq'.2 : ℝ))
            have h2 := abs_add_le (x - y) (y - (pq'.1 : ℝ) / (pq'.2 : ℝ))
            have hs1 : ((p₁ : ℝ) / (q₁ : ℝ) - x) + (x - (pq'.1 : ℝ) / (pq'.2 : ℝ)) =
                (p₁ : ℝ) / (q₁ : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ) := by ring
            have hs2 : (x - y) + (y - (pq'.1 : ℝ) / (pq'.2 : ℝ)) = x - (pq'.1 : ℝ) / (pq'.2 : ℝ) := by ring
            rw [hs1, abs_sub_comm ((p₁ : ℝ) / (q₁ : ℝ)) x] at h1
            rw [hs2] at h2
            linarith
          linarith [hκ_small q₁ hm_lo, hκ_small pq'.2 (hm'_eq ▸ hpq'.2.2.1), (play.B (k' + 1)).hpos]
        -- By coprimality + positivity, `pq'.2 = q₁`!
        have hq_same : pq'.2 = q₁ := by
          have hq1R : (q₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq₁_pos).ne'
          have hq2R : (pq'.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpq'.1).ne'
          have hcrossR : (p₁ : ℝ) * (pq'.2 : ℝ) = (pq'.1 : ℝ) * (q₁ : ℝ) :=
            (div_eq_div_iff hq1R hq2R).mp hfrac_same
          have hcrossZ : p₁ * (pq'.2 : ℤ) = pq'.1 * (q₁ : ℤ) := by exact_mod_cast hcrossR
          have hcrossN : p₁.natAbs * pq'.2 = pq'.1.natAbs * q₁ := by
            have := congrArg Int.natAbs hcrossZ
            simpa [Int.natAbs_mul] using this
          have h1 : q₁ ∣ pq'.2 := hcop.symm.dvd_of_dvd_mul_left ⟨pq'.1.natAbs, by linarith⟩
          have h2 : pq'.2 ∣ q₁ := hpq'.2.1.symm.dvd_of_dvd_mul_left ⟨p₁.natAbs, by linarith⟩
          exact Nat.dvd_antisymm h2 h1
        rw [← hfrac_same, hq_same] at hnotk
        exact hnotk (by rw [Set.mem_Ioo]; have := abs_lt.mp hlt_κ; constructor <;> linarith)

/-! ### Section 3: Two-Sided Ridout Sets `RidoutSet P D ε` (`neon_r4` Lemma 2.4) -/

/-- `P`-smooth part `s_P(n) = ∏_{p ∈ P, p prime} p^{v_p(n)}` of a natural number `n`. -/
def smoothPart (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ P.filter Nat.Prime, p ^ n.factorization p

theorem smoothPart_pos (P : Finset ℕ) (n : ℕ) : 0 < smoothPart P n := by
  unfold smoothPart
  exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)

theorem smoothPart_dvd (P : Finset ℕ) {n : ℕ} (_hn : 0 < n) : smoothPart P n ∣ n := by
  unfold smoothPart
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p ^ n.factorization p) ∣ n := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) :=
          Nat.Coprime.prod_right (fun p hp =>
            ((Nat.coprime_primes ha_pr (hs p (Finset.mem_insert_of_mem hp))).mpr
              (fun h => ha (h ▸ hp))).pow _ _)
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n a)
          (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)))
  exact haux (P.filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2)

theorem smoothPart_le (P : Finset ℕ) {n : ℕ} (hn : 0 < n) : smoothPart P n ≤ n :=
  Nat.le_of_dvd hn (smoothPart_dvd P hn)

theorem smoothPart_mul (P : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    smoothPart P (a * b) = smoothPart P a * smoothPart P b := by
  unfold smoothPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add]

/-- **Coprime-Fraction Separation (`neon_r4` Lemma 2.4):**
for distinct reduced fractions `p/q ≠ p'/q'` sharing `u = s_P(|p|) = s_P(|p'|)` and
`v = s_D(q) = s_D(q')`, `u` and `v` are coprime (even if `P ∩ D ≠ ∅`!) and
`|p/q - p'/q'| ≥ (u * v) / (q * q')`. -/
theorem ridout_reduced_separation {P D : Finset ℕ} {p p' : ℤ} {q q' u v : ℕ}
    (hp : p ≠ 0) (hp' : p' ≠ 0) (hq : 0 < q) (hq' : 0 < q')
    (hcop : Nat.Coprime p.natAbs q)
    (hu1 : smoothPart P p.natAbs = u) (hu2 : smoothPart P p'.natAbs = u)
    (hv1 : smoothPart D q = v) (hv2 : smoothPart D q' = v)
    (hne : (p : ℝ) / (q : ℝ) ≠ (p' : ℝ) / (q' : ℝ)) :
    Nat.Coprime u v ∧
    (u : ℝ) * (v : ℝ) / ((q : ℝ) * (q' : ℝ)) ≤ |(p : ℝ) / (q : ℝ) - (p' : ℝ) / (q' : ℝ)| := by
  have hup1 : u ∣ p.natAbs := hu1 ▸ smoothPart_dvd P (Int.natAbs_pos.mpr hp)
  have hup2 : u ∣ p'.natAbs := hu2 ▸ smoothPart_dvd P (Int.natAbs_pos.mpr hp')
  have hvq1 : v ∣ q := hv1 ▸ smoothPart_dvd D hq
  have hvq2 : v ∣ q' := hv2 ▸ smoothPart_dvd D hq'
  have hcop_uv : Nat.Coprime u v := hcop.coprime_dvd_left hup1 |>.coprime_dvd_right hvq1
  refine ⟨hcop_uv, ?_⟩
  have huZ : (u : ℤ) ∣ (p * (q' : ℤ) - p' * (q : ℤ)) :=
    dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hup1) _)
      (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hup2) _)
  have hvZ : (v : ℤ) ∣ (p * (q' : ℤ) - p' * (q : ℤ)) :=
    dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hvq2) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hvq1) _)
  have huv_dvd : u * v ∣ (p * (q' : ℤ) - p' * (q : ℤ)).natAbs :=
    hcop_uv.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp huZ) (Int.ofNat_dvd_left.mp hvZ)
  have hnum_ne : p * (q' : ℤ) - p' * (q : ℤ) ≠ 0 := by
    intro h0; apply hne
    have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hq'R : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq').ne'
    have h0R : (p : ℝ) * (q' : ℝ) - (p' : ℝ) * (q : ℝ) = 0 := by exact_mod_cast h0
    rw [div_eq_div_iff hqR hq'R]; linarith
  have huv_le : u * v ≤ (p * (q' : ℤ) - p' * (q : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hnum_ne) huv_dvd
  have huv_leR : (u : ℝ) * (v : ℝ) ≤ |(p : ℝ) * (q' : ℝ) - (q : ℝ) * (p' : ℝ)| := by
    have h1 : ((u * v : ℕ) : ℝ) ≤ ((p * (q' : ℤ) - p' * (q : ℤ)).natAbs : ℝ) := by exact_mod_cast huv_le
    rw [natAbs_cast_real] at h1
    push_cast at h1
    rw [mul_comm (q : ℝ) (p' : ℝ)]
    exact h1
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'p : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
  rw [div_sub_div _ _ hqp.ne' hq'p.ne', abs_div, abs_of_pos (mul_pos hqp hq'p)]
  exact div_le_div_of_nonneg_right huv_leR (mul_pos hqp hq'p).le

/-- Two-Sided Ridout set `Ridout(P, D, ε)` (for all unreduced fractions `p/q`, `q ≥ Q₀`). -/
def RidoutSet (P D : Finset ℕ) (ε : ℝ) : Set ℝ :=
  {x : ℝ | ∃ Q₀ : ℕ, ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q → 0 < q → p ≠ 0 →
    (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε) <
      |x - (p : ℝ) / (q : ℝ)|}

/-- Reduced-fraction Two-Sided Ridout set `Ridout*(P, D, ε)`. -/
def RidoutReducedSet (P D : Finset ℕ) (ε : ℝ) : Set ℝ :=
  {x : ℝ | ∃ Q₁ : ℕ, ∀ (p : ℤ) (q : ℕ), Q₁ ≤ q → 0 < q → p ≠ 0 → Nat.Coprime p.natAbs q →
    (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε) <
      |x - (p : ℝ) / (q : ℝ)|}

/-- Reduction from unreduced to reduced fractions for any irrational `x` (`neon_r4` Lem 2.4). -/
theorem ridout_of_reduced_and_irrational {P D : Finset ℕ} {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx_irr : x ∈ (Set.range ((↑) : ℚ → ℝ))ᶜ) (hx_red : x ∈ RidoutReducedSet P D ε) :
    x ∈ RidoutSet P D ε := by
  obtain ⟨Q₁, hQ₁⟩ := hx_red
  -- Finite set of reduced fractions with `1 ≤ q₀ < Q₁` and `|p₀/q₀ - x| < 1`:
  set Pbd : ℕ := Nat.ceil ((|x| + 1) * (Q₁ : ℝ)) + 1
  set Small := (Finset.Icc (-(Pbd : ℤ)) Pbd ×ˢ Finset.Icc 1 Q₁).filter
    (fun pq : ℤ × ℕ => pq.1 ≠ 0)
  have hpos_each : ∀ pq ∈ Small, 0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| := by
    intro pq hpq
    apply abs_pos.mpr
    intro h0
    apply hx_irr
    refine ⟨(pq.1 : ℚ) / (pq.2 : ℚ), ?_⟩
    push_cast; linarith
  set η : ℝ := if h : Small.Nonempty then
      min 1 (Small.inf' h (fun pq => |x - (pq.1 : ℝ) / (pq.2 : ℝ)|))
    else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with h
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff h).mpr hpos_each)
    · exact zero_lt_one
  have hη_le : ∀ pq ∈ Small, η ≤ |x - (pq.1 : ℝ) / (pq.2 : ℝ)| := by
    intro pq hpq
    dsimp only [η]
    have hne : Small.Nonempty := ⟨pq, hpq⟩
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hpq)
  -- Pick `Q₀` large enough that `(|x| + 1) / Q₀^ε < 1` and `(|x| + 1) / (Q₀ / max Q₁ 1)^ε < η`:
  have hpow_zero : Tendsto (fun t : ℕ => (|x| + 1) / (t : ℝ) ^ ε) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    have hm := h.const_mul (|x| + 1)
    rw [mul_zero] at hm
    refine hm.congr (fun t => ?_)
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg t), div_eq_mul_inv]
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hpow_zero) (min 1 η) (lt_min zero_lt_one hη_pos)
  set Q₀ : ℕ := max (max T₀ 2) ((max T₀ 2) * (max Q₁ 1))
  refine ⟨Q₀, ?_⟩
  intro p q hqQ₀ hq hp
  have hq_ge_T : T₀ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hqQ₀
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hfar : 1 ≤ |x - (p : ℝ) / (q : ℝ)|
  · -- Case 1: `|x - p/q| ≥ 1`, so `s_P(|p|) s_D(q) / q^{2+ε} ≤ (|p|/q)/q^ε ≤ ((|x|+1)/q^ε) |x - p/q| < |x - p/q|`:
    have hsP : (smoothPart P p.natAbs : ℝ) ≤ |(p : ℝ)| := by
      have h1 : (smoothPart P p.natAbs : ℝ) ≤ (p.natAbs : ℝ) :=
        by exact_mod_cast smoothPart_le P (Int.natAbs_pos.mpr hp)
      rw [natAbs_cast_real] at h1
      exact h1
    have hsD : (smoothPart D q : ℝ) ≤ (q : ℝ) := by exact_mod_cast smoothPart_le D hq
    have hpq_le : |(p : ℝ)| / (q : ℝ) ≤ (|x| + 1) * |x - (p : ℝ) / (q : ℝ)| := by
      have h1 : |(p : ℝ) / (q : ℝ)| ≤ |x| + |x - (p : ℝ) / (q : ℝ)| := by
        have := abs_add_le x ((p : ℝ) / (q : ℝ) - x)
        have hs : x + ((p : ℝ) / (q : ℝ) - x) = (p : ℝ) / (q : ℝ) := by ring
        rw [hs, abs_sub_comm] at this; exact this
      rw [abs_div, abs_of_pos hqR] at h1
      nlinarith [abs_nonneg x]
    have hq_small : (|x| + 1) / (q : ℝ) ^ ε < 1 := by
      have h := hT₀ q hq_ge_T
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact lt_of_lt_of_le h (min_le_left _ _)
    have hqpow : (q : ℝ) ^ (2 + ε) = (q : ℝ) ^ 2 * (q : ℝ) ^ ε := by
      rw [Real.rpow_add hqR, Real.rpow_two]
    calc (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε)
        ≤ |(p : ℝ)| * (q : ℝ) / ((q : ℝ) ^ 2 * (q : ℝ) ^ ε) := by
          rw [hqpow]
          exact div_le_div_of_nonneg_right (mul_le_mul hsP hsD (by positivity) (abs_nonneg _)) (by positivity)
      _ = (|(p : ℝ)| / (q : ℝ)) / (q : ℝ) ^ ε := by
          have : (q : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hqR ε).ne'
          field_simp
      _ ≤ ((|x| + 1) * |x - (p : ℝ) / (q : ℝ)|) / (q : ℝ) ^ ε :=
          div_le_div_of_nonneg_right hpq_le (by positivity)
      _ = ((|x| + 1) / (q : ℝ) ^ ε) * |x - (p : ℝ) / (q : ℝ)| := by ring
      _ < 1 * |x - (p : ℝ) / (q : ℝ)| :=
          mul_lt_mul_of_pos_right hq_small (by linarith)
      _ = |x - (p : ℝ) / (q : ℝ)| := one_mul _
  · -- Case 2: `|x - p/q| < 1`; reduce by `d = gcd(|p|, q)`:
    have hnear : |x - (p : ℝ) / (q : ℝ)| < 1 := not_le.mp hfar
    set d : ℕ := Nat.gcd p.natAbs q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq
    have hdp : (d : ℤ) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left p.natAbs q)
    have hdq : d ∣ q := Nat.gcd_dvd_right p.natAbs q
    set p₀ : ℤ := p / (d : ℤ)
    set q₀ : ℕ := q / d
    have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
    have hp₀_ne : p₀ ≠ 0 := fun h0 => hp (by
      have hp_eq : p = (d : ℤ) * p₀ := (Int.mul_ediv_cancel' hdp).symm
      rw [h0, mul_zero] at hp_eq; exact hp_eq)
    have hcop : Nat.Coprime p₀.natAbs q₀ := by
      have : p₀.natAbs = p.natAbs / d := by simpa using Int.natAbs_ediv_of_dvd hdp
      rw [this]; exact Nat.coprime_div_gcd_div_gcd hd_pos
    have hfrac_eq : (p : ℝ) / (q : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) := by
      have hp_eq : p = (d : ℤ) * p₀ := (Int.mul_ediv_cancel' hdp).symm
      have hq_eq : q = d * q₀ := (Nat.mul_div_cancel' hdq).symm
      rw [hp_eq, hq_eq]; push_cast
      have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
      field_simp
    have hred_le : (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε) ≤
        ((d : ℝ) ^ ε)⁻¹ * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε)) := by
      have hp_abs : p.natAbs = d * p₀.natAbs := by
        have hp_eq : p = (d : ℤ) * p₀ := (Int.mul_ediv_cancel' hdp).symm
        rw [hp_eq, Int.natAbs_mul]; simp
      have hq_eq : q = d * q₀ := (Nat.mul_div_cancel' hdq).symm
      rw [hp_abs, hq_eq, smoothPart_mul P hd_pos (Int.natAbs_pos.mpr hp₀_ne),
        smoothPart_mul D hd_pos hq₀_pos]
      push_cast
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
      rw [Real.mul_rpow hdR.le hq₀R.le, Real.rpow_add hdR, Real.rpow_two]
      have hsPd : (smoothPart P d : ℝ) ≤ (d : ℝ) := by exact_mod_cast smoothPart_le P hd_pos
      have hsDd : (smoothPart D d : ℝ) ≤ (d : ℝ) := by exact_mod_cast smoothPart_le D hd_pos
      have hprod_d : (smoothPart P d : ℝ) * (smoothPart D d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hsPd hsDd (by positivity) hdR.le
      calc (smoothPart P d : ℝ) * (smoothPart P p₀.natAbs : ℝ) *
              ((smoothPart D d : ℝ) * (smoothPart D q₀ : ℝ)) /
              ((d : ℝ) ^ 2 * (d : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + ε))
          = ((smoothPart P d : ℝ) * (smoothPart D d : ℝ) / (d : ℝ) ^ 2) *
              (((d : ℝ) ^ ε)⁻¹ * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε))) := by
            have : (d : ℝ) ^ 2 ≠ 0 := by positivity
            have : (d : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hdR ε).ne'
            have : (q₀ : ℝ) ^ (2 + ε) ≠ 0 := (Real.rpow_pos_of_pos hq₀R _).ne'
            field_simp
        _ ≤ 1 * (((d : ℝ) ^ ε)⁻¹ * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (div_le_one (by positivity)).mpr hprod_d
        _ = _ := one_mul _
    rw [hfrac_eq] at hnear ⊢
    by_cases hq₀_big : Q₁ ≤ q₀
    · have hinv1 : ((d : ℝ) ^ ε)⁻¹ ≤ 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd1 hε.le)
      have hbase := hQ₁ p₀ q₀ hq₀_big hq₀_pos hp₀_ne hcop
      calc _ ≤ ((d : ℝ) ^ ε)⁻¹ * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε)) := hred_le
        _ ≤ 1 * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε)) :=
            mul_le_mul_of_nonneg_right hinv1 (by positivity)
        _ = (smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε) := one_mul _
        _ < |x - (p₀ : ℝ) / (q₀ : ℝ)| := hbase
    · -- `q₀ < Q₁`, so `(p₀, q₀) ∈ Small` and `d ≥ T₀`:
      have hq₀_lt : q₀ < Q₁ := not_le.mp hq₀_big
      have hp₀_bd : p₀.natAbs ≤ Pbd := by
        have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
        have h1 : |(p₀ : ℝ) / (q₀ : ℝ)| ≤ |x| + 1 := by
          have := abs_add_le x ((p₀ : ℝ) / (q₀ : ℝ) - x)
          have hs : x + ((p₀ : ℝ) / (q₀ : ℝ) - x) = (p₀ : ℝ) / (q₀ : ℝ) := by ring
          rw [hs, abs_sub_comm] at this; linarith
        rw [abs_div, abs_of_pos hq₀R, div_le_iff₀ hq₀R] at h1
        have h2 : (p₀.natAbs : ℝ) < (Pbd : ℝ) := by
          rw [natAbs_cast_real]
          dsimp only [Pbd]; push_cast
          have hqR : (q₀ : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hq₀_lt.le
          have := Nat.le_ceil ((|x| + 1) * (Q₁ : ℝ))
          nlinarith [abs_nonneg x]
        exact le_of_lt (by exact_mod_cast h2)
      have hmem_small : (p₀, q₀) ∈ Small := by
        simp only [Small, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hq₀_pos, hq₀_lt.le⟩⟩, hp₀_ne⟩
      have hd_ge_T : T₀ ≤ d := by
        have hq_eq : q = d * q₀ := (Nat.mul_div_cancel' hdq).symm
        have hprod : (max T₀ 2) * (max Q₁ 1) ≤ d * q₀ := hq_eq ▸ (le_max_right _ _).trans hqQ₀
        have hq₀_le : q₀ ≤ max Q₁ 1 := hq₀_lt.le.trans (le_max_left _ _)
        have hle : max T₀ 2 ≤ d := by
          by_contra hlt
          have : d * q₀ < (max T₀ 2) * (max Q₁ 1) := by
            have hdlt : d < max T₀ 2 := not_le.mp hlt
            calc d * q₀ ≤ d * max Q₁ 1 := Nat.mul_le_mul_left d hq₀_le
              _ < (max T₀ 2) * (max Q₁ 1) := Nat.mul_lt_mul_of_pos_right hdlt (by omega)
          omega
        exact (le_max_left T₀ 2).trans hle
      have hsmall_d : (|x| + 1) / (d : ℝ) ^ ε < η := by
        have h := hT₀ d hd_ge_T
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact lt_of_lt_of_le h (min_le_right _ _)
      have hq₀_bd : (smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε) ≤ |x| + 1 := by
        have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
        have hsP : (smoothPart P p₀.natAbs : ℝ) ≤ |(p₀ : ℝ)| := by
          have h1 : (smoothPart P p₀.natAbs : ℝ) ≤ (p₀.natAbs : ℝ) :=
            by exact_mod_cast smoothPart_le P (Int.natAbs_pos.mpr hp₀_ne)
          rw [natAbs_cast_real] at h1
          exact h1
        have hsD : (smoothPart D q₀ : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast smoothPart_le D hq₀_pos
        have hp₀_div : |(p₀ : ℝ)| / (q₀ : ℝ) ≤ |x| + 1 := by
          have h1 := abs_add_le x ((p₀ : ℝ) / (q₀ : ℝ) - x)
          have hs : x + ((p₀ : ℝ) / (q₀ : ℝ) - x) = (p₀ : ℝ) / (q₀ : ℝ) := by ring
          rw [hs, abs_sub_comm] at h1
          rw [abs_div, abs_of_pos hq₀R] at h1; linarith
        have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hq₀_pos) hε.le
        rw [Real.rpow_add hq₀R, Real.rpow_two]
        calc _ ≤ |(p₀ : ℝ)| * (q₀ : ℝ) / ((q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ ε) :=
              div_le_div_of_nonneg_right (mul_le_mul hsP hsD (by positivity) (abs_nonneg _)) (by positivity)
          _ = (|(p₀ : ℝ)| / (q₀ : ℝ)) / (q₀ : ℝ) ^ ε := by
              have : (q₀ : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hq₀R ε).ne'; field_simp
          _ ≤ |(p₀ : ℝ)| / (q₀ : ℝ) := div_le_self (by positivity) hq₀_ge1
          _ ≤ |x| + 1 := hp₀_div
      calc _ ≤ ((d : ℝ) ^ ε)⁻¹ * ((smoothPart P p₀.natAbs : ℝ) * (smoothPart D q₀ : ℝ) / (q₀ : ℝ) ^ (2 + ε)) := hred_le
        _ ≤ ((d : ℝ) ^ ε)⁻¹ * (|x| + 1) := mul_le_mul_of_nonneg_left hq₀_bd (by positivity)
        _ = (|x| + 1) / (d : ℝ) ^ ε := by ring
        _ < η := hsmall_d
        _ ≤ |x - (p₀ : ℝ) / (q₀ : ℝ)| := hη_le (p₀, q₀) hmem_small

/-- **Every reduced Two-Sided Ridout set is `c`-potential winning (`neon_r4` Lemma 2.4).** -/
theorem potentialWinning_ridoutReduced (P D : Finset ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    PotentialWinning c (RidoutReducedSet P D ε) := by
  intro β hβ0 hβ1 B₀
  set R : ℝ := β⁻¹
  have hR4 : 4 < R := by dsimp only [R]; rw [lt_inv_comm₀ (by norm_num) hβ0]; linarith
  have hRpos : 0 < R := by linarith
  have hRβ : R * β = 1 := inv_mul_cancel₀ hβ0.ne'
  set M₀ : ℝ := |B₀.center| + B₀.radius + 2
  have hM₀_ge2 : 2 ≤ M₀ := by dsimp only [M₀]; linarith [abs_nonneg B₀.center, B₀.hpos]
  set P' := P.filter Nat.Prime
  set D' := D.filter Nat.Prime
  set K₀ : ℕ := Nat.ceil (4 * M₀) + 2
  -- Finite exponent-tuple type indexing smooth pairs `(u, v)` at dyadic scale `m`:
  let GType : ℕ → Type := fun m => (P' → Fin (m + K₀)) × (D' → Fin (m + 2))
  let evalP : ∀ {m : ℕ}, (P' → Fin (m + K₀)) → ℕ := fun e => ∏ p : P', p.val ^ (e p).val
  let evalD : ∀ {m : ℕ}, (D' → Fin (m + 2)) → ℕ := fun e => ∏ p : D', p.val ^ (e p).val
  have hevalP_pos : ∀ {m : ℕ} (e : P' → Fin (m + K₀)), 0 < evalP e := fun e =>
    Finset.prod_pos (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)
  have hevalD_pos : ∀ {m : ℕ} (e : D' → Fin (m + 2)), 0 < evalD e := fun e =>
    Finset.prod_pos (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)
  -- Cardinality bound `|GType m| ≤ (m + K₀)^(|P'| + |D'|)`:
  have hGcard : ∀ m : ℕ, (Fintype.card (GType m) : ℝ) ≤ ((m + K₀ : ℕ) : ℝ) ^ (P'.card + D'.card) := by
    intro m
    have hcard : Fintype.card (GType m) = (m + K₀) ^ P'.card * (m + 2) ^ D'.card := by
      simp only [GType, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hle : (m + K₀) ^ P'.card * (m + 2) ^ D'.card ≤ (m + K₀) ^ (P'.card + D'.card) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    rw [hcard]; exact_mod_cast hle
  -- Summability of the polynomial-times-geometric series `∑ ((m + K₀)^d) * (2^(-c*ε))^m`:
  set d_exp : ℕ := P'.card + D'.card
  set θ : ℝ := (2 : ℝ) ^ (-c * ε)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := by
    dsimp only [θ]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  have hsumm_poly : Summable (fun m : ℕ => ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ d_exp * θ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one d_exp (by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1)
    have hshift := (summable_nat_add_iff K₀).mpr hbase
    have hmul := hshift.mul_right ((θ ^ K₀)⁻¹)
    refine hmul.congr (fun m => ?_)
    rw [pow_add θ m K₀]
    have hne : θ ^ K₀ ≠ 0 := (pow_pos hθ0 K₀).ne'
    field_simp
  -- Pick `m₀` large enough for all 3 conditions of `neon_r4` Lem 2.4 (with factor 2 on `δGrp` for strict `<`):
  set Cmax : ℝ := max ((32 * R ^ 2) ^ c) ((16 * M₀ * R / B₀.radius) ^ c)
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have htail_zero : Tendsto (fun m₀ : ℕ => ∑' m : ℕ, if m < m₀ then (0 : ℝ) else
      ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) atTop (𝓝 0) := by
    have h1 := hsumm_poly.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun m₀ : ℕ => (∑' m : ℕ, ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) -
        ∑ m ∈ Finset.range m₀, ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' m : ℕ, ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m)).sub h1
    refine h2.congr (fun m₀ => ?_)
    have hsplit := hsumm_poly.sum_add_tsum_nat_add m₀
    have htsum_eq : (∑' m : ℕ, if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) =
        ∑' m : ℕ, (((m + m₀) + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ (m + m₀) := by
      have hsumm_if : Summable (fun m : ℕ => if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [positivity; exact le_rfl]) hsumm_poly
      rw [← hsumm_if.sum_add_tsum_nat_add m₀]
      have hzero : ∑ m ∈ Finset.range m₀, (if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) = 0 :=
        Finset.sum_eq_zero (fun m hm => by simp only [Finset.mem_range.mp hm, ↓reduceIte])
      rw [hzero, zero_add]
      congr 1; ext m; simp only [show ¬(m + m₀ < m₀) by omega, ↓reduceIte]
    rw [htsum_eq]; linarith
  have h2eps_zero : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-ε)) ^ m) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp htail_zero) (1 / Cmax) (div_pos zero_lt_one hCmax_pos)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp h2eps_zero) (min (1 / (32 * R)) (B₀.radius / (16 * M₀)))
    (lt_min (by positivity) (div_pos B₀.hpos (by positivity)))
  set m₀ : ℕ := max (max M1 M2) 1
  have hm₀_tail : Cmax * (∑' m : ℕ, if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) ≤ 1 := by
    have h := hM1 m₀ ((le_max_left M1 M2).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun m => by split_ifs <;> positivity))] at h
    rw [← le_div_iff₀' hCmax_pos]; exact h.le
  have hm₀_small : ∀ m ≥ m₀, ((2 : ℝ) ^ (-ε)) ^ m < 1 / (32 * R) ∧ ((2 : ℝ) ^ (-ε)) ^ m < B₀.radius / (16 * M₀) := by
    intro m hm
    have h := hM2 m (le_trans ((le_max_right M1 M2).trans (le_max_left _ _)) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact ⟨lt_of_lt_of_le h (min_le_left _ _), lt_of_lt_of_le h (min_le_right _ _)⟩
  -- Helper: group parameters `r(m, g) = u v / (4 * 4^m)` and `δ(m, g) = 2 u v / (2^m)^{2+ε}`:
  let rGrp : ∀ m : ℕ, GType m → ℝ := fun m g =>
    ((evalP g.1 : ℝ) * (evalD g.2 : ℝ)) / (4 * ((2 ^ m : ℕ) : ℝ) ^ 2)
  let δGrp : ∀ m : ℕ, GType m → ℝ := fun m g =>
    2 * ((evalP g.1 : ℝ) * (evalD g.2 : ℝ)) / (((2 ^ m : ℕ) : ℝ) ^ (2 + ε))
  have hrGrp_pos : ∀ m g, 0 < rGrp m g := fun m g =>
    div_pos (mul_pos (Nat.cast_pos.mpr (hevalP_pos g.1)) (Nat.cast_pos.mpr (hevalD_pos g.2))) (by positivity)
  have hδGrp_eq : ∀ m g, δGrp m g = 8 * rGrp m g * ((2 : ℝ) ^ (-ε)) ^ m := by
    intro m g
    dsimp only [δGrp, rGrp]
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    rw [Real.rpow_add h2m_pos, Real.rpow_two]
    have hpow : ((2 : ℝ) ^ (-ε)) ^ m = (((2 ^ m : ℕ) : ℝ) ^ ε)⁻¹ := by
      push_cast
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [hpow]
    have h1 : ((2 ^ m : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have h2 : ((2 ^ m : ℕ) : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos h2m_pos ε).ne'
    field_simp; ring
  -- Group-membership predicate for a reduced pair `(p, q)` intersecting a ball `B`:
  let hitGrp : ClosedBall1D → ∀ m : ℕ, GType m → (ℤ × ℕ) → Prop := fun B m g pq =>
    0 < pq.2 ∧ pq.1 ≠ 0 ∧ Nat.Coprime pq.1.natAbs pq.2 ∧
    2 ^ m ≤ pq.2 ∧ pq.2 < 2 * 2 ^ m ∧
    smoothPart P pq.1.natAbs = evalP g.1 ∧ smoothPart D pq.2 = evalD g.2 ∧
    (evalP g.1 : ℝ) ≤ 4 * M₀ * ((2 ^ m : ℕ) : ℝ) ∧ (evalD g.2 : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) ∧
    (Set.Ioo ((pq.1 : ℝ) / (pq.2 : ℝ) - δGrp m g) ((pq.1 : ℝ) / (pq.2 : ℝ) + δGrp m g) ∩ B.toSet).Nonempty
  -- Alice's strategy: factor `(m, j)` cleanly via `ridoutMove` before decoding `Nat.unpair n`:
  let ridoutMove : ∀ k : ℕ, (Fin (k + 1) → ClosedBall1D) → ℕ → ℕ → Option OpenBall1D := fun k hist m j =>
    if hm : m₀ ≤ m then
      if hj : j < Fintype.card (GType m) then
        let g := (Fintype.equivFin (GType m)).symm ⟨j, hj⟩
        let assigned : Prop :=
          match k with
          | 0 => 4 * (hist 0).radius ≤ rGrp m g
          | k' + 1 => rGrp m g < 4 * (hist 0).radius ∧
              (hist (Fin.last (k' + 1))).radius ≤ rGrp m g / 4 ∧
              rGrp m g / 4 < (hist ⟨k', by omega⟩).radius
        if h : assigned ∧ ∃ pq : ℤ × ℕ, hitGrp (hist (Fin.last k)) m g pq then
          let pq := h.2.choose
          some ⟨(pq.1 : ℝ) / (pq.2 : ℝ), δGrp m g, by
            rw [hδGrp_eq]; exact mul_pos (mul_pos (by norm_num) (hrGrp_pos m g)) (by positivity)⟩
        else none
      else none
    else none
  let strat : ∀ k : ℕ, (Fin (k + 1) → ClosedBall1D) → (ℕ → Option OpenBall1D) := fun k hist n =>
    ridoutMove k hist (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨strat, ?_, ?_⟩
  · -- Legality of `strat` at every turn `k`:
    intro play h0 k
    have hpow_θ : ∀ m : ℕ, (((2 : ℝ) ^ (-ε)) ^ m) ^ c = θ ^ m := fun m => by
      dsimp only [θ]
      have h1 : ((2 : ℝ) ^ (-ε)) ^ m = (2 : ℝ) ^ ((-ε) * (m : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : ((2 : ℝ) ^ (-c * ε)) ^ m = (2 : ℝ) ^ ((-c * ε) * (m : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c * ε)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h1, h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    let prefC : ℝ := match k with
      | 0 => (16 * M₀) ^ c
      | k' + 1 => (32 * R * (play.B (k' + 1)).radius) ^ c
    have hpref_nn : 0 ≤ prefC := by
      dsimp only [prefC]
      cases k with
      | zero => exact Real.rpow_nonneg (by positivity) c
      | succ k' => exact Real.rpow_nonneg (mul_nonneg (by positivity) (play.B (k' + 1)).hpos.le) c
    let scaleBound : ℕ → ℝ := fun m => if m < m₀ then 0 else prefC * θ ^ m
    have hscale_nn : ∀ m : ℕ, 0 ≤ scaleBound m := fun m => by
      dsimp only [scaleBound]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hpref_nn (pow_nonneg hθ0.le m)
    have hterm_le : ∀ m j : ℕ,
        optBallPow c (strat k (fun i => play.B i.val) (Nat.pair m j)) ≤
          if j < Fintype.card (GType m) then scaleBound m else 0 := by
      intro m j
      change optBallPow c (ridoutMove k (fun i => play.B i.val)
        (Nat.unpair (Nat.pair m j)).1 (Nat.unpair (Nat.pair m j)).2) ≤ _
      rw [Nat.unpair_pair]
      dsimp only [ridoutMove]
      by_cases hm : m₀ ≤ m
      · simp only [hm, ↓reduceDIte]
        by_cases hj : j < Fintype.card (GType m)
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          split_ifs with h
          · simp only [optBallPow]
            have hnotlt : ¬(m < m₀) := by omega
            dsimp only [scaleBound]
            simp only [hnotlt, ↓reduceIte]
            set g := (Fintype.equivFin (GType m)).symm ⟨j, hj⟩
            have hpq := Classical.choose_spec h.2
            have hδ_nn : 0 ≤ δGrp m g := by
              rw [hδGrp_eq]
              exact mul_nonneg (mul_nonneg (by norm_num) (hrGrp_pos m g).le) (by positivity)
            cases k with
            | zero =>
                dsimp only [prefC]
                have hr_le : rGrp m g ≤ 2 * M₀ := by
                  dsimp only [rGrp]
                  rw [div_le_iff₀ (by positivity)]
                  have h1 : (evalP g.1 : ℝ) ≤ 4 * M₀ * ((2 ^ m : ℕ) : ℝ) := hpq.2.2.2.2.2.2.2.1
                  have h2 : (evalD g.2 : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := hpq.2.2.2.2.2.2.2.2.1
                  have hprod : (evalP g.1 : ℝ) * (evalD g.2 : ℝ) ≤
                      (4 * M₀ * ((2 ^ m : ℕ) : ℝ)) * (2 * ((2 ^ m : ℕ) : ℝ)) :=
                    mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
                  linarith
                have hδ_le : δGrp m g ≤ 16 * M₀ * ((2 : ℝ) ^ (-ε)) ^ m := by
                  rw [hδGrp_eq]
                  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                calc (δGrp m g) ^ c ≤ (16 * M₀ * ((2 : ℝ) ^ (-ε)) ^ m) ^ c :=
                      Real.rpow_le_rpow hδ_nn hδ_le hc.le
                  _ = (16 * M₀) ^ c * (((2 : ℝ) ^ (-ε)) ^ m) ^ c :=
                      Real.mul_rpow (by positivity) (by positivity)
                  _ = (16 * M₀) ^ c * θ ^ m := by rw [hpow_θ m]
            | succ k' =>
                dsimp only [prefC]
                have hprev : rGrp m g / 4 < (play.B k').radius := h.1.2.2
                have hrat := play.hratio k'
                have hr_lt : rGrp m g < 4 * R * (play.B (k' + 1)).radius := by
                  have h1 : (play.B k').radius ≤ R * (play.B (k' + 1)).radius := by
                    have := mul_le_mul_of_nonneg_left hrat hRpos.le
                    rw [← mul_assoc, hRβ, one_mul] at this; exact this
                  linarith
                have hδ_le : δGrp m g ≤ 32 * R * (play.B (k' + 1)).radius * ((2 : ℝ) ^ (-ε)) ^ m := by
                  rw [hδGrp_eq]
                  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                calc (δGrp m g) ^ c ≤ (32 * R * (play.B (k' + 1)).radius * ((2 : ℝ) ^ (-ε)) ^ m) ^ c :=
                      Real.rpow_le_rpow hδ_nn hδ_le hc.le
                  _ = (32 * R * (play.B (k' + 1)).radius) ^ c * (((2 : ℝ) ^ (-ε)) ^ m) ^ c :=
                      Real.mul_rpow (mul_nonneg (by positivity) (play.B (k' + 1)).hpos.le) (by positivity)
                  _ = (32 * R * (play.B (k' + 1)).radius) ^ c * θ ^ m := by rw [hpow_θ m]
          · simp only [optBallPow]; exact hscale_nn m
        · simp only [hj, ↓reduceDIte, ↓reduceIte, optBallPow]; exact le_rfl
      · simp only [hm, ↓reduceDIte, optBallPow]
        split_ifs
        · exact hscale_nn m
        · exact le_rfl
    have hmaj_summ : Summable (fun p : ℕ × ℕ => if p.2 < Fintype.card (GType p.1) then scaleBound p.1 else 0) := by
      rw [summable_prod_of_nonneg (fun p => by split_ifs <;> [exact hscale_nn p.1; exact le_rfl])]
      refine ⟨fun m => summable_of_ne_finset_zero (s := Finset.range (Fintype.card (GType m)))
        (fun j hj => by simp only [show ¬(j < Fintype.card (GType m)) by simpa using hj, ↓reduceIte]), ?_⟩
      have heq : ∀ m : ℕ, (∑' j : ℕ, if j < Fintype.card (GType m) then scaleBound m else 0) =
          (Fintype.card (GType m) : ℝ) * scaleBound m := fun m => by
        rw [tsum_eq_sum (s := Finset.range (Fintype.card (GType m)))
          (fun j hj => by simp only [show ¬(j < Fintype.card (GType m)) by simpa using hj, ↓reduceIte])]
        have hconst : ∑ j ∈ Finset.range (Fintype.card (GType m)),
            (if j < Fintype.card (GType m) then scaleBound m else 0) =
            ∑ _j ∈ Finset.range (Fintype.card (GType m)), scaleBound m :=
          Finset.sum_congr rfl (fun j hj => by simp only [Finset.mem_range.mp hj, ↓reduceIte])
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [heq]
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (hscale_nn m))
        (fun m => ?_) (hsumm_poly.mul_left prefC)
      by_cases hm : m < m₀
      · simp only [scaleBound, hm, ↓reduceIte, mul_zero]
        exact mul_nonneg hpref_nn (by positivity)
      · simp only [scaleBound, hm, ↓reduceIte]
        have h1 := hGcard m
        have h2 : (Fintype.card (GType m) : ℝ) * (prefC * θ ^ m) = prefC * ((Fintype.card (GType m) : ℝ) * θ ^ m) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hpref_nn
    have hprod_summ : Summable (fun p : ℕ × ℕ => optBallPow c (strat k (fun i => play.B i.val) (Nat.pair p.1 p.2))) :=
      Summable.of_nonneg_of_le (fun _ => optBallPow_nonneg c _) (fun p => hterm_le p.1 p.2) hmaj_summ
    have hnat_summ : Summable (fun n : ℕ => optBallPow c (strat k (fun i => play.B i.val) n)) := by
      have hcomp := hprod_summ.comp_injective Nat.pairEquiv.symm.injective
      refine hcomp.congr (fun n => ?_)
      simp only [Function.comp_apply, Nat.pairEquiv_symm_apply, Nat.pair_unpair]
    refine ⟨hnat_summ, ?_⟩
    have htsum_le : (∑' n : ℕ, optBallPow c (strat k (fun i => play.B i.val) n)) ≤
        prefC * ∑' m : ℕ, if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m := by
      have heq1 : (∑' n : ℕ, optBallPow c (strat k (fun i => play.B i.val) n)) =
          ∑' p : ℕ × ℕ, optBallPow c (strat k (fun i => play.B i.val) (Nat.pair p.1 p.2)) :=
        (Equiv.tsum_eq Nat.pairEquiv (fun n => optBallPow c (strat k (fun i => play.B i.val) n))).symm
      rw [heq1]
      have htsum_prod_le : (∑' p : ℕ × ℕ, optBallPow c (strat k (fun i => play.B i.val) (Nat.pair p.1 p.2))) ≤
          ∑' p : ℕ × ℕ, (if p.2 < Fintype.card (GType p.1) then scaleBound p.1 else 0) :=
        Summable.tsum_le_tsum (fun p => hterm_le p.1 p.2) hprod_summ hmaj_summ
      refine htsum_prod_le.trans ?_
      rw [hmaj_summ.tsum_prod]
      have hinner : ∀ m : ℕ, (∑' j : ℕ, if j < Fintype.card (GType m) then scaleBound m else 0) ≤
          prefC * (if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) := fun m => by
        rw [tsum_eq_sum (s := Finset.range (Fintype.card (GType m)))
          (fun j hj => by simp only [show ¬(j < Fintype.card (GType m)) by simpa using hj, ↓reduceIte])]
        have hconst : ∑ j ∈ Finset.range (Fintype.card (GType m)),
            (if j < Fintype.card (GType m) then scaleBound m else 0) =
            ∑ _j ∈ Finset.range (Fintype.card (GType m)), scaleBound m :=
          Finset.sum_congr rfl (fun j hj => by simp only [Finset.mem_range.mp hj, ↓reduceIte])
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        by_cases hm : m < m₀
        · simp only [scaleBound, hm, ↓reduceIte, mul_zero]; exact le_rfl
        · simp only [scaleBound, hm, ↓reduceIte]
          have h1 := hGcard m
          have h2 : (Fintype.card (GType m) : ℝ) * (prefC * θ ^ m) = prefC * ((Fintype.card (GType m) : ℝ) * θ ^ m) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hpref_nn
      have houter_summ : Summable (fun m : ℕ => ∑' j : ℕ, if j < Fintype.card (GType m) then scaleBound m else 0) :=
        ((summable_prod_of_nonneg (fun p => by split_ifs <;> [exact hscale_nn p.1; exact le_rfl])).mp hmaj_summ).2
      have htail_summ : Summable (fun m : ℕ => if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [positivity; exact le_rfl]) hsumm_poly
      rw [← tsum_mul_left]
      exact houter_summ.tsum_le_tsum hinner (htail_summ.mul_left prefC)
    refine htsum_le.trans ?_
    have hpref_le : prefC ≤ Cmax * (β * (play.B k).radius) ^ c := by
      cases k with
      | zero =>
          dsimp only [prefC]
          rw [h0]
          have hle : (16 * M₀ * R / B₀.radius) ^ c ≤ Cmax := le_max_right _ _
          have heq : (16 * M₀) ^ c = (16 * M₀ * R / B₀.radius) ^ c * (β * B₀.radius) ^ c := by
            rw [← Real.mul_rpow (div_nonneg (by positivity) B₀.hpos.le) (mul_nonneg hβ0.le B₀.hpos.le)]
            congr 1
            have h1 : B₀.radius ≠ 0 := B₀.hpos.ne'
            calc 16 * M₀ = 16 * M₀ * (R * β) := by rw [hRβ, mul_one]
              _ = 16 * M₀ * R / B₀.radius * (β * B₀.radius) := by field_simp
          rw [heq]
          exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (mul_nonneg hβ0.le B₀.hpos.le) c)
      | succ k' =>
          dsimp only [prefC]
          have hle : (32 * R ^ 2) ^ c ≤ Cmax := le_max_left _ _
          have heq : (32 * R * (play.B (k' + 1)).radius) ^ c =
              (32 * R ^ 2) ^ c * (β * (play.B (k' + 1)).radius) ^ c := by
            rw [← Real.mul_rpow (by positivity) (mul_nonneg hβ0.le (play.B (k' + 1)).hpos.le)]
            congr 1
            calc 32 * R * (play.B (k' + 1)).radius
                = 32 * R * (R * β) * (play.B (k' + 1)).radius := by rw [hRβ, mul_one]
              _ = 32 * R ^ 2 * (β * (play.B (k' + 1)).radius) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (mul_nonneg hβ0.le (play.B (k' + 1)).hpos.le) c)
    calc prefC * ∑' m : ℕ, (if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m)
        ≤ (Cmax * (β * (play.B k).radius) ^ c) *
            ∑' m : ℕ, (if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m) :=
          mul_le_mul_of_nonneg_right hpref_le (tsum_nonneg (fun m => by split_ifs <;> positivity))
      _ = (β * (play.B k).radius) ^ c *
            (Cmax * ∑' m : ℕ, (if m < m₀ then (0 : ℝ) else ((m + K₀ : ℕ) : ℝ) ^ d_exp * θ ^ m)) := by ring
      _ ≤ (β * (play.B k).radius) ^ c * 1 :=
          mul_le_mul_of_nonneg_left hm₀_tail (Real.rpow_nonneg (mul_nonneg hβ0.le (play.B k).hpos.le) c)
      _ = (β * (play.B k).radius) ^ c := mul_one _
  · -- Winning condition:
    intro play h0 x hx
    by_cases hhit : ∃ k n : ℕ, x ∈ optBallSet (strat k (fun i => play.B i.val) n)
    · exact Or.inr hhit
    · left
      refine ⟨2 ^ m₀, ?_⟩
      intro p q hq_ge hq hp hcop
      by_contra hle
      push Not at hle
      set m := Nat.log 2 q
      have hm_lo : 2 ^ m ≤ q := Nat.pow_log_le_self 2 hq.ne'
      have hm_hi : q < 2 * 2 ^ m := by rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) q
      have hm_ge : m₀ ≤ m := by
        by_contra hlt
        have : 2 * 2 ^ m ≤ 2 ^ m₀ := by
          rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have h2m_le_q : ((2 ^ m : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_lo
      have hq_lt_2m : (q : ℝ) < 2 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm_hi
      have hq_eps_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ ε := by
        have h1 := (hm₀_small m hm_ge).1
        have h32 : 1 / (32 * R) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hlt2 : ((2 : ℝ) ^ (-ε)) ^ m < 1 / 2 := h1.trans h32
        have hpow : ((2 : ℝ) ^ (-ε)) ^ m = (((2 ^ m : ℕ) : ℝ) ^ ε)⁻¹ := by
          push_cast
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [hpow, inv_lt_comm₀ (Real.rpow_pos_of_pos h2m_pos ε) (by norm_num)] at hlt2
        have h2le : (2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ ε := by norm_num at hlt2; push_cast; linarith
        exact h2le.trans (Real.rpow_le_rpow h2m_pos.le h2m_le_q hε.le)
      have hp_le_2M0q : (p.natAbs : ℝ) ≤ 2 * M₀ * (q : ℝ) := by
        have hxB0 : x ∈ B₀.toSet := by rw [← h0]; exact hx 0
        have hx_le : |x| ≤ |B₀.center| + B₀.radius := by
          have := abs_add_le B₀.center (x - B₀.center)
          have h1 : |x - B₀.center| ≤ B₀.radius := by rw [abs_le]; constructor <;> linarith [hxB0.1, hxB0.2]
          have hs : B₀.center + (x - B₀.center) = x := by ring
          rw [hs] at this; linarith
        have hsP : (smoothPart P p.natAbs : ℝ) ≤ (p.natAbs : ℝ) :=
          by exact_mod_cast smoothPart_le P (Int.natAbs_pos.mpr hp)
        have hsD : (smoothPart D q : ℝ) ≤ (q : ℝ) := by exact_mod_cast smoothPart_le D hq
        have hdiv_le : (p.natAbs : ℝ) / (q : ℝ) ≤ |x| + |x - (p : ℝ) / (q : ℝ)| := by
          have h1 := abs_add_le x ((p : ℝ) / (q : ℝ) - x)
          have hs : x + ((p : ℝ) / (q : ℝ) - x) = (p : ℝ) / (q : ℝ) := by ring
          rw [hs, abs_sub_comm, abs_div, abs_of_pos hqR] at h1
          rw [natAbs_cast_real]
          linarith
        have hrem_le : (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε) ≤
            ((p.natAbs : ℝ) / (q : ℝ)) / 2 := by
          rw [Real.rpow_add hqR, Real.rpow_two]
          calc _ ≤ (p.natAbs : ℝ) * (q : ℝ) / ((q : ℝ) ^ 2 * (q : ℝ) ^ ε) :=
                div_le_div_of_nonneg_right (mul_le_mul hsP hsD (by positivity) (Nat.cast_nonneg _)) (by positivity)
            _ = ((p.natAbs : ℝ) / (q : ℝ)) / (q : ℝ) ^ ε := by
                have : (q : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hqR ε).ne'; field_simp
            _ ≤ ((p.natAbs : ℝ) / (q : ℝ)) / 2 :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_eps_ge2
        have hhalf : (p.natAbs : ℝ) / (q : ℝ) ≤ 2 * M₀ := by dsimp only [M₀]; linarith
        rwa [div_le_iff₀ hqR] at hhalf
      have hu_le : (smoothPart P p.natAbs : ℝ) ≤ 4 * M₀ * ((2 ^ m : ℕ) : ℝ) := by
        have := (by exact_mod_cast smoothPart_le P (Int.natAbs_pos.mpr hp) :
          (smoothPart P p.natAbs : ℝ) ≤ (p.natAbs : ℝ))
        nlinarith
      have hv_le : (smoothPart D q : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
        have := (by exact_mod_cast smoothPart_le D hq : (smoothPart D q : ℝ) ≤ (q : ℝ))
        linarith
      have hu_lt : smoothPart P p.natAbs < 2 ^ (m + K₀) := by
        have h2 : 4 * M₀ < ((2 ^ K₀ : ℕ) : ℝ) := by
          have hle1 : 4 * M₀ ≤ (K₀ : ℝ) := by
            dsimp only [K₀]; push_cast; linarith [Nat.le_ceil (4 * M₀)]
          have hlt2 : (K₀ : ℝ) < ((2 ^ K₀ : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
          linarith
        have h3 : (smoothPart P p.natAbs : ℝ) < ((2 ^ (m + K₀) : ℕ) : ℝ) := by
          rw [pow_add, Nat.cast_mul]; nlinarith
        exact_mod_cast h3
      have hv_lt : smoothPart D q < 2 ^ (m + 2) := by
        have h1 : smoothPart D q ≤ q := smoothPart_le D hq
        have h2 : 2 * 2 ^ m < 2 ^ (m + 2) := by rw [pow_add]; norm_num; omega
        omega
      let g : GType m :=
        (fun r => ⟨p.natAbs.factorization r.val, by
            have hr2 : 2 ≤ r.val := (Finset.mem_filter.mp r.2).2.two_le
            have hpow_le : 2 ^ p.natAbs.factorization r.val ≤ smoothPart P p.natAbs := by
              calc 2 ^ p.natAbs.factorization r.val ≤ r.val ^ p.natAbs.factorization r.val :=
                    Nat.pow_le_pow_left hr2 _
                _ ≤ smoothPart P p.natAbs := Nat.le_of_dvd (smoothPart_pos P _)
                    (Finset.dvd_prod_of_mem (fun t => t ^ p.natAbs.factorization t) r.2)
            exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hpow_le hu_lt)⟩,
         fun r => ⟨q.factorization r.val, by
            have hr2 : 2 ≤ r.val := (Finset.mem_filter.mp r.2).2.two_le
            have hpow_le : 2 ^ q.factorization r.val ≤ smoothPart D q := by
              calc 2 ^ q.factorization r.val ≤ r.val ^ q.factorization r.val :=
                    Nat.pow_le_pow_left hr2 _
                _ ≤ smoothPart D q := Nat.le_of_dvd (smoothPart_pos D _)
                    (Finset.dvd_prod_of_mem (fun t => t ^ q.factorization t) r.2)
            exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hpow_le hv_lt)⟩)
      have hgevalP : smoothPart P p.natAbs = evalP g.1 := by
        unfold smoothPart; dsimp only [evalP, g]; exact (Finset.prod_coe_sort P' _).symm
      have hgevalD : smoothPart D q = evalD g.2 := by
        unfold smoothPart; dsimp only [evalD, g]; exact (Finset.prod_coe_sort D' _).symm
      have hlt_δ : |x - (p : ℝ) / (q : ℝ)| < δGrp m g := by
        have hq_pow : ((2 ^ m : ℕ) : ℝ) ^ (2 + ε) ≤ (q : ℝ) ^ (2 + ε) :=
          Real.rpow_le_rpow h2m_pos.le h2m_le_q (by linarith)
        have h1 : (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε) ≤
            ((evalP g.1 : ℝ) * (evalD g.2 : ℝ)) / (((2 ^ m : ℕ) : ℝ) ^ (2 + ε)) := by
          rw [hgevalP, hgevalD]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hq_pow
        have hpos_half : 0 < ((evalP g.1 : ℝ) * (evalD g.2 : ℝ)) / (((2 ^ m : ℕ) : ℝ) ^ (2 + ε)) :=
          div_pos (mul_pos (Nat.cast_pos.mpr (hevalP_pos g.1)) (Nat.cast_pos.mpr (hevalD_pos g.2))) (by positivity)
        have h2 : δGrp m g = 2 * (((evalP g.1 : ℝ) * (evalD g.2 : ℝ)) / (((2 ^ m : ℕ) : ℝ) ^ (2 + ε))) := by
          dsimp only [δGrp]; ring
        linarith
      -- Helper: at any turn `k` where `2 * (play.B k).radius + 2 * δGrp m g < rGrp m g`,
      -- ANY two hitting pairs in `(m, g)` represent the SAME rational `p/q`!
      have huniq_hit : ∀ (k : ℕ), 2 * (play.B k).radius + 2 * δGrp m g < rGrp m g →
          ∀ pq' : ℤ × ℕ, hitGrp (play.B k) m g pq' → (p : ℝ) / (q : ℝ) = (pq'.1 : ℝ) / (pq'.2 : ℝ) := by
        intro k hgap pq' hpq'
        by_contra hne
        have hsep := (ridout_reduced_separation hp hpq'.2.1 hq hpq'.1 hcop hgevalP hpq'.2.2.2.2.2.1
          hgevalD hpq'.2.2.2.2.2.2.1 hne).2
        have hprod_lt : (q : ℝ) * (pq'.2 : ℝ) < 4 * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
          have hq'lt : (pq'.2 : ℝ) < 2 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hpq'.2.2.2.2.1
          nlinarith
        have hr_lt : rGrp m g < |(p : ℝ) / (q : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ)| := by
          refine lt_of_lt_of_le ?_ hsep
          dsimp only [rGrp]
          exact div_lt_div_of_pos_left (mul_pos (Nat.cast_pos.mpr (hevalP_pos g.1))
            (Nat.cast_pos.mpr (hevalD_pos g.2))) (mul_pos hqR (Nat.cast_pos.mpr hpq'.1)) hprod_lt
        obtain ⟨y, hyI, hyB⟩ := hpq'.2.2.2.2.2.2.2.2.2
        have hxB : x ∈ (play.B k).toSet := hx k
        have hxy : |x - y| ≤ 2 * (play.B k).radius := by
          rw [abs_le]; constructor <;> linarith [hxB.1, hxB.2, hyB.1, hyB.2]
        have hy_dist : |y - (pq'.1 : ℝ) / (pq'.2 : ℝ)| < δGrp m g := by
          rw [abs_lt]; constructor <;> linarith [hyI.1, hyI.2]
        have htri : |(p : ℝ) / (q : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ)| ≤
            |x - (p : ℝ) / (q : ℝ)| + |x - y| + |y - (pq'.1 : ℝ) / (pq'.2 : ℝ)| := by
          have h1 := abs_add_le ((p : ℝ) / (q : ℝ) - x) (x - (pq'.1 : ℝ) / (pq'.2 : ℝ))
          have h2 := abs_add_le (x - y) (y - (pq'.1 : ℝ) / (pq'.2 : ℝ))
          have hs1 : ((p : ℝ) / (q : ℝ) - x) + (x - (pq'.1 : ℝ) / (pq'.2 : ℝ)) =
              (p : ℝ) / (q : ℝ) - (pq'.1 : ℝ) / (pq'.2 : ℝ) := by ring
          have hs2 : (x - y) + (y - (pq'.1 : ℝ) / (pq'.2 : ℝ)) = x - (pq'.1 : ℝ) / (pq'.2 : ℝ) := by ring
          rw [hs1, abs_sub_comm ((p : ℝ) / (q : ℝ)) x] at h1; rw [hs2] at h2; linarith
        linarith
      -- Find the unique turn `k` assigned to `(m, g)` and contradict `hhit`:
      set jg : Fin (Fintype.card (GType m)) := Fintype.equivFin (GType m) g
      have hhit_at : ∀ k : ℕ, hitGrp (play.B k) m g (p, q) := fun k =>
        ⟨hq, hp, hcop, hm_lo, hm_hi, hgevalP, hgevalD, hgevalP ▸ hu_le, hgevalD ▸ hv_le,
          x, by rw [Set.mem_Ioo]; have := abs_lt.mp hlt_δ; constructor <;> linarith, hx k⟩
      by_cases hturn0 : 4 * (play.B 0).radius ≤ rGrp m g
      · have hδ_lt_ρ0 : δGrp m g < (play.B 0).radius := by
          rw [h0, hδGrp_eq]
          have hr_le : rGrp m g ≤ 2 * M₀ := by
            dsimp only [rGrp]; rw [div_le_iff₀ (by positivity)]
            have hprod : (evalP g.1 : ℝ) * (evalD g.2 : ℝ) ≤ (4 * M₀ * ((2 ^ m : ℕ) : ℝ)) * (2 * ((2 ^ m : ℕ) : ℝ)) :=
              mul_le_mul (hgevalP ▸ hu_le) (hgevalD ▸ hv_le) (by positivity) (by positivity)
            linarith
          have hsm := (hm₀_small m hm_ge).2
          have hM0_ne : M₀ ≠ 0 := by linarith
          calc 8 * rGrp m g * ((2 : ℝ) ^ (-ε)) ^ m ≤ 8 * (2 * M₀) * ((2 : ℝ) ^ (-ε)) ^ m :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 16 * M₀ * ((2 : ℝ) ^ (-ε)) ^ m := by ring
            _ < 16 * M₀ * (B₀.radius / (16 * M₀)) := mul_lt_mul_of_pos_left hsm (by positivity)
            _ = B₀.radius := by field_simp
        have hgap : 2 * (play.B 0).radius + 2 * δGrp m g < rGrp m g := by linarith
        have hnot0 : x ∉ optBallSet (strat 0 (fun i => play.B i.val) (Nat.pair m jg.val)) :=
          fun h => hhit ⟨0, Nat.pair m jg.val, h⟩
        have hcond0 : (4 * (play.B 0).radius ≤ rGrp m g) ∧ ∃ pq' : ℤ × ℕ, hitGrp (play.B 0) m g pq' :=
          ⟨hturn0, (p, q), hhit_at 0⟩
        change x ∉ optBallSet (ridoutMove 0 (fun i => play.B i.val) (Nat.unpair (Nat.pair m jg.val)).1 (Nat.unpair (Nat.pair m jg.val)).2) at hnot0
        rw [Nat.unpair_pair] at hnot0
        dsimp only [ridoutMove] at hnot0
        simp only [hm_ge, jg.isLt, ↓reduceDIte, Fin.val_zero, Fin.val_last] at hnot0
        have heqg : (Fintype.equivFin (GType m)).symm ⟨jg.val, jg.isLt⟩ = g := Equiv.symm_apply_apply _ g
        simp only [heqg] at hnot0
        simp only [hcond0, and_self, ↓reduceDIte, optBallSet, OpenBall1D.toSet] at hnot0
        have hsame := huniq_hit 0 hgap _ (Classical.choose_spec hcond0.2)
        rw [← hsame] at hnot0
        exact hnot0 (by rw [Set.mem_Ioo]; have := abs_lt.mp hlt_δ; constructor <;> linarith)
      · have hr_lt0 : rGrp m g < 4 * (play.B 0).radius := not_le.mp hturn0
        have hturn_ex : ∃ k : ℕ, (play.B k).radius ≤ rGrp m g / 4 := by
          obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp play.htend) (rGrp m g / 4) (by linarith [hrGrp_pos m g])
          have h := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (play.B k).hpos] at h
          exact ⟨k, h.le⟩
        set k := Nat.find hturn_ex
        have hk_le : (play.B k).radius ≤ rGrp m g / 4 := Nat.find_spec hturn_ex
        have hk_pos : 0 < k := by
          by_contra h0k; have hk0 : k = 0 := by omega
          rw [hk0] at hk_le; linarith
        set k' := k - 1
        have hk_eq : k = k' + 1 := by omega
        have hk_prev : rGrp m g / 4 < (play.B k').radius :=
          not_le.mp (Nat.find_min hturn_ex (by omega : k' < k))
        have hδ_lt_ρk : δGrp m g < (play.B (k' + 1)).radius := by
          have hrat := play.hratio k'
          have hr_lt : rGrp m g < 4 * R * (play.B (k' + 1)).radius := by
            have h1 : (play.B k').radius ≤ R * (play.B (k' + 1)).radius := by
              have := mul_le_mul_of_nonneg_left hrat hRpos.le
              rw [← mul_assoc, hRβ, one_mul] at this; exact this
            linarith
          have hsm := (hm₀_small m hm_ge).1
          rw [hδGrp_eq]
          calc 8 * rGrp m g * ((2 : ℝ) ^ (-ε)) ^ m < 8 * (4 * R * (play.B (k' + 1)).radius) * (1 / (32 * R)) :=
                mul_lt_mul (by linarith) hsm.le (by positivity)
                  (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (play.B (k' + 1)).hpos.le))
            _ = (play.B (k' + 1)).radius := by field_simp; ring
        have hgap : 2 * (play.B (k' + 1)).radius + 2 * δGrp m g < rGrp m g := by
          have h1 : (play.B (k' + 1)).radius ≤ rGrp m g / 4 := hk_eq ▸ hk_le
          linarith
        have hnotk : x ∉ optBallSet (strat (k' + 1) (fun i => play.B i.val) (Nat.pair m jg.val)) :=
          fun h => hhit ⟨k' + 1, Nat.pair m jg.val, h⟩
        have hcondk : (rGrp m g < 4 * (play.B 0).radius ∧ (play.B (k' + 1)).radius ≤ rGrp m g / 4 ∧
            rGrp m g / 4 < (play.B k').radius) ∧ ∃ pq' : ℤ × ℕ, hitGrp (play.B (k' + 1)) m g pq' :=
          ⟨⟨hr_lt0, hk_eq ▸ hk_le, hk_prev⟩, (p, q), hhit_at (k' + 1)⟩
        change x ∉ optBallSet (ridoutMove (k' + 1) (fun i => play.B i.val) (Nat.unpair (Nat.pair m jg.val)).1 (Nat.unpair (Nat.pair m jg.val)).2) at hnotk
        rw [Nat.unpair_pair] at hnotk
        dsimp only [ridoutMove] at hnotk
        simp only [hm_ge, jg.isLt, ↓reduceDIte, Fin.val_zero, Fin.val_last] at hnotk
        have heqg : (Fintype.equivFin (GType m)).symm ⟨jg.val, jg.isLt⟩ = g := Equiv.symm_apply_apply _ g
        simp only [heqg] at hnotk
        simp only [hcondk, and_self, ↓reduceDIte, optBallSet, OpenBall1D.toSet] at hnotk
        have hsame := huniq_hit (k' + 1) hgap _ (Classical.choose_spec hcondk.2)
        rw [← hsame] at hnotk
        exact hnotk (by rw [Set.mem_Ioo]; have := abs_lt.mp hlt_δ; constructor <;> linarith)

/-- **Full Two-Sided Ridout Sets Are `c`-Potential Winning (`neon_r4` Lemma 2.4):**
for every pair of finite prime sets `P, D`, every `ε > 0`, and every `c > 0`,
`RidoutSet P D ε` is `c`-potential winning. -/
theorem potentialWinning_ridout (P D : Finset ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    PotentialWinning c (RidoutSet P D ε) := by
  let S : ℕ → Set ℝ := fun i => if i = 0 then (Set.range ((↑) : ℚ → ℝ))ᶜ else RidoutReducedSet P D ε
  have hS : ∀ i : ℕ, PotentialWinning c (S i) := fun i => by
    dsimp only [S]; split_ifs
    · exact potentialWinning_irrational hc
    · exact potentialWinning_ridoutReduced P D hε hc
  refine (potentialWinning_iInter hc hS).mono ?_
  intro x hx
  rw [Set.mem_iInter] at hx
  exact ridout_of_reduced_and_irrational hε (by simpa [S] using hx 0) (by simpa [S] using hx 1)

/-! ### Section 4: Base-`b` Non-Dense Sets & Fixed-Word Strategy (`neon_r7` Lemma 1.1(2)) -/

/-- Open interval `I_{b, M} = (3/4 * b^{-M}, 9/4 * b^{-M}) ⊂ (0, 1)`. -/
def nonDenseWordSet (b M : ℕ) : Set ℝ :=
  {x : ℝ | ∀ n : ℕ, Int.fract ((b : ℝ) ^ n * x) ∉
    Set.Ioo ((3 / 4 : ℝ) * (b : ℝ) ^ (-(M : ℤ))) ((9 / 4 : ℝ) * (b : ℝ) ^ (-(M : ℤ)))}

/-- Base-`b` non-dense set `ND_b = ⋃_{M ≥ 2} U_{b, M}`. -/
def nonDenseBase (b : ℕ) : Set ℝ :=
  ⋃ (M : ℕ) (_ : 2 ≤ M), nonDenseWordSet b M

/-- Every `x ∈ nonDenseWordSet b M` (`b ≥ 2, M ≥ 2`) omits the finite word `0^{M-1} 1`
(`{b^n x} ∉ [b^{-M}, 2 b^{-M})`) at every index `n : ℕ`. -/
theorem nonDenseWordSet_omits_word {b M : ℕ} (hb : 2 ≤ b) (_hM : 2 ≤ M) {x : ℝ}
    (hx : x ∈ nonDenseWordSet b M) (n : ℕ) :
    ¬((b : ℝ) ^ (-(M : ℤ)) ≤ Int.fract ((b : ℝ) ^ n * x) ∧
      Int.fract ((b : ℝ) ^ n * x) < 2 * (b : ℝ) ^ (-(M : ℤ))) := by
  rintro ⟨hlo, hhi⟩
  have hbp : (0 : ℝ) < (b : ℝ) ^ (-(M : ℤ)) := zpow_pos (by exact_mod_cast (by omega : 0 < b)) _
  exact hx n ⟨by linarith, by linarith⟩

/-- **Exact Fixed-Word Potential Winning (`neon_r7` Lemma 1.1(2), Eq. (1.1)):**
on any initial ball `B₀` of radius `ρ₀`, Alice wins the `(c, β)`-potential game for the single
fixed-word set `nonDenseWordSet b M` whenever `b ≥ 2`, `M ≥ 2`, and
`(1 - b^{-c})^{-1} * max((3 R^2)^c, (3 R / (4 ρ₀))^c) ≤ b^{M c}` (`R = β⁻¹`). -/
theorem potentialWinningOn_nonDenseWordSet {b M : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    {c β : ℝ} (hc : 0 < c) (hβ0 : 0 < β) (hβ1 : β < 1 / 4) (B₀ : ClosedBall1D)
    (hbud : (1 - (b : ℝ) ^ (-c))⁻¹ * max ((3 * β⁻¹ ^ 2) ^ c) ((3 * β⁻¹ / (4 * B₀.radius)) ^ c) ≤
      (b : ℝ) ^ ((M : ℝ) * c)) :
    PotentialWinningOn c β B₀ (nonDenseWordSet b M) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  set R : ℝ := β⁻¹
  have hRpos : 0 < R := inv_pos.mpr hβ0
  have hRβ : R * β = 1 := inv_mul_cancel₀ hβ0.ne'
  set bM : ℝ := (b : ℝ) ^ (-(M : ℤ))
  have hbM_pos : 0 < bM := zpow_pos hbpos _
  have hbM_le : bM ≤ 1 / 4 := by
    dsimp only [bM]
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (pow_pos hbpos M) (by norm_num)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [show ((1 / 4 : ℝ))⁻¹ = (2 : ℝ) ^ 2 by norm_num]
    calc (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
      _ ≤ (b : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) hbR M
  have hbc_lt1 : (b : ℝ) ^ (-c) < 1 := by
    rw [← Real.rpow_zero (b : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  have hbc_pos : 0 < (b : ℝ) ^ (-c) := Real.rpow_pos_of_pos hbpos _
  have h1mbc : 0 < 1 - (b : ℝ) ^ (-c) := by linarith
  -- Open forbidden interval `J_{n, m} = ((m + 3/4 b^{-M})/b^n, (m + 9/4 b^{-M})/b^n)`:
  let Jnm : ℕ → ℤ → OpenBall1D := fun n m =>
    ⟨((m : ℝ) + (3 / 2 : ℝ) * bM) / (b : ℝ) ^ n, (3 / 4 : ℝ) * bM / (b : ℝ) ^ n,
      div_pos (mul_pos (by norm_num) hbM_pos) (pow_pos hbpos n)⟩
  have hJnm_iff : ∀ (n : ℕ) (x : ℝ),
      (Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ioo ((3 / 4 : ℝ) * bM) ((9 / 4 : ℝ) * bM)) ↔
      ∃ m : ℤ, x ∈ (Jnm n m).toSet := by
    intro n x
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hbpos n
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⌊(b : ℝ) ^ n * x⌋, ?_⟩
      simp only [Jnm, OpenBall1D.toSet, Set.mem_Ioo]
      unfold Int.fract at h1 h2
      constructor
      · rw [← sub_div, div_lt_iff₀ hbn]; linarith
      · rw [← add_div, lt_div_iff₀ hbn]; linarith
    · rintro ⟨m, h1, h2⟩
      simp only [Jnm] at h1 h2
      have hlo : (m : ℝ) + (3 / 4 : ℝ) * bM < (b : ℝ) ^ n * x := by
        rw [← sub_div, div_lt_iff₀ hbn] at h1; linarith
      have hhi : (b : ℝ) ^ n * x < (m : ℝ) + (9 / 4 : ℝ) * bM := by
        rw [← add_div, lt_div_iff₀ hbn] at h2; linarith
      have hfl : ⌊(b : ℝ) ^ n * x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      unfold Int.fract; rw [hfl]; exact ⟨by linarith, by linarith⟩
  -- Gap separation: if `2 * B.radius ≤ (1/2) * b^{-n}`, at most one `m : ℤ` has `Jnm n m` meeting `B`:
  have huniq_m : ∀ (n : ℕ) (B : ClosedBall1D), B.radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n →
      ∀ m₁ m₂ : ℤ, ((Jnm n m₁).toSet ∩ B.toSet).Nonempty →
        ((Jnm n m₂).toSet ∩ B.toSet).Nonempty → m₁ = m₂ := by
    intro n B hrad m₁ m₂ ⟨x₁, hx₁J, hx₁B⟩ ⟨x₂, hx₂J, hx₂B⟩
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hbpos n
    simp only [Jnm, OpenBall1D.toSet, Set.mem_Ioo] at hx₁J hx₂J
    have h1a : (m₁ : ℝ) + (3 / 4 : ℝ) * bM < (b : ℝ) ^ n * x₁ := by
      rw [← sub_div, div_lt_iff₀ hbn] at hx₁J; linarith
    have h1b : (b : ℝ) ^ n * x₁ < (m₁ : ℝ) + (9 / 4 : ℝ) * bM := by
      rw [← add_div, lt_div_iff₀ hbn] at hx₁J; linarith
    have h2a : (m₂ : ℝ) + (3 / 4 : ℝ) * bM < (b : ℝ) ^ n * x₂ := by
      rw [← sub_div, div_lt_iff₀ hbn] at hx₂J; linarith
    have h2b : (b : ℝ) ^ n * x₂ < (m₂ : ℝ) + (9 / 4 : ℝ) * bM := by
      rw [← add_div, lt_div_iff₀ hbn] at hx₂J; linarith
    have hdx : |(b : ℝ) ^ n * x₁ - (b : ℝ) ^ n * x₂| ≤ 1 / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hbn]
      have hx12 : |x₁ - x₂| ≤ 2 * B.radius := by rw [abs_le]; constructor <;> linarith [hx₁B.1, hx₁B.2, hx₂B.1, hx₂B.2]
      have hbr : (b : ℝ) ^ n * (2 * B.radius) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hrad hbn.le
        rw [mul_div_cancel₀ _ hbn.ne'] at this; linarith
      nlinarith
    have hdm : |(m₁ : ℝ) - (m₂ : ℝ)| < 1 := by
      rw [abs_le] at hdx
      rw [abs_lt]; constructor <;> linarith
    have hdmZ : |m₁ - m₂| < 1 := by exact_mod_cast hdm
    rw [abs_lt] at hdmZ
    omega
  -- Geometric series `∑' j, (b^{-c})^j = (1 - b^{-c})^{-1}`:
  have hgeom : HasSum (fun j : ℕ => ((b : ℝ) ^ (-c)) ^ j) (1 - (b : ℝ) ^ (-c))⁻¹ :=
    hasSum_geometric_of_lt_one hbc_pos.le hbc_lt1
  -- Alice's strategy:
  let strat : ∀ k : ℕ, (Fin (k + 1) → ClosedBall1D) → (ℕ → Option OpenBall1D) := fun k hist n =>
    let active : Prop :=
      match k with
      | 0 => 4 * (hist 0).radius ≤ 1 / (b : ℝ) ^ n
      | k' + 1 => 1 / (b : ℝ) ^ n < 4 * (hist 0).radius ∧
          (hist (Fin.last (k' + 1))).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n ∧
          (1 / 4 : ℝ) / (b : ℝ) ^ n < (hist ⟨k', by omega⟩).radius
    if h : active ∧ ∃ m : ℤ, ((Jnm n m).toSet ∩ (hist (Fin.last k)).toSet).Nonempty then
      some (Jnm n h.2.choose)
    else none
  have hbMc : bM ^ c = ((b : ℝ) ^ ((M : ℝ) * c))⁻¹ := by
    dsimp only [bM]
    rw [zpow_neg, zpow_natCast, Real.inv_rpow (pow_nonneg hbpos.le M), ← Real.rpow_natCast (b : ℝ) M,
      ← Real.rpow_mul hbpos.le]
  have hbn_pow_inv : ∀ t : ℕ, (((b : ℝ) ^ t) ^ c)⁻¹ = ((b : ℝ) ^ (-c)) ^ t := fun t => by
    rw [← Real.rpow_natCast (b : ℝ) t, ← Real.rpow_mul hbpos.le, ← Real.rpow_neg hbpos.le,
      ← Real.rpow_natCast ((b : ℝ) ^ (-c)) t, ← Real.rpow_mul hbpos.le]
    congr 1; ring
  refine ⟨strat, ?_, ?_⟩
  · -- Legality of `strat`:
    intro play h0 k
    cases k with
    | zero =>
        have hle_term : ∀ n : ℕ, optBallPow c (strat 0 (fun i => play.B i.val) n) ≤
            ((3 / 4 : ℝ) * bM) ^ c * ((b : ℝ) ^ (-c)) ^ n := by
          intro n
          dsimp only [strat]
          split_ifs with h
          · simp only [optBallPow, Jnm]
            rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, hbn_pow_inv n]
          · simp only [optBallPow]; positivity
        have hmaj : Summable (fun n : ℕ => ((3 / 4 : ℝ) * bM) ^ c * ((b : ℝ) ^ (-c)) ^ n) :=
          hgeom.summable.mul_left _
        have hsumm : Summable (fun n : ℕ => optBallPow c (strat 0 (fun i => play.B i.val) n)) :=
          Summable.of_nonneg_of_le (fun _ => optBallPow_nonneg c _) hle_term hmaj
        refine ⟨hsumm, ?_⟩
        refine (hsumm.tsum_le_tsum hle_term hmaj).trans ?_
        rw [tsum_mul_left, hgeom.tsum_eq, h0, Real.mul_rpow (by norm_num) hbM_pos.le, hbMc]
        have hbud0 : (1 - (b : ℝ) ^ (-c))⁻¹ * (3 * R / (4 * B₀.radius)) ^ c ≤ (b : ℝ) ^ ((M : ℝ) * c) :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr h1mbc.le)).trans hbud
        have hdiv : ((3 / 4 : ℝ) ^ c * ((b : ℝ) ^ ((M : ℝ) * c))⁻¹) * (1 - (b : ℝ) ^ (-c))⁻¹ ≤
            (β * B₀.radius) ^ c := by
          have hbMc_pos : 0 < (b : ℝ) ^ ((M : ℝ) * c) := Real.rpow_pos_of_pos hbpos _
          have heq1 : (3 * R / (4 * B₀.radius)) ^ c = (3 / 4 : ℝ) ^ c / (β * B₀.radius) ^ c := by
            rw [← Real.div_rpow (by norm_num) (mul_nonneg hβ0.le B₀.hpos.le)]
            congr 1
            have h1 : B₀.radius ≠ 0 := B₀.hpos.ne'
            have h2 : β ≠ 0 := hβ0.ne'
            calc 3 * R / (4 * B₀.radius) = (3 * R * β) / (4 * (β * B₀.radius)) := by field_simp
              _ = 3 / 4 / (β * B₀.radius) := by rw [mul_assoc, hRβ, mul_one]; ring
          rw [heq1] at hbud0
          have hβρ_pos : 0 < (β * B₀.radius) ^ c := Real.rpow_pos_of_pos (mul_pos hβ0 B₀.hpos) c
          rw [mul_div_assoc', div_le_iff₀ hβρ_pos] at hbud0
          rw [mul_comm, ← mul_assoc, mul_comm _ ((3 / 4 : ℝ) ^ c), mul_inv_le_iff₀ hbMc_pos]
          linarith
        exact hdiv
    | succ k' =>
        -- Find least `n₁` with `1 / b^{n₁} < 4 * R * ρ_{k'+1}`:
        have hzero : Tendsto (fun n : ℕ => 1 / (b : ℝ) ^ n) atTop (𝓝 0) := by
          have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
            ((div_lt_one hbpos).mpr (by linarith))
          refine h.congr (fun n => ?_); rw [one_div, inv_pow, one_div]
        obtain ⟨n_big, hn_big⟩ := (Metric.tendsto_atTop.mp hzero) (4 * R * (play.B (k' + 1)).radius)
          (mul_pos (by positivity) (play.B (k' + 1)).hpos)
        have hex : ∃ n : ℕ, 1 / (b : ℝ) ^ n < 4 * R * (play.B (k' + 1)).radius :=
          ⟨n_big, by have h := hn_big n_big le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h⟩
        set n₁ := Nat.find hex
        have hn₁_lt : 1 / (b : ℝ) ^ n₁ < 4 * R * (play.B (k' + 1)).radius := Nat.find_spec hex
        -- Every active `n` at turn `k' + 1` satisfies `n₁ ≤ n`!
        have hactive_ge : ∀ n : ℕ,
            (1 / (b : ℝ) ^ n < 4 * (play.B 0).radius ∧
             (play.B (k' + 1)).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n ∧
             (1 / 4 : ℝ) / (b : ℝ) ^ n < (play.B k').radius) → n₁ ≤ n := by
          intro n hact
          have hrat := play.hratio k'
          have hlt : 1 / (b : ℝ) ^ n < 4 * R * (play.B (k' + 1)).radius := by
            have h1 : (play.B k').radius ≤ R * (play.B (k' + 1)).radius := by
              have := mul_le_mul_of_nonneg_left hrat hRpos.le
              rw [← mul_assoc, hRβ, one_mul] at this; exact this
            have h2 : (1 / 4 : ℝ) / (b : ℝ) ^ n = (1 / 4 : ℝ) * (1 / (b : ℝ) ^ n) := by ring
            linarith [hact.2.2]
          exact Nat.find_min' hex hlt
        have hle_term : ∀ n : ℕ, optBallPow c (strat (k' + 1) (fun i => play.B i.val) n) ≤
            if n < n₁ then 0 else (3 * R * (play.B (k' + 1)).radius * bM) ^ c * ((b : ℝ) ^ (-c)) ^ (n - n₁) := by
          intro n
          dsimp only [strat]
          simp only [Fin.val_zero, Fin.val_last]
          by_cases hact : (1 / (b : ℝ) ^ n < 4 * (play.B 0).radius ∧
              (play.B (k' + 1)).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n ∧
              (1 / 4 : ℝ) / (b : ℝ) ^ n < (play.B k').radius) ∧
              ∃ m : ℤ, ((Jnm n m).toSet ∩ (play.B (k' + 1)).toSet).Nonempty
          · simp only [hact, and_self, ↓reduceDIte, optBallPow, Jnm]
            have hge : n₁ ≤ n := hactive_ge n hact.1
            have hnotlt : ¬(n < n₁) := not_lt.mpr hge
            simp only [hnotlt, ↓reduceIte]
            have hbn_eq : (b : ℝ) ^ n = (b : ℝ) ^ n₁ * (b : ℝ) ^ (n - n₁) := by
              rw [← pow_add, Nat.add_sub_cancel' hge]
            have hrad_le : (3 / 4 : ℝ) * bM / (b : ℝ) ^ n ≤
                (3 * R * (play.B (k' + 1)).radius * bM) / (b : ℝ) ^ (n - n₁) := by
              rw [hbn_eq, div_mul_eq_div_div, div_le_div_iff_of_pos_right (pow_pos hbpos _)]
              have h1 : (3 / 4 : ℝ) * bM / (b : ℝ) ^ n₁ = (3 / 4 : ℝ) * bM * (1 / (b : ℝ) ^ n₁) := by ring
              rw [h1]
              have h2 : (3 / 4 : ℝ) * bM * (1 / (b : ℝ) ^ n₁) ≤
                  (3 / 4 : ℝ) * bM * (4 * R * (play.B (k' + 1)).radius) :=
                mul_le_mul_of_nonneg_left hn₁_lt.le (by positivity)
              linarith
            calc ((3 / 4 : ℝ) * bM / (b : ℝ) ^ n) ^ c
                ≤ ((3 * R * (play.B (k' + 1)).radius * bM) / (b : ℝ) ^ (n - n₁)) ^ c :=
                  Real.rpow_le_rpow (by positivity) hrad_le hc.le
              _ = (3 * R * (play.B (k' + 1)).radius * bM) ^ c * ((b : ℝ) ^ (-c)) ^ (n - n₁) := by
                  rw [Real.div_rpow (mul_nonneg (mul_nonneg (by positivity) (play.B (k' + 1)).hpos.le) hbM_pos.le)
                    (by positivity), div_eq_mul_inv, hbn_pow_inv (n - n₁)]
          · simp only [hact, ↓reduceDIte, optBallPow]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (Real.rpow_nonneg
                (mul_nonneg (mul_nonneg (by positivity) (play.B (k' + 1)).hpos.le) hbM_pos.le) c) (by positivity)
        let fmaj : ℕ → ℝ := fun n =>
          if n < n₁ then 0 else (3 * R * (play.B (k' + 1)).radius * bM) ^ c * ((b : ℝ) ^ (-c)) ^ (n - n₁)
        have hmaj_summ : Summable fmaj := by
          rw [← summable_nat_add_iff n₁]
          have hsh : (fun j : ℕ => fmaj (j + n₁)) =
              fun j : ℕ => (3 * R * (play.B (k' + 1)).radius * bM) ^ c * ((b : ℝ) ^ (-c)) ^ j := by
            ext j; dsimp only [fmaj]
            simp only [show ¬(j + n₁ < n₁) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [hsh]; exact hgeom.summable.mul_left _
        have hsumm : Summable (fun n : ℕ => optBallPow c (strat (k' + 1) (fun i => play.B i.val) n)) :=
          Summable.of_nonneg_of_le (fun _ => optBallPow_nonneg c _) hle_term hmaj_summ
        refine ⟨hsumm, ?_⟩
        have hmaj_val : (∑' n : ℕ, fmaj n) =
            (3 * R * (play.B (k' + 1)).radius * bM) ^ c * (1 - (b : ℝ) ^ (-c))⁻¹ := by
          rw [← hmaj_summ.sum_add_tsum_nat_add n₁]
          have h0sum : ∑ n ∈ Finset.range n₁, fmaj n = 0 :=
            Finset.sum_eq_zero (fun n hn => by dsimp only [fmaj]; simp only [Finset.mem_range.mp hn, ↓reduceIte])
          rw [h0sum, zero_add]
          have hsh : (fun j : ℕ => fmaj (j + n₁)) =
              fun j : ℕ => (3 * R * (play.B (k' + 1)).radius * bM) ^ c * ((b : ℝ) ^ (-c)) ^ j := by
            ext j; dsimp only [fmaj]
            simp only [show ¬(j + n₁ < n₁) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [hsh, tsum_mul_left, hgeom.tsum_eq]
        refine (hsumm.tsum_le_tsum hle_term hmaj_summ).trans ?_
        rw [hmaj_val]
        have hbud1 : (1 - (b : ℝ) ^ (-c))⁻¹ * (3 * R ^ 2) ^ c ≤ (b : ℝ) ^ ((M : ℝ) * c) :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr h1mbc.le)).trans hbud
        have hfac : (3 * R * (play.B (k' + 1)).radius * bM) ^ c =
            (3 * R ^ 2) ^ c * ((b : ℝ) ^ ((M : ℝ) * c))⁻¹ * (β * (play.B (k' + 1)).radius) ^ c := by
          rw [← hbMc, ← Real.mul_rpow (by positivity) hbM_pos.le,
            ← Real.mul_rpow (by positivity) (mul_nonneg hβ0.le (play.B (k' + 1)).hpos.le)]
          congr 1
          calc 3 * R * (play.B (k' + 1)).radius * bM
              = 3 * R * (R * β) * (play.B (k' + 1)).radius * bM := by rw [hRβ, mul_one]
            _ = 3 * R ^ 2 * bM * (β * (play.B (k' + 1)).radius) := by ring
        rw [hfac]
        have hbMc_pos : 0 < (b : ℝ) ^ ((M : ℝ) * c) := Real.rpow_pos_of_pos hbpos _
        have hle1 : (3 * R ^ 2) ^ c * ((b : ℝ) ^ ((M : ℝ) * c))⁻¹ * (1 - (b : ℝ) ^ (-c))⁻¹ ≤ 1 := by
          rw [mul_right_comm, mul_inv_le_iff₀ hbMc_pos, one_mul, mul_comm]; exact hbud1
        calc (3 * R ^ 2) ^ c * ((b : ℝ) ^ ((M : ℝ) * c))⁻¹ * (β * (play.B (k' + 1)).radius) ^ c *
              (1 - (b : ℝ) ^ (-c))⁻¹
            = ((3 * R ^ 2) ^ c * ((b : ℝ) ^ ((M : ℝ) * c))⁻¹ * (1 - (b : ℝ) ^ (-c))⁻¹) *
                (β * (play.B (k' + 1)).radius) ^ c := by ring
          _ ≤ 1 * (β * (play.B (k' + 1)).radius) ^ c :=
              mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (mul_nonneg hβ0.le (play.B (k' + 1)).hpos.le) c)
          _ = (β * (play.B (k' + 1)).radius) ^ c := one_mul _
  · -- Winning condition:
    intro play h0 x hx
    by_cases hhit : ∃ k n : ℕ, x ∈ optBallSet (strat k (fun i => play.B i.val) n)
    · exact Or.inr hhit
    · left
      intro n hmem
      obtain ⟨m, hxm⟩ := (hJnm_iff n x).mp hmem
      by_cases hturn0 : 4 * (play.B 0).radius ≤ 1 / (b : ℝ) ^ n
      · have hnot0 : x ∉ optBallSet (strat 0 (fun i => play.B i.val) n) := fun h => hhit ⟨0, n, h⟩
        have hcond0 : (4 * (play.B 0).radius ≤ 1 / (b : ℝ) ^ n) ∧
            ∃ m' : ℤ, ((Jnm n m').toSet ∩ (play.B 0).toSet).Nonempty := ⟨hturn0, m, x, hxm, hx 0⟩
        dsimp only [strat] at hnot0
        simp only [Fin.val_zero, Fin.val_last] at hnot0
        simp only [hcond0, and_self, ↓reduceDIte, optBallSet] at hnot0
        have hrad0 : (play.B 0).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n := by
          have : (1 / 4 : ℝ) / (b : ℝ) ^ n = (1 / 4 : ℝ) * (1 / (b : ℝ) ^ n) := by ring
          linarith
        have hm_eq := huniq_m n (play.B 0) hrad0 m hcond0.2.choose ⟨x, hxm, hx 0⟩
          (Classical.choose_spec hcond0.2)
        rw [← hm_eq] at hnot0
        exact hnot0 hxm
      · have hlt0 : 1 / (b : ℝ) ^ n < 4 * (play.B 0).radius := not_le.mp hturn0
        have hturn_ex : ∃ k : ℕ, (play.B k).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n := by
          obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp play.htend) ((1 / 4 : ℝ) / (b : ℝ) ^ n) (by positivity)
          have h := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (play.B k).hpos] at h
          exact ⟨k, h.le⟩
        set k := Nat.find hturn_ex
        have hk_le : (play.B k).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n := Nat.find_spec hturn_ex
        have hk_pos : 0 < k := by
          by_contra h0k; have hk0 : k = 0 := by omega
          rw [hk0] at hk_le
          have : (1 / 4 : ℝ) / (b : ℝ) ^ n = (1 / 4 : ℝ) * (1 / (b : ℝ) ^ n) := by ring
          linarith
        set k' := k - 1
        have hk_eq : k = k' + 1 := by omega
        have hk_prev : (1 / 4 : ℝ) / (b : ℝ) ^ n < (play.B k').radius :=
          not_le.mp (Nat.find_min hturn_ex (by omega : k' < k))
        have hnotk : x ∉ optBallSet (strat (k' + 1) (fun i => play.B i.val) n) :=
          fun h => hhit ⟨k' + 1, n, h⟩
        have hcondk : (1 / (b : ℝ) ^ n < 4 * (play.B 0).radius ∧
            (play.B (k' + 1)).radius ≤ (1 / 4 : ℝ) / (b : ℝ) ^ n ∧
            (1 / 4 : ℝ) / (b : ℝ) ^ n < (play.B k').radius) ∧
            ∃ m' : ℤ, ((Jnm n m').toSet ∩ (play.B (k' + 1)).toSet).Nonempty :=
          ⟨⟨hlt0, hk_eq ▸ hk_le, hk_prev⟩, m, x, hxm, hx (k' + 1)⟩
        dsimp only [strat] at hnotk
        simp only [Fin.val_zero, Fin.val_last] at hnotk
        simp only [hcondk, and_self, ↓reduceDIte, optBallSet] at hnotk
        have hm_eq := huniq_m n (play.B (k' + 1)) (hk_eq ▸ hk_le) m hcondk.2.choose
          ⟨x, hxm, hx (k' + 1)⟩ (Classical.choose_spec hcondk.2)
        rw [← hm_eq] at hnotk
        exact hnotk hxm

/-- **Every base-`b` non-dense set `ND_b` is `c`-potential winning (`neon_r7` Lemma 1.1(2)).** -/
theorem potentialWinning_nonDenseBase {b : ℕ} (hb : 2 ≤ b) {c : ℝ} (hc : 0 < c) :
    PotentialWinning c (nonDenseBase b) := by
  intro β hβ0 hβ1 B₀
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set rhs : ℝ := (1 - (b : ℝ) ^ (-c))⁻¹ * max ((3 * β⁻¹ ^ 2) ^ c) ((3 * β⁻¹ / (4 * B₀.radius)) ^ c)
  have htend : Tendsto (fun M : ℕ => ((b : ℝ) ^ c) ^ M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hbR hc)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) rhs)
  set M : ℕ := max M₀ 2
  have hbud : rhs ≤ (b : ℝ) ^ ((M : ℝ) * c) := by
    have h1 := hM₀ M (le_max_left _ _)
    rw [← Real.rpow_natCast ((b : ℝ) ^ c) M, ← Real.rpow_mul (by linarith), mul_comm c (M : ℝ)] at h1
    exact h1
  refine (potentialWinningOn_nonDenseWordSet hb (le_max_right M₀ 2) hc hβ0 hβ1 B₀ hbud).mono ?_
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨M, le_max_right M₀ 2, hx⟩

/-! ### Section 5: Simultaneous All-Base Dimension-1 Barrier & Uniform Omitted Words (`neon_r7` Thm 1.3) -/

/-- The simultaneous all-base non-dense, transcendental, badly approximable, full Two-Sided Ridout
barrier set `B_all` (`neon_r7` Thm 1.3(1)). -/
noncomputable def AllBaseBarrier : Set ℝ :=
  {x : ℝ | ¬IsAlgebraic ℚ x} ∩
  BadlyApprox ∩
  (⋂ (p : Finset ℕ × Finset ℕ × ℕ), RidoutSet p.1 p.2.1 (1 / ((p.2.2 : ℝ) + 1))) ∩
  (⋂ (b : ℕ), nonDenseBase (b + 2))

/-- `AllBaseBarrier` is `c`-potential winning for every `c > 0`. -/
theorem allBaseBarrier_potentialWinning {c : ℝ} (hc : 0 < c) :
    PotentialWinning c AllBaseBarrier := by
  let S : ℕ → Set ℝ := fun i =>
    match i with
    | 0 => {x : ℝ | ¬IsAlgebraic ℚ x}
    | 1 => BadlyApprox
    | 2 => ⋂ (p : Finset ℕ × Finset ℕ × ℕ), RidoutSet p.1 p.2.1 (1 / ((p.2.2 : ℝ) + 1))
    | _ => ⋂ (b : ℕ), nonDenseBase (b + 2)
  have hS : ∀ i : ℕ, PotentialWinning c (S i) := fun i => by
    match i with
    | 0 => exact potentialWinning_transcendental hc
    | 1 => exact potentialWinning_badlyApprox hc
    | 2 =>
        exact potentialWinning_iInter_countable hc
          (fun p => potentialWinning_ridout p.1 p.2.1 (by positivity) hc)
    | k + 3 =>
        exact potentialWinning_iInter hc (fun b => potentialWinning_nonDenseBase (by omega) hc)
  refine (potentialWinning_iInter hc hS).mono ?_
  intro x hx
  rw [Set.mem_iInter] at hx
  exact ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, hx 3⟩

/-- **Simultaneous All-Base Dimension-1 Barrier (`neon_r7` Thm 1.3(1)):**
for every nontrivial closed interval `[u, v] ⊂ ℝ`, `dimH (AllBaseBarrier ∩ [u, v]) = 1`. -/
theorem allBaseBarrier_dimH_eq_one {u v : ℝ} (huv : u < v) :
    dimH (AllBaseBarrier ∩ Set.Icc u v) = 1 :=
  potentialWinning_dimH_Icc_eq_one (c := 1 / 2) (by norm_num) (by norm_num)
    (allBaseBarrier_potentialWinning (by norm_num)) huv

/-- Every point `x ∈ AllBaseBarrier` simultaneously satisfies transcendence, `BadlyApprox`,
EVERY Two-Sided Ridout inequality (`ε > 0`), and non-dense base-`b` orbit for EVERY `b ≥ 2`. -/
theorem allBaseBarrier_mem_props {x : ℝ} (hx : x ∈ AllBaseBarrier) :
    ¬IsAlgebraic ℚ x ∧
    x ∈ BadlyApprox ∧
    (∀ (P D : Finset ℕ) (ε : ℝ), 0 < ε → x ∈ RidoutSet P D ε) ∧
    (∀ b : ℕ, 2 ≤ b → x ∈ nonDenseBase b) := by
  refine ⟨hx.1.1.1, hx.1.1.2, ?_, ?_⟩
  · intro P D ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hx_k := Set.mem_iInter.mp hx.1.2 (P, D, k)
    obtain ⟨Q₀, hQ₀⟩ := hx_k
    refine ⟨max Q₀ 1, fun p q hqQ hq hp => ?_⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpow : (q : ℝ) ^ (2 + (1 / ((k : ℝ) + 1))) ≤ (q : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    calc (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + ε)
        ≤ (smoothPart P p.natAbs : ℝ) * (smoothPart D q : ℝ) / (q : ℝ) ^ (2 + (1 / ((k : ℝ) + 1))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ < |x - (p : ℝ) / (q : ℝ)| := hQ₀ p q ((le_max_left Q₀ 1).trans hqQ) hq hp
  · intro b hb
    have hb2 := Set.mem_iInter.mp hx.2 (b - 2)
    rwa [Nat.sub_add_cancel hb] at hb2

/-- Explicit deterministic omitted-word length sequence `M_b` (`neon_r7` Thm 1.3(2), Eq. (1.3)). -/
noncomputable def uniformWordLen (m b : ℕ) : ℕ :=
  Nat.ceil ((Real.log 48 + (2 * (m : ℝ) + 8 * (b : ℝ)) * Real.log 2) / Real.log b)

/-- **Uniform All-Base Word-Length Budget (`neon_r7` Thm 1.3(2)):**
for every `m ≥ 12` and every `b ≥ 2`, `M_b = uniformWordLen m b` satisfies `2 ≤ M_b` and
verifies `neon_r7` Eq. (1.1) at `c = 1/2`, `β = 2^{-(m + 4b)}`, and `B₀ = [0, 1]` (`ρ₀ = 1/2`). -/
theorem uniform_allBase_wordLength_budget {m b : ℕ} (hm : 12 ≤ m) (hb : 2 ≤ b) :
    2 ≤ uniformWordLen m b ∧
    (1 - (b : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
      max ((3 * (((2 : ℝ) ^ (-(m + 4 * b : ℤ)))⁻¹) ^ 2) ^ (1 / 2 : ℝ))
          ((3 * ((2 : ℝ) ^ (-(m + 4 * b : ℤ)))⁻¹ / (4 * (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) ≤
      (b : ℝ) ^ ((uniformWordLen m b : ℝ) * (1 / 2 : ℝ)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set R : ℝ := ((2 : ℝ) ^ (-(m + 4 * b : ℤ)))⁻¹
  have hR_eq : R = (2 : ℝ) ^ (m + 4 * b) := by
    dsimp only [R]
    rw [zpow_neg, inv_inv, show (m + 4 * b : ℤ) = ((m + 4 * b : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hR_ge : (1 : ℝ) ≤ R := by rw [hR_eq]; exact one_le_pow₀ (by norm_num)
  -- First show `48 * R^2 ≤ b^{M_b}` via `exp` of the ceiling bound:
  have hceil_ge : (Real.log 48 + (2 * (m : ℝ) + 8 * (b : ℝ)) * Real.log 2) / Real.log (b : ℝ) ≤
      (uniformWordLen m b : ℝ) := Nat.le_ceil _
  have hlog_ineq : Real.log (48 * R ^ 2) ≤ (uniformWordLen m b : ℝ) * Real.log (b : ℝ) := by
    have h1 := (div_le_iff₀ hlogb).mp hceil_ge
    have hlog48R : Real.log (48 * R ^ 2) = Real.log 48 + (2 * (m : ℝ) + 8 * (b : ℝ)) * Real.log 2 := by
      rw [hR_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  have h48R2_le : 48 * R ^ 2 ≤ (b : ℝ) ^ (uniformWordLen m b : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (by positivity), mul_comm (uniformWordLen m b : ℝ) (Real.log (b : ℝ)),
      ← Real.rpow_def_of_pos hbpos] at hexp
    exact hexp
  -- Check `2 ≤ uniformWordLen m b`: since `b^2 < 48 * R^2` for all `b ≥ 2, m ≥ 12`!
  have hM2 : 2 ≤ uniformWordLen m b := by
    have hb2_lt : (b : ℝ) ^ 2 < 48 * R ^ 2 := by
      have hb_lt_pow : (b : ℝ) < (2 : ℝ) ^ (4 * b) := by
        have hnat : b < 2 ^ (4 * b) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hnat
      have hb_lt_R : (b : ℝ) < R := by
        rw [hR_eq]
        exact lt_of_lt_of_le hb_lt_pow (pow_le_pow_right₀ (by norm_num) (by omega))
      have hsq : (b : ℝ) ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hb_lt_R
      nlinarith
    have hlt_pow : (b : ℝ) ^ (2 : ℝ) < (b : ℝ) ^ (uniformWordLen m b : ℝ) := by
      rw [Real.rpow_two]; exact lt_of_lt_of_le hb2_lt h48R2_le
    have hlt_exp : (2 : ℝ) < (uniformWordLen m b : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by linarith : (1 : ℝ) < (b : ℝ))).mp hlt_pow
    exact le_of_lt (by exact_mod_cast hlt_exp)
  refine ⟨hM2, ?_⟩
  -- Bound `(1 - b^{-1/2})^{-1} ≤ 4` and `max((3 R^2)^{1/2}, (3 R / 2)^{1/2}) = (3 R^2)^{1/2}`:
  have hmax_eq : max ((3 * R ^ 2) ^ (1 / 2 : ℝ)) ((3 * R / (4 * (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) =
      (3 * R ^ 2) ^ (1 / 2 : ℝ) := by
    apply max_eq_left
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    nlinarith
  rw [hmax_eq]
  have hinv_le4 : (1 - (b : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
    have hb_ge2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≥ (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg hbpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_rpow (by norm_num) hbR (by norm_num))
    have h2_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
      have hsq : ((3 / 4 : ℝ)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    have h1m : (1 / 4 : ℝ) ≤ 1 - (b : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h48_sqrt : 4 * (3 * R ^ 2) ^ (1 / 2 : ℝ) = (48 * R ^ 2) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  calc (1 - (b : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (3 * R ^ 2) ^ (1 / 2 : ℝ)
      ≤ 4 * (3 * R ^ 2) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hinv_le4 (by positivity)
    _ = (48 * R ^ 2) ^ (1 / 2 : ℝ) := h48_sqrt
    _ ≤ ((b : ℝ) ^ (uniformWordLen m b : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h48R2_le (by norm_num)
    _ = (b : ℝ) ^ ((uniformWordLen m b : ℝ) * (1 / 2 : ℝ)) :=
        (Real.rpow_mul hbpos.le _ _).symm

/-- Subset of `AllBaseBarrier` whose points all omit the single deterministic word
`0^{M_b - 1} 1` (`M_b = uniformWordLen m b`) simultaneously in every base `b ≥ 2`. -/
noncomputable def AllBaseUniformBarrier (m : ℕ) : Set ℝ :=
  {x : ℝ | ¬IsAlgebraic ℚ x} ∩
  BadlyApprox ∩
  (⋂ (p : Finset ℕ × Finset ℕ × ℕ), RidoutSet p.1 p.2.1 (1 / ((p.2.2 : ℝ) + 1))) ∩
  (⋂ (b : ℕ), nonDenseWordSet (b + 2) (uniformWordLen m (b + 2)))

/-- **Uniform Deterministic All-Base Omitted-Word Barrier (`neon_r7` Thm 1.3(2)):**
for every `m ≥ 12`, `ENNReal.ofReal (1 - 1 / m) ≤ dimH (AllBaseUniformBarrier m ∩ [0, 1])`. -/
theorem allBaseUniformBarrier_dimH_ge {m : ℕ} (hm : 12 ≤ m) :
    ENNReal.ofReal (1 - 1 / (m : ℝ)) ≤ dimH (AllBaseUniformBarrier m ∩ Set.Icc 0 1) := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  set B₀ : ClosedBall1D := ballOfIcc h01
  have hB₀_rad : B₀.radius = 1 / 2 := by dsimp only [B₀, ballOfIcc]; norm_num
  set β : ℝ := 1 / ((2 ^ m : ℕ) : ℝ)
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 / 4 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h8 : 8 ≤ 2 ^ m := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (8 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h8
    linarith
  -- Check `2 * (2^m)^{1/2} + 24 ≤ (1/4) * 2^m` for `m ≥ 12`:
  have hBcond : 2 * ((2 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ) + 24 ≤ (1 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    have h2m_ge : (4096 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have : 4096 ≤ 2 ^ m := (by norm_num : 4096 = 2 ^ 12) ▸ Nat.pow_le_pow_right (by norm_num) hm
      exact_mod_cast this
    have hsqrt_le : ((2 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) / 64 := by
      have hsq : (((2 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (((2 ^ m : ℕ) : ℝ) / 64) ^ 2 := by
        rw [← Real.rpow_natCast (((2 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
        push_cast at h2m_ge
        nlinarith
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)) (1 / 2 : ℝ)]
    linarith
  -- Enumerate the countable intersection for `potentialWinningOn_iInter` at `c = 1/2`, `β = 2^{-m}`:
  -- Note `2^{-(j+1)/(1/2)} * 2^{-m} = 2^{-(m + 2(j+1))}`!
  -- Assign index `j = 2 * b + 3` (`j + 1 = 2 * (b + 2)`, so `2(j+1) = 4*(b+2)`!) to `nonDenseWordSet (b + 2) (uniformWordLen m (b + 2))`!
  -- Assign `j = 0, 1, 2` to Transcendental, BadlyApprox, and Ridout!
  let S : ℕ → Set ℝ := fun j =>
    match j with
    | 0 => {x : ℝ | ¬IsAlgebraic ℚ x}
    | 1 => BadlyApprox
    | 2 => ⋂ (p : Finset ℕ × Finset ℕ × ℕ), RidoutSet p.1 p.2.1 (1 / ((p.2.2 : ℝ) + 1))
    | j' + 3 =>
        if j' % 2 = 0 then nonDenseWordSet (j' / 2 + 2) (uniformWordLen m (j' / 2 + 2))
        else Set.univ
  have hβj_lt : ∀ j : ℕ, 0 < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) * β ∧
      (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) * β < 1 / 4 := fun j => by
    have hp0 : (0 : ℝ) < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hp1 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
    exact ⟨mul_pos hp0 hβ0, by nlinarith⟩
  have hwin2 : PotentialWinning (1 / 2 : ℝ)
      (⋂ (p : Finset ℕ × Finset ℕ × ℕ), RidoutSet p.1 p.2.1 (1 / ((p.2.2 : ℝ) + 1))) :=
    potentialWinning_iInter_countable (by norm_num)
      (fun p => potentialWinning_ridout p.1 p.2.1 (by positivity) (by norm_num))
  have hS_win : ∀ j : ℕ, PotentialWinningOn (1 / 2 : ℝ)
      ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) * β) B₀ (S j) := by
    intro j
    have ⟨hb0, hb1⟩ := hβj_lt j
    match j with
    | 0 => exact potentialWinning_transcendental (by norm_num) _ hb0 hb1 B₀
    | 1 => exact potentialWinning_badlyApprox (by norm_num) _ hb0 hb1 B₀
    | 2 => exact hwin2 _ hb0 hb1 B₀
    | j' + 3 =>
        dsimp only [S]
        split_ifs with hev
        · set b := j' / 2 + 2
          have hb_ge2 : 2 ≤ b := by omega
          have hβ_eq : (2 : ℝ) ^ (-(((j' + 3) + 1 : ℕ) : ℝ) / (1 / 2 : ℝ)) * β =
              (2 : ℝ) ^ (-(m + 4 * b : ℤ)) := by
            have h4b : 2 * (j' + 3 + 1) = 4 * b := by dsimp only [b]; omega
            dsimp only [β]
            rw [div_eq_mul_inv, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, one_div,
              show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) by rw [Real.rpow_natCast]; push_cast; rfl,
              ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_intCast]
            congr 1
            have h4bR : (2 : ℝ) * (((j' + 3 + 1 : ℕ) : ℝ)) = 4 * (b : ℝ) := by exact_mod_cast h4b
            push_cast at h4bR ⊢; linarith
          rw [hβ_eq]
          have ⟨hM2, hbud⟩ := uniform_allBase_wordLength_budget hm hb_ge2
          exact potentialWinningOn_nonDenseWordSet hb_ge2 hM2 (by norm_num)
            (hβ_eq ▸ hb0) (hβ_eq ▸ hb1) B₀ (by simpa [hB₀_rad] using hbud)
        · exact (potentialWinning_transcendental (by norm_num) _ hb0 hb1 B₀).mono (Set.subset_univ _)
  have hwin_all : PotentialWinningOn (1 / 2 : ℝ) β B₀ (AllBaseUniformBarrier m) := by
    refine (potentialWinningOn_iInter (by norm_num) hβ0 hS_win).mono ?_
    intro x hx
    rw [Set.mem_iInter] at hx
    refine ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, ?_⟩
    rw [Set.mem_iInter]
    intro b
    have h2b := hx (2 * b + 3)
    dsimp only [S] at h2b
    simp only [show (2 * b) % 2 = 0 by omega, ↓reduceIte, show (2 * b) / 2 = b by omega] at h2b
    exact h2b
  exact potentialWinningOn_dimH_Icc_ge h01 (by norm_num) (by norm_num) (by omega) hBcond hwin_all

/-- Every `x ∈ AllBaseUniformBarrier m` (`m ≥ 12`) is transcendental, in `BadlyApprox`,
satisfies every Two-Sided Ridout inequality, and omits the deterministic word `0^{M_b - 1} 1`
in **every** integer base `b ≥ 2` simultaneously. -/
theorem allBaseUniformBarrier_omits_all_words {m : ℕ} (hm : 12 ≤ m) {x : ℝ}
    (hx : x ∈ AllBaseUniformBarrier m) :
    ¬IsAlgebraic ℚ x ∧
    x ∈ BadlyApprox ∧
    (∀ (P D : Finset ℕ) (ε : ℝ), 0 < ε → x ∈ RidoutSet P D ε) ∧
    (∀ b : ℕ, 2 ≤ b → ∀ n : ℕ,
      ¬((b : ℝ) ^ (-(uniformWordLen m b : ℤ)) ≤ Int.fract ((b : ℝ) ^ n * x) ∧
        Int.fract ((b : ℝ) ^ n * x) < 2 * (b : ℝ) ^ (-(uniformWordLen m b : ℤ)))) := by
  have hx_base : x ∈ AllBaseBarrier := by
    refine ⟨hx.1, ?_⟩
    rw [Set.mem_iInter]
    intro b
    exact Set.mem_iUnion₂.mpr ⟨uniformWordLen m (b + 2),
      (uniform_allBase_wordLength_budget hm (by omega)).1, Set.mem_iInter.mp hx.2 b⟩
  have hprops := allBaseBarrier_mem_props hx_base
  refine ⟨hprops.1, hprops.2.1, hprops.2.2.1, ?_⟩
  intro b hb n
  have hmem := Set.mem_iInter.mp hx.2 (b - 2)
  rw [Nat.sub_add_cancel hb] at hmem
  exact nonDenseWordSet_omits_word hb (uniform_allBase_wordLength_budget hm hb).1 hmem n

end BBPBarriers
