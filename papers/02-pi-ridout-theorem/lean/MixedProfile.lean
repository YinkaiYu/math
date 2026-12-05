import Mathlib

/-! Counterexamples to a mixed-denominator bound admit a common local profile. -/
open Filter
open scoped Topology BigOperators
namespace PiNormality.Ridout

def primePart (S : Finset ℕ) (q : ℕ) : ℕ := ∏ l ∈ S, l ^ q.factorization l

theorem primePart_dvd (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) : primePart S q ∣ q := by
  classical
  let T := S ∪ q.primeFactors
  have h := Finset.prod_dvd_prod_of_subset S T (fun l => l ^ q.factorization l)
    (Finset.subset_union_left (s₂ := q.primeFactors))
  have he : (∏ l ∈ q.primeFactors, l ^ q.factorization l) =
      ∏ l ∈ T, l ^ q.factorization l := by
    apply Finset.prod_subset Finset.subset_union_right
    intro l _ hl
    have hz : q.factorization l = 0 := Finsupp.notMem_support_iff.mp hl
    simp [hz]
  rwa [← he, ← Nat.prod_primeFactors_pow_factorization hq] at h

private theorem part_log {S : Finset ℕ} (hS : ∀ l ∈ S, Nat.Prime l) (q : ℕ) :
    Real.log (primePart S q) = ∑ l ∈ S, (q.factorization l : ℝ) * Real.log l := by
  unfold primePart
  push_cast
  rw [Real.log_prod (fun l hl => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS l hl).ne_zero))]
  simp_rw [Real.log_pow]

/-- The profile controls arbitrarily large bad denominators at every requested
precision. We normalize by the exact ceiling weights of the interpolation matrix. -/
theorem counterexample_profile {x ε : ℝ} (hε : 0 < ε) (S : Finset ℕ)
    (hS : ∀ l ∈ S, Nat.Prime l)
    (bad : ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ,
      |x - (p:ℝ)/q| ≤ (primePart S q : ℝ) * (q:ℝ)^(-(2+ε))) :
    ∃ t : ℕ → ℝ, (∀ l ∈ S, 0 ≤ t l) ∧ (∑ l ∈ S, t l) ≤ 1 ∧
      ∀ δ > (0:ℝ), ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, 2 ≤ q ∧
        |x - (p:ℝ)/q| ≤ (q:ℝ)^(-(2+ε/2-∑ l ∈ S, t l)) ∧
        ∀ l ∈ S,
          max 0 (t l - δ) * (⌈Real.log q⌉₊ : ℝ) ≤ (q.factorization l : ℝ)*Real.log l ∧
          (q.factorization l : ℝ)*Real.log l ≤ (t l + δ) * (⌈Real.log q⌉₊ : ℝ) := by
  classical
  choose q hq p hp using fun n => bad (n+2)
  have htwo (n) : 2 ≤ q n := by have := hq n; omega
  have hpos (n) : 0 < (q n:ℝ) := by exact_mod_cast (by have := htwo n; omega : 0 < q n)
  have hlog (n) : 0 < Real.log (q n) := Real.log_pos (by exact_mod_cast (htwo n))
  let W (n : ℕ) : ℝ := ⌈Real.log (q n)⌉₊
  have hW (n) : Real.log (q n) ≤ W n := Nat.le_ceil _
  have hW0 (n) : 0 < W n := (hlog n).trans_le (hW n)
  let u (n l : ℕ) : ℝ := if l ∈ S then (q n |>.factorization l : ℝ) * Real.log l / W n else 0
  have hmass (n) : (∑ l ∈ S, u n l) * W n = Real.log (primePart S (q n)) := by
    rw [part_log hS, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    simp [u, hl, (hW0 n).ne']
  have hnn (n l) : 0 ≤ u n l := by
    dsimp [u]
    split_ifs with hl
    · exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hS l hl).one_le))) (hW0 n).le
    · rfl
  have hpart (n) : 0 < primePart S (q n) := Finset.prod_pos fun l hl => pow_pos (hS l hl).pos _
  have hsum (n) : (∑ l ∈ S, u n l) ≤ 1 := by
    apply (le_of_mul_le_mul_right ?_ (hW0 n))
    rw [hmass, one_mul]
    refine (Real.log_le_log (by exact_mod_cast hpart n) ?_).trans (hW n)
    exact_mod_cast Nat.le_of_dvd (by have := htwo n; omega) (primePart_dvd S (by have := htwo n; omega))
  have hbox (n) : u n ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 1) := by
    intro l _
    refine ⟨hnn n l, ?_⟩
    by_cases hl : l ∈ S
    · exact (Finset.single_le_sum (fun j _ => hnn n j) hl).trans (hsum n)
    · simp [u, hl]
  obtain ⟨t, ht, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun _ : ℕ => isCompact_Icc (a := (0:ℝ)) (b := 1))).tendsto_subseq hbox
  have hconv (l) : Tendsto (fun j => u (φ j) l) atTop (𝓝 (t l)) := tendsto_pi_nhds.mp hlim l
  have hSC := tendsto_finsetSum S (fun l _ => hconv l)
  let τ := ∑ l ∈ S, t l
  have ht0 (l : ℕ) : 0 ≤ t l := (ht l (Set.mem_univ _)).1
  have hτ : τ ≤ 1 := le_of_tendsto hSC (Eventually.of_forall fun j => hsum (φ j))
  refine ⟨t, fun l _ => ht0 l, hτ, ?_⟩
  intro δ hδ Q
  have hall : ∀ᶠ j in atTop, ∀ l ∈ S, dist (u (φ j) l) (t l) < δ :=
    (eventually_all_finset S).mpr (fun l _ => Metric.tendsto_nhds.mp (hconv l) δ hδ)
  have hslt : ∀ᶠ j in atTop, (∑ l ∈ S, u (φ j) l) < τ + ε/4 :=
    hSC.eventually_lt_const (by dsimp [τ]; linarith)
  have hqn : Tendsto (fun j => q (φ j)) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => j) (fun j => (hφ.id_le j).trans (Nat.le_trans (Nat.le_add_right _ _) (hq (φ j)))) tendsto_id
  have hLog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hqn)
  have hlarg : ∀ᶠ j in atTop, 4/ε ≤ Real.log (q (φ j)) := hLog.eventually_ge_atTop _
  obtain ⟨j, hj, hs, hL, hQ⟩ := (hall.and (hslt.and (hlarg.and (hqn.eventually_ge_atTop Q)))).exists
  let n := φ j
  have hs1 := hsum n
  have hs0 : 0 ≤ ∑ l ∈ S, u n l := Finset.sum_nonneg (fun l _ => hnn n l)
  have hw' : W n ≤ Real.log (q n) + 1 := (Nat.ceil_lt_add_one (hlog n).le).le
  have hL' : 4 ≤ Real.log (q n) * ε := (div_le_iff₀ hε).mp hL
  have hbd : Real.log (primePart S (q n)) ≤ Real.log (q n) * (τ+ε/2) := by
    rw [← hmass]
    calc
      _ ≤ (∑ l ∈ S, u n l) * (Real.log (q n) + 1) := by gcongr
      _ = (∑ l ∈ S, u n l) * Real.log (q n) + (∑ l ∈ S, u n l) := by ring
      _ ≤ (τ+ε/4) * Real.log (q n) + 1 := by gcongr
      _ ≤ _ := by nlinarith
  refine ⟨q n,hQ,p n,htwo n,(hp n).trans ?_,?_⟩
  · rw [Real.rpow_def_of_pos (hpos n), Real.rpow_def_of_pos (hpos n),
      ← Real.exp_log (by exact_mod_cast hpart n : 0 < (primePart S (q n):ℝ)), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [τ] at hbd
    linarith only [hbd]
  · intro l hl
    have hv := hj l hl
    rw [Real.dist_eq, abs_lt] at hv
    have hu : u n l * W n = (q n |>.factorization l : ℝ) * Real.log l := by
      simp [u, hl, (hW0 n).ne']
    rw [← hu]
    exact ⟨mul_le_mul_of_nonneg_right (max_le (hnn n l) (by dsimp [n]; linarith [hv.1])) (hW0 n).le,
      mul_le_mul_of_nonneg_right (by dsimp [n]; linarith [hv.2]) (hW0 n).le⟩

end PiNormality.Ridout
