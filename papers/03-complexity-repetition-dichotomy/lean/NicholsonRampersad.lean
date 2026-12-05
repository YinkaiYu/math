import Separation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open BigOperators
namespace ComplexityThreshold

/-!
# Quadratic Subword Complexity of the Nicholson–Rampersad Word

Formalizes Hall's ternary squarefree word (`hall`) with `complexity hall n ≤ 162 * n`,
the intermediate 5-letter ruler construction `nrY`, and its 18-uniform ternary coding `nrZ`,
proving `complexity nrZ k = Θ(k^2)` (`nr_complexity_quadratic`).
-/

section HallWord

def hallMorph : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 2]
  | 1 => [0, 2]
  | 2 => [1]

def hallIter : ℕ → List (Fin 3)
  | 0 => [0]
  | m + 1 => (hallIter m).flatMap hallMorph

def hallBlock : ℕ → Fin 3 → List (Fin 3)
  | 0, c => [c]
  | m + 1, c => (hallBlock m c).flatMap hallMorph

private def hallWt : Fin 3 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1

private def listWt (l : List (Fin 3)) : ℕ :=
  (l.map hallWt).sum

private theorem listWt_morph (c : Fin 3) : listWt (hallMorph c) = 2 * hallWt c := by
  fin_cases c <;> decide

private theorem listWt_append (l₁ l₂ : List (Fin 3)) :
    listWt (l₁ ++ l₂) = listWt l₁ + listWt l₂ := by
  simp [listWt, List.sum_append]

private theorem listWt_flatMap_morph (l : List (Fin 3)) :
    listWt (l.flatMap hallMorph) = 2 * listWt l := by
  induction l with
  | nil => simp [listWt]
  | cons a t ih =>
      rw [List.flatMap_cons, listWt_append, listWt_morph, ih]
      simp [listWt, mul_add]

private theorem listWt_bounds (l : List (Fin 3)) :
    l.length ≤ listWt l ∧ listWt l ≤ 3 * l.length := by
  induction l with
  | nil => simp [listWt]
  | cons a t ih =>
      simp only [listWt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have ha : 1 ≤ hallWt a ∧ hallWt a ≤ 3 := by fin_cases a <;> decide
      omega

theorem hallBlock_listWt (m : ℕ) (c : Fin 3) : listWt (hallBlock m c) = 2 ^ m * hallWt c := by
  induction m with
  | zero => simp [hallBlock, listWt]
  | succ m ih =>
      rw [hallBlock, listWt_flatMap_morph, ih, pow_succ]
      ring

theorem hallBlock_length_bounds (m : ℕ) (c : Fin 3) :
    2 ^ m ≤ 3 * (hallBlock m c).length ∧ (hallBlock m c).length ≤ 3 * 2 ^ m := by
  have hw := hallBlock_listWt m c
  have hb := listWt_bounds (hallBlock m c)
  have hc1 : 1 ≤ hallWt c := by fin_cases c <;> decide
  have hc3 : hallWt c ≤ 3 := by fin_cases c <;> decide
  have hlo : 2 ^ m * 1 ≤ 2 ^ m * hallWt c := Nat.mul_le_mul_left _ hc1
  have hhi : 2 ^ m * hallWt c ≤ 2 ^ m * 3 := Nat.mul_le_mul_left _ hc3
  omega

theorem hallIter_eq_block (m : ℕ) : hallIter m = hallBlock m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [hallIter, hallBlock, ih]

private theorem two_pow_ge_succ (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ']; omega

theorem hallIter_length_ge (m : ℕ) : m + 1 ≤ (hallIter m).length := by
  rw [hallIter_eq_block]
  have hw := hallBlock_listWt m 0
  have hb := listWt_bounds (hallBlock m 0)
  have hwt0 : hallWt 0 = 3 := rfl
  rw [hwt0] at hw
  have hpow := two_pow_ge_succ m
  omega

theorem hallIter_prefix_succ (m : ℕ) : ∃ suf, hallIter (m + 1) = hallIter m ++ suf := by
  induction m with
  | zero => exact ⟨[1, 2], rfl⟩
  | succ m ih =>
      rcases ih with ⟨suf, hs⟩
      refine ⟨suf.flatMap hallMorph, ?_⟩
      calc hallIter (m + 2)
          = (hallIter (m + 1)).flatMap hallMorph := rfl
        _ = (hallIter m ++ suf).flatMap hallMorph := by rw [hs]
        _ = (hallIter m).flatMap hallMorph ++ suf.flatMap hallMorph := List.flatMap_append
        _ = hallIter (m + 1) ++ suf.flatMap hallMorph := rfl

theorem hallIter_prefix_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∃ suf, hallIter m₂ = hallIter m₁ ++ suf := by
  induction m₂ with
  | zero =>
      obtain rfl : m₁ = 0 := by omega
      exact ⟨[], by simp⟩
  | succ m₂ ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ⟨[], by simp⟩
      · obtain ⟨s1, h1⟩ := ih (by omega)
        obtain ⟨s2, h2⟩ := hallIter_prefix_succ m₂
        exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩

/-- Hall's ternary squarefree word. -/
def hall (n : ℕ) : Fin 3 :=
  (hallIter n).getD n 0

theorem hall_eq_iter {m n : ℕ} (hn : n < (hallIter m).length) :
    hall n = (hallIter m).getD n 0 := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨suf, hs⟩ := hallIter_prefix_le hnm
    dsimp [hall]
    have hl : n < (hallIter n).length := hallIter_length_ge n
    rw [hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  · obtain ⟨suf, hs⟩ := hallIter_prefix_le hmn
    dsimp [hall]
    rw [hs, List.getD_eq_getElem?_getD, List.getElem?_append_left hn, ← List.getD_eq_getElem?_getD]

private theorem hallIter_flatMap_block (m k : ℕ) :
    hallIter (m + k) = (hallIter k).flatMap (hallBlock m) := by
  induction m with
  | zero => simp [hallBlock]
  | succ m ih =>
      rw [show m + 1 + k = (m + k) + 1 by omega, hallIter, ih, List.flatMap_assoc]
      rfl

/-- Every length-`n` factor of `hall` lies inside two adjacent level-`m` blocks `hallBlock m c₁ ++ hallBlock m c₂`. -/
private theorem hall_factor_in_two_blocks {m n : ℕ} (hn_pos : 1 ≤ n)
    (hm_len : ∀ c : Fin 3, n ≤ (hallBlock m c).length) (i : ℕ) :
    ∃ (c₁ c₂ : Fin 3) (off : ℕ), off < (hallBlock m c₁).length ∧
      (fun t : Fin n => hall (i + t)) =
        fun t : Fin n => (hallBlock m c₁ ++ hallBlock m c₂).getD (off + t) 0 := by
  let k := i + n
  have hk_len : i + n ≤ (hallIter (m + k)).length := by
    have := hallIter_length_ge (m + k)
    omega
  -- Unfold `(hallIter k).flatMap (hallBlock m)` inductively to find adjacent blocks `c₁, c₂`.
  have hex : ∀ (l : List (Fin 3)) (j : ℕ), j + n ≤ (l.flatMap (hallBlock m)).length →
      ∃ (c₁ c₂ : Fin 3) (off : ℕ), off < (hallBlock m c₁).length ∧
        ∀ t < n, (l.flatMap (hallBlock m)).getD (j + t) 0 =
          (hallBlock m c₁ ++ hallBlock m c₂).getD (off + t) 0 := by
    intro l
    induction l with
    | nil =>
        intro j hj
        simp at hj
        omega
    | cons a bs ih =>
        intro j hj
        rw [List.flatMap_cons] at hj ⊢
        by_cases hja : j < (hallBlock m a).length
        · cases bs with
          | nil =>
              simp only [List.flatMap_nil, List.append_nil] at hj ⊢
              refine ⟨a, 0, j, hja, fun t ht => ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
          | cons b bs' =>
              rw [List.flatMap_cons]
              by_cases hfit : j + n ≤ (hallBlock m a ++ hallBlock m b).length
              · refine ⟨a, b, j, hja, fun t ht => ?_⟩
                have hlt2 : j + t < (hallBlock m a ++ hallBlock m b).length := by omega
                rw [← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2,
                  ← List.getD_eq_getElem?_getD]
              · have hb_ge : n ≤ (hallBlock m b).length := hm_len b
                simp only [List.length_append] at hfit
                omega
        · rw [List.length_append] at hj
          obtain ⟨c₁, c₂, off, hoff, heq⟩ := ih (j - (hallBlock m a).length) (by omega)
          refine ⟨c₁, c₂, off, hoff, fun t ht => ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            ← List.getD_eq_getElem?_getD]
          rw [show j + t - (hallBlock m a).length = (j - (hallBlock m a).length) + t by omega]
          exact heq t ht
  have hk_len2 : i + n ≤ ((hallIter k).flatMap (hallBlock m)).length := by
    rw [← hallIter_flatMap_block m k]; exact hk_len
  obtain ⟨c₁, c₂, off, hoff, heq⟩ := hex (hallIter k) i hk_len2
  refine ⟨c₁, c₂, off, hoff, ?_⟩
  funext t
  have hlt : i + t.val < (hallIter (m + k)).length := by
    have := hallIter_length_ge (m + k)
    have ht := t.isLt
    dsimp [k] at *
    omega
  rw [hall_eq_iter hlt]
  have hres := heq t.val t.isLt
  have hflat : hallIter (m + k) = (hallIter k).flatMap (hallBlock m) := hallIter_flatMap_block m k
  rw [← hflat] at hres
  exact hres

theorem complexity_hall_upper (n : ℕ) (hn : 1 ≤ n) :
    complexity hall n ≤ 162 * n := by
  classical
  have hex_m : ∃ m : ℕ, 3 * n ≤ 2 ^ m := by
    refine ⟨3 * n, ?_⟩
    exact (Nat.lt_pow_self (by decide : 1 < 2)).le
  let m := Nat.find hex_m
  have hm_ge : 3 * n ≤ 2 ^ m := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hm_ge
    omega
  have hm_prev_not : ¬ (3 * n ≤ 2 ^ (m - 1)) := Nat.find_min hex_m (by omega)
  have hm_prev : 2 ^ (m - 1) < 3 * n := Nat.lt_of_not_le hm_prev_not
  have hm_lt : 2 ^ m < 6 * n := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    omega
  have hm_len : ∀ c : Fin 3, n ≤ (hallBlock m c).length := by
    intro c
    have := (hallBlock_length_bounds m c).1
    omega
  have hm_hi : ∀ c : Fin 3, (hallBlock m c).length < 18 * n := by
    intro c
    have := (hallBlock_length_bounds m c).2
    omega
  let T := Fin 3 × Fin 3 × Fin (18 * n)
  let decode : T → (Fin n → Fin 3) := fun ⟨c₁, c₂, off⟩ t =>
    (hallBlock m c₁ ++ hallBlock m c₂).getD (off.val + t.val) 0
  let R := Set.range (fun i : ℕ => fun t : Fin n => hall (i + t))
  have hmem : ∀ r : R, ∃ x : T, decode x = r.1 := by
    rintro ⟨_, i, rfl⟩
    obtain ⟨c₁, c₂, off, hoff, heq⟩ := hall_factor_in_two_blocks hn hm_len i
    refine ⟨⟨c₁, c₂, ⟨off, hoff.trans (hm_hi c₁)⟩⟩, ?_⟩
    exact heq.symm
  let enc : R → T := fun r => Classical.choose (hmem r)
  have henc_inj : Function.Injective enc := by
    intro r₁ r₂ heq
    have h1 : decode (enc r₁) = r₁.1 := Classical.choose_spec (hmem r₁)
    have h2 : decode (enc r₂) = r₂.1 := Classical.choose_spec (hmem r₂)
    apply Subtype.ext
    rw [← h1, ← h2, heq]
  have hcard : Nat.card R ≤ Nat.card T := Nat.card_le_card_of_injective enc henc_inj
  have hcardT : Nat.card T = 162 * n := by
    dsimp [T]
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcardT] at hcard
  exact hcard

end HallWord

section NicholsonRampersadWord

/-- 2-adic valuation of positive integers (`nu2 n = ν_2(n)` for `n ≥ 1`). -/
def nu2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then nu2 ((n + 1) / 2) + 1 else 0

theorem nu2_odd {k : ℕ} : nu2 (2 * k + 1) = 0 := by
  rw [show 2 * k + 1 = (2 * k) + 1 by omega, nu2]
  simp [show (2 * k + 1) % 2 = 1 by omega]

theorem nu2_two_mul {k : ℕ} (hk : 1 ≤ k) : nu2 (2 * k) = nu2 k + 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, nu2]
  have hev : (2 * k' + 1 + 1) % 2 = 0 := by omega
  have hdiv : (2 * k' + 1 + 1) / 2 = k' + 1 := by omega
  simp only [hev, ↓reduceIte, hdiv]

theorem nu2_pow_two (m : ℕ) : nu2 (2 ^ m) = m := by
  induction m with
  | zero => rw [pow_zero]; exact nu2_odd (k := 0)
  | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ', nu2_two_mul hp, ih]

theorem nu2_mul_pow_ge (c m : ℕ) (hc : 1 ≤ c) : m ≤ nu2 (c * 2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hpos : 1 ≤ c * 2 ^ m := Nat.mul_pos hc (Nat.one_le_pow m 2 (by decide))
      rw [pow_succ', show c * (2 * 2 ^ m) = 2 * (c * 2 ^ m) by ring, nu2_two_mul hpos]
      omega

theorem nu2_lt_of_lt_pow {m r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m) : nu2 r < m := by
  induction m generalizing r with
  | zero => simp at hr2; omega
  | succ m ih =>
      by_cases hodd : r % 2 = 1
      · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
        rw [nu2_odd]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hk2 : k < 2 ^ m := by rw [pow_succ'] at hr2; omega
        rw [nu2_two_mul hk1]
        have := ih hk1 hk2
        omega

theorem nu2_add_mul_pow {m q r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m) :
    nu2 (q * 2 ^ m + r) = nu2 r := by
  induction m generalizing r with
  | zero => simp at hr2; omega
  | succ m ih =>
      by_cases hodd : r % 2 = 1
      · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
        rw [nu2_odd, pow_succ', show q * (2 * 2 ^ m) + (2 * k + 1) = 2 * (q * 2 ^ m + k) + 1 by ring, nu2_odd]
      · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hk2 : k < 2 ^ m := by rw [pow_succ'] at hr2; omega
        rw [nu2_two_mul hk1, pow_succ', show q * (2 * 2 ^ m) + 2 * k = 2 * (q * 2 ^ m + k) by ring,
            nu2_two_mul (by omega : 1 ≤ q * 2 ^ m + k)]
        congr 1
        exact ih hk1 hk2

/-- Block `θ(i) = d W_i e W_i` over alphabet `{0, 1, 2, d=3, e=4}`. -/
def nrBlock (i : ℕ) : List (Fin 5) :=
  [3] ++ (List.range i).map (fun r => (hall r).castAdd 2) ++
  [4] ++ (List.range i).map (fun r => (hall r).castAdd 2)

theorem nrBlock_length (i : ℕ) : (nrBlock i).length = 2 * i + 2 := by
  simp [nrBlock]; omega

theorem nrBlock_elem_zero (i : ℕ) : (nrBlock i).getD 0 0 = 3 := by
  simp [nrBlock]

theorem nrBlock_elem_mid (i : ℕ) : (nrBlock i).getD (i + 1) 0 = 4 := by
  dsimp [nrBlock]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.singleton_append,
    List.getElem?_cons_succ, List.getElem?_append_right (by simp),
    List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero]
  rfl

theorem nrBlock_lt_three_left {i j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ i) :
    ((nrBlock i).getD j 0).val < 3 := by
  dsimp [nrBlock]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.singleton_append]
  cases j with
  | zero => omega
  | succ j' =>
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range (by omega)]
      simp

theorem nrBlock_lt_three_right {i j : ℕ} (hj1 : i + 2 ≤ j) (hj2 : j < 2 * i + 2) :
    ((nrBlock i).getD j 0).val < 3 := by
  dsimp [nrBlock]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.singleton_append]
  cases j with
  | zero => omega
  | succ j' =>
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega),
        List.length_map, List.length_range,
        show j' - i = (j' - (i + 1)) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega)]
      simp

/-- Finite concatenation of `nrBlock (nu2 (r + 1))` for `r = 0 .. m - 1`. -/
def nrPref (m : ℕ) : List (Fin 5) :=
  (List.range m).flatMap (fun r => nrBlock (nu2 (r + 1)))

theorem nrPref_length_ge (m : ℕ) : 2 * m ≤ (nrPref m).length := by
  induction m with
  | zero => simp [nrPref]
  | succ m ih =>
      rw [nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        nrBlock_length]
      dsimp [nrPref] at ih
      omega

theorem nrPref_prefix {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∃ suf, nrPref m₂ = nrPref m₁ ++ suf := by
  induction m₂ with
  | zero =>
      obtain rfl : m₁ = 0 := by omega
      exact ⟨[], by simp⟩
  | succ m₂ ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ⟨[], by simp⟩
      · obtain ⟨s, hs⟩ := ih (by omega)
        refine ⟨s ++ nrBlock (nu2 (m₂ + 1)), ?_⟩
        calc nrPref (m₂ + 1)
            = nrPref m₂ ++ nrBlock (nu2 (m₂ + 1)) := by
                rw [nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
          _ = nrPref m₁ ++ (s ++ nrBlock (nu2 (m₂ + 1))) := by rw [hs, List.append_assoc]

/-- The intermediate 5-letter Nicholson–Rampersad word `y`. -/
def nrY (n : ℕ) : Fin 5 :=
  (nrPref (n + 1)).getD n 0

theorem nrY_eq_getD {m n : ℕ} (hn : n < (nrPref m).length) :
    nrY n = (nrPref m).getD n 0 := by
  rcases le_total (n + 1) m with hnm | hmn
  · obtain ⟨s, hs⟩ := nrPref_prefix hnm
    dsimp [nrY]
    have hl : n < (nrPref (n + 1)).length := by have := nrPref_length_ge (n + 1); omega
    rw [hs]
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]
  · obtain ⟨s, hs⟩ := nrPref_prefix hmn
    dsimp [nrY]
    rw [hs]
    conv_lhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hn, ← List.getD_eq_getElem?_getD]

/-- Comma-free injective 18-uniform morphism `σ : Fin 5 → Fin 18 → Fin 3`
(unique header `[0, 0, 0]` followed by a `{1, 2}` tag). -/
def sigmaNR (c : Fin 5) (t : Fin 18) : Fin 3 :=
  if t.val < 3 then 0
  else if t.val = 3 then 1
  else if t.val = 4 then if c.val = 0 then 1 else 2
  else if t.val = 5 then if c.val = 1 then 1 else 2
  else if t.val = 6 then if c.val = 2 then 1 else 2
  else if t.val = 7 then if c.val = 3 then 1 else 2
  else if t.val = 8 then if c.val = 4 then 1 else 2
  else 1

theorem sigmaNR_inj : Function.Injective sigmaNR := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    have h6 := congrFun h 6
    have h7 := congrFun h 7
    have h8 := congrFun h 8
    simp [sigmaNR] at h4 h5 h6 h7 h8)

/-- Nicholson–Rampersad's ternary word `nrZ = σ(nrY)`. -/
def nrZ (n : ℕ) : Fin 3 :=
  sigmaNR (nrY (n / 18)) ⟨n % 18, Nat.mod_lt n (by decide)⟩

theorem nrY_in_block {r u : ℕ} (hu : u < (nrBlock (nu2 (r + 1))).length) :
    nrY ((nrPref r).length + u) = (nrBlock (nu2 (r + 1))).getD u 0 := by
  have hcat : nrPref (r + 1) = nrPref r ++ nrBlock (nu2 (r + 1)) := by
    rw [nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
  have hlt : (nrPref r).length + u < (nrPref (r + 1)).length := by
    rw [hcat, List.length_append]; omega
  rw [nrY_eq_getD hlt, hcat, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Quadratic lower bound for `nrY`: `complexity nrY n ≥ (n / 12) ^ 2` for all `n ≥ 48`. -/
theorem nrY_complexity_lower {n : ℕ} (hn : 48 ≤ n) :
    (n / 12) ^ 2 ≤ complexity nrY n := by
  classical
  let I := Finset.Ico (n / 4 + 2) (n / 3)
  let L := Finset.range (n / 4 + 1)
  let P := I ×ˢ L
  let startPos (il : ℕ × ℕ) : ℕ :=
    (nrPref (2 ^ il.1 - 1)).length + (il.1 + 1 - il.2)
  let f : P → Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t)) := fun ⟨⟨i, l⟩, _⟩ =>
    ⟨fun t => nrY (startPos (i, l) + t.val), startPos (i, l), rfl⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨i₁, l₁⟩, h₁⟩ ⟨⟨i₂, l₂⟩, h₂⟩ heq
    have hval := congrArg Subtype.val heq
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h₁ h₂
    have hsp : ∀ i l : ℕ, n / 4 + 2 ≤ i → i < n / 3 → l < n / 4 + 1 →
        (∀ t < l, (nrY (startPos (i, l) + t)).val < 3) ∧
        nrY (startPos (i, l) + l) = 4 ∧
        (∀ t, l + 1 ≤ t → t ≤ l + i → (nrY (startPos (i, l) + t)).val < 3) ∧
        nrY (startPos (i, l) + (l + i + 1)) = 3 := by
      intro i l hi1 hi2 hl
      have hpow_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      have hnu : nu2 ((2 ^ i - 1) + 1) = i := by
        rw [show 2 ^ i - 1 + 1 = 2 ^ i by omega, nu2_pow_two]
      have hlen_b : (nrBlock (nu2 ((2 ^ i - 1) + 1))).length = 2 * i + 2 := by
        rw [hnu, nrBlock_length]
      have hcat_b : (nrPref (2 ^ i)).length = (nrPref (2 ^ i - 1)).length + (2 * i + 2) := by
        have hcat : nrPref (2 ^ i) = nrPref (2 ^ i - 1) ++ nrBlock (nu2 ((2 ^ i - 1) + 1)) := by
          have : 2 ^ i = (2 ^ i - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
        rw [hcat, List.length_append, hlen_b]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        have hu : i + 1 - l + t < (nrBlock (nu2 ((2 ^ i - 1) + 1))).length := by omega
        rw [show startPos (i, l) + t = (nrPref (2 ^ i - 1)).length + (i + 1 - l + t) by dsimp [startPos]; omega,
            nrY_in_block hu, hnu]
        exact nrBlock_lt_three_left (by omega) (by omega)
      · have hu : i + 1 < (nrBlock (nu2 ((2 ^ i - 1) + 1))).length := by omega
        rw [show startPos (i, l) + l = (nrPref (2 ^ i - 1)).length + (i + 1) by dsimp [startPos]; omega,
            nrY_in_block hu, hnu, nrBlock_elem_mid]
      · intro t ht1 ht2
        have hu : i + 1 - l + t < (nrBlock (nu2 ((2 ^ i - 1) + 1))).length := by omega
        rw [show startPos (i, l) + t = (nrPref (2 ^ i - 1)).length + (i + 1 - l + t) by dsimp [startPos]; omega,
            nrY_in_block hu, hnu]
        exact nrBlock_lt_three_right (by omega) (by omega)
      · have h0 : 0 < (nrBlock (nu2 (2 ^ i + 1))).length := by rw [nrBlock_length]; omega
        rw [show startPos (i, l) + (l + i + 1) = (nrPref (2 ^ i)).length + 0 by
            dsimp [startPos]; rw [hcat_b]; omega, nrY_in_block h0, nrBlock_elem_zero]
    have hs1 := hsp i₁ l₁ h₁.1.1 h₁.1.2 h₁.2
    have hs2 := hsp i₂ l₂ h₂.1.1 h₂.1.2 h₂.2
    have hl_eq : l₁ = l₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have he1 : l₁ < n := by omega
        have hc := congrFun hval ⟨l₁, he1⟩
        dsimp only [f] at hc
        rw [hs1.2.1] at hc
        have := hs2.1 l₁ hlt
        omega
      · have he2 : l₂ < n := by omega
        have hc := congrFun hval ⟨l₂, he2⟩
        dsimp only [f] at hc
        rw [hs2.2.1] at hc
        have := hs1.1 l₂ hlt
        omega
    subst hl_eq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have he1 : l₁ + i₁ + 1 < n := by omega
        have hc := congrFun hval ⟨l₁ + i₁ + 1, he1⟩
        dsimp only [f] at hc
        rw [hs1.2.2.2] at hc
        have := hs2.2.2.1 (l₁ + i₁ + 1) (by omega) (by omega)
        omega
      · have he2 : l₁ + i₂ + 1 < n := by omega
        have hc := congrFun hval ⟨l₁ + i₂ + 1, he2⟩
        dsimp only [f] at hc
        rw [hs2.2.2.2] at hc
        have := hs1.2.2.1 (l₁ + i₂ + 1) (by omega) (by omega)
        omega
    subst hi_eq
    rfl
  have hcard_P : Fintype.card P ≤ complexity nrY n := by
    have hfin : Finite (Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t))) := Subtype.finite
    simpa [complexity] using Nat.card_le_card_of_injective f hf_inj
  have hP_val : P.card = (n / 3 - (n / 4 + 2)) * (n / 4 + 1) := by
    dsimp [P, I, L]
    rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
  have hA : 12 * (n / 3 - (n / 4 + 2)) ≥ n - 32 := by omega
  have hB : 4 * (n / 4 + 1) ≥ n := by omega
  have hq : 12 * (n / 12) ≤ n := Nat.mul_div_le n 12
  have hcard_sq : (n / 12) ^ 2 ≤ P.card := by
    rw [hP_val]
    set A := n / 3 - (n / 4 + 2)
    set B := n / 4 + 1
    have h1 : 48 * (A * B) ≥ (n - 32) * n := by nlinarith
    have h2 : 3 * (n - 32) ≥ n := by omega
    have h3 : 144 * (A * B) ≥ n * n := by nlinarith
    have h4 : (12 * (n / 12)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hq 2
    have h5 : 144 * (n / 12) ^ 2 ≤ 144 * (A * B) := by linarith
    omega
  have hPF : P.card = Fintype.card P := (Fintype.card_coe P).symm
  omega

theorem nrPref_add_shift (q m k : ℕ) (hk : k < 2 ^ m) :
    nrPref (q * 2 ^ m + k) = nrPref (q * 2 ^ m) ++ nrPref k := by
  induction k with
  | zero => simp [nrPref]
  | succ k ih =>
      have hk_nu : nu2 (q * 2 ^ m + (k + 1)) = nu2 (k + 1) :=
        nu2_add_mul_pow (by omega) hk
      have h1 : nrPref (q * 2 ^ m + (k + 1)) = nrPref (q * 2 ^ m + k) ++ nrBlock (nu2 (q * 2 ^ m + (k + 1))) := by
        rw [show q * 2 ^ m + (k + 1) = (q * 2 ^ m + k) + 1 by omega, nrPref, List.range_succ,
            List.flatMap_append, List.flatMap_singleton]; rfl
      have h2 : nrPref (k + 1) = nrPref k ++ nrBlock (nu2 (k + 1)) := by
        rw [nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
      rw [h1, ih (by omega), hk_nu, h2, List.append_assoc]

/-- Fixed spacer word `S_m` of length `2^m - 1` blocks between high powers of `2`. -/
def nrSpacer (m : ℕ) : List (Fin 5) :=
  nrPref (2 ^ m - 1)

theorem nrSpacer_succ (m : ℕ) :
    nrSpacer (m + 1) = nrSpacer m ++ nrBlock m ++ nrSpacer m := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h1 : 2 ^ (m + 1) - 1 = 1 * 2 ^ m + (2 ^ m - 1) := by rw [pow_succ']; omega
  have h2 : 1 * 2 ^ m = (2 ^ m - 1) + 1 := by omega
  have h3 : nrPref (1 * 2 ^ m) = nrPref (2 ^ m - 1) ++ nrBlock (nu2 (2 ^ m)) := by
    rw [h2, nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp [show 2 ^ m - 1 + 1 = 2 ^ m by omega]; rfl
  dsimp [nrSpacer]
  rw [h1, nrPref_add_shift 1 m (2 ^ m - 1) (by omega), h3, nu2_pow_two]

theorem nrSpacer_length_bounds (m : ℕ) :
    2 * (2 ^ m - 1) ≤ (nrSpacer m).length ∧ (nrSpacer m).length ≤ 4 * 2 ^ m := by
  have hexact : (nrSpacer m).length + 2 * m + 4 = 4 * 2 ^ m := by
    induction m with
    | zero => simp [nrSpacer, nrPref]
    | succ m ih =>
        rw [nrSpacer_succ, List.length_append, List.length_append, nrBlock_length, pow_succ']
        omega
  have hge : 2 * (2 ^ m - 1) ≤ (nrSpacer m).length := by
    dsimp [nrSpacer]
    exact nrPref_length_ge (2 ^ m - 1)
  omega

/-- Every factor of length `n ≥ 2` in `nrY` hits at most one multiple-of-`2^m` block `q * 2^m`,
giving the quadratic upper bound `complexity nrY n ≤ 500 * n ^ 2`. -/
theorem nrY_complexity_upper {n : ℕ} (hn : 2 ≤ n) :
    complexity nrY n ≤ 500 * n ^ 2 := by
  classical
  have hex_m : ∃ m : ℕ, n ≤ 2 ^ m := ⟨n, (Nat.lt_pow_self (by decide : 1 < 2)).le⟩
  let m := Nat.find hex_m
  have hm_ge : n ≤ 2 ^ m := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, pow_zero] at hm_ge; omega
  have hm_prev : 2 ^ (m - 1) < n := Nat.lt_of_not_le (Nat.find_min hex_m (by omega))
  have hm_lt : 2 ^ m < 2 * n := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    omega
  have hsp_lo : n ≤ (nrSpacer m).length := by
    have := (nrSpacer_length_bounds m).1; omega
  have hsp_hi : (nrSpacer m).length < 8 * n := by
    have := (nrSpacer_length_bounds m).2; omega
  -- Helper: any starting index `p` lies in block `r` inside a cycle `[q*2^m - 1, (q+1)*2^m - 1)`.
  have hpos_in_window : ∀ p : ℕ, ∃ (i : ℕ) (off : ℕ), m ≤ i ∧
      (off < (nrSpacer m).length + (2 * i + 2)) ∧
      (fun t : Fin n => nrY (p + t.val)) =
        fun t : Fin n => (nrSpacer m ++ nrBlock i ++ nrSpacer m).getD (off + t.val) 0 := by
    intro p
    -- Pick least `K` with `p + n < (nrPref (K * 2 ^ m)).length` (`K ≥ 1`).
    have hex_K : ∃ K : ℕ, p + n < (nrPref (K * 2 ^ m)).length := by
      refine ⟨p + n + 1, ?_⟩
      have := nrPref_length_ge ((p + n + 1) * 2 ^ m)
      nlinarith
    let K := Nat.find hex_K
    have hK_lt : p + n < (nrPref (K * 2 ^ m)).length := Nat.find_spec hex_K
    have hK_pos : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, zero_mul] at hK_lt
      simp [nrPref] at hK_lt
    -- Split `nrPref ((K + 1) * 2 ^ m)` as `... ++ nrSpacer m ++ nrBlock i ++ nrSpacer m`:
    -- Even cleaner: split `nrPref (K * 2^m)` by the UNIQUE `q ∈ [1..K]` containing `p`!
    -- Specifically, find largest `q` with `(nrPref (q * 2^m - 1)).length ≤ p`:
    -- Notice at `q = 0`, `nrPref 0 = []` has length `0 ≤ p`, and `q = K` has `p + n < (nrPref (K * 2^m)).length`.
    -- Actually split `nrPref (K * 2^m + (2^m - 1))` around each `q * 2^m` (`q = 0..K`)!
    have hex_q : ∃ q : ℕ, (nrPref (q * 2 ^ m)).length ≤ p ∧ p < (nrPref ((q + 1) * 2 ^ m)).length := by
      let S := (Finset.range (K + 1)).filter (fun q => (nrPref (q * 2 ^ m)).length ≤ p)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [nrPref]⟩⟩
      let q := S.max' hSne
      have hqm : q ∈ S := Finset.max'_mem S hSne
      have hq_le : (nrPref (q * 2 ^ m)).length ≤ p := (Finset.mem_filter.mp hqm).2
      have hq_range : q < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hqm).1
      have hq1_gt : p < (nrPref ((q + 1) * 2 ^ m)).length := by
        by_contra hle
        have hqK : q + 1 ≤ K := by
          by_contra hgt
          have hq_eq : q = K := by omega
          rw [hq_eq] at hq_le; omega
        have hm1 : q + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.not_lt.mp hle⟩
        have := Finset.le_max' S (q + 1) hm1
        omega
      exact ⟨q, hq_le, hq1_gt⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := hex_q
    -- `nrPref ((q + 1) * 2^m) = nrPref (q * 2^m) ++ nrSpacer m ++ nrBlock i` where `i = nu2 ((q + 1) * 2^m) ≥ m`!
    -- And `nrPref ((q + 1) * 2^m + (2^m - 1)) = nrPref (q * 2^m) ++ nrSpacer m ++ nrBlock i ++ nrSpacer m`!
    let i := nu2 ((q + 1) * 2 ^ m)
    have hi_ge : m ≤ i := nu2_mul_pow_ge (q + 1) m (by omega)
    have hq_step : (q + 1) * 2 ^ m = q * 2 ^ m + (2 ^ m - 1) + 1 := by
      have hp1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.add_one_mul]; omega
    have hpref_split : nrPref ((q + 1) * 2 ^ m + (2 ^ m - 1)) =
        nrPref (q * 2 ^ m) ++ (nrSpacer m ++ nrBlock i ++ nrSpacer m) := by
      have hp1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : nrPref ((q + 1) * 2 ^ m) =
          nrPref (q * 2 ^ m) ++ nrSpacer m ++ nrBlock i := by
        rw [hq_step, nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        change nrPref (q * 2 ^ m + (2 ^ m - 1)) ++ nrBlock (nu2 (q * 2 ^ m + (2 ^ m - 1) + 1)) = _
        rw [nrPref_add_shift q m (2 ^ m - 1) (by omega), ← hq_step]
        rfl
      rw [nrPref_add_shift (q + 1) m (2 ^ m - 1) (by omega), h2]
      simp [List.append_assoc, nrSpacer]
    let off := p - (nrPref (q * 2 ^ m)).length
    have hoff_lt : off < (nrSpacer m).length + (2 * i + 2) := by
      have hp1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : (nrPref ((q + 1) * 2 ^ m)).length =
          (nrPref (q * 2 ^ m)).length + (nrSpacer m).length + (2 * i + 2) := by
        rw [hq_step, nrPref, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        change (nrPref (q * 2 ^ m + (2 ^ m - 1)) ++ nrBlock (nu2 (q * 2 ^ m + (2 ^ m - 1) + 1))).length = _
        rw [nrPref_add_shift q m (2 ^ m - 1) (by omega), List.length_append, List.length_append,
            ← hq_step, nrBlock_length]
        rfl
      omega
    refine ⟨i, off, hi_ge, hoff_lt, ?_⟩
    funext t
    have hlt_win : p + t.val < (nrPref ((q + 1) * 2 ^ m + (2 ^ m - 1))).length := by
      rw [hpref_split, List.length_append, List.length_append, List.length_append, nrBlock_length]
      have ht := t.isLt
      omega
    have hp_eq : p + t.val = (nrPref (q * 2 ^ m)).length + (off + t.val) := by omega
    rw [nrY_eq_getD hlt_win, hpref_split, hp_eq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD]
  -- Pointwise formula for `(nrSpacer m ++ nrBlock i ++ nrSpacer m).getD u 0`:
  have hwin_getD : ∀ i u : ℕ, u < (nrSpacer m).length + (2 * i + 2) + (nrSpacer m).length →
      (nrSpacer m ++ nrBlock i ++ nrSpacer m).getD u 0 =
        if u < (nrSpacer m).length then (nrSpacer m).getD u 0
        else if u = (nrSpacer m).length then 3
        else if u < (nrSpacer m).length + 1 + i then (hall (u - ((nrSpacer m).length + 1))).castAdd 2
        else if u = (nrSpacer m).length + 1 + i then 4
        else if u < (nrSpacer m).length + (2 * i + 2) then (hall (u - ((nrSpacer m).length + i + 2))).castAdd 2
        else (nrSpacer m).getD (u - ((nrSpacer m).length + (2 * i + 2))) 0 := by
    intro i u hu
    let sp := (nrSpacer m).length
    have hb_len : (nrBlock i).length = 2 * i + 2 := nrBlock_length i
    by_cases h1 : u < sp
    · rw [if_pos h1, List.getD_eq_getElem?_getD, List.append_assoc,
          List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]
    · rw [if_neg h1]
      by_cases h2 : u = sp
      · subst u
        rw [if_pos rfl, List.getD_eq_getElem?_getD, List.append_assoc,
            List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_append_left (by rw [hb_len]; omega), ← List.getD_eq_getElem?_getD, nrBlock_elem_zero]
      · rw [if_neg h2]
        have hu_ge : sp + 1 ≤ u := by omega
        by_cases h3 : u < sp + 1 + i
        · rw [if_pos h3, List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_right (by omega),
              List.getElem?_append_left (by rw [hb_len]; omega),
              ← List.getD_eq_getElem?_getD]
          dsimp [nrBlock]
          rw [List.append_assoc, List.getD_eq_getElem?_getD, List.singleton_append]
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u - sp ≠ 0)
          have hj'_eq : j' = u - (sp + 1) := by omega
          rw [hj', List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
              List.getElem?_map, List.getElem?_range (by omega)]
          simp [hj'_eq, sp]
        · rw [if_neg h3]
          by_cases h4 : u = sp + 1 + i
          · rw [if_pos h4, List.getD_eq_getElem?_getD, List.append_assoc,
                List.getElem?_append_right (by omega),
                List.getElem?_append_left (by rw [hb_len]; omega),
                ← List.getD_eq_getElem?_getD]
            rw [show u - sp = i + 1 by omega, nrBlock_elem_mid]
          · rw [if_neg h4]
            by_cases h5 : u < sp + (2 * i + 2)
            · rw [if_pos h5, List.getD_eq_getElem?_getD, List.append_assoc,
                  List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by rw [hb_len]; omega),
                  ← List.getD_eq_getElem?_getD]
              dsimp [nrBlock]
              rw [List.append_assoc, List.getD_eq_getElem?_getD, List.singleton_append]
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u - sp ≠ 0)
              have hj'_eq : j' - (i + 1) = u - (sp + i + 2) := by omega
              rw [hj', List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega),
                  List.length_map, List.length_range,
                  show j' - i = (j' - (i + 1)) + 1 by omega,
                  List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega)]
              simp [hj'_eq, sp]
            · rw [if_neg h5, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [List.length_append, hb_len]; omega),
                  List.length_append, hb_len, ← List.getD_eq_getElem?_getD]
  -- Define the 5-branch encoding type `T`.
  let RHall := ↥(Set.range (fun p : ℕ => fun t : Fin n => hall (p + t.val)))
  let T :=
    (Fin n × Fin (10 * n + 2)) ⊕
    Fin (8 * n + 1) ⊕
    RHall ⊕
    (Fin n × RHall) ⊕
    (Fin n × RHall)
  let decT : T → (Fin n → Fin 5)
    | .inl (i, off) => fun t => (nrSpacer m ++ nrBlock i.val ++ nrSpacer m).getD (off.val + t.val) 0
    | .inr (.inl off) => fun t =>
        let u := off.val + t.val
        if u < (nrSpacer m).length then (nrSpacer m).getD u 0
        else if u = (nrSpacer m).length then 3
        else (hall (u - ((nrSpacer m).length + 1))).castAdd 2
    | .inr (.inr (.inl h)) => fun t => (h.1 t).castAdd 2
    | .inr (.inr (.inr (.inl (d, h)))) => fun t =>
        if ht : t.val < d.val then (h.1 ⟨n - d.val + t.val, by omega⟩).castAdd 2
        else if t.val = d.val then 4
        else (hall (t.val - d.val - 1)).castAdd 2
    | .inr (.inr (.inr (.inr (d, h)))) => fun t =>
        if ht : t.val < d.val then (h.1 ⟨n - d.val + t.val, by omega⟩).castAdd 2
        else (nrSpacer m).getD (t.val - d.val) 0
  have hmem : ∀ r : Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t.val)), ∃ x : T, decT x = r.1 := by
    rintro ⟨_, p, rfl⟩
    obtain ⟨i, off, hi_ge, hoff_lt, hwin⟩ := hpos_in_window p
    by_cases hin : i < n
    · refine ⟨.inl (⟨i, hin⟩, ⟨off, by omega⟩), ?_⟩
      dsimp only; exact hwin.symm
    · have hi_ge_n : n ≤ i := Nat.not_lt.mp hin
      let sp := (nrSpacer m).length
      by_cases ha : off < sp + 1
      · refine ⟨.inr (.inl ⟨off, by omega⟩), ?_⟩
        dsimp only; rw [hwin]; funext t
        have ht := t.isLt
        rw [hwin_getD i (off + t.val) (by omega)]
        by_cases h1 : off + t.val < sp
        · simp [decT, sp, h1]
        · by_cases h2 : off + t.val = sp
          · simp [decT, sp, h1, h2]
          · have h3 : off + t.val < sp + 1 + i := by omega
            simp [decT, sp, h1, h2, h3]
      · by_cases hb : off + n ≤ sp + 1 + i
        · refine ⟨.inr (.inr (.inl ⟨fun t => hall ((off - (sp + 1)) + t.val), off - (sp + 1), rfl⟩)), ?_⟩
          dsimp only; rw [hwin]; funext t
          have ht := t.isLt
          rw [hwin_getD i (off + t.val) (by omega)]
          have h1 : ¬ (off + t.val < sp) := by omega
          have h2 : off + t.val ≠ sp := by omega
          have h3 : off + t.val < sp + 1 + i := by omega
          rw [if_neg h1, if_neg h2, if_pos h3]
          simp [decT, sp]; congr 2; dsimp [sp] at *; omega
        · by_cases hc : off ≤ sp + 1 + i
          · let d := sp + 1 + i - off
            have hd_lt : d < n := by omega
            refine ⟨.inr (.inr (.inr (.inl (⟨d, hd_lt⟩,
              ⟨fun s => hall ((i - n) + s.val), i - n, rfl⟩)))), ?_⟩
            dsimp only; rw [hwin]; funext t
            have ht := t.isLt
            rw [hwin_getD i (off + t.val) (by omega)]
            dsimp [decT]
            by_cases htd : t.val < d
            · have h1 : ¬ (off + t.val < sp) := by omega
              have h2 : off + t.val ≠ sp := by omega
              have h3 : off + t.val < sp + 1 + i := by omega
              rw [if_neg h1, if_neg h2, if_pos h3, if_pos htd]
              congr 2; dsimp [d, sp] at *; omega
            · rw [if_neg htd]
              by_cases heq : t.val = d
              · have h1 : ¬ (off + t.val < sp) := by omega
                have h2 : off + t.val ≠ sp := by omega
                have h3 : ¬ (off + t.val < sp + 1 + i) := by omega
                have h4 : off + t.val = sp + 1 + i := by omega
                rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos heq]
              · have h1 : ¬ (off + t.val < sp) := by omega
                have h2 : off + t.val ≠ sp := by omega
                have h3 : ¬ (off + t.val < sp + 1 + i) := by omega
                have h4 : off + t.val ≠ sp + 1 + i := by omega
                have h5 : off + t.val < sp + (2 * i + 2) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_neg heq]
                congr 2; dsimp [d, sp] at *; omega
          · by_cases hd : off + n ≤ sp + (2 * i + 2)
            · refine ⟨.inr (.inr (.inl ⟨fun t => hall ((off - (sp + i + 2)) + t.val), off - (sp + i + 2), rfl⟩)), ?_⟩
              dsimp only; rw [hwin]; funext t
              have ht := t.isLt
              rw [hwin_getD i (off + t.val) (by omega)]
              have h1 : ¬ (off + t.val < sp) := by omega
              have h2 : off + t.val ≠ sp := by omega
              have h3 : ¬ (off + t.val < sp + 1 + i) := by omega
              have h4 : off + t.val ≠ sp + 1 + i := by omega
              have h5 : off + t.val < sp + (2 * i + 2) := by omega
              rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
              simp [decT, sp]; congr 2; dsimp [sp] at *; omega
            · let d := sp + (2 * i + 2) - off
              have hd_lt : d < n := by omega
              refine ⟨.inr (.inr (.inr (.inr (⟨d, hd_lt⟩,
                ⟨fun s => hall ((i - n) + s.val), i - n, rfl⟩)))), ?_⟩
              dsimp only; rw [hwin]; funext t
              have ht := t.isLt
              rw [hwin_getD i (off + t.val) (by omega)]
              dsimp [decT]
              by_cases htd : t.val < d
              · have h1 : ¬ (off + t.val < sp) := by omega
                have h2 : off + t.val ≠ sp := by omega
                have h3 : ¬ (off + t.val < sp + 1 + i) := by omega
                have h4 : off + t.val ≠ sp + 1 + i := by omega
                have h5 : off + t.val < sp + (2 * i + 2) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_pos htd]
                congr 2; dsimp [d, sp] at *; omega
              · have h1 : ¬ (off + t.val < sp) := by omega
                have h2 : off + t.val ≠ sp := by omega
                have h3 : ¬ (off + t.val < sp + 1 + i) := by omega
                have h4 : off + t.val ≠ sp + 1 + i := by omega
                have h5 : ¬ (off + t.val < sp + (2 * i + 2)) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg htd]
                congr 1; omega
  let enc : Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t.val)) → T :=
    fun r => Classical.choose (hmem r)
  have henc_inj : Function.Injective enc := by
    intro r₁ r₂ heq
    have h1 := Classical.choose_spec (hmem r₁)
    have h2 := Classical.choose_spec (hmem r₂)
    exact Subtype.ext (h1.symm.trans ((congrArg decT heq).trans h2))
  haveI hfinR : Finite RHall := Subtype.finite
  haveI hfinProdR : Finite (Fin n × RHall) := inferInstance
  haveI hfinT : Finite T := inferInstance
  have hcard : complexity nrY n ≤ Nat.card T :=
    Nat.card_le_card_of_injective enc henc_inj
  have hRh : Nat.card RHall ≤ 162 * n := complexity_hall_upper n (by omega)
  have hcard1 : Nat.card (Fin n × Fin (10 * n + 2)) = n * (10 * n + 2) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  have hcard2 : Nat.card (Fin (8 * n + 1)) = 8 * n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard4 : Nat.card (Fin n × RHall) = n * Nat.card RHall := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum_card : Nat.card T =
      n * (10 * n + 2) + (8 * n + 1) + Nat.card RHall + n * Nat.card RHall + n * Nat.card RHall := by
    dsimp only [T]
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, hcard1, hcard2, hcard4]
    ring
  rw [hsum_card] at hcard
  have hle500 : n * (10 * n + 2) + (8 * n + 1) + Nat.card RHall + n * Nat.card RHall + n * Nat.card RHall ≤
      500 * n ^ 2 := by
    nlinarith
  exact hcard.trans hle500

/-- Lifting quadratic subword complexity `Θ(k^2)` from `nrY` to the 18-uniform ternary word `nrZ`. -/
theorem nr_complexity_quadratic :
    ∀ k ≥ 900, (k / 250) ^ 2 ≤ complexity nrZ k ∧ complexity nrZ k ≤ 100 * k ^ 2 := by
  intro k hk
  classical
  have hmono_Z : ∀ m : ℕ, complexity nrZ m ≤ complexity nrZ (m + 1) := by
    intro m
    let S1 := Set.range (fun i : ℕ => fun t : Fin (m + 1) => nrZ (i + t))
    let S0 := Set.range (fun i : ℕ => fun t : Fin m => nrZ (i + t))
    let proj : S1 → S0 := fun f =>
      ⟨fun t : Fin m => f.1 t.castSucc, by obtain ⟨i, hi⟩ := f.2; exact ⟨i, funext fun t => congrFun hi t.castSucc⟩⟩
    have hsurj : Function.Surjective proj := by
      rintro ⟨f, i, rfl⟩
      exact ⟨⟨fun t : Fin (m + 1) => nrZ (i + t), i, rfl⟩, Subtype.ext rfl⟩
    have : Finite S1 := Subtype.finite
    exact Nat.card_le_card_of_surjective proj hsurj
  have hmono_Z_le : ∀ a b : ℕ, a ≤ b → complexity nrZ a ≤ complexity nrZ b := by
    intro a b hab
    induction b with
    | zero =>
        obtain rfl : a = 0 := by omega
        exact le_rfl
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega)).trans (hmono_Z b)
  constructor
  · let n := k / 18
    have hn48 : 48 ≤ n := by dsimp [n]; omega
    have h18n : 18 * n ≤ k := Nat.mul_div_le k 18
    have hy_lo := nrY_complexity_lower hn48
    let liftY (u : Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t))) :
        Set.range (fun i : ℕ => fun t : Fin (18 * n) => nrZ (i + t)) :=
      ⟨fun t => sigmaNR (u.1 ⟨t.val / 18, Nat.div_lt_of_lt_mul (by linarith [t.isLt])⟩)
          ⟨t.val % 18, Nat.mod_lt _ (by decide)⟩, by
        obtain ⟨p, hp⟩ := u.2
        refine ⟨18 * p, funext fun t => ?_⟩
        have hval_eq : (fun s : Fin n => nrY (p + s.val)) = u.1 := hp
        have hidx : sigmaNR (u.1 ⟨t.val / 18, Nat.div_lt_of_lt_mul (by linarith [t.isLt])⟩)
            ⟨t.val % 18, Nat.mod_lt _ (by decide)⟩ =
            sigmaNR (nrY (p + t.val / 18)) ⟨t.val % 18, Nat.mod_lt _ (by decide)⟩ := by
          congr 1
          exact (congrFun hval_eq ⟨t.val / 18, Nat.div_lt_of_lt_mul (by linarith [t.isLt])⟩).symm
        dsimp [nrZ]
        rw [hidx]
        congr 1
        · exact congrArg nrY (by omega)
        · ext; dsimp; omega⟩
    have hlift_inj : Function.Injective liftY := by
      intro u₁ u₂ heq
      have hval := congrArg Subtype.val heq
      apply Subtype.ext
      funext s
      have he1 : ∀ t_rem : Fin 18,
          sigmaNR (u₁.1 s) t_rem = sigmaNR (u₂.1 s) t_rem := by
        intro t_rem
        have hidx : 18 * s.val + t_rem.val < 18 * n := by have := s.isLt; have := t_rem.isLt; omega
        have hc := congrFun hval ⟨18 * s.val + t_rem.val, hidx⟩
        dsimp [liftY] at hc
        simp only [show (18 * s.val + t_rem.val) / 18 = s.val by omega,
          show (18 * s.val + t_rem.val) % 18 = t_rem.val by omega] at hc
        exact hc
      exact sigmaNR_inj (funext he1)
    have hfinZ : Finite (Set.range (fun i : ℕ => fun t : Fin (18 * n) => nrZ (i + t))) := Subtype.finite
    have hcard_lift : complexity nrY n ≤ complexity nrZ (18 * n) :=
      Nat.card_le_card_of_injective liftY hlift_inj
    have hZ_mono := hmono_Z_le (18 * n) k h18n
    have hdiv_sq : (k / 250) ^ 2 ≤ (n / 12) ^ 2 := by
      have : k / 250 ≤ n / 12 := by dsimp [n]; omega
      exact Nat.pow_le_pow_left this 2
    omega
  · let n := k / 18 + 2
    have hn2 : 2 ≤ n := by omega
    have hy_hi := nrY_complexity_upper hn2
    let RZ := Set.range (fun i : ℕ => fun t : Fin k => nrZ (i + t))
    let RY := Set.range (fun p : ℕ => fun t : Fin n => nrY (p + t))
    let decZ : Fin 18 × RY → (Fin k → Fin 3) := fun ⟨off, y⟩ t =>
      sigmaNR (y.1 ⟨(off.val + t.val) / 18, by
        have ho := off.isLt; have ht := t.isLt; dsimp [n]; omega⟩)
        ⟨(off.val + t.val) % 18, Nat.mod_lt _ (by decide)⟩
    have hmemZ : ∀ r : RZ, ∃ x : Fin 18 × RY, decZ x = r.1 := by
      rintro ⟨_, i, rfl⟩
      refine ⟨⟨⟨i % 18, Nat.mod_lt _ (by decide)⟩, ⟨fun s => nrY (i / 18 + s.val), i / 18, rfl⟩⟩, ?_⟩
      funext t
      have hdiv_i : i = 18 * (i / 18) + i % 18 := (Nat.div_add_mod i 18).symm
      dsimp [decZ, nrZ]
      congr 1
      · congr 1; omega
      · ext; dsimp; conv_rhs => rw [hdiv_i]; rw [add_assoc, Nat.mul_add_mod]
    let encZ : RZ → Fin 18 × RY := fun r => Classical.choose (hmemZ r)
    have hencZ_inj : Function.Injective encZ := by
      intro r₁ r₂ heq
      have h1 := Classical.choose_spec (hmemZ r₁)
      have h2 := Classical.choose_spec (hmemZ r₂)
      exact Subtype.ext (h1.symm.trans ((congrArg decZ heq).trans h2))
    have hfinRY : Finite RY := Subtype.finite
    have hfinProd : Finite (Fin 18 × RY) := inferInstance
    have hcardZ : complexity nrZ k ≤ Nat.card (Fin 18 × RY) :=
      Nat.card_le_card_of_injective encZ hencZ_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at hcardZ
    have hle100 : 18 * (500 * n ^ 2) ≤ 100 * k ^ 2 := by
      have hn_le : 18 * n ≤ k + 36 := by dsimp [n]; omega
      nlinarith
    exact hcardZ.trans ((Nat.mul_le_mul_left 18 hy_hi).trans hle100)

end NicholsonRampersadWord

end ComplexityThreshold
