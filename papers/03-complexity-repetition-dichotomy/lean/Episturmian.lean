import Separation
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Dedup

/-!
# Uniform Superlogarithmic Hamming Exclusion of All Episturmian Words

Formalizes Theorem 1.3(b) of Paper 1 (*The Complexity Threshold Three for Separated Words*):
for any alphabet size `D ≥ 1`, any separated infinite word `w : ℕ → α` (in particular, the base-`b`
fractional expansion `digit x hb` of any real number `x` obeying `SmoothPartBound x b`), and any
`C : ℝ`, there exists `N₀` such that for all `N ≥ N₀`, every directive sequence `dir : ℕ → Fin D`,
every episturmian word `v : ℕ → Fin D` sharing the factor language of the standard episturmian word
associated with `dir` (covering all intercepts and Arnoux–Rauzy words), and every letter-to-digit
coding `τ : Fin D → α`,
  `(hamming w (fun n => τ (v n)) N : ℝ) ≥ C * Real.log N`.
-/

open Filter
namespace ComplexityThreshold

/-! ### 1. Elementary Episturmian Morphisms, Directive Tiles, and Palindromic Prefixes -/

/-- Elementary episturmian endomorphism `L_a`: fixes `a` and maps `c ≠ a` to `[a, c]`. -/
def epiMorph {α : Type*} [DecidableEq α] (a c : α) : List α :=
  if c = a then [a] else [a, c]

/-- Apply a letter-to-word morphism `φ` to a finite word. -/
def applyMorph {α : Type*} (φ : α → List α) (w : List α) : List α :=
  w.flatMap φ

@[simp] theorem applyMorph_nil {α : Type*} (φ : α → List α) :
    applyMorph φ [] = [] := rfl

@[simp] theorem applyMorph_cons {α : Type*} (φ : α → List α) (c : α) (w : List α) :
    applyMorph φ (c :: w) = φ c ++ applyMorph φ w := rfl

@[simp] theorem applyMorph_singleton {α : Type*} (w : List α) :
    applyMorph (fun c => [c]) w = w := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [applyMorph_cons, List.singleton_append, ih]

theorem applyMorph_append {α : Type*} (φ : α → List α) (u v : List α) :
    applyMorph φ (u ++ v) = applyMorph φ u ++ applyMorph φ v :=
  List.flatMap_append

theorem applyMorph_assoc {α : Type*} (φ ψ : α → List α) (w : List α) :
    applyMorph φ (applyMorph ψ w) = applyMorph (fun c => applyMorph φ (ψ c)) w := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [applyMorph_cons, applyMorph_append, ih]

theorem applyMorph_length_ge {α : Type*} {φ : α → List α} (hφ : ∀ c, 1 ≤ (φ c).length)
    (w : List α) : w.length ≤ (applyMorph φ w).length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    have hc := hφ c
    omega

theorem epiMorph_length_pos {α : Type*} [DecidableEq α] (a c : α) :
    1 ≤ (epiMorph a c).length := by
  unfold epiMorph
  split_ifs <;> simp

theorem epiMorph_head_eq {α : Type*} [DecidableEq α] (a c : α) :
    ∃ r : List α, epiMorph a c = a :: r := by
  unfold epiMorph
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨[c], rfl⟩

/-- `n`-th directive tile morphism `M_n = L_{dir 0} ∘ ⋯ ∘ L_{dir (n-1)}`. -/
def epiTile {α : Type*} [DecidableEq α] (dir : ℕ → α) : ℕ → α → List α
  | 0, c => [c]
  | n + 1, c => applyMorph (epiTile dir n) (epiMorph (dir n) c)

/-- `n`-th standard palindromic prefix `U_n` (`U_0 = []`, `U_{n+1} = M_n(dir n) ++ U_n`). -/
def epiPrefix {α : Type*} [DecidableEq α] (dir : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => epiTile dir n (dir n) ++ epiPrefix dir n

/-- Shifted directive sequence `k ↦ dir (n + k)`. -/
def dirShift {α : Type*} (dir : ℕ → α) (n : ℕ) : ℕ → α :=
  fun k => dir (n + k)

theorem epiTile_succ_apply {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) (w : List α) :
    applyMorph (epiTile dir (n + 1)) w =
      applyMorph (epiTile dir n) (applyMorph (epiMorph (dir n)) w) := by
  rw [applyMorph_assoc]
  rfl

theorem epiTile_length_pos {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) (c : α) :
    1 ≤ (epiTile dir n c).length := by
  induction n generalizing c with
  | zero => simp [epiTile]
  | succ n ih =>
    change 1 ≤ (applyMorph (epiTile dir n) (epiMorph (dir n) c)).length
    exact (epiMorph_length_pos (dir n) c).trans (applyMorph_length_ge ih _)

theorem epiPrefix_length_ge {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) :
    n ≤ (epiPrefix dir n).length := by
  induction n with
  | zero => simp [epiPrefix]
  | succ n ih =>
    simp only [epiPrefix, List.length_append]
    have h1 := epiTile_length_pos dir n (dir n)
    omega

theorem epiTile_length_le {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) (c : α) :
    (epiTile dir n c).length ≤ (epiPrefix dir n).length + 1 := by
  induction n generalizing c with
  | zero => simp [epiTile, epiPrefix]
  | succ n ih =>
    simp only [epiTile, epiPrefix, epiMorph]
    split_ifs with hca
    · simp only [applyMorph_cons, applyMorph_nil, List.append_nil, List.length_append]
      omega
    · simp only [applyMorph_cons, applyMorph_nil, List.append_nil, List.length_append]
      have hc := ih c
      omega

theorem epiPrefix_length_step {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) :
    (epiPrefix dir (n + 1)).length + 1 ≤ 2 * ((epiPrefix dir n).length + 1) := by
  simp only [epiPrefix, List.length_append]
  have h := epiTile_length_le dir n (dir n)
  omega

/-- Key prefix propagation: whenever `U_n` is a prefix of `tail`, `U_n` is also a prefix
of `M_n(c) ++ tail`. -/
theorem epiPrefix_prefix_tile_append {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) :
    ∀ (c : α) (tail : List α), epiPrefix dir n <+: tail →
      epiPrefix dir n <+: epiTile dir n c ++ tail := by
  induction n with
  | zero =>
    intro c tail _
    exact List.nil_prefix
  | succ n ih =>
    intro c tail hpref
    have hUn_sub : epiPrefix dir n <+: epiPrefix dir (n + 1) := by
      simpa [epiPrefix] using ih (dir n) (epiPrefix dir n) List.prefix_rfl
    have hUn_tail : epiPrefix dir n <+: tail := hUn_sub.trans hpref
    simp only [epiTile, epiPrefix, epiMorph]
    split_ifs
    · simp only [applyMorph_cons, applyMorph_nil, List.append_nil]
      exact (List.prefix_append_right_inj _).mpr hUn_tail
    · simp only [applyMorph_cons, applyMorph_nil, List.append_nil, List.append_assoc]
      exact (List.prefix_append_right_inj _).mpr (ih c tail hUn_tail)

theorem epiPrefix_prefix_succ {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) :
    epiPrefix dir n <+: epiPrefix dir (n + 1) := by
  simpa [epiPrefix] using epiPrefix_prefix_tile_append dir n (dir n) (epiPrefix dir n) List.prefix_rfl

theorem epiPrefix_prefix_of_le {α : Type*} [DecidableEq α] (dir : ℕ → α) {n m : ℕ}
    (hnm : n ≤ m) : epiPrefix dir n <+: epiPrefix dir m := by
  induction hnm with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (epiPrefix_prefix_succ dir _)

/-- For any finite word `w` of length at least `n`, `U_n` is a prefix of `M_n(w)`. -/
theorem epiPrefix_prefix_applyMorph {α : Type*} [DecidableEq α] (dir : ℕ → α) (n : ℕ) :
    ∀ (w : List α), n ≤ w.length → epiPrefix dir n <+: applyMorph (epiTile dir n) w := by
  induction n with
  | zero =>
    intro _ _
    exact List.nil_prefix
  | succ n ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons c tail =>
      rw [epiTile_succ_apply, applyMorph_cons]
      obtain ⟨r, hr⟩ := epiMorph_head_eq (dir n) c
      rw [hr, List.cons_append, applyMorph_cons]
      simp only [epiPrefix]
      apply (List.prefix_append_right_inj _).mpr
      apply ih
      have hlen : tail.length ≤ (applyMorph (epiMorph (dir n)) tail).length :=
        applyMorph_length_ge (epiMorph_length_pos (dir n)) tail
      simp only [List.length_cons] at hw
      simp only [List.length_append]
      omega

/-- Tile composition under shifting the directive sequence. -/
theorem epiTile_add {α : Type*} [DecidableEq α] (dir : ℕ → α) (n m : ℕ) (c : α) :
    epiTile dir (n + m) c = applyMorph (epiTile dir n) (epiTile (dirShift dir n) m c) := by
  induction m generalizing c with
  | zero => simp [epiTile, applyMorph]
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega]
    simp only [epiTile, dirShift]
    rw [applyMorph_assoc]
    have hcongr : (fun x => applyMorph (epiTile dir n) (epiTile (dirShift dir n) m x)) =
        epiTile dir (n + m) := by
      funext x
      exact (ih x).symm
    rw [hcongr]

/-- Exact prefix decomposition: `U_{n+m} = M_n(U'_m) ++ U_n` where `U'_m` is the `m`-th prefix
of `dirShift dir n`. -/
theorem epiPrefix_add {α : Type*} [DecidableEq α] (dir : ℕ → α) (n m : ℕ) :
    epiPrefix dir (n + m) =
      applyMorph (epiTile dir n) (epiPrefix (dirShift dir n) m) ++ epiPrefix dir n := by
  induction m with
  | zero => simp [epiPrefix]
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega]
    simp only [epiPrefix, applyMorph_append, List.append_assoc]
    rw [ih, epiTile_add]
    rfl

/-- Constructive standard episturmian infinite word associated with directive sequence `dir`. -/
def stdEpisturmian {α : Type*} [DecidableEq α] (dir : ℕ → α) (k : ℕ) : α :=
  (epiPrefix dir (k + 1))[k]'(by
    have h := epiPrefix_length_ge dir (k + 1)
    omega)

theorem stdEpisturmian_eq_getElem {α : Type*} [DecidableEq α] (dir : ℕ → α) {n k : ℕ}
    (hk : k < (epiPrefix dir n).length) :
    stdEpisturmian dir k = (epiPrefix dir n)[k]'hk := by
  unfold stdEpisturmian
  rcases le_total (k + 1) n with hle | hle
  · have hpref := epiPrefix_prefix_of_le dir hle
    exact List.IsPrefix.getElem hpref _
  · have hpref := epiPrefix_prefix_of_le dir hle
    exact (List.IsPrefix.getElem hpref hk).symm

/-- An infinite word `v` is episturmian with directive sequence `dir` if every finite factor
of `v` occurs in `stdEpisturmian dir` (equivalently, `v` lies in the shift-orbit closure of
`stdEpisturmian dir` / has the same factor language). -/
def IsEpisturmian {D : ℕ} (dir : ℕ → Fin D) (v : ℕ → Fin D) : Prop :=
  ∀ start len : ℕ, ∃ pos : ℕ, ∀ t < len, v (start + t) = stdEpisturmian dir (pos + t)

theorem stdEpisturmian_isEpisturmian {D : ℕ} (dir : ℕ → Fin D) :
    IsEpisturmian dir (stdEpisturmian dir) :=
  fun start _ => ⟨start, fun _ _ => rfl⟩

/-! ### 2. Squarefree Factor Bound `f(d) = 2^(d+1) - 2` -/

/-- Recursive upper bound on the length of a squarefree episturmian factor over `d` letters:
`f(0) = 0`, `f(d + 1) = 2 f(d) + 2`. -/
def sqFreeBound : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * sqFreeBound d + 2

theorem sqFreeBound_add_two (d : ℕ) : sqFreeBound d + 2 = 2 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sqFreeBound, pow_succ]
    omega

/-- A finite list `w` is squarefree if it contains no nonempty contiguous square `u ++ u`. -/
def Squarefree {α : Type*} (w : List α) : Prop :=
  ∀ u : List α, u ≠ [] → ¬ (u ++ u <:+: w)

private theorem applyMorph_epiMorph_append_head {α : Type*} [DecidableEq α] (a : α) (X : List α) :
    ∃ r : List α, applyMorph (epiMorph a) X ++ [a] = a :: r := by
  cases X with
  | nil => exact ⟨[], rfl⟩
  | cons x X' =>
    obtain ⟨r, hr⟩ := epiMorph_head_eq a x
    refine ⟨r ++ applyMorph (epiMorph a) X' ++ [a], ?_⟩
    simp only [applyMorph_cons, hr, List.cons_append, List.append_assoc]

/-- Separating-letter property: in `applyMorph (epiMorph a) X ++ [a]`, no two consecutive
letters are both different from `a`. -/
private theorem no_adj_ne_in_epiMorph_image {α : Type*} [DecidableEq α] (a : α) (X : List α) :
    ∀ x y : α, x ≠ a → y ≠ a → ¬ ([x, y] <:+: applyMorph (epiMorph a) X ++ [a]) := by
  induction X with
  | nil =>
    intro x y hx _ hinf
    have hlen := hinf.length_le
    simp at hlen
  | cons c X' ih =>
    intro x y hx hy hinf
    rcases hinf with ⟨p, q, hpq⟩
    simp only [applyMorph_cons, epiMorph] at hpq
    split_ifs at hpq with hca
    · -- `c = a`: `[a] ++ (applyMorph (epiMorph a) X' ++ [a]) = p ++ [x, y] ++ q`
      simp only [List.cons_append, List.nil_append] at hpq
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append] at hpq
        exact hx (List.cons.inj hpq).1
      | cons p0 p' =>
        simp only [List.cons_append] at hpq
        exact ih x y hx hy ⟨p', q, (List.cons.inj hpq).2⟩
    · -- `c ≠ a`: `a :: c :: (applyMorph (epiMorph a) X' ++ [a]) = p ++ [x, y] ++ q`
      simp only [List.cons_append, List.nil_append] at hpq
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append] at hpq
        exact hx (List.cons.inj hpq).1
      | cons p0 p' =>
        cases p' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hpq
          have htail := (List.cons.inj hpq).2
          have htail2 := (List.cons.inj htail).2
          obtain ⟨r, hr⟩ := applyMorph_epiMorph_append_head a X'
          rw [hr] at htail2
          exact hy (List.cons.inj htail2).1
        | cons p1 p'' =>
          simp only [List.cons_append] at hpq
          exact ih x y hx hy ⟨p'', q, (List.cons.inj (List.cons.inj hpq).2).2⟩

/-- Prefix decoding for `epiMorph a`: if `v` uses no `a` and `L_a(v)` is a prefix of
`L_a(X) ++ [a]`, then `v` is a prefix of `X`. -/
private theorem decode_epiMorph_prefix {α : Type*} [DecidableEq α] (a : α) :
    ∀ (v X : List α), (∀ c ∈ v, c ≠ a) →
      applyMorph (epiMorph a) v <+: applyMorph (epiMorph a) X ++ [a] → v <+: X := by
  intro v
  induction v with
  | nil =>
    intro X _ _
    exact List.nil_prefix
  | cons c v' ih =>
    intro X hv hpref
    have hc : c ≠ a := hv c (by simp)
    have hv' : ∀ z ∈ v', z ≠ a := fun z hz => hv z (by simp [hz])
    have hec : epiMorph a c = [a, c] := by simp [epiMorph, hc]
    simp only [applyMorph_cons, hec, List.cons_append, List.nil_append] at hpref
    cases X with
    | nil =>
      have hlen := hpref.length_le
      simp at hlen
    | cons x X' =>
      by_cases hxa : x = a
      · have hex : epiMorph a x = [a] := by simp [epiMorph, hxa]
        simp only [applyMorph_cons, hex, List.cons_append, List.nil_append] at hpref
        obtain ⟨r, hr⟩ := applyMorph_epiMorph_append_head a X'
        rw [hr] at hpref
        rcases hpref with ⟨t, ht⟩
        simp only [List.cons_append] at ht
        have h2 := (List.cons.inj ht).2
        exact absurd (List.cons.inj h2).1 hc
      · have hex : epiMorph a x = [a, x] := by simp [epiMorph, hxa]
        simp only [applyMorph_cons, hex, List.cons_append, List.nil_append] at hpref
        rcases hpref with ⟨t, ht⟩
        simp only [List.cons_append] at ht
        have h2 := (List.cons.inj ht).2
        have hcx : c = x := (List.cons.inj h2).1
        have hrest : applyMorph (epiMorph a) v' <+: applyMorph (epiMorph a) X' ++ [a] :=
          ⟨t, (List.cons.inj h2).2⟩
        subst hcx
        exact List.cons_prefix_cons.mpr ⟨rfl, ih X' hv' hrest⟩

/-- Infix decoding for `epiMorph a`: if `v` uses no `a` and `L_a(v)` is a contiguous factor of
`L_a(X) ++ [a]`, then `v` is a contiguous factor of `X`. -/
private theorem decode_epiMorph_infix {α : Type*} [DecidableEq α] (a : α) {v : List α}
    (hv : ∀ c ∈ v, c ≠ a) (X : List α)
    (hinf : applyMorph (epiMorph a) v <:+: applyMorph (epiMorph a) X ++ [a]) :
    v <:+: X := by
  cases v with
  | nil => exact List.nil_infix
  | cons c v' =>
    have hc : c ≠ a := hv c (by simp)
    have hec : epiMorph a c = [a, c] := by simp [epiMorph, hc]
    induction X with
    | nil =>
      have hlen := hinf.length_le
      simp [applyMorph_cons, hec] at hlen
    | cons x X' ih =>
      rcases hinf with ⟨p, q, hpq⟩
      cases p with
      | nil =>
        have hpref : applyMorph (epiMorph a) (c :: v') <+:
            applyMorph (epiMorph a) (x :: X') ++ [a] := ⟨q, by simpa using hpq⟩
        exact (decode_epiMorph_prefix a (c :: v') (x :: X') hv hpref).isInfix
      | cons p0 p' =>
        by_cases hxa : x = a
        · have hex : epiMorph a x = [a] := by simp [epiMorph, hxa]
          conv_rhs at hpq => rw [applyMorph_cons, hex]
          simp only [List.cons_append, List.nil_append] at hpq
          have hsub : applyMorph (epiMorph a) (c :: v') <:+:
              applyMorph (epiMorph a) X' ++ [a] := ⟨p', q, (List.cons.inj hpq).2⟩
          exact (ih hsub).trans (List.suffix_cons x X').isInfix
        · have hex : epiMorph a x = [a, x] := by simp [epiMorph, hxa]
          conv_rhs at hpq => rw [applyMorph_cons, hex]
          simp only [List.cons_append, List.nil_append] at hpq
          cases p' with
          | nil =>
            rw [applyMorph_cons (epiMorph a) c v', hec] at hpq
            simp only [List.cons_append, List.nil_append] at hpq
            have h2 := (List.cons.inj hpq).2
            exact absurd (List.cons.inj h2).1.symm hxa
          | cons p1 p'' =>
            simp only [List.cons_append] at hpq
            have hsub : applyMorph (epiMorph a) (c :: v') <:+:
                applyMorph (epiMorph a) X' ++ [a] :=
              ⟨p'', q, (List.cons.inj (List.cons.inj hpq).2).2⟩
            exact (ih hsub).trans (List.suffix_cons x X').isInfix

/-- Alternating decomposition: if `w` contains neither `[a, a]` nor any `[x, y]` with `x ≠ a, y ≠ a`,
then dropping at most one leading and one trailing element leaves `L_a(v)` for a word `v` of
letters `≠ a`, with `w.length ≤ 2 * v.length + 2`. -/
private theorem alternating_decode {α : Type*} [DecidableEq α] (a : α) (w : List α)
    (hno_aa : ¬ ([a, a] <:+: w))
    (hno_bb : ∀ x y, x ≠ a → y ≠ a → ¬ ([x, y] <:+: w)) :
    ∃ v : List α, (∀ c ∈ v, c ≠ a) ∧
      applyMorph (epiMorph a) v <:+: w ∧
      w.length ≤ 2 * v.length + 2 := by
  -- Helper for lists that ALREADY start with `a` (or are empty):
  have haux : ∀ u : List α, (∀ h : u ≠ [], u.head h = a) →
      (¬ ([a, a] <:+: u)) →
      (∀ x y, x ≠ a → y ≠ a → ¬ ([x, y] <:+: u)) →
      ∃ v : List α, (∀ c ∈ v, c ≠ a) ∧
        applyMorph (epiMorph a) v <+: u ∧
        u.length ≤ 2 * v.length + 1 := by
    intro u
    induction u using List.twoStepInduction with
    | nil =>
      intro _ _ _
      exact ⟨[], by simp, List.nil_prefix, by simp⟩
    | singleton x =>
      intro _ _ _
      exact ⟨[], by simp, List.nil_prefix, by simp⟩
    | cons_cons x y rest ih =>
      intro hhead haa hbb
      have hx : x = a := hhead (by simp)
      subst x
      have hy : y ≠ a := fun h => haa ⟨[], rest, by simp [h]⟩
      have hrest_head : ∀ h : rest ≠ [], rest.head h = a := by
        intro hne
        cases rest with
        | nil => exact absurd rfl hne
        | cons z rest' =>
          by_contra hz
          exact hbb y z hy hz ⟨[a], rest', by simp⟩
      have hrest_aa : ¬ ([a, a] <:+: rest) :=
        fun h => haa (h.trans ((List.suffix_cons y rest).trans (List.suffix_cons a _)).isInfix)
      have hrest_bb : ∀ u1 u2, u1 ≠ a → u2 ≠ a → ¬ ([u1, u2] <:+: rest) :=
        fun u1 u2 h1 h2 h => hbb u1 u2 h1 h2
          (h.trans ((List.suffix_cons y rest).trans (List.suffix_cons a _)).isInfix)
      obtain ⟨v', hv', hpref', hlen'⟩ := ih hrest_head hrest_aa hrest_bb
      refine ⟨y :: v', ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcv'
        · exact hy
        · exact hv' c hcv'
      · have hey : epiMorph a y = [a, y] := by simp [epiMorph, hy]
        simp only [applyMorph_cons, hey, List.cons_append, List.nil_append]
        exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hpref'⟩⟩
      · simp only [List.length_cons] at hlen' ⊢
        omega
  cases w with
  | nil => exact ⟨[], by simp, List.nil_infix, by simp⟩
  | cons x w' =>
    by_cases hxa : x = a
    · subst x
      obtain ⟨v, hv, hpref, hlen⟩ := haux (a :: w') (fun _ => rfl) hno_aa hno_bb
      exact ⟨v, hv, hpref.isInfix, by omega⟩
    · have hw'_head : ∀ h : w' ≠ [], w'.head h = a := by
        intro hne
        cases w' with
        | nil => exact absurd rfl hne
        | cons y w'' =>
          by_contra hy
          exact hno_bb x y hxa hy ⟨[], w'', by simp⟩
      have hw'_aa : ¬ ([a, a] <:+: w') :=
        fun h => hno_aa (h.trans (List.suffix_cons x w').isInfix)
      have hw'_bb : ∀ u1 u2, u1 ≠ a → u2 ≠ a → ¬ ([u1, u2] <:+: w') :=
        fun u1 u2 h1 h2 h => hno_bb u1 u2 h1 h2 (h.trans (List.suffix_cons x w').isInfix)
      obtain ⟨v, hv, hpref, hlen⟩ := haux w' hw'_head hw'_aa hw'_bb
      refine ⟨v, hv, hpref.isInfix.trans (List.suffix_cons x w').isInfix, ?_⟩
      simp only [List.length_cons]
      omega

private theorem mem_of_applyMorph_epiMorph_infix {α : Type*} [DecidableEq α] {a : α}
    {v w : List α} (hv : ∀ c ∈ v, c ≠ a) (hinf : applyMorph (epiMorph a) v <:+: w) :
    ∀ c ∈ v, c ∈ w := by
  intro c hc
  have hca := hv c hc
  have hmem : c ∈ applyMorph (epiMorph a) v := by
    rw [applyMorph, List.mem_flatMap]
    exact ⟨c, hc, by simp [epiMorph, hca]⟩
  exact hinf.subset hmem

private theorem dedup_length_lt_of_subset_ne {α : Type*} [DecidableEq α] {a : α}
    {v w : List α} (ha_w : a ∈ w) (hv_ne : ∀ c ∈ v, c ≠ a) (hsub : ∀ c ∈ v, c ∈ w) :
    v.dedup.length + 1 ≤ w.dedup.length := by
  have hsub_fin : insert a v.toFinset ⊆ w.toFinset := by
    intro x hx
    rw [Finset.mem_insert, List.mem_toFinset] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | hxv
    · exact ha_w
    · exact hsub x hxv
  have hnotmem : a ∉ v.toFinset := by
    rw [List.mem_toFinset]
    exact fun h => hv_ne a h rfl
  have hcard := Finset.card_le_card hsub_fin
  rw [Finset.card_insert_of_notMem hnotmem] at hcard
  simpa only [List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup,
    List.card_toFinset] using hcard

/-- Core squarefree bound (`R1` §3): every squarefree contiguous factor `w` of `epiPrefix dir m`
using at most `d` distinct letters has length at most `sqFreeBound d`. -/
theorem epiFactor_squarefree_length_le {α : Type*} [DecidableEq α] :
    ∀ (d : ℕ) (dir : ℕ → α) (m : ℕ) (w : List α),
      w <:+: epiPrefix dir m →
      Squarefree w →
      w.dedup.length ≤ d →
      w.length ≤ sqFreeBound d := by
  intro d
  induction d with
  | zero =>
    intro dir m w _ _ hcard
    cases w with
    | nil => simp [sqFreeBound]
    | cons x w' =>
      have hx : x ∈ (x :: w').dedup := List.mem_dedup.mpr (by simp)
      have hpos : 0 < (x :: w').dedup.length := List.length_pos_of_mem hx
      omega
  | succ d ih =>
    intro dir m w hinf hsq hcard
    by_cases hlen : w.length ≤ 2
    · simp only [sqFreeBound]; omega
    · cases m with
      | zero =>
        have h0 := hinf.length_le
        simp only [epiPrefix, List.length_nil] at h0
        omega
      | succ m' =>
        have hdecomp : epiPrefix dir (m' + 1) =
            applyMorph (epiMorph (dir 0)) (epiPrefix (dirShift dir 1) m') ++ [dir 0] := by
          have h1 := epiPrefix_add dir 1 m'
          rw [show 1 + m' = m' + 1 by omega] at h1
          have htile1 : epiTile dir 1 = epiMorph (dir 0) := by
            funext c
            simp only [epiTile, applyMorph_singleton]
          have hpref1 : epiPrefix dir 1 = [dir 0] := by
            simp only [epiPrefix, epiTile, List.append_nil]
          rw [htile1, hpref1] at h1
          exact h1
        rw [hdecomp] at hinf
        set a := dir 0
        have hno_aa : ¬ ([a, a] <:+: w) := hsq [a] (by simp)
        have hno_bb : ∀ x y, x ≠ a → y ≠ a → ¬ ([x, y] <:+: w) :=
          fun x y hx hy hxy => no_adj_ne_in_epiMorph_image a _ x y hx hy (hxy.trans hinf)
        obtain ⟨v, hv_ne, hv_inf, hw_le⟩ := alternating_decode a w hno_aa hno_bb
        -- `a` must appear in `w` since `w.length ≥ 3`
        have ha_w : a ∈ w := by
          cases w with
          | nil => simp at hlen
          | cons x rest =>
            cases rest with
            | nil => simp at hlen
            | cons y rest' =>
              by_cases hx : x = a
              · simp [hx]
              · by_cases hy : y = a
                · simp [hy]
                · exact absurd ⟨[], rest', rfl⟩ (hno_bb x y hx hy)
        have hv_dir : v <:+: epiPrefix (dirShift dir 1) m' :=
          decode_epiMorph_infix a hv_ne _ (hv_inf.trans hinf)
        have hv_sq : Squarefree v := by
          intro u hu huu
          have hne_u : applyMorph (epiMorph a) u ≠ [] := by
            intro heq
            have hpos := applyMorph_length_ge (epiMorph_length_pos a) u
            rw [heq, List.length_nil] at hpos
            have : u.length > 0 := List.length_pos_of_ne_nil hu
            omega
          have huu_img : applyMorph (epiMorph a) u ++ applyMorph (epiMorph a) u <:+: w := by
            rw [← applyMorph_append]
            have h1 : applyMorph (epiMorph a) (u ++ u) <:+: applyMorph (epiMorph a) v := by
              rcases huu with ⟨p, q, rfl⟩
              refine ⟨applyMorph (epiMorph a) p, applyMorph (epiMorph a) q, ?_⟩
              simp only [applyMorph_append, List.append_assoc]
            exact h1.trans hv_inf
          exact hsq (applyMorph (epiMorph a) u) hne_u huu_img
        have hv_card : v.dedup.length ≤ d := by
          have hsub := mem_of_applyMorph_epiMorph_infix hv_ne hv_inf
          have hlt := dedup_length_lt_of_subset_ne ha_w hv_ne hsub
          omega
        have hv_len := ih (dirShift dir 1) m' v hv_dir hv_sq hv_card
        simp only [sqFreeBound]
        omega

/-- Every contiguous factor of `epiPrefix dir m` over `Fin D` of length `sqFreeBound D + 1`
contains a nonempty square. -/
theorem epiFactor_has_square {D : ℕ} (dir : ℕ → Fin D) (m : ℕ) (w : List (Fin D))
    (hinf : w <:+: epiPrefix dir m) (hlen : w.length = sqFreeBound D + 1) :
    ∃ u : List (Fin D), u ≠ [] ∧ u ++ u <:+: w := by
  by_contra hnsq
  push Not at hnsq
  have hsq : Squarefree w := hnsq
  have hcard : w.dedup.length ≤ D := by
    have h1 : w.toFinset.card ≤ Fintype.card (Fin D) := Finset.card_le_univ _
    simpa only [List.card_toFinset, Fintype.card_fin] using h1
  have hle := epiFactor_squarefree_length_le D dir m w hinf hsq hcard
  omega

/-! ### 3. Local Overlap Witnesses Inside Every Window of Length `(sqFreeBound D + 3) * t` -/

private theorem getElem_append_right_eq {α : Type*} (l₁ l₂ : List α) {k i : ℕ}
    (hki : k = l₁.length + i) (hi : i < l₂.length) :
    (l₁ ++ l₂)[k]'(by simp only [List.length_append]; omega) = l₂[i]'hi := by
  subst hki
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem exists_tile_boundary {α : Type*} (φ : α → List α)
    (hmax : ∀ c, (φ c).length ≤ t) (X : List α) (pos : ℕ)
    (hpos : pos ≤ (applyMorph φ X).length) :
    ∃ k ≤ X.length,
      pos ≤ (applyMorph φ (X.take k)).length ∧
      (applyMorph φ (X.take k)).length < pos + t + 1 ∧
      (pos < (applyMorph φ X).length → (applyMorph φ (X.take k)).length < pos + t) := by
  -- Find least `k ≤ X.length` with `pos ≤ (applyMorph φ (X.take k)).length`
  have hex : ∃ k, k ≤ X.length ∧ pos ≤ (applyMorph φ (X.take k)).length :=
    ⟨X.length, le_rfl, by simpa using hpos⟩
  classical
  obtain ⟨hk_le, hk_ge⟩ := Nat.find_spec hex
  have hk_min : ∀ m < Nat.find hex, ¬ (m ≤ X.length ∧ pos ≤ (applyMorph φ (X.take m)).length) :=
    fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = k at hk_le hk_ge hk_min
  refine ⟨k, hk_le, hk_ge, ?_, ?_⟩
  · cases k with
    | zero =>
      simp only [List.take_zero, applyMorph_nil, List.length_nil] at hk_ge ⊢
      omega
    | succ k' =>
      have hprev := hk_min k' (Nat.lt_succ_self k')
      have hk'_lt : k' < X.length := by omega
      have hlt : (applyMorph φ (X.take k')).length < pos := by
        by_contra hge
        exact hprev ⟨hk'_lt.le, by omega⟩
      have htake : X.take (k' + 1) = X.take k' ++ [X[k']'hk'_lt] :=
        List.take_succ_eq_append_getElem hk'_lt
      rw [htake, applyMorph_append, List.length_append]
      have hc : (applyMorph φ [X[k']'hk'_lt]).length ≤ t := by
        simpa [applyMorph] using hmax (X[k']'hk'_lt)
      omega
  · intro hstrict
    cases k with
    | zero =>
      simp only [List.take_zero, applyMorph_nil, List.length_nil] at hk_ge ⊢
      have ht_pos : 0 < t := by
        cases X with
        | nil => simp at hstrict
        | cons c X' =>
          by_contra ht0
          have ht_eq : t = 0 := by omega
          have hzero : ∀ c, (φ c).length = 0 := fun c => by have := hmax c; omega
          have hall : (applyMorph φ (c :: X')).length = 0 := by
            clear hstrict hk_ge
            induction (c :: X') with
            | nil => simp
            | cons a l ih => simp [applyMorph_cons, hzero a, ih]
          omega
      omega
    | succ k' =>
      have hprev := hk_min k' (Nat.lt_succ_self k')
      have hk'_lt : k' < X.length := by omega
      have hlt : (applyMorph φ (X.take k')).length < pos := by
        by_contra hge
        exact hprev ⟨hk'_lt.le, by omega⟩
      have htake : X.take (k' + 1) = X.take k' ++ [X[k']'hk'_lt] :=
        List.take_succ_eq_append_getElem hk'_lt
      rw [htake, applyMorph_append, List.length_append]
      have hc : (applyMorph φ [X[k']'hk'_lt]).length ≤ t := by
        simpa [applyMorph] using hmax (X[k']'hk'_lt)
      omega

private theorem applyMorph_length_le_mul {α : Type*} {φ : α → List α} {t : ℕ}
    (hmax : ∀ c, (φ c).length ≤ t) (w : List α) :
    (applyMorph φ w).length ≤ w.length * t := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [applyMorph_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hc := hmax c
    omega

/-- Local overlap witness theorem (`R1` §3): for any episturmian word `v : ℕ → Fin D`, any
level `n : ℕ` (with tile scale `t = (epiPrefix dir n).length + 1`), and any starting position `a`,
the window `[a, a + (sqFreeBound D + 3) * t)` contains an equal factor match `Match v i j L` with
`i < j`, `L = (j - i) + (t - 1)`, and `j + L ≤ a + (sqFreeBound D + 3) * t`. -/
theorem episturmian_window_overlap {D : ℕ} {dir : ℕ → Fin D} {v : ℕ → Fin D}
    (hv : IsEpisturmian dir v) (n a : ℕ) :
    let t := (epiPrefix dir n).length + 1
    let W := (sqFreeBound D + 3) * t
    ∃ i j L : ℕ, a ≤ i ∧ i < j ∧ j + L ≤ a + W ∧ L = (j - i) + (t - 1) ∧ Match v i j L := by
  intro t W
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  obtain ⟨pos, hpos⟩ := hv a W
  set m := pos + W + n + 2
  set X := epiPrefix (dirShift dir n) m
  have hX_len : m ≤ X.length := epiPrefix_length_ge (dirShift dir n) m
  have hφ_pos : ∀ c : Fin D, 1 ≤ (epiTile dir n c).length := epiTile_length_pos dir n
  have hφ_max : ∀ c : Fin D, (epiTile dir n c).length ≤ t := epiTile_length_le dir n
  have hImg_len : m ≤ (applyMorph (epiTile dir n) X).length :=
    hX_len.trans (applyMorph_length_ge hφ_pos X)
  have hpos_lt : pos < (applyMorph (epiTile dir n) X).length := by omega
  obtain ⟨k₀, hk₀_le, hk₀_ge, _, hk₀_lt_fn⟩ :=
    exists_tile_boundary (epiTile dir n) hφ_max X pos hpos_lt.le
  have hk₀_lt : (applyMorph (epiTile dir n) (X.take k₀)).length < pos + t := hk₀_lt_fn hpos_lt
  have hk₀_bound : k₀ < pos + t := by
    have h1 := applyMorph_length_ge hφ_pos (X.take k₀)
    rw [List.length_take_of_le hk₀_le] at h1
    omega
  set B := sqFreeBound D + 1
  have hk₀B_le : k₀ + B + n ≤ X.length := by
    have hB_le_W : t + B ≤ W := by
      dsimp [W, B]
      nlinarith
    omega
  set Y := (X.drop k₀).take B
  have hY_len : Y.length = B := by
    dsimp [Y]
    rw [List.length_take_of_le]
    rw [List.length_drop]
    omega
  have hY_inf : Y <:+: X :=
    (List.take_prefix B (X.drop k₀)).isInfix.trans (List.drop_suffix k₀ X).isInfix
  obtain ⟨u, hu_ne, huu⟩ := epiFactor_has_square (dirShift dir n) m Y hY_inf hY_len
  rcases huu with ⟨p, q, hpq⟩
  -- Decompose `X` cleanly around `p ++ u ++ u ++ q`
  have hX_split : X = X.take k₀ ++ p ++ u ++ u ++ (q ++ X.drop (k₀ + B)) := by
    have h1 : X = X.take k₀ ++ X.drop k₀ := (List.take_append_drop k₀ X).symm
    have h2 : X.drop k₀ = Y ++ (X.drop k₀).drop B := (List.take_append_drop B (X.drop k₀)).symm
    conv_lhs => rw [h1, h2, List.drop_drop, ← hpq]
    simp only [List.append_assoc]
  set pre := applyMorph (epiTile dir n) (X.take k₀ ++ p)
  set U := applyMorph (epiTile dir n) u
  set rem := q ++ X.drop (k₀ + B)
  have hrem_len : n ≤ rem.length := by
    dsimp [rem]
    rw [List.length_append, List.length_drop]
    omega
  have hImg_split : applyMorph (epiTile dir n) X =
      pre ++ U ++ U ++ applyMorph (epiTile dir n) rem := by
    conv_lhs => rw [hX_split]
    simp only [pre, U, rem, applyMorph_append, List.append_assoc]
  have hU_pos : 0 < U.length := by
    have h1 := applyMorph_length_ge hφ_pos u
    have h2 : 0 < u.length := List.length_pos_of_ne_nil hu_ne
    dsimp [U]
    omega
  -- `U_n` is a prefix of BOTH `U ++ applyMorph (epiTile dir n) rem` AND `applyMorph (epiTile dir n) rem`
  have hUn_rem : epiPrefix dir n <+: applyMorph (epiTile dir n) rem :=
    epiPrefix_prefix_applyMorph dir n rem hrem_len
  have hUn_Urem : epiPrefix dir n <+: U ++ applyMorph (epiTile dir n) rem := by
    have hlen_ur : n ≤ (u ++ rem).length := by rw [List.length_append]; omega
    simpa only [U, applyMorph_append] using epiPrefix_prefix_applyMorph dir n (u ++ rem) hlen_ur
  -- Indices inside `epiPrefix dir (n + m)`
  set i₁ := pre.length
  set j₁ := pre.length + U.length
  set L := U.length + (t - 1)
  have hi₁_ge_pos : pos ≤ i₁ := by
    dsimp [i₁, pre]
    rw [applyMorph_append, List.length_append]
    omega
  have h_p2u_le : p.length + 2 * u.length ≤ B := by
    have h := congrArg List.length hpq
    simp only [List.length_append] at h
    omega
  have hj₁L_lt : j₁ + L < pos + W := by
    dsimp [j₁, L, pre, U]
    rw [applyMorph_append, List.length_append]
    have hp_le := applyMorph_length_le_mul hφ_max p
    have hu_le := applyMorph_length_le_mul hφ_max u
    have h1 : (applyMorph (epiTile dir n) p).length +
        2 * (applyMorph (epiTile dir n) u).length ≤ B * t := by
      calc (applyMorph (epiTile dir n) p).length + 2 * (applyMorph (epiTile dir n) u).length
          ≤ p.length * t + 2 * (u.length * t) := by omega
        _ = (p.length + 2 * u.length) * t := by ring
        _ ≤ B * t := Nat.mul_le_mul_right t h_p2u_le
    dsimp [W, B] at *
    have hW_eq : (sqFreeBound D + 3) * t = (sqFreeBound D + 1) * t + t + t := by ring
    omega
  -- Map back to `[a, a + W)`
  refine ⟨a + (i₁ - pos), a + (j₁ - pos), L, by omega, by omega, by omega, ?_, ?_⟩
  · dsimp [i₁, j₁, L]
    omega
  · intro h hh
    have hi_h : i₁ - pos + h < W := by omega
    have hj_h : j₁ - pos + h < W := by omega
    rw [Nat.add_assoc, hpos (i₁ - pos + h) hi_h, Nat.add_assoc, hpos (j₁ - pos + h) hj_h]
    have hpos_i : pos + (i₁ - pos + h) = i₁ + h := by omega
    have hpos_j : pos + (j₁ - pos + h) = j₁ + h := by omega
    rw [hpos_i, hpos_j]
    have hfull_len : i₁ + h < (epiPrefix dir (n + m)).length := by
      have := epiPrefix_length_ge dir (n + m); omega
    have hfull_len_j : j₁ + h < (epiPrefix dir (n + m)).length := by
      have := epiPrefix_length_ge dir (n + m); omega
    rw [stdEpisturmian_eq_getElem dir hfull_len, stdEpisturmian_eq_getElem dir hfull_len_j]
    -- Compare `(pre ++ U ++ U ++ applyMorph ... ++ U_n)` at `pre.length + h` vs `pre.length + U.length + h`
    have h_i_in_img : i₁ + h < (applyMorph (epiTile dir n) X).length := by
      rw [hImg_split]
      have hUn_len : (epiPrefix dir n).length ≤ (applyMorph (epiTile dir n) rem).length :=
        hUn_rem.length_le
      simp only [List.length_append]
      dsimp [i₁, L, t] at hh ⊢
      omega
    have h_j_in_img : j₁ + h < (applyMorph (epiTile dir n) X).length := by
      rw [hImg_split]
      have hUn_len : (epiPrefix dir n).length ≤ (applyMorph (epiTile dir n) rem).length :=
        hUn_rem.length_le
      simp only [List.length_append]
      dsimp [j₁, L, t] at hh ⊢
      omega
    -- Reduce both sides to indexing into `applyMorph (epiTile dir n) X`
    have hleft_eq : (epiPrefix dir (n + m))[i₁ + h]'hfull_len =
        (applyMorph (epiTile dir n) X)[i₁ + h]'h_i_in_img := by
      simp only [epiPrefix_add]
      exact List.getElem_append_left h_i_in_img
    have hright_eq : (epiPrefix dir (n + m))[j₁ + h]'hfull_len_j =
        (applyMorph (epiTile dir n) X)[j₁ + h]'h_j_in_img := by
      simp only [epiPrefix_add]
      exact List.getElem_append_left h_j_in_img
    rw [hleft_eq, hright_eq]
    have hassoc : applyMorph (epiTile dir n) X =
        pre ++ (U ++ (U ++ applyMorph (epiTile dir n) rem)) := by
      rw [hImg_split]; simp only [List.append_assoc]
    -- Now split on `h < U.length` vs `U.length ≤ h < U.length + (t - 1)`
    by_cases hU : h < U.length
    · -- Inside the square `U ++ U`
      have h1 : (pre ++ (U ++ (U ++ applyMorph (epiTile dir n) rem)))[pre.length + h]'(by
          simp only [List.length_append]; omega) = U[h]'hU := by
        rw [getElem_append_right_eq pre _ rfl (by simp only [List.length_append]; omega)]
        exact List.getElem_append_left hU
      have h2 : (pre ++ (U ++ (U ++ applyMorph (epiTile dir n) rem)))[pre.length + U.length + h]'(by
          simp only [List.length_append]; omega) = U[h]'hU := by
        rw [getElem_append_right_eq pre _
          (by omega : pre.length + U.length + h = pre.length + (U.length + h))
          (by simp only [List.length_append]; omega)]
        rw [getElem_append_right_eq U _ rfl (by simp only [List.length_append]; omega)]
        exact List.getElem_append_left hU
      simp only [hassoc, i₁, j₁]
      rw [h1, h2]
    · -- Inside the shared `U_n` prefix of `U ++ applyMorph rem` and `applyMorph rem`
      set h' := h - U.length
      have hh' : h' < (epiPrefix dir n).length := by
        dsimp [h', L, t] at hh ⊢; omega
      have hUn_rem_len : (epiPrefix dir n).length ≤ (applyMorph (epiTile dir n) rem).length :=
        hUn_rem.length_le
      have h1 : (pre ++ (U ++ (U ++ applyMorph (epiTile dir n) rem)))[pre.length + h]'(by
          simp only [List.length_append]; omega) = (epiPrefix dir n)[h']'hh' := by
        rw [getElem_append_right_eq pre _ rfl (by simp only [List.length_append]; omega)]
        rw [getElem_append_right_eq U _ (by omega : h = U.length + h')
          (by simp only [List.length_append]; omega)]
        exact (List.IsPrefix.getElem hUn_Urem hh').symm
      have h2 : (pre ++ (U ++ (U ++ applyMorph (epiTile dir n) rem)))[pre.length + U.length + h]'(by
          simp only [List.length_append]; omega) = (epiPrefix dir n)[h']'hh' := by
        rw [getElem_append_right_eq pre _
          (by omega : pre.length + U.length + h = pre.length + (U.length + h))
          (by simp only [List.length_append]; omega)]
        rw [getElem_append_right_eq U _ rfl (by simp only [List.length_append]; omega)]
        rw [getElem_append_right_eq U _ (by omega : h = U.length + h') (by omega)]
        exact (List.IsPrefix.getElem hUn_rem hh').symm
      simp only [hassoc, i₁, j₁]
      rw [h1, h2]

/-! ### 4. Uniform Superlogarithmic Hamming Divergence (Theorem 1.3(b)) -/

/-- Hamming distance between two infinite words on `[0, N)`. -/
def hamming {α : Type*} [DecidableEq α] (u v : ℕ → α) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => u n ≠ v n)).card

theorem hamming_mono {α : Type*} [DecidableEq α] (u v : ℕ → α) {N M : ℕ} (h : N ≤ M) :
    hamming u v N ≤ hamming u v M :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Existence of a tile scale `n` with `M * K * t_n ≤ N < 2 * M * K * t_n`. -/
private theorem exists_episturmian_scale {D : ℕ} (dir : ℕ → Fin D) {M K N : ℕ}
    (hMK : 1 ≤ M * K) (hN : M * K ≤ N) :
    ∃ n : ℕ,
      M * K * ((epiPrefix dir n).length + 1) ≤ N ∧
      N < 2 * M * K * ((epiPrefix dir n).length + 1) := by
  have hex : ∃ n, N < M * K * ((epiPrefix dir n).length + 1) := by
    refine ⟨N, ?_⟩
    have h1 := epiPrefix_length_ge dir N
    nlinarith
  classical
  let n₁ := Nat.find hex
  have hn₁ : N < M * K * ((epiPrefix dir n₁).length + 1) := Nat.find_spec hex
  have hn₁_pos : 0 < n₁ := by
    by_contra h0
    have heq : n₁ = 0 := by omega
    rw [heq] at hn₁
    simp only [epiPrefix, List.length_nil, zero_add, mul_one] at hn₁
    omega
  let n := n₁ - 1
  have hn_succ : n + 1 = n₁ := by omega
  have hle : M * K * ((epiPrefix dir n).length + 1) ≤ N := by
    have hmin := Nat.find_min hex (show n < n₁ by omega)
    omega
  have hstep := epiPrefix_length_step dir n
  refine ⟨n, hle, ?_⟩
  rw [← hn_succ] at hn₁
  nlinarith

/-- Dyadic increment bound: for any separated word `w`, alphabet size `D`, and integer `M ≥ 1`,
there exists a uniform threshold `N₁` such that for all `N ≥ N₁`, all directive sequences `dir`,
all episturmian words `v` with directive `dir`, and all codings `τ`,
`hamming w (τ ∘ v) (2 * N) ≥ hamming w (τ ∘ v) N + M`. -/
theorem uniform_episturmian_dyadic_step {α : Type*} [DecidableEq α] {w : ℕ → α}
    (hw : Separated w) (D M : ℕ) (hM : 1 ≤ M) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N ≥ N₁, ∀ (dir : ℕ → Fin D) (v : ℕ → Fin D),
      IsEpisturmian dir v → ∀ (τ : Fin D → α),
        hamming w (fun n => τ (v n)) N + M ≤ hamming w (fun n => τ (v n)) (2 * N) := by
  set K := sqFreeBound D + 3
  have hK : 3 ≤ K := by dsimp [K]; omega
  have hMK : 1 ≤ M * K := by nlinarith
  set ε : ℝ := 1 / (8 * (M : ℝ) * (K : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := hw ε hε
  have h1_4MK : 1 ≤ 4 * M * K := by nlinarith
  refine ⟨max N₀ (4 * M * K), le_trans h1_4MK (le_max_right _ _), fun N hN dir v hv τ => ?_⟩
  have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_4MK : 4 * M * K ≤ N := (le_max_right _ _).trans hN
  have hN_MK : M * K ≤ N := by nlinarith
  obtain ⟨n, ht_le, ht_gt⟩ := exists_episturmian_scale dir hMK hN_MK
  set t := (epiPrefix dir n).length + 1
  have ht2 : 2 ≤ t := by
    by_contra ht1
    have ht_le1 : t ≤ 1 := by omega
    have hmul : 2 * M * K * t ≤ 2 * M * K * 1 := Nat.mul_le_mul_left (2 * M * K) ht_le1
    have hlt2 : 2 * M * K < 4 * M * K := by
      have : 4 * M * K = 2 * (2 * M * K) := by ring
      have hpos : 0 < 2 * M * K := by nlinarith
      omega
    omega
  set W := K * t
  -- In each of the `M` disjoint windows `[N + r*W, N + (r+1)*W) ⊂ [N, 2*N)`, there is a mismatch!
  have hhit : ∀ r < M, ∃ m, N + r * W ≤ m ∧ m < N + (r + 1) * W ∧ w m ≠ τ (v m) := by
    intro r hr
    obtain ⟨i, j, L, hai, hij, hjL, hL, hmv⟩ := episturmian_window_overlap hv n (N + r * W)
    have hjL' : j + L ≤ N + (r + 1) * W := by
      have hrW : r * W + W = (r + 1) * W := by ring
      change j + L ≤ N + r * W + W at hjL
      omega
    by_contra hall
    push Not at hall
    have hmw : Match w i j L := by
      intro h hh
      have hi_in : N + r * W ≤ i + h ∧ i + h < N + (r + 1) * W := by omega
      have hj_in : N + r * W ≤ j + h ∧ j + h < N + (r + 1) * W := by omega
      rw [hall (i + h) hi_in.1 hi_in.2, hall (j + h) hj_in.1 hj_in.2]
      exact congrArg τ (hmv h hh)
    have hj_ge_N₀ : N₀ ≤ j := by omega
    have hsep := hN₀ i j L hij hj_ge_N₀ hmw
    have hj_lt_2N : j < 2 * N := by
      have hMW : (r + 1) * W ≤ M * W := Nat.mul_le_mul_right W (by omega)
      have hMW_le_N : M * W ≤ N := by dsimp [W]; rw [← mul_assoc]; exact ht_le
      omega
    have hj_real : (j : ℝ) < 4 * (M : ℝ) * (K : ℝ) * (t : ℝ) := by
      have h1 : j < 4 * M * K * t := by
        have h4 : 4 * M * K * t = 2 * (2 * M * K * t) := by ring
        omega
      exact_mod_cast h1
    have hεj : ε * (j : ℝ) < (t : ℝ) / 2 := by
      dsimp [ε]
      have hpos_den : (0 : ℝ) < 8 * (M : ℝ) * (K : ℝ) := by positivity
      rw [one_div, inv_mul_lt_iff₀ hpos_den]
      linarith
    have hL_real : (L : ℝ) = ((j - i : ℕ) : ℝ) + ((t : ℝ) - 1) := by
      rw [hL, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  -- Collect the `M` distinct mismatches inside `[N, 2 * N)`
  classical
  let witness : Fin M → ℕ := fun r => Classical.choose (hhit r.val r.isLt)
  have hwit_spec : ∀ r : Fin M,
      N + r.val * W ≤ witness r ∧ witness r < N + (r.val + 1) * W ∧
      w (witness r) ≠ τ (v (witness r)) :=
    fun r => Classical.choose_spec (hhit r.val r.isLt)
  have hwit_inj : Function.Injective witness := by
    intro r₁ r₂ heq
    have h1 := hwit_spec r₁
    have h2 := hwit_spec r₂
    by_contra hne
    have hval : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have : (r₁.val + 1) * W ≤ r₂.val * W := Nat.mul_le_mul_right W (by omega)
      omega
    · have : (r₂.val + 1) * W ≤ r₁.val * W := Nat.mul_le_mul_right W (by omega)
      omega
  let S_old := (Finset.range N).filter (fun m => w m ≠ τ (v m))
  let S_new := Finset.univ.image witness
  have hdisj : Disjoint S_old S_new := by
    rw [Finset.disjoint_left]
    intro m hm_old hm_new
    rw [Finset.mem_filter, Finset.mem_range] at hm_old
    rw [Finset.mem_image] at hm_new
    obtain ⟨r, _, rfl⟩ := hm_new
    have h1 := (hwit_spec r).1
    omega
  have hsub : S_old ∪ S_new ⊆ (Finset.range (2 * N)).filter (fun m => w m ≠ τ (v m)) := by
    intro m hm
    rw [Finset.mem_union] at hm
    rcases hm with hm_old | hm_new
    · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega)) hm_old
    · rw [Finset.mem_image] at hm_new
      obtain ⟨r, _, rfl⟩ := hm_new
      obtain ⟨_, hlt, hne⟩ := hwit_spec r
      rw [Finset.mem_filter, Finset.mem_range]
      have hMW : (r.val + 1) * W ≤ M * W := Nat.mul_le_mul_right W (by omega)
      have hMW_le_N : M * W ≤ N := by dsimp [W]; rw [← mul_assoc]; exact ht_le
      exact ⟨by omega, hne⟩
  have hcard_union := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hwit_inj,
    Finset.card_univ, Fintype.card_fin] at hcard_union
  exact hcard_union

/-- Main Theorem 1.3(b) (Uniform Superlogarithmic Hamming Exclusion of All Episturmian Words):
for any separated word `w : ℕ → α`, alphabet size `D`, and constant `C : ℝ`, there exists `N₀`
such that for all `N ≥ N₀`, every directive sequence `dir : ℕ → Fin D`, every episturmian word
`v` with directive `dir`, and every coding `τ : Fin D → α`,
  `(hamming w (fun n => τ (v n)) N : ℝ) ≥ C * Real.log N`. -/
theorem uniform_episturmian_hamming {α : Type*} [DecidableEq α] {w : ℕ → α}
    (hw : Separated w) (D : ℕ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (dir : ℕ → Fin D) (v : ℕ → Fin D),
      IsEpisturmian dir v → ∀ (τ : Fin D → α),
        C * Real.log (N : ℝ) ≤ (hamming w (fun n => τ (v n)) N : ℝ) := by
  let M : ℕ := max 1 (Nat.ceil (2 * max C 0 * Real.log 2) + 1)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨N₁, hN₁_pos, hstep⟩ := uniform_episturmian_dyadic_step hw D M hM
  -- Induction on dyadic steps: `k * M ≤ hamming w coded (N₁ * 2 ^ k)`
  have hdyadic : ∀ (k : ℕ) (dir : ℕ → Fin D) (v : ℕ → Fin D),
      IsEpisturmian dir v → ∀ (τ : Fin D → α),
        k * M ≤ hamming w (fun n => τ (v n)) (N₁ * 2 ^ k) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro dir v hv τ
      have hge : N₁ ≤ N₁ * 2 ^ k := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        nlinarith
      have h1 := hstep (N₁ * 2 ^ k) hge dir v hv τ
      have h2 := ih dir v hv τ
      rw [show N₁ * 2 ^ (k + 1) = 2 * (N₁ * 2 ^ k) by rw [pow_succ]; ring, Nat.succ_mul]
      omega
  -- Choose `k₀` large enough that `2 * (Real.log N₁ + Real.log 2) ≤ k₀ * Real.log 2`
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * (Real.log (N₁ : ℝ) / Real.log 2 + 1) + 1)
  refine ⟨N₁ * 2 ^ k₀, fun N hN dir v hv τ => ?_⟩
  by_cases hC : C ≤ 0
  · have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have hp : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
      exact_mod_cast (show 1 ≤ N by nlinarith)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have h1 : C * Real.log (N : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hlog_nn
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hC
    -- Let `k` be the largest integer with `N₁ * 2 ^ k ≤ N`
    have hex : ∃ m, N < N₁ * 2 ^ m := by
      refine ⟨N, ?_⟩
      have h2 : N < 2 ^ N := Nat.lt_pow_self (n := N) (by decide : 1 < 2)
      nlinarith
    classical
    let m := Nat.find hex
    have hm_gt : N < N₁ * 2 ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have heq : m = 0 := by omega
      rw [heq] at hm_gt
      simp only [pow_zero, mul_one] at hm_gt
      have hp : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
      nlinarith
    let k := m - 1
    have hk_succ : k + 1 = m := by omega
    have hk_le : N₁ * 2 ^ k ≤ N := by
      have hmin := Nat.find_min hex (show k < m by omega)
      omega
    have hk_ge_k₀ : k₀ ≤ k := by
      by_contra hlt
      have hk1 : k + 1 ≤ k₀ := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
      rw [← hk_succ] at hm_gt
      nlinarith
    have hham_ge : k * M ≤ hamming w (fun n => τ (v n)) N :=
      (hdyadic k dir v hv τ).trans (hamming_mono w (fun n => τ (v n)) hk_le)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have hp : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
      exact_mod_cast (show 0 < N by nlinarith)
    have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
    -- Upper bound `Real.log N ≤ Real.log N₁ + (k + 1) * Real.log 2 ≤ 2 * k * Real.log 2`
    have hlogN : Real.log (N : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
      have hN_lt_R : (N : ℝ) < (N₁ : ℝ) * (2 : ℝ) ^ (k + 1) := by
        rw [← hk_succ] at hm_gt
        exact_mod_cast hm_gt
      have h1 : Real.log (N : ℝ) ≤ Real.log ((N₁ : ℝ) * (2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log hN_pos hN_lt_R.le
      rw [Real.log_mul hN₁_posR.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
        Real.log_pow] at h1
      push_cast at h1
      have hk_gt : 2 * (Real.log (N₁ : ℝ) / Real.log 2 + 1) < (k : ℝ) := by
        have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_k₀
        linarith
      have hmul := mul_lt_mul_of_pos_right hk_gt hlog2
      have hsimp : 2 * (Real.log (N₁ : ℝ) / Real.log 2 + 1) * Real.log 2 =
          2 * Real.log (N₁ : ℝ) + 2 * Real.log 2 := by
        field_simp
      rw [hsimp] at hmul
      have hlogN₁_nn : 0 ≤ Real.log (N₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hN₁_pos)
      linarith
    have hM_ge : 2 * C * Real.log 2 ≤ (M : ℝ) := by
      have hmaxC : max C 0 = C := max_eq_left hC.le
      have hceil : 2 * C * Real.log 2 ≤ (Nat.ceil (2 * max C 0 * Real.log 2) : ℝ) := by
        rw [hmaxC]
        exact Nat.le_ceil _
      have hleM : (Nat.ceil (2 * max C 0 * Real.log 2) : ℝ) ≤ (M : ℝ) := by
        have : Nat.ceil (2 * max C 0 * Real.log 2) ≤ M := by dsimp [M]; omega
        exact_mod_cast this
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc C * Real.log (N : ℝ)
        ≤ C * (2 * (k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hlogN hC.le
      _ = (k : ℝ) * (2 * C * Real.log 2) := by ring
      _ ≤ (k : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge hk_nn
      _ = ((k * M : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (hamming w (fun n => τ (v n)) N : ℝ) := by exact_mod_cast hham_ge

/-- Diophantine corollary: for any real number `x` obeying denominator-only Ridout
(`SmoothPartBound x b` in base `b ≥ 2`), `digit x hb` has uniform superlogarithmic Hamming
distance from all episturmian words on `Fin D` under arbitrary codings `Fin D → Fin b`. -/
theorem uniform_episturmian_hamming_of_smoothPartBound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) (D : ℕ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (dir : ℕ → Fin D) (v : ℕ → Fin D),
      IsEpisturmian dir v → ∀ (τ : Fin D → Fin b),
        C * Real.log (N : ℝ) ≤ (hamming (digit x hb) (fun n => τ (v n)) N : ℝ) :=
  uniform_episturmian_hamming (separated_of_smoothPartBound hb hbound) D C

end ComplexityThreshold
