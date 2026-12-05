import RauzyCertData
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace ComplexityThreshold

/-!
# Finite Rauzy Graph Lemma at Branching Surplus ≤ 2

Every finite strongly connected directed multigraph `(V, E, src, dst)` with branching surplus
`|E| - |V| ≤ 2` and no vertex of `indeg = outdeg = 1` (except possibly a 1-vertex multigraph)
has `|V| ≤ 4`. Ordering `V` by non-increasing outdegree produces an adjacency-count matrix in
`scReducedMatrices` (verified equal to `explicitScMatrices`), which permutes into one of the
19 canonical matrices in `canonMatrices`. Combining `canonMatrices_certified` with
`goCert_sound` proves `reduced_multigraph_hasGapWitness` for every 32-arc walk.
-/

/-- Witness predicate on an abstract walk `(vtx, edg)` of length `T` arcs. -/
def HasGapWitness {V E : Type*} (vtx : ℕ → V) (edg : ℕ → E) (T : ℕ) : Prop :=
  (∃ a b h : ℕ, a < b ∧ b ≤ T ∧ h ≤ a ∧ b - h ≤ a ∧ vtx a = vtx b ∧
      ∀ t < h, edg (a - 1 - t) = edg (b - 1 - t)) ∨
  (∃ a₁ b₁ h₁ a₂ b₂ h₂ a₃ b₃ h₃ : ℕ,
      (a₁ < b₁ ∧ b₁ ≤ T ∧ h₁ ≤ a₁ ∧ a₁ < b₁ - h₁ ∧ vtx a₁ = vtx b₁ ∧
        (∀ t < h₁, edg (a₁ - 1 - t) = edg (b₁ - 1 - t)) ∧
        (∀ t₁ t₂, a₁ ≤ t₁ → t₁ < t₂ → t₂ < b₁ - h₁ → edg t₁ ≠ edg t₂)) ∧
      (a₂ < b₂ ∧ b₂ ≤ T ∧ h₂ ≤ a₂ ∧ a₂ < b₂ - h₂ ∧ vtx a₂ = vtx b₂ ∧
        (∀ t < h₂, edg (a₂ - 1 - t) = edg (b₂ - 1 - t)) ∧
        (∀ t₁ t₂, a₂ ≤ t₁ → t₁ < t₂ → t₂ < b₂ - h₂ → edg t₁ ≠ edg t₂)) ∧
      (a₃ < b₃ ∧ b₃ ≤ T ∧ h₃ ≤ a₃ ∧ a₃ < b₃ - h₃ ∧ vtx a₃ = vtx b₃ ∧
        (∀ t < h₃, edg (a₃ - 1 - t) = edg (b₃ - 1 - t)) ∧
        (∀ t₁ t₂, a₃ ≤ t₁ → t₁ < t₂ → t₂ < b₃ - h₃ → edg t₁ ≠ edg t₂)) ∧
      (∀ t₁ t₂, a₁ ≤ t₁ → t₁ < b₁ - h₁ → a₂ ≤ t₂ → t₂ < b₂ - h₂ → edg t₁ ≠ edg t₂) ∧
      (∀ t₁ t₂, a₁ ≤ t₁ → t₁ < b₁ - h₁ → a₃ ≤ t₂ → t₂ < b₃ - h₃ → edg t₁ ≠ edg t₂) ∧
      (∀ t₁ t₂, a₂ ≤ t₁ → t₁ < b₂ - h₂ → a₃ ≤ t₂ → t₂ < b₃ - h₃ → edg t₁ ≠ edg t₂))

theorem hasGapWitness_mono {V E : Type*} {vtx : ℕ → V} {edg : ℕ → E} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) (hw : HasGapWitness vtx edg T₁) : HasGapWitness vtx edg T₂ := by
  rcases hw with ⟨a, b, h, h1, h2, h3, h4, h5, h6⟩ |
      ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃, g1, g2, g3, d12, d13, d23⟩
  · exact Or.inl ⟨a, b, h, h1, h2.trans hT, h3, h4, h5, h6⟩
  · exact Or.inr ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃,
      ⟨g1.1, g1.2.1.trans hT, g1.2.2⟩,
      ⟨g2.1, g2.2.1.trans hT, g2.2.2⟩,
      ⟨g3.1, g3.2.1.trans hT, g3.2.2⟩, d12, d13, d23⟩

/-- Pulling back `HasGapWitness` along injective vertex and edge maps. -/
theorem hasGapWitness_pullback {V₁ E₁ V₂ E₂ : Type*}
    (fV : V₁ → V₂) (hfV : Function.Injective fV)
    (fE : E₁ → E₂) (hfE : Function.Injective fE)
    {vtx : ℕ → V₁} {edg : ℕ → E₁} {T : ℕ}
    (hw : HasGapWitness (fun t => fV (vtx t)) (fun t => fE (edg t)) T) :
    HasGapWitness vtx edg T := by
  rcases hw with ⟨a, b, h, h1, h2, h3, h4, hv, he⟩ |
      ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃, g1, g2, g3, d12, d13, d23⟩
  · exact Or.inl ⟨a, b, h, h1, h2, h3, h4, hfV hv, fun t ht => hfE (he t ht)⟩
  · refine Or.inr ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2.1, hfV g1.2.2.2.2.1,
        fun t ht => hfE (g1.2.2.2.2.2.1 t ht),
        fun t₁ t₂ h1 h2 h3 h => g1.2.2.2.2.2.2 t₁ t₂ h1 h2 h3 (congrArg fE h)⟩
    · exact ⟨g2.1, g2.2.1, g2.2.2.1, g2.2.2.2.1, hfV g2.2.2.2.2.1,
        fun t ht => hfE (g2.2.2.2.2.2.1 t ht),
        fun t₁ t₂ h1 h2 h3 h => g2.2.2.2.2.2.2 t₁ t₂ h1 h2 h3 (congrArg fE h)⟩
    · exact ⟨g3.1, g3.2.1, g3.2.2.1, g3.2.2.2.1, hfV g3.2.2.2.2.1,
        fun t ht => hfE (g3.2.2.2.2.2.1 t ht),
        fun t₁ t₂ h1 h2 h3 h => g3.2.2.2.2.2.2 t₁ t₂ h1 h2 h3 (congrArg fE h)⟩
    · exact fun t₁ t₂ h1 h2 h3 h4 h => d12 t₁ t₂ h1 h2 h3 h4 (congrArg fE h)
    · exact fun t₁ t₂ h1 h2 h3 h4 h => d13 t₁ t₂ h1 h2 h3 h4 (congrArg fE h)
    · exact fun t₁ t₂ h1 h2 h3 h4 h => d23 t₁ t₂ h1 h2 h3 h4 (congrArg fE h)

section MatrixEnumeration

def sumList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumList xs

def colSum (M : AdjMat) (c : ℕ) : ℕ :=
  sumList (M.map (fun row => row.getD c 0))

def isStronglyConnected (M : AdjMat) : Bool :=
  let n := M.length
  let adj := M.map (fun row => (List.range n).filter (fun c => row.getD c 0 > 0))
  let reachFrom (s : ℕ) : Bool :=
    let step (vis : List ℕ) : List ℕ :=
      let nxt := vis.flatMap (fun u => adj.getD u [])
      (List.range n).filter (fun v => vis.contains v || nxt.contains v)
    let fin := (List.range n).foldl (fun vis _ => step vis) [s]
    fin.length == n
  (List.range n).all reachFrom

private def rowsGenAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _, 0 => []
  | len + 1, rem, _ + 1 =>
    (List.range (rem + 1)).flatMap (fun x =>
      (rowsGenAux len (rem - x) (rem - x + 1)).map (fun r => x :: r))

def genRowsExact (n rem : ℕ) : List (List ℕ) :=
  rowsGenAux n rem (rem + 1)

def addRowCap : List ℕ → List AdjMat → List (List ℕ) → List AdjMat
  | [], acc, _ => acc
  | cap, acc, rlist =>
    acc.flatMap (fun prefixM =>
      (rlist.filter (fun row =>
        let M' := prefixM ++ [row]
        (List.range cap.length).all (fun c => colSum M' c ≤ cap.getD c 0))).map
        (fun row => prefixM ++ [row]))

def matricesForProfile (n : ℕ) (prof : List ℕ) (cap : List ℕ) : List AdjMat :=
  let cands : List AdjMat :=
    prof.foldl (fun acc rsum =>
      let rlist := genRowsExact n rsum
      if cap.isEmpty then
        acc.flatMap (fun p => rlist.map (fun r => p ++ [r]))
      else
        addRowCap cap acc rlist) [[]]
  cands.filter (fun M =>
    let colsOk := (List.range n).all (fun c => colSum M c > 0)
    let redOk := n == 1 || (List.range n).all (fun i =>
      prof.getD i 0 ≥ 2 || colSum M i ≥ 2)
    colsOk && redOk && isStronglyConnected M)

def validProfiles : List (ℕ × List ℕ × List ℕ) :=
  [ (1, [1], []), (1, [2], []), (1, [3], []),
    (2, [2, 1], []), (2, [3, 1], []), (2, [2, 2], []),
    (3, [2, 1, 1], []), (3, [3, 1, 1], []), (3, [2, 2, 1], []),
    (4, [2, 2, 1, 1], [1, 1, 2, 2]) ]

def scReducedMatrices : List AdjMat :=
  validProfiles.flatMap (fun ⟨n, prof, cap⟩ => matricesForProfile n prof cap)

/-- Exhaustive profile-split enumeration produces the exact 34 matrices. -/
theorem scReducedMatrices_eq : scReducedMatrices = explicitScMatrices := by
  decide

end MatrixEnumeration

section CertificateSoundness

private theorem listPrefixEq_sound :
    ∀ {h : ℕ} {xs ys : List ℕ},
      listPrefixEq h xs ys = true →
      ∀ t < h, ∃ x, xs[t]? = some x ∧ ys[t]? = some x
  | 0, _, _, _, t, ht => by omega
  | _ + 1, [], _, hpf, _, _ => by simp [listPrefixEq] at hpf
  | _ + 1, _ :: _, [], hpf, _, _ => by simp [listPrefixEq] at hpf
  | k + 1, x :: xs, y :: ys, hpf, t, ht => by
      simp only [listPrefixEq, Bool.and_eq_true, beq_iff_eq] at hpf
      rcases hpf with ⟨rfl, hrest⟩
      cases t with
      | zero => exact ⟨x, rfl, rfl⟩
      | succ t' => exact listPrefixEq_sound hrest t' (by omega)

private theorem allDistinct_nodup :
    ∀ {l : List ℕ}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h
      have hnot : x ∉ xs := by
        intro hx
        exact h.1 (List.contains_iff_mem.mpr hx)
      exact List.nodup_cons.mpr ⟨hnot, allDistinct_nodup h.2⟩

private theorem head?_drop_eq {α : Type*} (l : List α) (k : ℕ) :
    (l.drop k).head? = l[k]? := by
  induction k generalizing l with
  | zero => cases l <;> simp
  | succ k ih => cases l <;> simp [ih]

/-- Matrix walk predicate of length `T` arcs on `M`. -/
def MatrixWalk (M : AdjMat) (vtx edg : ℕ → ℕ) (T : ℕ) : Prop :=
  vtx 0 < M.length ∧
  ∀ t < T, edg t < (edgesOfMatrix M).length ∧
    (edgesOfMatrix M)[edg t]? = some (vtx t, vtx (t + 1))

private def WInv (vtx edg : ℕ → ℕ) (T cur : ℕ) (rvs res : List ℕ) : Prop :=
  T ≤ 32 ∧
  cur = vtx T ∧
  rvs = (List.range (T + 1)).map (fun i => vtx (T - i)) ∧
  res = (List.range T).map (fun i => edg (T - 1 - i))

private theorem winv_init (vtx edg : ℕ → ℕ) :
    WInv vtx edg 0 (vtx 0) [vtx 0] [] := by
  refine ⟨by omega, rfl, ?_, ?_⟩ <;> simp [List.range_succ_eq_map]

private theorem winv_step {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hT : T < 32) (hw : WInv vtx edg T cur rvs res) :
    WInv vtx edg (T + 1) (vtx (T + 1)) (vtx (T + 1) :: rvs) (edg T :: res) := by
  rcases hw with ⟨_, _, hrvs, hres⟩
  refine ⟨by omega, rfl, ?_, ?_⟩
  · rw [hrvs]
    conv_rhs => rw [List.range_succ_eq_map]
    simp only [List.map_cons, Nat.sub_zero, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    congr 1
    omega
  · rw [hres]
    conv_rhs => rw [List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_sub_cancel, Nat.sub_zero, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    congr 1
    omega

private theorem winv_rvs_get? {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a : ℕ} (ha : a ≤ T) :
    rvs[T - a]? = some (vtx a) := by
  rcases hw with ⟨_, _, hrvs, _⟩
  rw [hrvs, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  omega

private theorem winv_res_drop_get? {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a t : ℕ} (ha : a ≤ T) (ht : t < a) :
    (res.drop (T - a))[t]? = some (edg (a - 1 - t)) := by
  rcases hw with ⟨_, _, _, hres⟩
  rw [List.getElem?_drop, hres, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  omega

private theorem checkSingle_sound {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a b h : ℕ}
    (hc : checkSingle T rvs res a b h = true) :
    a < b ∧ b ≤ T ∧ h ≤ a ∧ vtx a = vtx b ∧
      ∀ t < h, edg (a - 1 - t) = edg (b - 1 - t) := by
  simp only [checkSingle, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hab, hbT⟩, ha⟩, hm⟩
  rw [head?_drop_eq, head?_drop_eq, winv_rvs_get? hw (by omega), winv_rvs_get? hw hbT] at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  refine ⟨hab, hbT, ha, hm.1, ?_⟩
  intro t ht
  obtain ⟨x, hxb, hxa⟩ := listPrefixEq_sound hm.2 t ht
  rw [winv_res_drop_get? hw hbT (by omega)] at hxb
  rw [winv_res_drop_get? hw (by omega) (by omega)] at hxa
  have hx1 : edg (b - 1 - t) = x := Option.some.inj hxb
  have hx2 : edg (a - 1 - t) = x := Option.some.inj hxa
  exact hx2.trans hx1.symm

private theorem gapSlice_length {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a b h : ℕ} (hbT : b ≤ T) (_hg : a < b - h) :
    (gapSlice T res a b h).length = b - h - a := by
  rcases hw with ⟨_, _, _, hres⟩
  dsimp [gapSlice]
  have hres_len : res.length = T := by rw [hres, List.length_map, List.length_range]
  rw [List.length_take, List.length_drop, hres_len]
  omega

private theorem gapSlice_get? {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a b h : ℕ} (hbT : b ≤ T) (hg : a < b - h)
    {u : ℕ} (hu1 : a ≤ u) (hu2 : u < b - h) :
    (gapSlice T res a b h)[b - h - 1 - u]? = some (edg u) := by
  rcases hw with ⟨_, _, _, hres⟩
  dsimp [gapSlice]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hres, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  omega

private theorem nodup_three_gaps {g₁ g₂ g₃ : List ℕ} (hn : (g₁ ++ g₂ ++ g₃).Nodup) :
    g₁.Nodup ∧ g₂.Nodup ∧ g₃.Nodup ∧
      (∀ x ∈ g₁, x ∉ g₂) ∧ (∀ x ∈ g₁, x ∉ g₃) ∧ (∀ x ∈ g₂, x ∉ g₃) := by
  rw [List.nodup_append] at hn
  rcases hn with ⟨hn12, hn3, hd12_3⟩
  rw [List.nodup_append] at hn12
  rcases hn12 with ⟨hn1, hn2, hd12⟩
  refine ⟨hn1, hn2, hn3, ?_, ?_, ?_⟩
  · exact fun x hx hx2 => hd12 x hx x hx2 rfl
  · exact fun x hx hx3 => hd12_3 x (List.mem_append_left g₂ hx) x hx3 rfl
  · exact fun x hx hx3 => hd12_3 x (List.mem_append_right g₁ hx) x hx3 rfl

private theorem distinct_of_gapSlice_nodup {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res) {a b h : ℕ} (hbT : b ≤ T) (hg : a < b - h)
    (hn : (gapSlice T res a b h).Nodup) :
    ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ < b - h → edg t₁ ≠ edg t₂ := by
  intro t₁ t₂ h1 h12 h2 heq
  let i₁ := b - h - 1 - t₁
  let i₂ := b - h - 1 - t₂
  have hlen : (gapSlice T res a b h).length = b - h - a := gapSlice_length hw hbT hg
  have hi1 : i₁ < (gapSlice T res a b h).length := by omega
  have hi2 : i₂ < (gapSlice T res a b h).length := by omega
  have hg1 := gapSlice_get? hw hbT hg h1 (by omega)
  have hg2 := gapSlice_get? hw hbT hg (by omega) h2
  have hval : (gapSlice T res a b h)[i₁] = (gapSlice T res a b h)[i₂] := by
    have p1 : some (gapSlice T res a b h)[i₁] = some (edg t₁) := by
      rw [← List.getElem?_eq_getElem hi1]; exact hg1
    have p2 : some (gapSlice T res a b h)[i₂] = some (edg t₂) := by
      rw [← List.getElem?_eq_getElem hi2]; exact hg2
    exact Option.some.inj (p1.trans (by rw [heq]; exact p2.symm))
  have hpair : (gapSlice T res a b h).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hn
  have hne := List.pairwise_iff_getElem.mp hpair i₂ i₁ hi2 hi1 (by omega)
  exact hne hval.symm

private theorem disjoint_of_gapSlice_disjoint {vtx edg : ℕ → ℕ} {T cur : ℕ} {rvs res : List ℕ}
    (hw : WInv vtx edg T cur rvs res)
    {a₁ b₁ h₁ a₂ b₂ h₂ : ℕ} (hb1 : b₁ ≤ T) (hg1 : a₁ < b₁ - h₁)
    (hb2 : b₂ ≤ T) (hg2 : a₂ < b₂ - h₂)
    (hd : ∀ x ∈ gapSlice T res a₁ b₁ h₁, x ∉ gapSlice T res a₂ b₂ h₂) :
    ∀ t₁ t₂, a₁ ≤ t₁ → t₁ < b₁ - h₁ → a₂ ≤ t₂ → t₂ < b₂ - h₂ → edg t₁ ≠ edg t₂ := by
  intro t₁ t₂ h1l h1r h2l h2r heq
  have hm1 : edg t₁ ∈ gapSlice T res a₁ b₁ h₁ :=
    List.mem_of_getElem? (gapSlice_get? hw hb1 hg1 h1l h1r)
  have hm2 : edg t₂ ∈ gapSlice T res a₂ b₂ h₂ :=
    List.mem_of_getElem? (gapSlice_get? hw hb2 hg2 h2l h2r)
  rw [← heq] at hm2
  exact hd (edg t₁) hm1 hm2

private theorem mem_adjOfMatrix_of_edge {M : AdjMat} {e u v : ℕ}
    (he : e < (edgesOfMatrix M).length)
    (hm : (edgesOfMatrix M)[e]? = some (u, v))
    (hu : u < M.length) :
    (e, v) ∈ (adjOfMatrix M).getD u [] := by
  dsimp [adjOfMatrix]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  simp only [Option.map_some, Option.getD_some, List.mem_filterMap, List.mem_range]
  refine ⟨e, he, ?_⟩
  rw [hm]
  simp

private theorem goList_mem {adj : List (List (ℕ × ℕ))} {T : ℕ}
    {outs : List (ℕ × ℕ)} {cs : List CertNode} {rvs res : List ℕ}
    (hgo : goCert.goList adj T outs cs rvs res = true)
    {e nxt : ℕ} (hm : (e, nxt) ∈ outs) :
    ∃ c ∈ cs, goCert adj (T + 1) nxt (nxt :: rvs) (e :: res) c = true := by
  induction outs generalizing cs with
  | nil => simp at hm
  | cons p outs ih =>
      cases cs with
      | nil => simp [goCert.goList] at hgo
      | cons c cs' =>
          rcases p with ⟨e0, nxt0⟩
          simp only [goCert.goList, Bool.and_eq_true] at hgo
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq
            exact ⟨c, by simp, hgo.1⟩
          · obtain ⟨c', hc', hrec⟩ := ih hgo.2 hm'
            exact ⟨c', List.mem_cons_of_mem _ hc', hrec⟩

private theorem goCert_sound_aux :
    ∀ (rem : ℕ) (M : AdjMat) (vtx edg : ℕ → ℕ)
      (_hw : MatrixWalk M vtx edg 32)
      (T cur : ℕ) (rvs res : List ℕ) (c : CertNode),
      32 - T = rem →
      WInv vtx edg T cur rvs res →
      goCert (adjOfMatrix M) T cur rvs res c = true →
      HasGapWitness vtx edg 32
  | rem, M, vtx, edg, hw, T, cur, rvs, res, c, _hrem, hwinv, hcert => by
      cases c with
      | np a b h =>
          simp only [goCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
          obtain ⟨hab, hbT, ha, hv, he⟩ := checkSingle_sound hwinv hcert.1
          exact Or.inl ⟨a, b, h, hab, hbT.trans hwinv.1, ha, hcert.2, hv, he⟩
      | tr a₁ b₁ h₁ a₂ b₂ h₂ a₃ b₃ h₃ =>
          simp only [goCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
          rcases hcert with ⟨⟨⟨⟨⟨⟨hs1, hg1⟩, hs2⟩, hg2⟩, hs3⟩, hg3⟩, hdist⟩
          obtain ⟨hab1, hbT1, ha1, hv1, he1⟩ := checkSingle_sound hwinv hs1
          obtain ⟨hab2, hbT2, ha2, hv2, he2⟩ := checkSingle_sound hwinv hs2
          obtain ⟨hab3, hbT3, ha3, hv3, he3⟩ := checkSingle_sound hwinv hs3
          have hnodup := allDistinct_nodup hdist
          obtain ⟨hn1, hn2, hn3, hd12, hd13, hd23⟩ := nodup_three_gaps hnodup
          refine Or.inr ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨hab1, hbT1.trans hwinv.1, ha1, hg1, hv1, he1,
              distinct_of_gapSlice_nodup hwinv hbT1 hg1 hn1⟩
          · exact ⟨hab2, hbT2.trans hwinv.1, ha2, hg2, hv2, he2,
              distinct_of_gapSlice_nodup hwinv hbT2 hg2 hn2⟩
          · exact ⟨hab3, hbT3.trans hwinv.1, ha3, hg3, hv3, he3,
              distinct_of_gapSlice_nodup hwinv hbT3 hg3 hn3⟩
          · exact disjoint_of_gapSlice_disjoint hwinv hbT1 hg1 hbT2 hg2 hd12
          · exact disjoint_of_gapSlice_disjoint hwinv hbT1 hg1 hbT3 hg3 hd13
          · exact disjoint_of_gapSlice_disjoint hwinv hbT2 hg2 hbT3 hg3 hd23
      | br cs =>
          simp only [goCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
          have hT : T < 32 := hcert.1
          have he_spec := hw.2 T hT
          have hu_lt : vtx T < M.length := by
            rcases Nat.eq_zero_or_pos T with rfl | hTpos
            · exact hw.1
            · obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
              have hp := (hw.2 t (by omega)).2
              have hm := List.mem_of_getElem? hp
              dsimp [edgesOfMatrix] at hm
              simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hm
              rcases hm with ⟨u, _, v, hv, _, heq⟩
              cases heq
              exact hv
          have hmem : (edg T, vtx (T + 1)) ∈ (adjOfMatrix M).getD cur [] := by
            rw [hwinv.2.1]
            exact mem_adjOfMatrix_of_edge he_spec.1 he_spec.2 hu_lt
          obtain ⟨c', _, hc'⟩ := goList_mem hcert.2 hmem
          exact goCert_sound_aux (32 - (T + 1)) M vtx edg hw (T + 1) (vtx (T + 1))
            (vtx (T + 1) :: rvs) (edg T :: res) c' rfl (winv_step hT hwinv) hc'
termination_by rem => rem

theorem checkCert_sound {M : AdjMat} {c : CertNode} {vtx edg : ℕ → ℕ}
    (hw : MatrixWalk M vtx edg 32)
    (hcert : goCert (adjOfMatrix M) 0 (vtx 0) [vtx 0] [] c = true) :
    HasGapWitness vtx edg 32 :=
  goCert_sound_aux 32 M vtx edg hw 0 (vtx 0) [vtx 0] [] c rfl (winv_init vtx edg) hcert

end CertificateSoundness

section MultigraphBridge

/-- A walk `(vtx, edg)` of `T` arcs in a multigraph `(src, dst : E → V)`. -/
def IsGraphWalk {V E : Type*} (src dst : E → V) (vtx : ℕ → V) (edg : ℕ → E) (T : ℕ) : Prop :=
  ∀ t < T, src (edg t) = vtx t ∧ dst (edg t) = vtx (t + 1)

/-- Strong connectivity of a directed multigraph `(src, dst : E → V)`. -/
def StronglyConnected {V E : Type*} (src dst : E → V) : Prop :=
  ∀ u v : V, ∃ k : ℕ, ∃ (p : ℕ → V) (e : ℕ → E),
    p 0 = u ∧ p k = v ∧ IsGraphWalk src dst p e k

def outdeg {V E : Type*} [DecidableEq V] [Fintype E] (src : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => src e = v)).card

def indeg {V E : Type*} [DecidableEq V] [Fintype E] (dst : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => dst e = v)).card

private theorem sum_outdeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src : E → V) : ∑ v : V, outdeg src v = Fintype.card E := by
  classical
  simp only [outdeg]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card ?_
    ext e
    simp
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro e hu hv
    simp only [Finset.mem_filter] at hu hv
    exact huv (hu.2.symm.trans hv.2)

private theorem sum_indeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (dst : E → V) : ∑ v : V, indeg dst v = Fintype.card E := by
  classical
  simp only [indeg]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card ?_
    ext e
    simp
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro e hu hv
    simp only [Finset.mem_filter] at hu hv
    exact huv (hu.2.symm.trans hv.2)

private theorem outdeg_pos_of_sc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src dst : E → V} (hsc : StronglyConnected src dst) (hV : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ outdeg src v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have hc : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨w, hne⟩ := hex
  obtain ⟨k, p, e, hp0, hpk, hw⟩ := hsc v w
  cases k with
  | zero => exact False.elim (hne (hpk.symm.trans hp0))
  | succ k' =>
      have hsrc := (hw 0 (by omega)).1
      rw [hp0] at hsrc
      exact Finset.card_pos.mpr ⟨e 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩⟩

private theorem indeg_pos_of_sc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src dst : E → V} (hsc : StronglyConnected src dst) (hV : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ indeg dst v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have hc : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨w, hne⟩ := hex
  obtain ⟨k, p, e, hp0, hpk, hw⟩ := hsc w v
  cases k with
  | zero => exact False.elim (hne (hp0.symm.trans hpk))
  | succ k' =>
      have hdst := (hw k' (by omega)).2
      rw [hpk] at hdst
      exact Finset.card_pos.mpr ⟨e k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst⟩⟩

private theorem card_V_le_four {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src dst : E → V} (hsc : StronglyConnected src dst)
    (hsur : Fintype.card E ≤ Fintype.card V + 2)
    (hred : Fintype.card V = 1 ∨ ∀ v : V, 2 ≤ outdeg src v ∨ 2 ≤ indeg dst v) :
    Fintype.card V ≤ 4 := by
  rcases hred with h1 | hgt
  · omega
  · by_cases hc : Fintype.card V ≤ 1
    · omega
    · have hV2 : 2 ≤ Fintype.card V := by omega
      have h3 : 3 * Fintype.card V ≤ ∑ v : V, (outdeg src v + indeg dst v) := by
        calc 3 * Fintype.card V
            = ∑ _v : V, 3 := by simp [mul_comm]
          _ ≤ ∑ v : V, (outdeg src v + indeg dst v) := by
              apply Finset.sum_le_sum
              intro v _
              have ho := outdeg_pos_of_sc hsc hV2 v
              have hi := indeg_pos_of_sc hsc hV2 v
              rcases hgt v with h | h <;> omega
      rw [Finset.sum_add_distrib, sum_outdeg, sum_indeg] at h3
      omega

private theorem genRowsExact_complete :
    ∀ (len rem : ℕ) (row : List ℕ),
      row.length = len → sumList row = rem → row ∈ rowsGenAux len rem (rem + 1)
  | 0, 0, [], _, _ => by simp [rowsGenAux]
  | 0, _ + 1, [], _, hs => by simp [sumList] at hs
  | 0, _, _ :: _, hl, _ => by simp at hl
  | _ + 1, _, [], hl, _ => by simp at hl
  | len + 1, rem, x :: xs, hl, hs => by
      simp only [List.length_cons] at hl
      simp only [sumList] at hs
      have hxr : x < rem + 1 := by omega
      have hxrem : sumList xs = rem - x := by omega
      have hxs := genRowsExact_complete len (rem - x) xs (by omega) hxrem
      simp only [rowsGenAux, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x, hxr, xs, hxs, rfl⟩

private theorem colSum_prefix_le {M₁ M₂ : AdjMat} (c : ℕ) :
    colSum M₁ c ≤ colSum (M₁ ++ M₂) c := by
  simp only [colSum, List.map_append]
  have h : ∀ l₁ l₂ : List ℕ, sumList l₁ ≤ sumList (l₁ ++ l₂) := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [sumList]
    | cons a t ih => simp only [List.cons_append, sumList]; omega
  exact h _ _

private theorem foldl_rows_mem :
    ∀ (prof : List ℕ) (n : ℕ) (acc : List AdjMat) (p M : AdjMat),
      p ∈ acc →
      M.length = prof.length →
      (∀ i < prof.length, (M.getD i []).length = n ∧ sumList (M.getD i []) = prof.getD i 0) →
      p ++ M ∈ prof.foldl (fun a rsum =>
        a.flatMap (fun pr => (genRowsExact n rsum).map (fun r => pr ++ [r]))) acc
  | [], _, _, p, [], hp, _, _ => by simpa using hp
  | [], _, _, _, _ :: _, _, hm, _ => by simp at hm
  | _ :: _, _, _, _, [], _, hm, _ => by simp at hm
  | r :: rs, n, acc, p, row :: rows, hp, hm, hrows => by
      simp only [List.foldl_cons]
      have hr0 := hrows 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hr0
      have hrow_mem : row ∈ genRowsExact n r := genRowsExact_complete n r row hr0.1 hr0.2
      have hp_mem : p ++ [row] ∈ acc.flatMap (fun pr => (genRowsExact n r).map (fun rw => pr ++ [rw])) := by
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨p, hp, row, hrow_mem, rfl⟩
      have hrec := foldl_rows_mem rs n _ (p ++ [row]) rows hp_mem (by simpa using hm)
        (fun i hi => by simpa using hrows (i + 1) (by simpa using Nat.succ_lt_succ hi))
      simpa [List.append_assoc] using hrec

private theorem foldl_rows_cap_mem :
    ∀ (prof : List ℕ) (n : ℕ) (cap : List ℕ) (_hcap_ne : cap ≠ []) (acc : List AdjMat) (p M : AdjMat),
      p ∈ acc →
      M.length = prof.length →
      (∀ i < prof.length, (M.getD i []).length = n ∧ sumList (M.getD i []) = prof.getD i 0) →
      (∀ c < cap.length, colSum (p ++ M) c ≤ cap.getD c 0) →
      p ++ M ∈ prof.foldl (fun a rsum => addRowCap cap a (genRowsExact n rsum)) acc
  | [], _, _, _, _, p, [], hp, _, _, _ => by simpa using hp
  | [], _, _, _, _, _, _ :: _, _, hm, _, _ => by simp at hm
  | _ :: _, _, _, _, _, _, [], _, hm, _, _ => by simp at hm
  | r :: rs, n, cap, hcap_ne, acc, p, row :: rows, hp, hm, hrows, hbound => by
      simp only [List.foldl_cons]
      have hr0 := hrows 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hr0
      have hrow_mem : row ∈ genRowsExact n r := genRowsExact_complete n r row hr0.1 hr0.2
      have hbound_pref : ∀ c < cap.length, colSum (p ++ [row]) c ≤ cap.getD c 0 := by
        intro c hc
        have hle := colSum_prefix_le (M₁ := p ++ [row]) (M₂ := rows) c
        rw [List.append_assoc, List.singleton_append] at hle
        exact hle.trans (hbound c hc)
      have hp_mem : p ++ [row] ∈ addRowCap cap acc (genRowsExact n r) := by
        cases cap with
        | nil => exact False.elim (hcap_ne rfl)
        | cons c0 cs =>
            simp only [addRowCap, List.mem_flatMap, List.mem_map, List.mem_filter]
            refine ⟨p, hp, row, ⟨hrow_mem, ?_⟩, rfl⟩
            simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
            exact hbound_pref
      have hrec := foldl_rows_cap_mem rs n cap hcap_ne _ (p ++ [row]) rows hp_mem
        (by simpa using hm)
        (fun i hi => by simpa using hrows (i + 1) (by simpa using Nat.succ_lt_succ hi))
        (by simpa [List.append_assoc] using hbound)
      simpa [List.append_assoc] using hrec

private theorem mem_matricesForProfile {n : ℕ} {prof cap : List ℕ} {M : AdjMat}
    (hlen : M.length = n) (hplen : prof.length = n)
    (hrows : ∀ i < n, (M.getD i []).length = n ∧ sumList (M.getD i []) = prof.getD i 0)
    (hcap : cap = [] ∨ (∀ c < cap.length, colSum M c ≤ cap.getD c 0))
    (hcols : ∀ c < n, 0 < colSum M c)
    (hred : n = 1 ∨ ∀ i < n, 2 ≤ prof.getD i 0 ∨ 2 ≤ colSum M i)
    (hsc : isStronglyConnected M = true) :
    M ∈ matricesForProfile n prof cap := by
  dsimp [matricesForProfile]
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · rcases hcap with rfl | hb
    · simpa using foldl_rows_mem prof n [[]] [] M (List.mem_singleton_self _)
        (hlen.trans hplen.symm) (fun i hi => hrows i (hi.trans_eq hplen))
    · by_cases hce : cap = []
      · subst hce
        simpa using foldl_rows_mem prof n [[]] [] M (List.mem_singleton_self _)
          (hlen.trans hplen.symm) (fun i hi => hrows i (hi.trans_eq hplen))
      · have heq : (fun a rsum =>
            if cap.isEmpty then a.flatMap (fun p => (genRowsExact n rsum).map (fun r => p ++ [r]))
            else addRowCap cap a (genRowsExact n rsum)) =
            (fun a rsum => addRowCap cap a (genRowsExact n rsum)) := by
          funext a rsum
          have : cap.isEmpty = false := List.isEmpty_eq_false_iff.mpr hce
          simp [this]
        rw [heq]
        simpa using foldl_rows_cap_mem prof n cap hce [[]] [] M (List.mem_singleton_self _)
          (hlen.trans hplen.symm) (fun i hi => hrows i (hi.trans_eq hplen)) (by simpa using hb)
  · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hcols, ?_⟩, hsc⟩
    rcases hred with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr hr

/-- Every reduced strongly connected matrix with descending row sums is in `scReducedMatrices`. -/
private theorem mat_mem_scReducedMatrices {M : AdjMat} {n : ℕ}
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hlen : M.length = n)
    (hrowlen : ∀ i < n, (M.getD i []).length = n)
    (hdesc : ∀ i j, i ≤ j → j < n → sumList (M.getD j []) ≤ sumList (M.getD i []))
    (hrow_pos : ∀ i < n, 1 ≤ sumList (M.getD i []))
    (hsur : (∑ i ∈ Finset.range n, sumList (M.getD i [])) ≤ n + 2)
    (hcols : ∀ c < n, 1 ≤ colSum M c)
    (hcol_eq : (∑ c ∈ Finset.range n, colSum M c) = ∑ i ∈ Finset.range n, sumList (M.getD i []))
    (hred : n = 1 ∨ ∀ i < n, 2 ≤ sumList (M.getD i []) ∨ 2 ≤ colSum M i)
    (hsc : isStronglyConnected M = true) :
    M ∈ scReducedMatrices := by
  dsimp [scReducedMatrices, validProfiles]
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  let r0 := sumList (M.getD 0 [])
  have hr0_ge : 1 ≤ r0 := hrow_pos 0 (by omega)
  have hr0_le : r0 ≤ 3 := by
    have hmem0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsplit : r0 + ∑ i ∈ (Finset.range n).erase 0, sumList (M.getD i []) ≤ n + 2 := by
      rw [Finset.add_sum_erase (Finset.range n) (fun i => sumList (M.getD i [])) hmem0]
      exact hsur
    have hcard_er : ((Finset.range n).erase 0).card = n - 1 := by
      rw [Finset.card_erase_of_mem hmem0, Finset.card_range]
    have hrest : n - 1 ≤ ∑ i ∈ (Finset.range n).erase 0, sumList (M.getD i []) := by
      calc n - 1 = ((Finset.range n).erase 0).card := hcard_er.symm
        _ = ∑ _i ∈ (Finset.range n).erase 0, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => hrow_pos i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
    omega
  have hm_case : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hm_case with rfl | rfl | rfl | rfl
  · -- n = 1
    have h1 : r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
    rcases h1 with h1 | h1 | h1
    · refine ⟨(1, [1], []), Or.inl rfl, mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols (Or.inl rfl) hsc⟩
      intro i hi; have : i = 0 := by omega
      subst this; exact ⟨hrowlen 0 hi, h1⟩
    · refine ⟨(1, [2], []), Or.inr (Or.inl rfl), mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols (Or.inl rfl) hsc⟩
      intro i hi; have : i = 0 := by omega
      subst this; exact ⟨hrowlen 0 hi, h1⟩
    · refine ⟨(1, [3], []), Or.inr (Or.inr (Or.inl rfl)), mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols (Or.inl rfl) hsc⟩
      intro i hi; have : i = 0 := by omega
      subst this; exact ⟨hrowlen 0 hi, h1⟩
  · -- n = 2
    let r1 := sumList (M.getD 1 [])
    have hr1_ge : 1 ≤ r1 := hrow_pos 1 (by omega)
    have h01 : r1 ≤ r0 := hdesc 0 1 (by omega) (by omega)
    have hsum2 : r0 + r1 ≤ 4 := by simpa [Finset.sum_range_succ, r0, r1] using hsur
    have hnot11 : ¬(r0 = 1 ∧ r1 = 1) := by
      rintro ⟨e0, e1⟩
      rcases hred with h1 | hr
      · omega
      · have c0 := (hr 0 (by omega)).resolve_left (by omega)
        have c1 := (hr 1 (by omega)).resolve_left (by omega)
        have hs := hcol_eq
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
        omega
    have hcases : (r0 = 2 ∧ r1 = 1) ∨ (r0 = 3 ∧ r1 = 1) ∨ (r0 = 2 ∧ r1 = 2) := by omega
    rcases hcases with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
    · refine ⟨(2, [2, 1], []), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩
      · rcases hred with h | h; · omega
        exact Or.inr fun i hi => by
          match i with
          | 0 => exact Or.inl (by simp)
          | 1 =>
              rcases h 1 hi with h2 | h2
              · exact absurd h2 (by dsimp [r1] at e1; omega)
              · exact Or.inr h2
    · refine ⟨(2, [3, 1], []), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩
      · rcases hred with h | h; · omega
        exact Or.inr fun i hi => by
          match i with
          | 0 => exact Or.inl (by simp)
          | 1 =>
              rcases h 1 hi with h2 | h2
              · exact absurd h2 (by dsimp [r1] at e1; omega)
              · exact Or.inr h2
    · refine ⟨(2, [2, 2], []), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩
      · exact Or.inr fun i hi => by match i with | 0 => exact Or.inl (by simp) | 1 => exact Or.inl (by simp)
  · -- n = 3
    let r1 := sumList (M.getD 1 [])
    let r2 := sumList (M.getD 2 [])
    have hr1_ge : 1 ≤ r1 := hrow_pos 1 (by omega)
    have hr2_ge : 1 ≤ r2 := hrow_pos 2 (by omega)
    have h01 : r1 ≤ r0 := hdesc 0 1 (by omega) (by omega)
    have h12 : r2 ≤ r1 := hdesc 1 2 (by omega) (by omega)
    have hsum3 : r0 + r1 + r2 ≤ 5 := by simpa [Finset.sum_range_succ, add_assoc, r0, r1, r2] using hsur
    have hnot111 : ¬(r0 = 1 ∧ r1 = 1 ∧ r2 = 1) := by
      rintro ⟨e0, e1, e2⟩
      rcases hred with h1 | hr; · omega
      have c0 := (hr 0 (by omega)).resolve_left (by omega)
      have c1 := (hr 1 (by omega)).resolve_left (by omega)
      have c2 := (hr 2 (by omega)).resolve_left (by omega)
      have hs := hcol_eq
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
      omega
    have hcases : (r0 = 2 ∧ r1 = 1 ∧ r2 = 1) ∨ (r0 = 3 ∧ r1 = 1 ∧ r2 = 1) ∨ (r0 = 2 ∧ r1 = 2 ∧ r2 = 1) := by omega
    rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · refine ⟨(3, [2, 1, 1], []), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩ | 2 => exact ⟨hrowlen 2 hi, e2⟩
      · rcases hred with h | h; · omega
        exact Or.inr fun i hi => by
          match i with
          | 0 => exact Or.inl (by simp)
          | 1 =>
              rcases h 1 hi with h2 | h2
              · exact absurd h2 (by dsimp [r1] at e1; omega)
              · exact Or.inr h2
          | 2 =>
              rcases h 2 hi with h2 | h2
              · exact absurd h2 (by dsimp [r2] at e2; omega)
              · exact Or.inr h2
    · refine ⟨(3, [3, 1, 1], []), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩ | 2 => exact ⟨hrowlen 2 hi, e2⟩
      · rcases hred with h | h; · omega
        exact Or.inr fun i hi => by
          match i with
          | 0 => exact Or.inl (by simp)
          | 1 =>
              rcases h 1 hi with h2 | h2
              · exact absurd h2 (by dsimp [r1] at e1; omega)
              · exact Or.inr h2
          | 2 =>
              rcases h 2 hi with h2 | h2
              · exact absurd h2 (by dsimp [r2] at e2; omega)
              · exact Or.inr h2
    · refine ⟨(3, [2, 2, 1], []), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
        mem_matricesForProfile hlen rfl ?_ (Or.inl rfl) hcols ?_ hsc⟩
      · intro i hi; match i with | 0 => exact ⟨hrowlen 0 hi, e0⟩ | 1 => exact ⟨hrowlen 1 hi, e1⟩ | 2 => exact ⟨hrowlen 2 hi, e2⟩
      · rcases hred with h | h; · omega
        exact Or.inr fun i hi => by
          match i with
          | 0 => exact Or.inl (by simp)
          | 1 => exact Or.inl (by simp)
          | 2 =>
              rcases h 2 hi with h2 | h2
              · exact absurd h2 (by dsimp [r2] at e2; omega)
              · exact Or.inr h2
  · -- n = 4
    let r1 := sumList (M.getD 1 [])
    let r2 := sumList (M.getD 2 [])
    let r3 := sumList (M.getD 3 [])
    have hr1_ge : 1 ≤ r1 := hrow_pos 1 (by omega)
    have hr2_ge : 1 ≤ r2 := hrow_pos 2 (by omega)
    have hr3_ge : 1 ≤ r3 := hrow_pos 3 (by omega)
    have h01 : r1 ≤ r0 := hdesc 0 1 (by omega) (by omega)
    have h12 : r2 ≤ r1 := hdesc 1 2 (by omega) (by omega)
    have h23 : r3 ≤ r2 := hdesc 2 3 (by omega) (by omega)
    have hsum4 : r0 + r1 + r2 + r3 ≤ 6 := by
      simpa [Finset.sum_range_succ, add_assoc, r0, r1, r2, r3] using hsur
    have hr1_ge2 : 2 ≤ r1 := by
      by_contra hlt
      have hr1_1 : r1 = 1 := by omega
      have hr2_1 : r2 = 1 := by omega
      have hr3_1 : r3 = 1 := by omega
      rcases hred with h1 | hr; · omega
      have c1 := (hr 1 (by omega)).resolve_left (by omega)
      have c2 := (hr 2 (by omega)).resolve_left (by omega)
      have c3 := (hr 3 (by omega)).resolve_left (by omega)
      have c0 := hcols 0 (by omega)
      have hs := hcol_eq
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
      omega
    have e0 : r0 = 2 := by omega
    have e1 : r1 = 2 := by omega
    have e2 : r2 = 1 := by omega
    have e3 : r3 = 1 := by omega
    rcases hred with h1 | hr; · omega
    have hc2 : 2 ≤ colSum M 2 := (hr 2 (by omega)).resolve_left (by omega)
    have hc3 : 2 ≤ colSum M 3 := (hr 3 (by omega)).resolve_left (by omega)
    have hc0 : 1 ≤ colSum M 0 := hcols 0 (by omega)
    have hc1 : 1 ≤ colSum M 1 := hcols 1 (by omega)
    have hs := hcol_eq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
    have hcap4 : ∀ c < ([1, 1, 2, 2] : List ℕ).length, colSum M c ≤ [1, 1, 2, 2].getD c 0 := by
      intro c hc
      match c with
      | 0 => simp; omega
      | 1 => simp; omega
      | 2 => simp; omega
      | 3 => simp; omega
      | _ + 4 => simp at hc
    refine ⟨(4, [2, 2, 1, 1], [1, 1, 2, 2]),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))),
      mem_matricesForProfile hlen rfl ?_ (Or.inr hcap4) hcols ?_ hsc⟩
    · intro i hi
      match i with
      | 0 => exact ⟨hrowlen 0 hi, e0⟩
      | 1 => exact ⟨hrowlen 1 hi, e1⟩
      | 2 => exact ⟨hrowlen 2 hi, e2⟩
      | 3 => exact ⟨hrowlen 3 hi, e3⟩
    · exact Or.inr fun i hi => by
        match i with
        | 0 => exact Or.inl (by simp)
        | 1 => exact Or.inl (by simp)
        | 2 => exact Or.inr hc2
        | 3 => exact Or.inr hc3

end MultigraphBridge

section AbstractWalkReduction

private theorem sumList_ofFn_fin {n : ℕ} (f : Fin n → ℕ) :
    sumList (List.ofFn f) = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumList]
  | succ n ih =>
      rw [List.ofFn_succ, sumList, Fin.sum_univ_succ, ih (fun i => f i.succ)]

private theorem getD_ofFn_nat {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

private theorem isStronglyConnected_of_sc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (eV : V ≃ Fin n) (src dst : E → V) (M : AdjMat)
    (hM_len : M.length = n)
    (hM_entry : ∀ u v : Fin n, 0 < (M.getD u.val []).getD v.val 0 ↔ ∃ e : E, eV (src e) = u ∧ eV (dst e) = v)
    (hsc : StronglyConnected src dst) :
    isStronglyConnected M = true := by
  dsimp [isStronglyConnected]
  rw [hM_len]
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro s hs
  let adj := M.map (fun row => (List.range n).filter (fun c => row.getD c 0 > 0))
  let step : List ℕ → List ℕ := fun vis =>
    let nxt := vis.flatMap (fun u => adj.getD u [])
    (List.range n).filter (fun v => vis.contains v || nxt.contains v)
  let steps (k : ℕ) : List ℕ := (List.range k).foldl (fun vis _ => step vis) [s]
  have hadj_mem : ∀ u v : Fin n, v.val ∈ adj.getD u.val [] ↔ ∃ e : E, eV (src e) = u ∧ eV (dst e) = v := by
    intro u v
    have huM : u.val < M.length := by rw [hM_len]; exact u.isLt
    dsimp [adj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem huM]
    simp only [Option.map_some, Option.getD_some, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hpos⟩
      have h' : 0 < (M.getD u.val []).getD v.val 0 := by
        rw [List.getD_eq_getElem?_getD (l := M), List.getElem?_eq_getElem huM, Option.getD_some,
          List.getD_eq_getElem?_getD]
        exact hpos
      exact (hM_entry u v).mp h'
    · intro hex
      refine ⟨v.isLt, ?_⟩
      have h' := (hM_entry u v).mpr hex
      rw [List.getD_eq_getElem?_getD (l := M), List.getElem?_eq_getElem huM, Option.getD_some,
        List.getD_eq_getElem?_getD] at h'
      exact h'
  have hsteps_mono : ∀ k x, x ∈ steps k → x ∈ steps (k + 1) := by
    intro k x hx
    have hfold : steps (k + 1) = step (steps k) := by
      dsimp [steps]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    dsimp [step]
    rw [List.mem_filter]
    refine ⟨?_, Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr hx))⟩
    cases k with
    | zero =>
        simp only [steps, List.range_zero, List.foldl_nil, List.mem_singleton] at hx
        subst hx; exact List.mem_range.mpr hs
    | succ k' =>
        have hstep' : steps (k' + 1) = step (steps k') := by
          dsimp [steps]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep'] at hx
        exact (List.mem_filter.mp hx).1
  have hsteps_step : ∀ k u v (hu : u < n) (hv : v < n),
      u ∈ steps k → (∃ e : E, eV (src e) = ⟨u, hu⟩ ∧ eV (dst e) = ⟨v, hv⟩) → v ∈ steps (k + 1) := by
    intro k u v hu hv hmem hex
    have hfold : steps (k + 1) = step (steps k) := by
      dsimp [steps]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    dsimp [step]
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hv, Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr ?_))⟩
    rw [List.mem_flatMap]
    exact ⟨u, hmem, (hadj_mem ⟨u, hu⟩ ⟨v, hv⟩).mpr hex⟩
  have hsteps_ge : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ x, x ∈ steps k₁ → x ∈ steps k₂ := by
    intro k₁ k₂ hle x hx
    induction k₂ with
    | zero =>
        obtain rfl : k₁ = 0 := by omega
        exact hx
    | succ k₂ ih =>
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hx
        · exact hsteps_mono k₂ x (ih (by omega))
  have hnodup : ∀ t, (steps t).Nodup ∧ ∀ x ∈ steps t, x < n := by
    intro t
    induction t with
    | zero => simp [steps, hs]
    | succ t' _ =>
        have hfold : steps (t' + 1) = step (steps t') := by
          dsimp [steps]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold]
        dsimp [step]
        exact ⟨List.Nodup.filter _ List.nodup_range, fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1⟩
  have hlen_le : ∀ t, (steps t).length ≤ n := by
    intro t
    have hnd := (hnodup t).1
    have hsub : ∀ x ∈ steps t, x ∈ List.range n := fun x hx => List.mem_range.mpr ((hnodup t).2 x hx)
    have hc : (steps t).toFinset.card ≤ (Finset.range n).card := by
      apply Finset.card_le_card
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr ((hnodup t).2 x hx)
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
    exact hc
  have hstab : ∃ t < n, ∀ x ∈ steps (t + 1), x ∈ steps t := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ t ≤ n, t + 1 ≤ (steps t).length := by
      intro t
      induction t with
      | zero => intro _; simp [steps]
      | succ t ih =>
          intro ht
          have h1 := ih (by omega)
          obtain ⟨x, hx1, hx0⟩ := hno t (by omega)
          have hc : (steps t).toFinset.card < (steps (t + 1)).toFinset.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨x, List.mem_toFinset.mpr hx1, fun hx => hx0 (List.mem_toFinset.mp hx)⟩
            · intro y hy
              exact List.mem_toFinset.mpr (hsteps_mono t y (List.mem_toFinset.mp hy))
          rw [List.toFinset_card_of_nodup (hnodup t).1,
              List.toFinset_card_of_nodup (hnodup (t + 1)).1] at hc
          omega
    have hbad := hstrict n (le_refl n)
    have hle := hlen_le n
    omega
  obtain ⟨t, ht, hsub⟩ := hstab
  have hall_in : ∀ v < n, v ∈ steps n := by
    intro v hv
    obtain ⟨k, p, e, hp0, hpk, hwalk⟩ := hsc (eV.symm ⟨s, hs⟩) (eV.symm ⟨v, hv⟩)
    have hwalk_in : ∀ m ≤ k, (eV (p m)).val ∈ steps t := by
      intro m
      induction m with
      | zero =>
          intro _
          rw [hp0, Equiv.apply_symm_apply]
          exact hsteps_ge 0 t (Nat.zero_le t) s (by simp [steps])
      | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstepm := hwalk m (by omega)
          have hm1 : (eV (p (m + 1))).val ∈ steps (t + 1) :=
            hsteps_step t (eV (p m)).val (eV (p (m + 1))).val (eV (p m)).isLt (eV (p (m + 1))).isLt
              hprev ⟨e m, congrArg eV hstepm.1, congrArg eV hstepm.2⟩
          exact hsub _ hm1
    have hvk := hwalk_in k (le_refl k)
    rw [hpk, Equiv.apply_symm_apply] at hvk
    exact hsteps_ge t n ht.le v hvk
  have hge_len : n ≤ (steps n).length := by
    have hc : (Finset.range n).card ≤ (steps n).toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      exact List.mem_toFinset.mpr (hall_in x (Finset.mem_range.mp hx))
    rw [Finset.card_range, List.toFinset_card_of_nodup (hnodup n).1] at hc
    exact hc
  have hle_len := hlen_le n
  change (steps n).length = n
  omega

private theorem mem_explicitScMatrices_of_reduced_graph
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V)
    (eV : V ≃ Fin (Fintype.card V))
    (hsc : StronglyConnected src dst)
    (hn1 : 1 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 4)
    (hsur : Fintype.card E ≤ Fintype.card V + 2)
    (hdesc : ∀ i j : Fin (Fintype.card V), i ≤ j →
      outdeg src (eV.symm j) ≤ outdeg src (eV.symm i))
    (hout_pos : ∀ v : V, 1 ≤ outdeg src v)
    (hin_pos : ∀ v : V, 1 ≤ indeg dst v)
    (hred : Fintype.card V = 1 ∨ ∀ v : V, 2 ≤ outdeg src v ∨ 2 ≤ indeg dst v) :
    let n := Fintype.card V
    let M : AdjMat := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      (Finset.univ.filter fun e : E => eV (src e) = i ∧ eV (dst e) = j).card
    M ∈ explicitScMatrices := by
  intro n M
  rw [← scReducedMatrices_eq]
  have hM_len : M.length = n := by simp [M]
  have hM_row_len : ∀ i < n, (M.getD i []).length = n := by
    intro i hi
    simp only [M, getD_ofFn_nat _ [] i hi, List.length_ofFn]
  have hM_entry : ∀ u v : Fin n, (M.getD u.val []).getD v.val 0 =
      (Finset.univ.filter fun e : E => eV (src e) = u ∧ eV (dst e) = v).card := by
    intro u v
    simp only [M, getD_ofFn_nat _ [] u.val u.isLt, getD_ofFn_nat _ 0 v.val v.isLt]
  have hM_row_sum : ∀ i : Fin n, sumList (M.getD i.val []) = outdeg src (eV.symm i) := by
    intro i
    classical
    simp only [M, getD_ofFn_nat _ [] i.val i.isLt, sumList_ofFn_fin, outdeg]
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨j, hj1, _⟩; exact hj1
      · intro hs; exact ⟨eV (dst e), hs, (eV.symm_apply_apply (dst e)).symm⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro e ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.2.symm.trans hb.2.2)
  have hM_col_sum : ∀ j : Fin n, colSum M j.val = indeg dst (eV.symm j) := by
    intro j
    classical
    dsimp [colSum]
    have hmap : M.map (fun row => row.getD j.val 0) =
        List.ofFn (fun i : Fin n => (M.getD i.val []).getD j.val 0) := by
      dsimp [M]
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp_apply, getD_ofFn_nat _ [] i.val i.isLt]
    rw [hmap, sumList_ofFn_fin]
    simp_rw [hM_entry]
    dsimp [indeg]
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨i, _, hi2⟩; exact hi2
      · intro hd; exact ⟨eV (src e), (eV.symm_apply_apply (src e)).symm, hd⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro e ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.1.symm.trans hb.2.1)
  have hM_sc : isStronglyConnected M = true := by
    apply isStronglyConnected_of_sc eV src dst M hM_len _ hsc
    intro u v
    rw [hM_entry u v, Finset.card_pos]
    exact ⟨fun ⟨e, he⟩ => ⟨e, (Finset.mem_filter.mp he).2⟩,
      fun ⟨e, he⟩ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩⟩
  have hsum_row : ∑ i ∈ Finset.range n, sumList (M.getD i []) = Fintype.card E := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => sumList (M.getD i []))]
    simp_rw [hM_row_sum]
    have hb : ∑ i : Fin n, outdeg src (eV.symm i) = ∑ v : V, outdeg src v :=
      Equiv.sum_comp eV.symm (outdeg src)
    rw [hb, sum_outdeg]
  have hsum_col : ∑ c ∈ Finset.range n, colSum M c = Fintype.card E := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => colSum M c)]
    simp_rw [hM_col_sum]
    have hb : ∑ j : Fin n, indeg dst (eV.symm j) = ∑ v : V, indeg dst v :=
      Equiv.sum_comp eV.symm (indeg dst)
    rw [hb, sum_indeg]
  have hsur' : ∑ i ∈ Finset.range n, sumList (M.getD i []) ≤ n + 2 := by rw [hsum_row]; exact hsur
  have hcol_eq' : ∑ c ∈ Finset.range n, colSum M c = ∑ i ∈ Finset.range n, sumList (M.getD i []) := by
    rw [hsum_col, hsum_row]
  refine mat_mem_scReducedMatrices hn1 hn4 hM_len hM_row_len ?_ ?_ hsur' ?_ hcol_eq' ?_ hM_sc
  · intro i j hij hj
    have hr_i := hM_row_sum ⟨i, by omega⟩
    have hr_j := hM_row_sum ⟨j, hj⟩
    dsimp only at hr_i hr_j
    rw [hr_i, hr_j]
    exact hdesc ⟨i, by omega⟩ ⟨j, hj⟩ hij
  · intro i hi
    have hr_i := hM_row_sum ⟨i, hi⟩
    dsimp only at hr_i
    rw [hr_i]
    exact hout_pos (eV.symm ⟨i, hi⟩)
  · intro c hc
    have hc_c := hM_col_sum ⟨c, hc⟩
    dsimp only at hc_c
    rw [hc_c]
    exact hin_pos (eV.symm ⟨c, hc⟩)
  · rcases hred with h1 | hr
    · exact Or.inl h1
    · exact Or.inr fun i hi => by
        have hr_i := hM_row_sum ⟨i, hi⟩
        have hc_i := hM_col_sum ⟨i, hi⟩
        dsimp only at hr_i hc_i
        rw [hr_i, hc_i]
        exact hr (eV.symm ⟨i, hi⟩)

private noncomputable def sortVerticesDesc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src : E → V) :
    { eV : V ≃ Fin (Fintype.card V) //
      ∀ i j : Fin (Fintype.card V), i ≤ j →
        outdeg src (eV.symm j) ≤ outdeg src (eV.symm i) } := by
  classical
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let r : V → V → Prop := fun u v =>
    outdeg src v < outdeg src u ∨ (outdeg src v = outdeg src u ∧ e0 u ≤ e0 v)
  have hr_total : Std.Total r := ⟨fun u v => by
    dsimp [r]
    rcases lt_trichotomy (outdeg src v) (outdeg src u) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (e0 u) (e0 v) with hl | hr'
      · exact Or.inl (Or.inr ⟨h, hl⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hr'⟩)
    · exact Or.inr (Or.inl h)⟩
  have hr_trans : IsTrans V r := ⟨fun a b c hab hbc => by
    dsimp [r] at hab hbc ⊢
    rcases hab with h1 | ⟨h1e, h1l⟩ <;> rcases hbc with h2 | ⟨h2e, h2l⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h2e.trans h1e, h1l.trans h2l⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba => by
    dsimp [r] at hab hba
    rcases hab with h1 | ⟨h1e, h1l⟩ <;> rcases hba with h2 | ⟨h2e, h2l⟩
    · omega
    · omega
    · omega
    · exact e0.injective (le_antisymm h1l h2l)⟩
  let l : List V := Finset.univ.sort r
  have hl_nd : l.Nodup := Finset.sort_nodup Finset.univ r
  have hl_mem : ∀ v : V, v ∈ l := fun v => (Finset.mem_sort r).mpr (Finset.mem_univ v)
  have hl_len : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl_nd]
    congr 1
    ext v
    simp [hl_mem v]
  let getFin : Fin (Fintype.card V) → V := fun i => l.get (Fin.cast hl_len.symm i)
  have hget_inj : Function.Injective getFin := by
    intro i j hij
    have he := hl_nd.get_inj_iff.mp hij
    exact Fin.ext (by simpa using congrArg Fin.val he)
  let eV_inv := Equiv.ofBijective getFin ((Fintype.bijective_iff_injective_and_card getFin).mpr
    ⟨hget_inj, by simp⟩)
  let eV := eV_inv.symm
  refine ⟨eV, fun i j hij => ?_⟩
  change outdeg src (getFin j) ≤ outdeg src (getFin i)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpair : l.Pairwise r := Finset.pairwise_sort Finset.univ r
    have hrel := List.pairwise_iff_get.mp hpair (Fin.cast hl_len.symm i) (Fin.cast hl_len.symm j) hlt
    rcases hrel with h | ⟨heq, _⟩
    · exact h.le
    · exact heq.le

private theorem permuteMat_entry {n : ℕ} (p : List ℕ) (M : AdjMat) (u v : Fin n)
    (hp_len : p.length = n) (_hp_lt : ∀ x ∈ p, x < n) (_hM_len : M.length = n)
    (_hM_row : ∀ i < n, (M.getD i []).length = n) :
    let ep_u : ℕ := p.getD u.val 0
    let ep_v : ℕ := p.getD v.val 0
    ((permuteMat p M).getD u.val []).getD v.val 0 = (M.getD ep_u []).getD ep_v 0 := by
  intro ep_u ep_v
  have hu : u.val < p.length := by omega
  have hv : v.val < p.length := by omega
  dsimp [permuteMat]
  rw [List.getD_eq_getElem?_getD (l := p.map _), List.getElem?_map, List.getElem?_eq_getElem hu]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD (l := p.map _), List.getElem?_map, List.getElem?_eq_getElem hv]
  simp only [Option.map_some, Option.getD_some, ep_u, ep_v, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv]

private theorem list_count_flatMap {α β : Type*} [DecidableEq β]
    (x : β) (f : α → List β) (l : List α) :
    (l.flatMap f).count x = sumList (l.map (fun a => (f a).count x)) := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [List.flatMap_cons, List.count_append, sumList, ih]

private theorem fin_filter_card_eq_count {α : Type*} [DecidableEq α]
    (l : List α) (a : α) :
    (Finset.univ.filter fun idx : Fin l.length => l[idx] = a).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.count_cons, Finset.card_filter]
      change (∑ i : Fin (xs.length + 1), if (x :: xs)[i.val] = a then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      have htail : (∑ i : Fin xs.length, if xs[i.val] = a then 1 else 0) = xs.count a := by
        rw [Finset.card_filter] at ih
        exact ih
      rw [htail]
      by_cases hx : x = a
      · simp [hx, add_comm]
      · simp [hx]

private theorem count_edgesOfMatrix {M : AdjMat} {n : ℕ}
    (hM_len : M.length = n) (_hM_row : ∀ i < n, (M.getD i []).length = n)
    (u v : Fin n) :
    (Finset.univ.filter fun idx : Fin (edgesOfMatrix M).length =>
      (edgesOfMatrix M)[idx] = (u.val, v.val)).card = (M.getD u.val []).getD v.val 0 := by
  rw [fin_filter_card_eq_count]
  dsimp [edgesOfMatrix]
  rw [hM_len, list_count_flatMap]
  have hrow_count : ∀ u0 < n,
      ((List.range n).flatMap (fun v0 => List.replicate ((M.getD u0 []).getD v0 0) (u0, v0))).count
        (u.val, v.val) = if u0 = u.val then (M.getD u.val []).getD v.val 0 else 0 := by
    intro u0 hu0
    rw [list_count_flatMap]
    have hmap : (List.range n).map (fun v0 =>
        (List.replicate ((M.getD u0 []).getD v0 0) (u0, v0)).count (u.val, v.val)) =
        (List.range n).map (fun v0 =>
          if u0 = u.val ∧ v0 = v.val then (M.getD u.val []).getD v.val 0 else 0) := by
      apply List.map_congr_left
      intro v0 _
      rw [List.count_replicate]
      by_cases h1 : u0 = u.val <;> by_cases h2 : v0 = v.val <;> simp [h1, h2]
    rw [hmap]
    clear hmap
    have hsum : ∀ (l : List ℕ), l.Nodup →
        sumList (l.map (fun v0 => if u0 = u.val ∧ v0 = v.val then (M.getD u.val []).getD v.val 0 else 0)) =
        if u0 = u.val ∧ v.val ∈ l then (M.getD u.val []).getD v.val 0 else 0 := by
      intro l hl
      induction l with
      | nil => simp [sumList]
      | cons y ys ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, sumList, ih hl.2, List.mem_cons]
          by_cases hu : u0 = u.val <;> by_cases hy : y = v.val
          · subst hy; simp [hu, hl.1]
          · simp [hu, hy, Ne.symm hy]
          · simp [hu, hy]
          · simp [hu, hy, Ne.symm hy]
    rw [hsum (List.range n) List.nodup_range]
    simp [v.isLt]
  have hmap_outer : (List.range n).map (fun u0 =>
      ((List.range n).flatMap (fun v0 => List.replicate ((M.getD u0 []).getD v0 0) (u0, v0))).count
        (u.val, v.val)) =
      (List.range n).map (fun u0 => if u0 = u.val then (M.getD u.val []).getD v.val 0 else 0) := by
    apply List.map_congr_left
    intro u0 hu0
    exact hrow_count u0 (List.mem_range.mp hu0)
  rw [hmap_outer]
  have hsum2 : ∀ (l : List ℕ), l.Nodup →
      sumList (l.map (fun u0 => if u0 = u.val then (M.getD u.val []).getD v.val 0 else 0)) =
      if u.val ∈ l then (M.getD u.val []).getD v.val 0 else 0 := by
    intro l hl
    induction l with
    | nil => simp [sumList]
    | cons y ys ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, sumList, ih hl.2, List.mem_cons]
        by_cases hy : y = u.val
        · subst hy; simp [hl.1]
        · simp [hy, Ne.symm hy]
  rw [hsum2 (List.range n) List.nodup_range]
  simp [u.isLt]

private theorem edgesOfMatrix_lt {M : AdjMat} {n : ℕ} (hM_len : M.length = n)
    {idx : Fin (edgesOfMatrix M).length} :
    (edgesOfMatrix M)[idx].1 < n ∧ (edgesOfMatrix M)[idx].2 < n := by
  let a := (edgesOfMatrix M)[idx].1
  let b := (edgesOfMatrix M)[idx].2
  have hm : (a, b) ∈ edgesOfMatrix M := by
    change (edgesOfMatrix M)[idx] ∈ edgesOfMatrix M
    exact List.getElem_mem idx.isLt
  dsimp [edgesOfMatrix] at hm
  rw [hM_len] at hm
  simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hm
  rcases hm with ⟨u, hu, v, hv, _, heq⟩
  cases heq
  exact ⟨hu, hv⟩

/-- **Finite Rauzy Graph Lemma at Branching Surplus ≤ 2:**
Every finite strongly connected multigraph `(src dst : E → V)` with `|E| - |V| ≤ 2` and no vertex
of `indeg = outdeg = 1` (except possibly when `|V| = 1`) forces `HasGapWitness` on every
32-arc walk. -/
theorem reduced_multigraph_hasGapWitness {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V)
    (hsc : StronglyConnected src dst)
    (hsur : Fintype.card E ≤ Fintype.card V + 2)
    (hred : Fintype.card V = 1 ∨ ∀ v : V, 2 ≤ outdeg src v ∨ 2 ≤ indeg dst v)
    (vtx : ℕ → V) (edg : ℕ → E) (hwalk : IsGraphWalk src dst vtx edg 32) :
    HasGapWitness vtx edg 32 := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨vtx 0⟩
  have hn4 : Fintype.card V ≤ 4 := card_V_le_four hsc hsur hred
  have hout_pos : ∀ v : V, 1 ≤ outdeg src v := by
    intro v
    by_cases hv1 : Fintype.card V = 1
    · have hv0 : v = vtx 0 := Fintype.card_le_one_iff.mp (by omega) v (vtx 0)
      rw [hv0]
      exact Finset.card_pos.mpr ⟨edg 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hwalk 0 (by omega)).1⟩⟩
    · exact outdeg_pos_of_sc hsc (by omega) v
  have hin_pos : ∀ v : V, 1 ≤ indeg dst v := by
    intro v
    by_cases hv1 : Fintype.card V = 1
    · have hv0 : v = vtx 1 := Fintype.card_le_one_iff.mp (by omega) v (vtx 1)
      rw [hv0]
      exact Finset.card_pos.mpr ⟨edg 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hwalk 0 (by omega)).2⟩⟩
    · exact indeg_pos_of_sc hsc (by omega) v
  obtain ⟨e₀, he₀⟩ := sortVerticesDesc src
  let n := Fintype.card V
  let M₀ : AdjMat := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    (Finset.univ.filter fun e : E => e₀ (src e) = i ∧ e₀ (dst e) = j).card
  have hM₀_mem : M₀ ∈ explicitScMatrices :=
    mem_explicitScMatrices_of_reduced_graph src dst e₀ hsc hn1 hn4 hsur he₀ hout_pos hin_pos hred
  obtain ⟨k, hk, hMk⟩ := List.getElem_of_mem hM₀_mem
  have hzip_len : explicitScMatrices.length = permFor34.length := by decide
  have hk2 : k < permFor34.length := by omega
  have hp_all := List.all_eq_true.mp permFor34_ok
  have hpair_mem : (M₀, permFor34[k]'hk2) ∈ List.zip explicitScMatrices permFor34 := by
    rw [← hMk]
    refine List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩
    · rw [List.length_zip]; omega
    · simp
  have hpk := hp_all _ hpair_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpk
  rcases hpk with ⟨⟨⟨⟨hci_lt, hp_len⟩, hp_nd⟩, hp_all_lt⟩, hperm_eq⟩
  let ci := (permFor34[k]'hk2).1
  let p := (permFor34[k]'hk2).2
  let M' := canonMatrices.getD ci []
  have hM'_mem : M' ∈ canonMatrices := by
    dsimp [M']
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci_lt]
    exact List.getElem_mem hci_lt
  change permuteMat p M₀ = M' at hperm_eq
  have hp_len_n : p.length = n := by simpa [M₀] using hp_len
  have hp_nodup : p.Nodup := allDistinct_nodup hp_nd
  let f_p : Fin n → Fin n := fun i =>
    ⟨p[i.val]'(by omega), by
      have hm := List.all_eq_true.mp hp_all_lt
      have hpi : i.val < p.length := by omega
      simpa [M₀] using hm (p[i.val]'hpi) (List.getElem_mem hpi)⟩
  have hf_inj : Function.Injective f_p := by
    intro a b hab
    have hval : p[a.val]'(by omega) = p[b.val]'(by omega) := congrArg Fin.val hab
    have hpair : p.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hp_nodup
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hpair a.val b.val (by omega) (by omega) hlt hval
    · exact List.pairwise_iff_getElem.mp hpair b.val a.val (by omega) (by omega) hlt hval.symm
  let ep : Fin n ≃ Fin n := Equiv.ofBijective f_p
    ((Fintype.bijective_iff_injective_and_card f_p).mpr ⟨hf_inj, by simp⟩)
  let eV : V ≃ Fin n := e₀.trans ep.symm
  have hM'_len : M'.length = n := by
    rw [← hperm_eq, permuteMat, List.length_map, hp_len_n]
  have hM'_row : ∀ i < n, (M'.getD i []).length = n := by
    intro i hi
    rw [← hperm_eq, permuteMat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    simp [hp_len_n]
  have hM'_entry : ∀ u v : Fin n, (M'.getD u.val []).getD v.val 0 =
      (Finset.univ.filter fun e : E => eV (src e) = u ∧ eV (dst e) = v).card := by
    intro u v
    rw [← hperm_eq]
    rw [permuteMat_entry p M₀ u v hp_len_n (fun x hx => by
      simpa [M₀] using (List.all_eq_true.mp hp_all_lt x hx)) (by simp [M₀])
      (fun i hi => by simp only [M₀, getD_ofFn_nat _ [] i hi, List.length_ofFn])]
    have hu_val : p.getD u.val 0 = (ep u).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hv_val : p.getD v.val 0 = (ep v).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hu_val, hv_val]
    simp only [M₀, getD_ofFn_nat _ [] (ep u).val (ep u).isLt,
      getD_ofFn_nat _ 0 (ep v).val (ep v).isLt, Fin.eta]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eV, Equiv.trans_apply,
      Equiv.symm_apply_eq]
  let toPairE : E → Fin n × Fin n := fun e => (eV (src e), eV (dst e))
  let toPairIdx : Fin (edgesOfMatrix M').length → Fin n × Fin n := fun idx =>
    ⟨⟨(edgesOfMatrix M')[idx].1, (edgesOfMatrix_lt hM'_len).1⟩,
     ⟨(edgesOfMatrix M')[idx].2, (edgesOfMatrix_lt hM'_len).2⟩⟩
  have hfiber_eq : ∀ p : Fin n × Fin n,
      Fintype.card { e : E // toPairE e = p } =
      Fintype.card { idx : Fin (edgesOfMatrix M').length // toPairIdx idx = p } := by
    rintro ⟨u, v⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hL : (Finset.univ.filter fun e : E => toPairE e = (u, v)).card =
        (M'.getD u.val []).getD v.val 0 := by
      rw [hM'_entry u v]
      congr 1
    have hR : (Finset.univ.filter fun idx : Fin (edgesOfMatrix M').length =>
        toPairIdx idx = (u, v)).card = (M'.getD u.val []).getD v.val 0 := by
      rw [← count_edgesOfMatrix hM'_len hM'_row u v]
      exact congrArg Finset.card (Finset.filter_congr fun idx _ => by
        simp [toPairIdx, Prod.ext_iff, Fin.ext_iff])
    exact hL.trans hR.symm
  let fiberEquiv : ∀ p : Fin n × Fin n,
      { e : E // toPairE e = p } ≃ { idx : Fin (edgesOfMatrix M').length // toPairIdx idx = p } :=
    fun p => Fintype.equivOfCardEq (hfiber_eq p)
  let eE : E ≃ Fin (edgesOfMatrix M').length :=
    (Equiv.sigmaFiberEquiv toPairE).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv toPairIdx))
  have heE_spec : ∀ e : E, toPairIdx (eE e) = toPairE e := by
    intro e
    dsimp [eE, Equiv.sigmaCongrRight, Equiv.sigmaFiberEquiv]
    exact ((fiberEquiv (toPairE e)) ⟨e, rfl⟩).property
  let vtx' : ℕ → ℕ := fun t => (eV (vtx t)).val
  let edg' : ℕ → ℕ := fun t => (eE (edg t)).val
  have hwalk' : MatrixWalk M' vtx' edg' 32 := by
    refine ⟨?_, ?_⟩
    · rw [hM'_len]; exact (eV (vtx 0)).isLt
    · intro t ht
      refine ⟨(eE (edg t)).isLt, ?_⟩
      have hs := heE_spec (edg t)
      have hw := hwalk t ht
      rw [List.getElem?_eq_getElem (eE (edg t)).isLt]
      congr 1
      have hs1 := congrArg Fin.val (congrArg Prod.fst hs)
      have hs2 := congrArg Fin.val (congrArg Prod.snd hs)
      dsimp [toPairIdx, toPairE] at hs1 hs2
      rw [hw.1] at hs1
      rw [hw.2] at hs2
      exact Prod.ext hs1 hs2
  obtain ⟨cert, hcert⟩ := canonMatrices_certified M' hM'_mem (vtx' 0)
    (by rw [hM'_len]; exact (eV (vtx 0)).isLt)
  have hw' := checkCert_sound hwalk' hcert
  exact hasGapWitness_pullback
    (fun v => (eV v).val) (fun a b hab => eV.injective (Fin.ext hab))
    (fun e => (eE e).val) (fun a b hab => eE.injective (Fin.ext hab)) hw'

end AbstractWalkReduction

end ComplexityThreshold
