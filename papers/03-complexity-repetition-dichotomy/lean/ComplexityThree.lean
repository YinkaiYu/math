import Separation
import RauzySurplusTwo
import Episturmian
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Filter BigOperators
namespace ComplexityThreshold

/-!
# The Complexity Threshold Three for Separated Words

Formalizes Paper 1's main complexity theorem (`liminf_complexity_ge_three`), local critical-exponent
dichotomy (`local_exponent_of_low_complexity`), Diophantine & first-difference corollaries
(`liminf_complexity_ge_three_digit`, `liminf_complexity_ge_three_binDiff`), and uniform
superlogarithmic Hamming divergence from all binary Rote words (`uniform_rote_hamming`).
-/

section RauzyGraphSetup

private def Vk {α : Type*} (w : ℕ → α) (k : ℕ) : Type _ :=
  Set.range (fun i : ℕ => fun t : Fin k => w (i + t))

private def Ek {α : Type*} (w : ℕ → α) (k : ℕ) : Type _ :=
  Set.range (fun i : ℕ => fun t : Fin (k + 1) => w (i + t))

private instance {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : Finite (Vk w k) :=
  Subtype.finite

private instance {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : Finite (Ek w k) :=
  Subtype.finite

private noncomputable instance {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : Fintype (Vk w k) :=
  Fintype.ofFinite _

private noncomputable instance {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) : Fintype (Ek w k) :=
  Fintype.ofFinite _

private theorem card_Vk {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    Fintype.card (Vk w k) = complexity w k :=
  Fintype.card_eq_nat_card

private theorem card_Ek {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    Fintype.card (Ek w k) = complexity w (k + 1) :=
  Fintype.card_eq_nat_card

private def vtxK {α : Type*} (w : ℕ → α) (k : ℕ) (i : ℕ) : Vk w k :=
  ⟨fun t => w (i + t), i, rfl⟩

private def edgK {α : Type*} (w : ℕ → α) (k : ℕ) (i : ℕ) : Ek w k :=
  ⟨fun t => w (i + t), i, rfl⟩

private def srcK {α : Type*} (w : ℕ → α) (k : ℕ) : Ek w k → Vk w k := fun e =>
  ⟨fun t => e.1 t.castSucc, by
    obtain ⟨i, hi⟩ := e.2
    refine ⟨i, funext fun t => ?_⟩
    exact congrFun hi t.castSucc⟩

private def dstK {α : Type*} (w : ℕ → α) (k : ℕ) : Ek w k → Vk w k := fun e =>
  ⟨fun t => e.1 t.succ, by
    obtain ⟨i, hi⟩ := e.2
    refine ⟨i + 1, funext fun t => ?_⟩
    have h := congrFun hi t.succ
    simp only [Fin.val_succ] at h ⊢
    rw [show i + (t.val + 1) = (i + 1) + t.val by omega] at h
    exact h⟩

private theorem edgK_src {α : Type*} (w : ℕ → α) (k i : ℕ) :
    srcK w k (edgK w k i) = vtxK w k i := by
  apply Subtype.ext; funext u; rfl

private theorem edgK_dst {α : Type*} (w : ℕ → α) (k i : ℕ) :
    dstK w k (edgK w k i) = vtxK w k (i + 1) := by
  apply Subtype.ext; funext u
  simp only [dstK, edgK, vtxK, Fin.val_succ]
  congr 1; omega

private theorem outdeg_srcK_pos {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) (v : Vk w k) :
    1 ≤ @outdeg (Vk w k) (Ek w k) (Classical.decEq _) _ (srcK w k) v := by
  classical
  obtain ⟨i, hi⟩ := v.2
  have hs : srcK w k (edgK w k i) = v := by
    rw [edgK_src]; apply Subtype.ext; exact hi
  exact Finset.card_pos.mpr ⟨edgK w k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩

private theorem factor_match_of_edgK {α : Type*} (w : ℕ → α) (k : ℕ)
    {i j H : ℕ} (hv : vtxK w k i = vtxK w k j)
    (he : ∀ u < H, edgK w k (i + u) = edgK w k (j + u)) :
    Match w i j (k + H) := by
  intro t ht
  by_cases htk : t < k
  · have h := congrFun (congrArg Subtype.val hv) ⟨t, htk⟩
    simpa [vtxK] using h
  · let u := t - k
    have hu : u < H := by omega
    have h := congrFun (congrArg Subtype.val (he u hu)) ⟨k, Nat.lt_succ_self k⟩
    simp only [edgK] at h
    rw [show i + u + k = i + t by omega, show j + u + k = j + t by omega] at h
    exact h

end RauzyGraphSetup

section SCCStay

private def StepRel {V E : Type*} (src dst : E → V) (u v : V) : Prop :=
  ∃ e : E, src e = u ∧ dst e = v

private def ReachRel {V E : Type*} (src dst : E → V) (u v : V) : Prop :=
  Relation.ReflTransGen (StepRel src dst) u v

private def SameSCC {V E : Type*} (src dst : E → V) (u v : V) : Prop :=
  ReachRel src dst u v ∧ ReachRel src dst v u

private theorem reach_of_walk {V E : Type*} {src dst : E → V} {vtx : ℕ → V} {edg : ℕ → E}
    (hw : ∀ t, src (edg t) = vtx t ∧ dst (edg t) = vtx (t + 1)) {a b : ℕ} (hab : a ≤ b) :
    ReachRel src dst (vtx a) (vtx b) := by
  induction b with
  | zero =>
      obtain rfl : a = 0 := by omega
      exact Relation.ReflTransGen.refl
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (ih (by omega)) ⟨edg b, hw b⟩

private theorem sameSCC_refl {V E : Type*} (src dst : E → V) (u : V) :
    SameSCC src dst u u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

private theorem sameSCC_symm {V E : Type*} {src dst : E → V} {u v : V}
    (h : SameSCC src dst u v) : SameSCC src dst v u :=
  ⟨h.2, h.1⟩

private theorem sameSCC_trans {V E : Type*} {src dst : E → V} {u v w : V}
    (h1 : SameSCC src dst u v) (h2 : SameSCC src dst v w) : SameSCC src dst u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private theorem sameSCC_convex {V E : Type*} {src dst : E → V} {vtx : ℕ → V} {edg : ℕ → E}
    (hw : ∀ t, src (edg t) = vtx t ∧ dst (edg t) = vtx (t + 1))
    {a b t : ℕ} (hat : a ≤ t) (htb : t ≤ b)
    (hsame : SameSCC src dst (vtx a) (vtx b)) :
    SameSCC src dst (vtx a) (vtx t) :=
  ⟨reach_of_walk hw hat, (reach_of_walk hw htb).trans hsame.2⟩

private theorem reachRel_to_walk {V E : Type*} [Nonempty E] {src dst : E → V} {u v : V}
    (h : ReachRel src dst u v) :
    ∃ n : ℕ, ∃ (p : ℕ → V) (e : ℕ → E), p 0 = u ∧ p n = v ∧ IsGraphWalk src dst p e n := by
  induction h with
  | refl =>
      exact ⟨0, fun _ => u, fun _ => Classical.arbitrary E, rfl, rfl, fun _ h => by omega⟩
  | @tail b c _ hbc ih =>
      obtain ⟨n, p, e, hp0, hpb, hw⟩ := ih
      obtain ⟨eb, hsrc, hdst⟩ := hbc
      refine ⟨n + 1, fun t => if t ≤ n then p t else c, fun t => if t < n then e t else eb, ?_, ?_, ?_⟩
      · simp [hp0]
      · simp
      · intro t ht
        by_cases htn : t < n
        · have ht1 : t + 1 ≤ n := by omega
          dsimp only
          rw [if_pos htn, if_pos (show t ≤ n by omega), if_pos ht1]
          exact hw t htn
        · have htn_eq : t = n := by omega
          subst htn_eq
          simp only [lt_irrefl, ↓reduceIte, le_refl, Nat.not_add_one_le_self]
          exact ⟨hsrc.trans hpb.symm, hdst⟩

private theorem sum_outdeg_sub_one_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src : E → V) (hpos : ∀ v : V, 1 ≤ outdeg src v) :
    ∑ v : V, (outdeg src v - 1) = Fintype.card E - Fintype.card V := by
  classical
  have h1 : ∀ v : V, outdeg src v = (outdeg src v - 1) + 1 := fun v => (Nat.sub_add_cancel (hpos v)).symm
  have hs : ∑ v : V, outdeg src v = (∑ v : V, (outdeg src v - 1)) + Fintype.card V := by
    calc ∑ v : V, outdeg src v
        = ∑ v : V, ((outdeg src v - 1) + 1) := Finset.sum_congr rfl fun v _ => h1 v
      _ = (∑ v : V, (outdeg src v - 1)) + ∑ _v : V, 1 := Finset.sum_add_distrib
      _ = (∑ v : V, (outdeg src v - 1)) + Fintype.card V := by simp
  have hcard : ∑ v : V, outdeg src v = Fintype.card E := by
    simp only [outdeg]
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext e; simp
    · intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro e hu hv
      simp only [Finset.mem_filter] at hu hv
      exact huv (hu.2.symm.trans hv.2)
  omega

private theorem exists_long_scc_stay {α : Type*} [Finite α] (w : ℕ → α) (k A : ℕ)
    (hsur : complexity w (k + 1) ≤ complexity w k + 2) :
    let p := complexity w k
    ∃ sC eC : ℕ, A ≤ sC ∧ sC + 35 * (p + 2) ≤ eC ∧ eC ≤ A + 110 * (p + 2) ∧
      SameSCC (srcK w k) (dstK w k) (vtxK w k sC) (vtxK w k eC) := by
  classical
  intro p
  let V := Vk w k
  let E := Ek w k
  let src := srcK w k
  let dst := dstK w k
  let vtx := vtxK w k
  let edg := edgK w k
  let B := A + 110 * (p + 2)
  have hw : ∀ t, src (edg t) = vtx t ∧ dst (edg t) = vtx (t + 1) :=
    fun t => ⟨edgK_src w k t, edgK_dst w k t⟩
  let repClass (u : V) : Finset V := Finset.univ.filter (SameSCC src dst u)
  have hrep_mem : ∀ u : V, u ∈ repClass u := fun u =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameSCC_refl src dst u⟩
  have hrep_eq_iff : ∀ u v : V, repClass u = repClass v ↔ SameSCC src dst u v := by
    intro u v
    constructor
    · intro heq
      have hm : v ∈ repClass u := by rw [heq]; exact hrep_mem v
      exact (Finset.mem_filter.mp hm).2
    · intro hs
      ext z
      simp only [repClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => sameSCC_trans (sameSCC_symm hs) h, fun h => sameSCC_trans hs h⟩
  have hrep_disj : ∀ u v : V, repClass u ≠ repClass v → Disjoint (repClass u) (repClass v) := by
    intro u v hne
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [repClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne ((hrep_eq_iff u v).mpr (sameSCC_trans h1 (sameSCC_symm h2)))
  let I_inter := (Finset.Ico A B).filter (fun t => ¬ SameSCC src dst (vtx t) (vtx (t + 1)))
  let I_int := (Finset.Ico A B).filter (fun t => SameSCC src dst (vtx t) (vtx (t + 1)))
  -- Bound inter-SCC edges: at most `p - 1`
  have hinter_le : I_inter.card + 1 ≤ p := by
    have hinj : Function.Injective (fun t : I_inter => repClass (vtx (t.val + 1))) := by
      rintro ⟨t₁, h1⟩ ⟨t₂, h2⟩ heq
      have hm1 := Finset.mem_filter.mp h1
      have hm2 := Finset.mem_filter.mp h2
      have hs := (hrep_eq_iff _ _).mp heq
      by_contra hne
      have hne_val : t₁ ≠ t₂ := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hlt
      · exact (Finset.mem_filter.mp h2).2
          ⟨reach_of_walk hw (show t₂ ≤ t₂ + 1 by omega),
           hs.2.trans (reach_of_walk hw (show t₁ + 1 ≤ t₂ by omega))⟩
      · exact (Finset.mem_filter.mp h1).2
          ⟨reach_of_walk hw (show t₁ ≤ t₁ + 1 by omega),
           hs.1.trans (reach_of_walk hw (show t₂ + 1 ≤ t₁ by omega))⟩
    have hnot_A : ∀ t ∈ I_inter, repClass (vtx (t + 1)) ≠ repClass (vtx A) := by
      intro t ht heq
      have hm := Finset.mem_filter.mp ht
      have hA : A ≤ t := (Finset.mem_Ico.mp hm.1).1
      have hs := (hrep_eq_iff _ _).mp heq
      exact hm.2 ⟨reach_of_walk hw (show t ≤ t + 1 by omega),
        hs.1.trans (reach_of_walk hw (show A ≤ t by omega))⟩
    let clsSet : Finset (Finset V) := insert (repClass (vtx A)) (I_inter.image fun t => repClass (vtx (t + 1)))
    have hcls_card : clsSet.card = I_inter.card + 1 := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_image_of_injOn fun a ha b hb hab => congrArg Subtype.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ hab),
          Nat.add_comm]
      · simp only [Finset.mem_image, not_exists, not_and]
        exact fun t ht heq => hnot_A t ht heq
    have hsum_le : clsSet.card ≤ Fintype.card V := by
      calc clsSet.card
          = ∑ C ∈ clsSet, 1 := by simp
        _ ≤ ∑ C ∈ clsSet, C.card := by
            apply Finset.sum_le_sum
            intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC'
            · exact Finset.card_pos.mpr ⟨vtx A, hrep_mem _⟩
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC'
              exact Finset.card_pos.mpr ⟨vtx (t + 1), hrep_mem _⟩
        _ = (clsSet.biUnion id).card := by
            refine Eq.symm (Finset.card_biUnion fun C1 hC1 C2 hC2 hne => ?_)
            rcases Finset.mem_insert.mp hC1 with rfl | h1 <;> rcases Finset.mem_insert.mp hC2 with rfl | h2
            · exact False.elim (hne rfl)
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2; exact hrep_disj _ _ hne
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1; exact hrep_disj _ _ hne
            · obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨t2, _, rfl⟩ := Finset.mem_image.mp h2
              exact hrep_disj _ _ hne
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    rw [← hcls_card]
    exact hsum_le.trans (by rw [card_Vk])
  have hint_card : 109 * (p + 2) ≤ I_int.card := by
    have hpart : I_int.card + I_inter.card = (Finset.Ico A B).card := by
      simpa [I_int, I_inter] using Finset.card_filter_add_card_filter_not
        (s := Finset.Ico A B) (p := fun t => SameSCC src dst (vtx t) (vtx (t + 1)))
    have hIco : (Finset.Ico A B).card = 110 * (p + 2) := by
      rw [Nat.card_Ico]; omega
    omega
  -- At most 3 distinct SCC classes appear in I_int
  let Classes : Finset (Finset V) := I_int.image (fun t => repClass (vtx t))
  have hClasses_le : Classes.card ≤ 3 := by
    let NonFinal := Classes.erase (repClass (vtx B))
    suffices hnf : NonFinal.card ≤ 2 by
      by_cases hmB : repClass (vtx B) ∈ Classes
      · have hc := Finset.card_erase_add_one hmB
        change NonFinal.card + 1 = Classes.card at hc
        omega
      · change (Classes.erase (repClass (vtx B))).card ≤ 2 at hnf
        rw [Finset.erase_eq_of_notMem hmB] at hnf
        omega
    -- Map each `C ∈ NonFinal` to an exit vertex `v ∈ C` with `2 ≤ outdeg src v`.
    have hexit : ∀ C ∈ NonFinal, ∃ v ∈ C, 2 ≤ outdeg src v := by
      intro C hC
      have hCm : C ∈ Classes := Finset.mem_of_mem_erase hC
      have hCne : C ≠ repClass (vtx B) := Finset.ne_of_mem_erase hC
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hCm
      have htIco := (Finset.mem_filter.mp ht).1
      have htsame := (Finset.mem_filter.mp ht).2
      have ht_lt_B : t < B := (Finset.mem_Ico.mp htIco).2
      have hnotB : ¬ SameSCC src dst (vtx t) (vtx B) := fun hs => hCne ((hrep_eq_iff _ _).mpr hs)
      let S := (Finset.Ico t B).filter (fun u => SameSCC src dst (vtx t) (vtx u))
      have hSne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht_lt_B⟩, sameSCC_refl src dst _⟩⟩
      let u := S.max' hSne
      have hu_mem : u ∈ S := Finset.max'_mem S hSne
      have hu_lt_B : u < B := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu_mem).1).2
      have hu_same : SameSCC src dst (vtx t) (vtx u) := (Finset.mem_filter.mp hu_mem).2
      have htu : t ≤ u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu_mem).1).1
      have hu_not_succ : ¬ SameSCC src dst (vtx t) (vtx (u + 1)) := by
        intro hs
        by_cases hu1B : u + 1 = B
        · rw [hu1B] at hs; exact hnotB hs
        · have hu1_mem : u + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs⟩
          have := Finset.le_max' S (u + 1) hu1_mem
          omega
      have ht_lt_u : t < u := by
        by_contra hle
        have hte : t = u := by omega
        rw [← hte] at hu_not_succ; exact hu_not_succ htsame
      let v := vtx u
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_same⟩, ?_⟩
      -- `edg u` leaves `vtx t`'s SCC, while an internal edge in SCC exits `v` inside `C`.
      let e_out := edg u
      have hsrc_out : src e_out = v := (hw u).1
      have hdst_out_not : ¬ SameSCC src dst (vtx t) (dst e_out) := by
        rw [(hw u).2]; exact hu_not_succ
      have hex_in : ∃ e_in : E, src e_in = v ∧ SameSCC src dst (vtx t) (dst e_in) := by
        -- Use `vtx (u - 1) ∈ C` and `ReachRel src dst (vtx u) (vtx (u - 1))`
        have hu1_same : SameSCC src dst (vtx t) (vtx (u - 1)) :=
          sameSCC_convex hw (by omega) (by omega) hu_same
        have hreach : ReachRel src dst (vtx u) (vtx (u - 1)) :=
          hu_same.2.trans hu1_same.1
        by_cases heq_u : vtx u = vtx (u - 1)
        · refine ⟨edg (u - 1), ?_, ?_⟩
          · rw [(hw (u - 1)).1]; exact heq_u.symm
          · rw [(hw (u - 1)).2, show u - 1 + 1 = u by omega]; exact hu_same
        · rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hab, hbc⟩
          · exact False.elim (heq_u heq)
          · obtain ⟨e_in, hsrc_in, hdst_in⟩ := hab
            refine ⟨e_in, hsrc_in, ?_⟩
            have hb_same : SameSCC src dst (vtx t) b :=
              ⟨hu_same.1.trans (Relation.ReflTransGen.single ⟨e_in, hsrc_in, hdst_in⟩),
               hbc.trans hu1_same.2⟩
            rw [hdst_in]; exact hb_same
      obtain ⟨e_in, hsrc_in, hdst_in⟩ := hex_in
      have hne_edges : e_in ≠ e_out := by
        intro heq; rw [heq] at hdst_in; exact hdst_out_not hdst_in
      have hs1 : e_in ∈ Finset.univ.filter (fun e => src e = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc_in⟩
      have hs2 : e_out ∈ Finset.univ.filter (fun e => src e = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc_out⟩
      have h2 : ({e_in, e_out} : Finset E).card ≤ (Finset.univ.filter (fun e => src e = v)).card :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hs1, Finset.singleton_subset_iff.mpr hs2⟩)
      rw [Finset.card_pair hne_edges] at h2
      exact h2
    -- Disjoint classes produce distinct vertices `v` with `1 ≤ outdeg src v - 1`, summed over `V`.
    have hsum_nf : NonFinal.card ≤ ∑ v : V, (outdeg src v - 1) := by
      choose f hf using hexit
      -- For `C ∈ NonFinal`, `f C (by ...)` has `f C ... ∈ C` and `1 ≤ outdeg src (f C ...) - 1`.
      have hinj_f : ∀ C₁ (h₁ : C₁ ∈ NonFinal) C₂ (h₂ : C₂ ∈ NonFinal), f C₁ h₁ = f C₂ h₂ → C₁ = C₂ := by
        intro C₁ h₁ C₂ h₂ heq
        by_contra hne
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₁)
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₂)
        have hdisj := hrep_disj _ _ hne
        exact (Finset.disjoint_left.mp hdisj) (hf _ h₁).1 (heq ▸ (hf _ h₂).1)
      let g : NonFinal → V := fun C => f C.1 C.2
      have hg_inj : Function.Injective g := by
        rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq
        exact Subtype.ext (hinj_f C₁ h₁ C₂ h₂ heq)
      calc NonFinal.card
          = Fintype.card NonFinal := (Fintype.card_coe NonFinal).symm
        _ = ∑ _x : NonFinal, 1 := by simp
        _ ≤ ∑ x : NonFinal, (outdeg src (g x) - 1) := by
            apply Finset.sum_le_sum
            rintro ⟨C, hC⟩ _
            have h2 := (hf C hC).2
            change 1 ≤ outdeg src (f C hC) - 1
            omega
        _ = ∑ v ∈ Finset.univ.image g, (outdeg src v - 1) := by
            rw [Finset.sum_image]
            intro a _ b _ hab; exact hg_inj hab
        _ ≤ ∑ v : V, (outdeg src v - 1) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [sum_outdeg_sub_one_le src (outdeg_srcK_pos w k), card_Ek, card_Vk] at hsum_nf
    omega
  -- Pigeonhole over Classes (size ≤ 3) on `I_int` (size ≥ 109 * (p + 2))
  have hpart_sum : I_int.card = ∑ C ∈ Classes, (I_int.filter (fun t => repClass (vtx t) = C)).card := by
    have hbi : I_int = Classes.biUnion (fun C => I_int.filter (fun t => repClass (vtx t) = C)) := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter, Classes, Finset.mem_image]
      constructor
      · intro ht; exact ⟨repClass (vtx t), ⟨t, ht, rfl⟩, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion fun C₁ _ C₂ _ hne => by
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)]
  have hex_large : ∃ C ∈ Classes, 36 * (p + 2) ≤ (I_int.filter (fun t => repClass (vtx t) = C)).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ C ∈ Classes, (I_int.filter (fun t => repClass (vtx t) = C)).card <
        ∑ _C ∈ Classes, 36 * (p + 2) := by
      rcases Finset.eq_empty_or_nonempty Classes with hce | hne
      · rw [hce] at hpart_sum; simp only [Finset.sum_empty] at hpart_sum; omega
      · exact Finset.sum_lt_sum (fun C hC => (hnone C hC).le)
          (let ⟨C₀, hC₀⟩ := hne; ⟨C₀, hC₀, hnone C₀ hC₀⟩)
    rw [← hpart_sum] at hlt
    have hle : ∑ _C ∈ Classes, 36 * (p + 2) ≤ 3 * (36 * (p + 2)) := by
      simp only [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hClasses_le
    omega
  obtain ⟨C, _, hCsize⟩ := hex_large
  let IC := I_int.filter (fun t => repClass (vtx t) = C)
  have hIC_ne : IC.Nonempty := Finset.card_pos.mp (by change 0 < (I_int.filter (fun t => repClass (vtx t) = C)).card; omega)
  let sC := IC.min' hIC_ne
  let mC := IC.max' hIC_ne
  have hsC_mem : sC ∈ IC := Finset.min'_mem IC hIC_ne
  have hmC_mem : mC ∈ IC := Finset.max'_mem IC hIC_ne
  have hIC_sub : IC ⊆ Finset.Icc sC mC := fun t ht =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le IC t ht, Finset.le_max' IC t ht⟩
  have hmC_sub_sC : 36 * (p + 2) ≤ mC - sC + 1 := by
    have h1 := Finset.card_le_card hIC_sub
    rw [Nat.card_Icc] at h1
    have hsm : sC ≤ mC := Finset.min'_le IC mC hmC_mem
    change 36 * (p + 2) ≤ IC.card at hCsize
    omega
  have hsC_Ico : sC ∈ Finset.Ico A B := (Finset.mem_filter.mp (Finset.mem_filter.mp hsC_mem).1).1
  have hmC_Ico : mC ∈ Finset.Ico A B := (Finset.mem_filter.mp (Finset.mem_filter.mp hmC_mem).1).1
  have hmC_same : SameSCC src dst (vtx mC) (vtx (mC + 1)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hmC_mem).1).2
  have hsm_eq : repClass (vtx sC) = repClass (vtx mC) :=
    (Finset.mem_filter.mp hsC_mem).2.trans (Finset.mem_filter.mp hmC_mem).2.symm
  have hsm_same : SameSCC src dst (vtx sC) (vtx mC) := (hrep_eq_iff _ _).mp hsm_eq
  refine ⟨sC, mC + 1, (Finset.mem_Ico.mp hsC_Ico).1, by omega, (Finset.mem_Ico.mp hmC_Ico).2,
    sameSCC_trans hsm_same hmC_same⟩

end SCCStay

section ReducedWalkExtraction

private theorem outdeg_pos_of_sc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src dst : E → V} (hsc : StronglyConnected src dst) (h2 : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ outdeg src v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hnone
    push Not at hnone
    have hc : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hnone a).trans (hnone b).symm
    omega
  obtain ⟨w, hne⟩ := hex
  obtain ⟨n, p, e, hp0, hpn, hwk⟩ := hsc v w
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hne (hpn.symm.trans hp0)
  have hsrc0 : src (e 0) = v := (hwk 0 hn_pos).1.trans hp0
  exact Finset.card_pos.mpr ⟨e 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc0⟩⟩

private theorem indeg_pos_of_sc {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src dst : E → V} (hsc : StronglyConnected src dst) (h2 : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ indeg dst v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hnone
    push Not at hnone
    have hc : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hnone a).trans (hnone b).symm
    omega
  obtain ⟨w, hne⟩ := hex
  obtain ⟨n, p, e, hp0, hpn, hwk⟩ := hsc w v
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hne (hp0.symm.trans hpn)
  have hdst_end : dst (e (n - 1)) = v := by
    have h1 := (hwk (n - 1) (by omega)).2
    rw [show n - 1 + 1 = n by omega] at h1
    exact h1.trans hpn
  exact Finset.card_pos.mpr ⟨e (n - 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst_end⟩⟩

/-- Main window match theorem for low-complexity windows (`complexity w (k + 1) ≤ complexity w k + 2`). -/
theorem complexity_three_window_match {α : Type*} [Finite α] (w : ℕ → α) (k A : ℕ)
    (hsur : complexity w (k + 1) ≤ complexity w k + 2) :
    let p := complexity w k
    ∃ i j L : ℕ, A ≤ i ∧ i < j ∧ j + L ≤ A + 110 * (p + 2) + k ∧
      j - i ≤ 32 * (p + 2) ∧ Match w i j L ∧
      3 * L + (p + 2) ≥ 3 * ((j - i) + k) := by
  classical
  intro p
  obtain ⟨sC, eC, hAs, hsCeC, heCB, hSCsame⟩ := exists_long_scc_stay w k A hsur
  let V := Vk w k
  let E := Ek w k
  let src := srcK w k
  let dst := dstK w k
  let vtx := vtxK w k
  let edg := edgK w k
  have hw : ∀ t, src (edg t) = vtx t ∧ dst (edg t) = vtx (t + 1) :=
    fun t => ⟨edgK_src w k t, edgK_dst w k t⟩
  let CPred : V → Prop := fun v => SameSCC src dst (vtx sC) v
  let CSub := { v : V // CPred v }
  let ESub := { e : E // CPred (src e) ∧ CPred (dst e) }
  let srcC : ESub → CSub := fun e => ⟨src e.1, e.2.1⟩
  let dstC : ESub → CSub := fun e => ⟨dst e.1, e.2.2⟩
  have hwalkC : ∀ t, sC ≤ t → t < eC → CPred (src (edg t)) ∧ CPred (dst (edg t)) := by
    intro t ht1 ht2
    constructor
    · rw [(hw t).1]; exact sameSCC_convex hw ht1 (by omega) hSCsame
    · rw [(hw t).2]; exact sameSCC_convex hw (by omega) ht2 hSCsame
  haveI : Nonempty ESub := ⟨⟨edg sC, hwalkC sC le_rfl (by omega)⟩⟩
  have hSC_CSub : StronglyConnected srcC dstC := by
    intro u v
    have huv : ReachRel src dst u.1 v.1 := u.2.2.trans v.2.1
    -- Every vertex along `u.1 →* v.1` lies in `CPred`.
    have hlifted : ReachRel srcC dstC u v := by
      have hgen : ∀ x y : V, ReachRel src dst x y →
          CPred x → CPred y → ∀ hx hy, ReachRel srcC dstC ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy
        induction hxy with
        | refl => intro _ _ hx hy; exact Relation.ReflTransGen.refl
        | @tail b c hxb hbc ih =>
            intro hCx hCc hx hy
            obtain ⟨eb, hsrcb, hdstb⟩ := hbc
            have hCb : CPred b := by
              have hr1 : ReachRel src dst (vtx sC) b := hCx.1.trans hxb
              have hr2 : ReachRel src dst b (vtx sC) :=
                (Relation.ReflTransGen.single ⟨eb, hsrcb, hdstb⟩).trans hCc.2
              exact ⟨hr1, hr2⟩
            let heb : ESub := ⟨eb, hsrcb ▸ hCb, hdstb ▸ hCc⟩
            have hsrc_e : srcC heb = ⟨b, hCb⟩ := Subtype.ext (by dsimp [srcC]; exact hsrcb)
            have hdst_e : dstC heb = ⟨c, hCc⟩ := Subtype.ext (by dsimp [dstC]; exact hdstb)
            exact Relation.ReflTransGen.tail (ih hCx hCb hx hCb) ⟨heb, hsrc_e, hdst_e⟩
      exact hgen u.1 v.1 huv u.2 v.2 u.2 v.2
    exact reachRel_to_walk hlifted
  have hC_pos : 1 ≤ Fintype.card CSub := Fintype.card_pos_iff.mpr ⟨⟨vtx sC, sameSCC_refl src dst _⟩⟩
  have houtC_pos : ∀ v : CSub, 1 ≤ outdeg srcC v := by
    intro v
    by_cases hv1 : Fintype.card CSub = 1
    · have hv_eq : v = ⟨vtx sC, sameSCC_refl src dst _⟩ :=
        Fintype.card_le_one_iff.mp (Nat.le_of_eq hv1) _ _
      rw [hv_eq]
      refine Finset.card_pos.mpr ⟨⟨edg sC, hwalkC sC le_rfl (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (hw sC).1⟩⟩
    · exact outdeg_pos_of_sc hSC_CSub (by omega) v
  have houtC_le_k : ∀ v : CSub, outdeg srcC v ≤ outdeg src v.1 := by
    intro v
    let f : { e : ESub // srcC e = v } → { e : E // src e = v.1 } :=
      fun e => ⟨e.1.1, congrArg Subtype.val e.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have hv1 : a.1 = b.1 := congrArg (Subtype.val : { e : E // src e = v.1 } → E) heq
      exact Subtype.ext (Subtype.ext hv1)
    have hc := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_subtype, outdeg] using hc
  have hcardE_le : Fintype.card ESub ≤ Fintype.card E :=
    Fintype.card_le_of_injective (fun e => e.1) (fun a b h => Subtype.ext h)
  have hcardE_p2 : Fintype.card ESub ≤ p + 2 :=
    hcardE_le.trans (by rw [card_Ek]; exact hsur)
  have hsurC : Fintype.card ESub ≤ Fintype.card CSub + 2 := by
    have h1 := sum_outdeg_sub_one_le srcC houtC_pos
    have h2 := sum_outdeg_sub_one_le src (outdeg_srcK_pos w k)
    have hsum_le : ∑ v : CSub, (outdeg srcC v - 1) ≤ ∑ v : CSub, (outdeg src v.1 - 1) :=
      Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (houtC_le_k v) 1
    have hinjV : Function.Injective (Subtype.val : CSub → V) := Subtype.val_injective
    have hsum_sub : ∑ v : CSub, (outdeg src v.1 - 1) ≤ ∑ v : V, (outdeg src v - 1) := by
      have himg : ∑ v : CSub, (outdeg src v.1 - 1) =
          ∑ w ∈ Finset.univ.image (Subtype.val : CSub → V), (outdeg src w - 1) := by
        rw [Finset.sum_image]
        intro a _ b _ hab; exact hinjV hab
      rw [himg]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hE_le : Fintype.card E - Fintype.card V ≤ 2 := by
      rw [card_Ek, card_Vk]; exact Nat.sub_le_of_le_add (by omega)
    have hdiff : Fintype.card ESub - Fintype.card CSub ≤ Fintype.card E - Fintype.card V := by
      linarith [h1, h2, hsum_le, hsum_sub]
    omega
  let RedPred : CSub → Prop := fun v => 2 ≤ outdeg srcC v ∨ 2 ≤ indeg dstC v
  by_cases hred_ne : ∃ r : CSub, RedPred r
  · -- Case B: `V_red` is nonempty. Construct reduced multigraph `(V_red, E_red)`.
    let Vred := { v : CSub // RedPred v }
    let Ered := { e : ESub // RedPred (srcC e) }
    haveI : Nonempty Vred := let ⟨r, hr⟩ := hred_ne; ⟨⟨r, hr⟩⟩
    have hout_nonred : ∀ v : CSub, ¬ RedPred v → outdeg srcC v = 1 := by
      intro v hnv
      have ho := houtC_pos v
      have hn2 : ¬ (2 ≤ outdeg srcC v) := fun h => hnv (Or.inl h)
      omega
    have hind_nonred : ∀ v : CSub, ¬ RedPred v → indeg dstC v = 1 := by
      intro v hnv
      have hi : 1 ≤ indeg dstC v := by
        by_cases hc1 : Fintype.card CSub = 1
        · have hv_eq : v = ⟨vtx sC, sameSCC_refl src dst _⟩ :=
            Fintype.card_le_one_iff.mp (Nat.le_of_eq hc1) _ _
          have heq_dst : dstC ⟨edg sC, hwalkC sC le_rfl (by omega)⟩ = v := by
            rw [hv_eq]
            have h1 : CPred (vtx (sC + 1)) := sameSCC_convex hw (by omega) (by omega) hSCsame
            have hvc : vtx (sC + 1) = vtx sC :=
              congrArg Subtype.val (Fintype.card_le_one_iff.mp (Nat.le_of_eq hc1)
                (⟨vtx (sC + 1), h1⟩ : CSub) ⟨vtx sC, sameSCC_refl src dst _⟩)
            exact Subtype.ext ((hw sC).2.trans hvc)
          exact Finset.card_pos.mpr ⟨⟨edg sC, hwalkC sC le_rfl (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_dst⟩⟩
        · exact indeg_pos_of_sc hSC_CSub (by omega) v
      have hn2 : ¬ (2 ≤ indeg dstC v) := fun h => hnv (Or.inr h)
      omega
    -- Deterministic step from any non-red vertex `v : CSub`: unique outgoing edge in `ESub`.
    have uniq_out_nonred : ∀ (v : CSub), ¬ RedPred v → ∃! e : ESub, srcC e = v := by
      intro v hnv
      have h1 := hout_nonred v hnv
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      refine ⟨e, ?_, ?_⟩
      · have hm : e ∈ Finset.univ.filter (fun x => srcC x = v) := by rw [he]; simp
        exact (Finset.mem_filter.mp hm).2
      · intro y hy
        have hm : y ∈ Finset.univ.filter (fun x => srcC x = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [he, Finset.mem_singleton] at hm
        exact hm
    have uniq_in_nonred : ∀ (v : CSub), ¬ RedPred v → ∃! e : ESub, dstC e = v := by
      intro v hnv
      have h1 := hind_nonred v hnv
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      refine ⟨e, ?_, ?_⟩
      · have hm : e ∈ Finset.univ.filter (fun x => dstC x = v) := by rw [he]; simp
        exact (Finset.mem_filter.mp hm).2
      · intro y hy
        have hm : y ∈ Finset.univ.filter (fun x => dstC x = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [he, Finset.mem_singleton] at hm
        exact hm
    let nextEdge (v : CSub) (hnv : ¬ RedPred v) : ESub :=
      Classical.choose (uniq_out_nonred v hnv).exists
    have hnextEdge_src (v : CSub) (hnv : ¬ RedPred v) : srcC (nextEdge v hnv) = v :=
      Classical.choose_spec (uniq_out_nonred v hnv).exists
    let stepNonRed (v : CSub) : CSub :=
      if h : RedPred v then v else dstC (nextEdge v h)
    -- Any `v : CSub` reaches `RedPred` in finitely many steps of `stepNonRed`.
    have reach_red : ∀ v : CSub, ∃ m : ℕ, RedPred (stepNonRed^[m] v) := by
      intro v
      obtain ⟨r, hr⟩ := hred_ne
      obtain ⟨n, p0, e0, hp0, hpn, hwk0⟩ := hSC_CSub v r
      -- Either `v` itself is red, or pick the first `m ≤ n` where `RedPred (p0 m)`.
      have hex_m : ∃ m ≤ n, RedPred (p0 m) := ⟨n, le_rfl, hpn ▸ hr⟩
      let m0 := Nat.find hex_m
      have hm0_spec : m0 ≤ n ∧ RedPred (p0 m0) := Nat.find_spec hex_m
      have hmatch : ∀ t ≤ m0, stepNonRed^[t] v = p0 t := by
        intro t
        induction t with
        | zero => intro _; simp [hp0]
        | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            have hnotred : ¬ RedPred (p0 t) := by
              intro hredt
              have := Nat.find_min hex_m (show t < m0 by omega)
              exact this ⟨by omega, hredt⟩
            rw [Function.iterate_succ_apply', hprev]
            dsimp [stepNonRed]
            rw [dif_neg hnotred]
            have hstep := hwk0 t (by omega)
            have he_eq : nextEdge (p0 t) hnotred = e0 t :=
              ((uniq_out_nonred (p0 t) hnotred).unique (hnextEdge_src (p0 t) hnotred) hstep.1)
            rw [he_eq, hstep.2]
      refine ⟨m0, ?_⟩
      rw [hmatch m0 le_rfl]
      exact hm0_spec.2
    -- Define chain vertex/edge sequence for each `e₀ : Ered` starting at `dstC e₀.1`.
    let hitSteps (e₀ : Ered) : ℕ := Nat.find (reach_red (dstC e₀.1))
    let chainLen (e₀ : Ered) : ℕ := hitSteps e₀ + 1
    let srcR : Ered → Vred := fun e => ⟨srcC e.1, e.2⟩
    let dstR : Ered → Vred := fun e => ⟨stepNonRed^[hitSteps e] (dstC e.1), Nat.find_spec (reach_red (dstC e.1))⟩
    have hhit_min : ∀ (e₀ : Ered) (m : ℕ), m < hitSteps e₀ → ¬ RedPred (stepNonRed^[m] (dstC e₀.1)) :=
      fun e₀ m hm => Nat.find_min (reach_red (dstC e₀.1)) hm
    -- Define the `m`-th `ESub` edge along `chain e₀` (`0 ≤ m < chainLen e₀`).
    let chainEdge (e₀ : Ered) : ℕ → ESub
      | 0 => e₀.1
      | m + 1 =>
          if h : RedPred (stepNonRed^[m] (dstC e₀.1)) then e₀.1
          else nextEdge (stepNonRed^[m] (dstC e₀.1)) h
    have hchainEdge_spec : ∀ (e₀ : Ered) (m : ℕ), m < chainLen e₀ →
        (m = 0 → chainEdge e₀ m = e₀.1) ∧
        (0 < m → ¬ RedPred (srcC (chainEdge e₀ m)) ∧ srcC (chainEdge e₀ m) = stepNonRed^[m - 1] (dstC e₀.1)) ∧
        dstC (chainEdge e₀ m) = stepNonRed^[m] (dstC e₀.1) := by
      intro e₀ m hm
      cases m with
      | zero =>
          refine ⟨fun _ => rfl, fun h => by omega, ?_⟩
          simp [chainEdge]
      | succ m' =>
          have hnr : ¬ RedPred (stepNonRed^[m'] (dstC e₀.1)) :=
            hhit_min e₀ m' (by dsimp [chainLen] at hm; omega)
          have hce : chainEdge e₀ (m' + 1) = nextEdge (stepNonRed^[m'] (dstC e₀.1)) hnr := by
            dsimp [chainEdge]; rw [dif_neg hnr]
          refine ⟨fun h => by omega, ?_, ?_⟩
          · intro _
            rw [hce]
            exact ⟨by rw [hnextEdge_src (stepNonRed^[m'] (dstC e₀.1)) hnr]; exact hnr, hnextEdge_src _ hnr⟩
          · rw [hce, Function.iterate_succ_apply']
            dsimp [stepNonRed]
            rw [dif_neg hnr]
    -- Chains of distinct `e₀, e₁ : Ered` are edge-disjoint in `ESub`.
    have hchain_disj : ∀ (e₀ e₁ : Ered) (m₀ m₁ : ℕ),
        m₀ < chainLen e₀ → m₁ < chainLen e₁ → chainEdge e₀ m₀ = chainEdge e₁ m₁ →
        e₀ = e₁ ∧ m₀ = m₁ := by
      intro e₀ e₁ m₀ m₁ hm0 hm1 heq
      -- Induct on `m₀ + m₁` using strong induction!
      suffices hmain : ∀ S m₀ m₁ (e₀ e₁ : Ered), m₀ + m₁ = S → m₀ < chainLen e₀ → m₁ < chainLen e₁ →
          chainEdge e₀ m₀ = chainEdge e₁ m₁ → e₀ = e₁ ∧ m₀ = m₁ from
        hmain (m₀ + m₁) m₀ m₁ e₀ e₁ rfl hm0 hm1 heq
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih =>
          intro m₀ m₁ e₀ e₁ hsum hm0 hm1 heq
          have sp0 := hchainEdge_spec e₀ m₀ hm0
          have sp1 := hchainEdge_spec e₁ m₁ hm1
          rcases Nat.eq_zero_or_pos m₀ with rfl | hp0 <;> rcases Nat.eq_zero_or_pos m₁ with rfl | hp1
          · rw [sp0.1 rfl, sp1.1 rfl] at heq
            exact ⟨Subtype.ext heq, rfl⟩
          · rw [sp0.1 rfl] at heq
            have hr0 : RedPred (srcC (chainEdge e₁ m₁)) := by rw [← heq]; exact e₀.2
            exact False.elim ((sp1.2.1 hp1).1 hr0)
          · rw [sp1.1 rfl] at heq
            have hr1 : RedPred (srcC (chainEdge e₀ m₀)) := by rw [heq]; exact e₁.2
            exact False.elim ((sp0.2.1 hp0).1 hr1)
          · have hsrc0 := (sp0.2.1 hp0).2
            have hsrc1 := (sp1.2.1 hp1).2
            have hdst0 := (hchainEdge_spec e₀ (m₀ - 1) (by omega)).2.2
            have hdst1 := (hchainEdge_spec e₁ (m₁ - 1) (by omega)).2.2
            have heq_dst : dstC (chainEdge e₀ (m₀ - 1)) = dstC (chainEdge e₁ (m₁ - 1)) := by
              rw [hdst0, hdst1, ← hsrc0, ← hsrc1, heq]
            have hprev_eq : chainEdge e₀ (m₀ - 1) = chainEdge e₁ (m₁ - 1) :=
              (uniq_in_nonred (srcC (chainEdge e₀ m₀)) (sp0.2.1 hp0).1).unique
                (hdst0.trans hsrc0.symm) ((hdst1.trans hsrc1.symm).trans (by rw [heq]))
            have hrec := ih (m₀ - 1 + (m₁ - 1)) (by omega) (m₀ - 1) (m₁ - 1) e₀ e₁ rfl
              (by omega) (by omega) hprev_eq
            exact ⟨hrec.1, by omega⟩
    -- Hence `∑ e₀ : Ered, chainLen e₀ ≤ Fintype.card ESub ≤ p + 2`.
    have hsum_chainLen : ∑ e₀ : Ered, chainLen e₀ ≤ Fintype.card ESub := by
      let pairs := (Finset.univ : Finset Ered).sigma (fun e₀ => Finset.range (chainLen e₀))
      let mapE : (Σ e₀ : Ered, ℕ) → ESub := fun p => chainEdge p.1 p.2
      have hinj_p : Set.InjOn mapE pairs := by
        intro ⟨e₀, m₀⟩ h0 ⟨e₁, m₁⟩ h1 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and,
          pairs] at h0 h1
        obtain ⟨rfl, rfl⟩ := hchain_disj e₀ e₁ m₀ m₁ h0 h1 heq
        rfl
      have hcard_p : pairs.card = ∑ e₀ : Ered, chainLen e₀ := by
        simp [pairs, Finset.card_sigma]
      have hle : pairs.card ≤ (Finset.univ : Finset ESub).card :=
        Finset.card_le_card_of_injOn mapE (fun _ _ => Finset.mem_univ _) hinj_p
      simpa [hcard_p] using hle
    have hlen_le_p2 : ∀ e₀ : Ered, chainLen e₀ ≤ p + 2 := by
      intro e₀
      have h1 : chainLen e₀ ≤ ∑ x : Ered, chainLen x :=
        Finset.single_le_sum (fun x _ => Nat.zero_le _) (Finset.mem_univ e₀)
      omega
    have houtR : ∀ v : Vred, outdeg srcR v = outdeg srcC v.1 := by
      intro v
      let f : { e : Ered // srcR e = v } → { e : ESub // srcC e = v.1 } :=
        fun e => ⟨e.1.1, congrArg Subtype.val e.2⟩
      let g : { e : ESub // srcC e = v.1 } → { e : Ered // srcR e = v } :=
        fun e => ⟨⟨e.1, by rw [e.2]; exact v.2⟩, Subtype.ext e.2⟩
      have hfg : Function.LeftInverse g f ∧ Function.RightInverse g f :=
        ⟨fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      simpa [outdeg, Fintype.card_subtype] using Fintype.card_congr ⟨f, g, hfg.1, hfg.2⟩
    have houtR_pos : ∀ v : Vred, 1 ≤ outdeg srcR v := by
      intro v; rw [houtR]; exact houtC_pos v.1
    have hsurR : Fintype.card Ered ≤ Fintype.card Vred + 2 := by
      have h1 := sum_outdeg_sub_one_le srcR houtR_pos
      have h2 := sum_outdeg_sub_one_le srcC houtC_pos
      have hsum_le : ∑ v : Vred, (outdeg srcR v - 1) ≤ ∑ v : CSub, (outdeg srcC v - 1) := by
        calc ∑ v : Vred, (outdeg srcR v - 1)
            = ∑ v : Vred, (outdeg srcC v.1 - 1) := Finset.sum_congr rfl fun v _ => by rw [houtR]
          _ = ∑ w ∈ Finset.univ.image (Subtype.val : Vred → CSub), (outdeg srcC w - 1) := by
              rw [Finset.sum_image]
              intro a _ b _ hab; exact Subtype.val_injective hab
          _ ≤ ∑ w : CSub, (outdeg srcC w - 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    -- Every `e : ESub` with `dstC e ∈ Vred` is the final edge of a chain from `Vred`.
    have hlast_surj : ∀ (e : ESub) (he : RedPred (dstC e)),
        ∃ e₀ : Ered, dstR e₀ = ⟨dstC e, he⟩ ∧ chainEdge e₀ (chainLen e₀ - 1) = e := by
      intro e he
      obtain ⟨r, hr⟩ := hred_ne
      obtain ⟨n, p0, e0, hp0, hpn, hwk0⟩ := hSC_CSub r (srcC e)
      -- Append edge `e` to get a walk `(p1, e1)` of length `n + 1` ending at `dstC e` with `e1 n = e`.
      let p1 : ℕ → CSub := fun t => if t ≤ n then p0 t else dstC e
      let e1 : ℕ → ESub := fun t => if t < n then e0 t else e
      have hwk1 : ∀ t < n + 1, srcC (e1 t) = p1 t ∧ dstC (e1 t) = p1 (t + 1) := by
        intro t ht
        by_cases htn : t < n
        · dsimp only [e1, p1]
          rw [if_pos htn, if_pos (show t ≤ n by omega), if_pos (show t + 1 ≤ n by omega)]
          exact hwk0 t htn
        · have ht_eq : t = n := by omega
          subst t
          dsimp only [e1, p1]
          rw [if_neg (lt_irrefl n), if_pos le_rfl, if_neg (Nat.not_add_one_le_self n)]
          exact ⟨hpn.symm, rfl⟩
      -- Pick the largest index `t ≤ n` where `RedPred (p1 t)`.
      let Sred := (Finset.range (n + 1)).filter (fun t => RedPred (p1 t))
      have hSred_ne : Sred.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [p1, hp0] using hr⟩⟩
      let t0 := Sred.max' hSred_ne
      have ht0_mem : t0 ∈ Sred := Finset.max'_mem Sred hSred_ne
      have ht0_le : t0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1)
      have ht0_red : RedPred (p1 t0) := (Finset.mem_filter.mp ht0_mem).2
      have ht0_after : ∀ u, t0 < u → u ≤ n → ¬ RedPred (p1 u) := by
        intro u hu1 hu2 hur
        have hm : u ∈ Sred := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hur⟩
        have := Finset.le_max' Sred u hm
        omega
      let e0R : Ered := ⟨e1 t0, by rw [(hwk1 t0 (by omega)).1]; exact ht0_red⟩
      have hstep_match : ∀ d ≤ n - t0, stepNonRed^[d] (dstC e0R.1) = p1 (t0 + 1 + d) := by
        intro d
        induction d with
        | zero =>
            intro _
            simpa [e0R] using (hwk1 t0 (by omega)).2
        | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hnr : ¬ RedPred (p1 (t0 + 1 + d)) := ht0_after (t0 + 1 + d) (by omega) (by omega)
            rw [Function.iterate_succ_apply', hprev]
            dsimp [stepNonRed]
            rw [dif_neg hnr]
            have hst := hwk1 (t0 + 1 + d) (by omega)
            have he_eq := (uniq_out_nonred (p1 (t0 + 1 + d)) hnr).unique
              (hnextEdge_src (p1 (t0 + 1 + d)) hnr) hst.1
            rw [he_eq, hst.2, show t0 + 1 + (d + 1) = t0 + 1 + d + 1 by omega]
      have hhit_eq : hitSteps e0R = n - t0 := by
        apply le_antisymm
        · apply Nat.find_min'
          rw [hstep_match (n - t0) le_rfl, show t0 + 1 + (n - t0) = n + 1 by omega]
          simpa [p1, show ¬ (n + 1 ≤ n) by omega] using he
        · by_contra hlt
          have hm := Nat.find_spec (reach_red (dstC e0R.1))
          have hpos_diff : hitSteps e0R < n - t0 := Nat.lt_of_not_le hlt
          rw [hstep_match (hitSteps e0R) hpos_diff.le] at hm
          exact ht0_after (t0 + 1 + hitSteps e0R) (by omega) (by omega) hm
      refine ⟨e0R, Subtype.ext ?_, ?_⟩
      · change stepNonRed^[hitSteps e0R] (dstC e0R.1) = dstC e
        rw [hhit_eq, hstep_match (n - t0) le_rfl, show t0 + 1 + (n - t0) = n + 1 by omega]
        simp [p1]
      · have hcl : chainLen e0R - 1 = n - t0 := by dsimp [chainLen]; omega
        rw [hcl]
        cases hn : n - t0 with
        | zero =>
            have htn_eq : t0 = n := by omega
            simp only [chainEdge, e0R, e1]
            rw [if_neg (by omega)]
        | succ d =>
            have hnr : ¬ RedPred (stepNonRed^[d] (dstC e0R.1)) := hhit_min e0R d (by omega)
            dsimp [chainEdge]
            rw [dif_neg hnr]
            have hprev := hstep_match d (by omega)
            have hst := hwk1 (t0 + 1 + d) (by omega)
            have ht0d : t0 + 1 + d = n := by omega
            rw [ht0d] at hst
            have h_eq_last : e1 n = e := by dsimp [e1]; rw [if_neg (lt_irrefl n)]
            rw [h_eq_last] at hst
            have hp_eq : p1 n = stepNonRed^[d] (dstC e0R.1) := by rw [← ht0d, hprev]
            exact (uniq_out_nonred (stepNonRed^[d] (dstC e0R.1)) hnr).unique
              (hnextEdge_src _ hnr) (hst.1.trans hp_eq)
    have hindR : ∀ v : Vred, indeg dstR v = indeg dstC v.1 := by
      intro v
      let f : { e : Ered // dstR e = v } → { e : ESub // dstC e = v.1 } :=
        fun ⟨e₀, he⟩ => ⟨chainEdge e₀ (chainLen e₀ - 1), by
          have hsp := (hchainEdge_spec e₀ (chainLen e₀ - 1) (by dsimp [chainLen]; omega)).2.2
          rw [hsp]; exact congrArg Subtype.val he⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
        have hv : chainEdge a (chainLen a - 1) = chainEdge b (chainLen b - 1) := congrArg Subtype.val heq
        have hdis := hchain_disj a b (chainLen a - 1) (chainLen b - 1)
          (by dsimp [chainLen]; omega) (by dsimp [chainLen]; omega) hv
        exact Subtype.ext hdis.1
      have hf_surj : Function.Surjective f := by
        rintro ⟨e, he⟩
        obtain ⟨e₀, hdst, hedge⟩ := hlast_surj e (by rw [he]; exact v.2)
        refine ⟨⟨e₀, hdst.trans (Subtype.ext he)⟩, Subtype.ext hedge⟩
      simpa [indeg, Fintype.card_subtype] using Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    have hredR : Fintype.card Vred = 1 ∨ ∀ v : Vred, 2 ≤ outdeg srcR v ∨ 2 ≤ indeg dstR v := by
      refine Or.inr fun v => ?_
      rw [houtR v, hindR v]
      exact v.2
    obtain ⟨r_ex, hr_ex⟩ := hred_ne
    obtain ⟨e_init, he_init⟩ := Finset.card_pos.mp (houtC_pos r_ex)
    haveI : Nonempty Ered := ⟨⟨e_init, by rw [(Finset.mem_filter.mp he_init).2]; exact hr_ex⟩⟩
    have hSC_R : StronglyConnected srcR dstR := by
      have hreach_R : ∀ (n : ℕ) (u v : Vred) (p0 : ℕ → CSub) (e0 : ℕ → ESub),
          p0 0 = u.1 → p0 n = v.1 → IsGraphWalk srcC dstC p0 e0 n → ReachRel srcR dstR u v := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
            intro u v p0 e0 hp0 hpn hwk
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · obtain rfl : u = v := Subtype.ext (hp0.symm.trans hpn)
              exact Relation.ReflTransGen.refl
            · let e₀ : Ered := ⟨e0 0, by rw [(hwk 0 hn_pos).1, hp0]; exact u.2⟩
              let S1 := (Finset.Icc 1 n).filter (fun t => RedPred (p0 t))
              have hS1_ne : S1.Nonempty :=
                ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, le_rfl⟩, hpn ▸ v.2⟩⟩
              let t1 := S1.min' hS1_ne
              have ht1_mem : t1 ∈ S1 := Finset.min'_mem S1 hS1_ne
              have ht1_ge : 1 ≤ t1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1_mem).1).1
              have ht1_le : t1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1_mem).1).2
              have ht1_red : RedPred (p0 t1) := (Finset.mem_filter.mp ht1_mem).2
              have ht1_before : ∀ t, 1 ≤ t → t < t1 → ¬ RedPred (p0 t) := by
                intro t h1 hlt hrt
                have hm : t ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hrt⟩
                have := Finset.min'_le S1 t hm
                omega
              have hm_match : ∀ m ≤ t1 - 1, stepNonRed^[m] (dstC e₀.1) = p0 (1 + m) := by
                intro m
                induction m with
                | zero =>
                    intro _
                    simpa [e₀] using (hwk 0 hn_pos).2
                | succ m ihm =>
                    intro hm_le
                    have hprev := ihm (by omega)
                    have hnr : ¬ RedPred (p0 (1 + m)) := ht1_before (1 + m) (by omega) (by omega)
                    rw [Function.iterate_succ_apply', hprev]
                    dsimp [stepNonRed]
                    rw [dif_neg hnr]
                    have hst := hwk (1 + m) (by omega)
                    have heq := (uniq_out_nonred (p0 (1 + m)) hnr).unique (hnextEdge_src _ hnr) hst.1
                    rw [heq, hst.2]
                    exact congrArg p0 (by omega)
              have hhit_eq : hitSteps e₀ = t1 - 1 := by
                apply le_antisymm
                · apply Nat.find_min'
                  rw [hm_match (t1 - 1) le_rfl, show 1 + (t1 - 1) = t1 by omega]
                  exact ht1_red
                · by_contra hlt
                  have hm := Nat.find_spec (reach_red (dstC e₀.1))
                  have hlt' : hitSteps e₀ < t1 - 1 := Nat.lt_of_not_le hlt
                  rw [hm_match (hitSteps e₀) hlt'.le] at hm
                  exact ht1_before (1 + hitSteps e₀) (by omega) (by omega) hm
              let w1 : Vred := ⟨p0 t1, ht1_red⟩
              have hdst_w1 : dstR e₀ = w1 := by
                apply Subtype.ext
                change stepNonRed^[hitSteps e₀] (dstC e₀.1) = p0 t1
                rw [hhit_eq, hm_match (t1 - 1) le_rfl, show 1 + (t1 - 1) = t1 by omega]
              have hsrc_u : srcR e₀ = u := Subtype.ext ((hwk 0 hn_pos).1.trans hp0)
              have hstep1 : ReachRel srcR dstR u w1 :=
                Relation.ReflTransGen.single ⟨e₀, hsrc_u, hdst_w1⟩
              have htail := ih (n - t1) (by omega) w1 v (fun t => p0 (t1 + t)) (fun t => e0 (t1 + t))
                (by simp [w1]) (by rw [show t1 + (n - t1) = n by omega, hpn])
                (fun t ht => by
                  dsimp only
                  rw [show t1 + (t + 1) = t1 + t + 1 by omega]
                  exact hwk (t1 + t) (by omega))
              exact hstep1.trans htail
      intro u v
      obtain ⟨n, p0, e0, hp0, hpn, hwk0⟩ := hSC_CSub u.1 v.1
      exact reachRel_to_walk (hreach_R n u v p0 e0 hp0 hpn hwk0)
    -- Bound the first hit step by `< Fintype.card CSub ≤ p`.
    have hm0_lt_card : ∀ u : CSub, Nat.find (reach_red u) < Fintype.card CSub := by
      intro u
      by_contra hge
      have hcard_lt : Fintype.card CSub < Fintype.card (Fin (Nat.find (reach_red u) + 1)) := by
        rw [Fintype.card_fin]; omega
      let g : Fin (Nat.find (reach_red u) + 1) → CSub := fun t => stepNonRed^[t.val] u
      obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
      wlog hab : a < b generalizing a b with H
      · exact H b a hne.symm heq.symm (lt_of_le_of_ne (Nat.not_lt.mp hab) hne.symm)
      have hab_val : a.val < b.val := hab
      have ha_lt : a.val < Nat.find (reach_red u) := Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)
      have hred_m : RedPred (stepNonRed^[Nat.find (reach_red u)] u) := Nat.find_spec (reach_red u)
      have hper : ∀ d, stepNonRed^[b.val + d] u = stepNonRed^[a.val + d] u := by
        intro d
        induction d with
        | zero => simpa [g] using heq.symm
        | succ d ih =>
            rw [show b.val + (d + 1) = (b.val + d) + 1 by omega,
                show a.val + (d + 1) = (a.val + d) + 1 by omega,
                Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hmod : ∀ q, stepNonRed^[a.val + q] u = stepNonRed^[a.val + q % (b.val - a.val)] u := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ihq =>
            by_cases hq : q < b.val - a.val
            · rw [Nat.mod_eq_of_lt hq]
            · have hq_ge : b.val - a.val ≤ q := Nat.not_lt.mp hq
              have hsub : a.val + q = b.val + (q - (b.val - a.val)) := by omega
              rw [hsub, hper, ihq (q - (b.val - a.val)) (by omega)]
              congr 2
              rw [Nat.mod_eq_sub_mod hq_ge]
      let m0 := Nat.find (reach_red u)
      have heq_m : stepNonRed^[m0] u = stepNonRed^[a.val + (m0 - a.val) % (b.val - a.val)] u := by
        simpa [show a.val + (m0 - a.val) = m0 by omega] using hmod (m0 - a.val)
      have hlt_m : a.val + (m0 - a.val) % (b.val - a.val) < m0 := by
        have h1 : (m0 - a.val) % (b.val - a.val) < b.val - a.val := Nat.mod_lt _ (by omega)
        have hb_le : b.val ≤ m0 := Nat.le_of_lt_succ b.isLt
        omega
      exact Nat.find_min (reach_red u) hlt_m (heq_m ▸ hred_m)
    have hcardC_le : Fintype.card CSub ≤ p :=
      (Fintype.card_le_of_injective (Subtype.val : CSub → V) Subtype.val_injective).trans (by
        rw [card_Vk])
    let s0 : CSub := ⟨vtx sC, sameSCC_refl src dst _⟩
    let m0 := Nat.find (reach_red s0)
    have hm0_le : m0 ≤ p := by have := hm0_lt_card s0; omega
    have hm0_match : ∀ t (ht : t ≤ m0), stepNonRed^[t] s0 = ⟨vtx (sC + t),
        sameSCC_convex hw (by omega) (by have := hm0_le; omega) hSCsame⟩ := by
      intro t ht
      induction t with
      | zero => simp [s0]
      | succ t ih =>
          have hprev := ih (by omega)
          have hnr : ¬ RedPred ⟨vtx (sC + t), sameSCC_convex hw (by omega) (by have := hm0_le; omega) hSCsame⟩ := by
            intro hrt
            have := Nat.find_min (reach_red s0) (show t < m0 by omega)
            rw [hprev] at this
            exact this hrt
          rw [Function.iterate_succ_apply', hprev]
          dsimp [stepNonRed]
          rw [dif_neg hnr]
          have heq := (uniq_out_nonred _ hnr).unique (hnextEdge_src _ hnr)
            (Subtype.ext (hw (sC + t)).1 : srcC ⟨edg (sC + t), hwalkC (sC + t) (by omega) (by have := hm0_le; omega)⟩ = _)
          apply Subtype.ext
          have := congrArg Subtype.val heq
          dsimp [dstC]
          rw [this]
          exact (hw (sC + t)).2
    let t0 := sC + m0
    have ht0_red : RedPred ⟨vtx t0, sameSCC_convex hw (by omega) (by omega) hSCsame⟩ := by
      have hm := Nat.find_spec (reach_red s0)
      rw [hm0_match m0 le_rfl] at hm
      exact hm
    -- Define the reduced walk along `t0 .. pos 32 ≤ eC`.
    let posEdge (p_cur : ℕ) : ℕ :=
      if h1 : sC ≤ p_cur ∧ p_cur < eC then
        if h2 : RedPred ⟨vtx p_cur, (hwalkC p_cur h1.1 h1.2).1⟩ then
          let e_cur : Ered := ⟨⟨edg p_cur, hwalkC p_cur h1.1 h1.2⟩, by
            change RedPred ⟨src (edg p_cur), _⟩
            simpa only [(hw p_cur).1] using h2⟩
          p_cur + chainLen e_cur
        else p_cur + 1
      else p_cur + 1
    let pos : ℕ → ℕ := Nat.rec t0 (fun _ cur => posEdge cur)
    have hpos_spec : ∀ m (hm : m ≤ 32),
        ∃ (h1 : sC ≤ pos m) (h2 : pos m < eC), pos m ≤ t0 + m * (p + 2) ∧
        RedPred ⟨vtx (pos m), sameSCC_convex hw h1 h2.le hSCsame⟩ := by
      intro m
      induction m with
      | zero =>
          intro _
          have hpos0 : pos 0 = t0 := rfl
          rw [hpos0]
          refine ⟨by omega, by omega, by omega, ht0_red⟩
      | succ m ih =>
          intro hm
          obtain ⟨hs_m, he_m, hbound_m, hred_m⟩ := ih (by omega)
          have hpos_eq : pos (m + 1) = posEdge (pos m) := rfl
          dsimp [posEdge] at hpos_eq
          have h1cond : sC ≤ pos m ∧ pos m < eC := ⟨hs_m, he_m⟩
          have h2cond : RedPred ⟨vtx (pos m), (hwalkC (pos m) hs_m he_m).1⟩ := hred_m
          rw [dif_pos h1cond, dif_pos h2cond] at hpos_eq
          let e_m : Ered := ⟨⟨edg (pos m), hwalkC (pos m) hs_m he_m⟩, by
            change RedPred ⟨src (edg (pos m)), _⟩
            simpa only [(hw (pos m)).1] using h2cond⟩
          have hpos_eq' : pos (m + 1) = pos m + chainLen e_m := hpos_eq
          have hcl_le : chainLen e_m ≤ p + 2 := hlen_le_p2 e_m
          have hpos_hi : pos m + chainLen e_m ≤ t0 + (m + 1) * (p + 2) := by
            rw [Nat.add_one_mul]; omega
          have he_next : pos m + chainLen e_m < eC := by
            have : t0 + (m + 1) * (p + 2) ≤ sC + p + 32 * (p + 2) := by
              have hm1 : (m + 1) * (p + 2) ≤ 32 * (p + 2) := Nat.mul_le_mul_right _ hm
              omega
            omega
          have hstep_walk : ∀ d (hd : d ≤ hitSteps e_m),
              stepNonRed^[d] (dstC e_m.1) =
                ⟨vtx (pos m + 1 + d), sameSCC_convex hw (by omega) (by have hcl : hitSteps e_m + 1 = chainLen e_m := rfl; omega) hSCsame⟩ := by
            intro d hd
            induction d with
            | zero =>
                apply Subtype.ext
                exact (hw (pos m)).2
            | succ d ihd =>
                have hprev := ihd (by omega)
                have hcl : hitSteps e_m + 1 = chainLen e_m := rfl
                have hcl : hitSteps e_m + 1 = chainLen e_m := rfl
                have hs1 : sC ≤ pos m + 1 + d := by omega
                have hs2 : pos m + 1 + d ≤ eC := by omega
                have hs3 : pos m + 1 + d < eC := by omega
                have hnr : ¬ RedPred ⟨vtx (pos m + 1 + d), sameSCC_convex hw hs1 hs2 hSCsame⟩ := by
                  intro hrt
                  have := hhit_min e_m d (by omega)
                  rw [hprev] at this
                  exact this hrt
                rw [Function.iterate_succ_apply', hprev]
                dsimp [stepNonRed]
                rw [dif_neg hnr]
                have hst := hwalkC (pos m + 1 + d) hs1 hs3
                have hsrc_eq : srcC ⟨edg (pos m + 1 + d), hst⟩ =
                    ⟨vtx (pos m + 1 + d), sameSCC_convex hw hs1 hs2 hSCsame⟩ :=
                  Subtype.ext (hw (pos m + 1 + d)).1
                have heq := (uniq_out_nonred _ hnr).unique (hnextEdge_src _ hnr) hsrc_eq
                apply Subtype.ext
                dsimp [dstC]
                rw [congrArg Subtype.val heq]
                have hdst_eq := (hw (pos m + 1 + d)).2
                rw [show pos m + 1 + d + 1 = pos m + 1 + (d + 1) by omega] at hdst_eq
                exact hdst_eq
          refine ⟨by rw [hpos_eq']; omega, by rw [hpos_eq']; exact he_next, by rw [hpos_eq']; exact hpos_hi, ?_⟩
          have hr_spec := Nat.find_spec (reach_red (dstC e_m.1))
          have hpm1 : pos (m + 1) = pos m + 1 + hitSteps e_m := by
            dsimp [chainLen] at hpos_eq'; omega
          rw [hstep_walk (hitSteps e_m) le_rfl] at hr_spec
          have hr' : RedPred ⟨vtx (pos (m + 1)), sameSCC_convex hw (by rw [hpos_eq']; omega) (by rw [hpos_eq']; exact he_next.le) hSCsame⟩ := by
            simpa only [hpm1] using hr_spec
          exact hr'
    have hpos_ge : ∀ m (hm : m ≤ 32), sC ≤ pos m := fun m hm => (hpos_spec m hm).choose
    have hpos_lt : ∀ m (hm : m ≤ 32), pos m < eC := fun m hm => (hpos_spec m hm).choose_spec.choose
    have hpos_bound : ∀ m (hm : m ≤ 32), pos m ≤ t0 + m * (p + 2) :=
      fun m hm => (hpos_spec m hm).choose_spec.choose_spec.1
    have hpos_red : ∀ m (hm : m ≤ 32),
        RedPred ⟨vtx (pos m), sameSCC_convex hw (hpos_ge m hm) (hpos_lt m hm).le hSCsame⟩ :=
      fun m hm => (hpos_spec m hm).choose_spec.choose_spec.2
    let vtxR (m : ℕ) : Vred :=
      if hm : m ≤ 32 then ⟨⟨vtx (pos m), sameSCC_convex hw (hpos_ge m hm) (hpos_lt m hm).le hSCsame⟩,
        hpos_red m hm⟩
      else ⟨r_ex, hr_ex⟩
    let edgR (m : ℕ) : Ered :=
      if hm : m < 32 then ⟨⟨edg (pos m), hwalkC (pos m) (hpos_ge m hm.le) (hpos_lt m hm.le)⟩, by
        change RedPred ⟨src (edg (pos m)), _⟩
        simpa only [(hw (pos m)).1] using hpos_red m hm.le⟩
      else Classical.arbitrary Ered
    have hpos_succ : ∀ m < 32, pos (m + 1) = pos m + chainLen (edgR m) := by
      intro m hm
      have h1 : pos (m + 1) = posEdge (pos m) := rfl
      dsimp [posEdge] at h1
      have hs_m := hpos_ge m hm.le
      have he_m := hpos_lt m hm.le
      have h1cond : sC ≤ pos m ∧ pos m < eC := ⟨hs_m, he_m⟩
      have h2cond : RedPred ⟨vtx (pos m), (hwalkC (pos m) hs_m he_m).1⟩ := hpos_red m hm.le
      rw [dif_pos h1cond, dif_pos h2cond] at h1
      convert h1 using 2
      dsimp [edgR]
      rw [dif_pos hm]
    have hpos_mono : ∀ a b, a ≤ b → b ≤ 32 → pos a ≤ pos b := by
      intro a b hab hb
      induction b with
      | zero =>
          obtain rfl : a = 0 := by omega
          exact le_rfl
      | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) (by omega)).trans (by rw [hpos_succ b (by omega)]; omega)
    have hpos_strict : ∀ a b, a < b → b ≤ 32 → pos a < pos b := by
      intro a b hab hb
      have h1 : pos a + 1 ≤ pos (a + 1) := by
        rw [hpos_succ a (by omega)]
        dsimp [chainLen]; omega
      have h2 := hpos_mono (a + 1) b hab hb
      omega
    have hchain_on_w : ∀ m (hm : m < 32) u (hu : u < chainLen (edgR m)),
        (⟨edg (pos m + u), hwalkC (pos m + u)
          (by have := hpos_ge m hm.le; omega)
          (by have := hpos_lt (m + 1) hm; rw [hpos_succ m hm] at this; omega)⟩ : ESub) =
          chainEdge (edgR m) u := by
      intro m hm u hu
      induction u with
      | zero =>
          have hsp := (hchainEdge_spec (edgR m) 0 hu).1 rfl
          rw [hsp]
          dsimp [edgR]
          rw [dif_pos hm]
      | succ u ihu =>
          have hsp := (hchainEdge_spec (edgR m) (u + 1) hu).2.1 (by omega)
          have hprev_dst := (hchainEdge_spec (edgR m) u (by omega)).2.2
          have hprev := ihu (by omega)
          have hpm := hpos_ge m hm.le
          have hpm1 := hpos_lt (m + 1) hm
          rw [hpos_succ m hm] at hpm1
          have heq_dst : dstC (chainEdge (edgR m) u) =
              ⟨vtx (pos m + (u + 1)), sameSCC_convex hw (by omega) (by omega) hSCsame⟩ := by
            rw [← hprev]
            apply Subtype.ext
            dsimp [dstC]
            have := (hw (pos m + u)).2
            rw [show pos m + u + 1 = pos m + (u + 1) by omega] at this
            exact this
          have heq_src : srcC (chainEdge (edgR m) (u + 1)) =
              ⟨vtx (pos m + (u + 1)), sameSCC_convex hw (by omega) (by omega) hSCsame⟩ := by
            rw [hsp.2, Nat.add_sub_cancel, ← hprev_dst, heq_dst]
          have hsrc_w : srcC (⟨edg (pos m + (u + 1)), hwalkC (pos m + (u + 1)) (by omega) (by omega)⟩ : ESub) =
              ⟨vtx (pos m + (u + 1)), sameSCC_convex hw (by omega) (by omega) hSCsame⟩ :=
            Subtype.ext (hw (pos m + (u + 1))).1
          exact ((uniq_out_nonred _ (by rw [← heq_src]; exact hsp.1)).unique hsrc_w heq_src)
    have hwalkR : IsGraphWalk srcR dstR vtxR edgR 32 := by
      intro m hm
      constructor
      · apply Subtype.ext
        apply Subtype.ext
        dsimp [srcR, edgR, vtxR]
        rw [dif_pos hm, dif_pos hm.le]
        exact (hw (pos m)).1
      · apply Subtype.ext
        apply Subtype.ext
        have hu_pos : 0 < chainLen (edgR m) := by dsimp [chainLen]; omega
        have hlast_sp := (hchainEdge_spec (edgR m) (chainLen (edgR m) - 1) (by omega)).2.2
        have hlast_w := hchain_on_w m hm (chainLen (edgR m) - 1) (by omega)
        have hdst_eq : dstR (edgR m) = ⟨dstC (chainEdge (edgR m) (chainLen (edgR m) - 1)), by
            change RedPred (dstC _)
            rw [hlast_sp]
            change RedPred (stepNonRed^[hitSteps (edgR m)] (dstC (edgR m).1))
            exact Nat.find_spec (reach_red (dstC (edgR m).1))⟩ := by
          apply Subtype.ext
          change stepNonRed^[hitSteps (edgR m)] (dstC (edgR m).1) = dstC (chainEdge (edgR m) (chainLen (edgR m) - 1))
          rw [hlast_sp]
          rfl
        have h1 : (dstR (edgR m)).1.1 = (dstC (chainEdge (edgR m) (chainLen (edgR m) - 1))).1 :=
          congrArg (fun z : Vred => z.1.1) hdst_eq
        change (dstR (edgR m)).1.1 = (vtxR (m + 1)).1.1
        rw [h1, ← hlast_w]
        dsimp [dstC]
        rw [(hw (pos m + (chainLen (edgR m) - 1))).2]
        have hpm1 : pos m + (chainLen (edgR m) - 1) + 1 = pos (m + 1) := by
          rw [hpos_succ m hm]; dsimp [chainLen]; omega
        rw [hpm1]
        dsimp [vtxR]
        rw [dif_pos (show m + 1 ≤ 32 by omega)]
    have hgap := reduced_multigraph_hasGapWitness srcR dstR hSC_R hsurR hredR vtxR edgR hwalkR
    -- Helper: if `edgR (a - 1 - t) = edgR (b - 1 - t)` for `t < h`, then `(pos a - pos (a - h)) = pos b - pos (b - h)`
    -- and every `edg` along the suffix agrees, and `vtx (pos (a - h)) = vtx (pos (b - h))`.
    have hlen_sum : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ 32 →
        pos m₂ - pos m₁ = ∑ u ∈ Finset.Ico m₁ m₂, chainLen (edgR u) := by
      intro m₁ m₂ hm₁₂ hm₂
      induction m₂ with
      | zero =>
          obtain rfl : m₁ = 0 := by omega
          simp
      | succ m₂ ih =>
          rcases eq_or_lt_of_le hm₁₂ with rfl | hlt
          · simp
          · rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega) (by omega), hpos_succ m₂ (by omega)]
            have hm_mono := hpos_mono m₁ m₂ (by omega) (by omega)
            omega
    have hsum_Ico_shift : ∀ (f : ℕ → ℕ) (x n : ℕ),
        ∑ u ∈ Finset.Ico x (x + n), f u = ∑ u ∈ Finset.range n, f (x + u) := by
      intro f x n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [show x + (n + 1) = (x + n) + 1 by omega,
              Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
    have hsuf_match : ∀ a b h : ℕ, a < b → b ≤ 32 → h ≤ a → vtxR a = vtxR b →
        (∀ t < h, edgR (a - 1 - t) = edgR (b - 1 - t)) →
        pos a - pos (a - h) = pos b - pos (b - h) ∧
        Match w (pos (a - h)) (pos (b - h)) (k + (pos a - pos (a - h))) := by
      intro a b h hab hb ha hva heq_e
      have heq_step : ∀ u < h, edgR (a - h + u) = edgR (b - h + u) := by
        intro u hu
        have := heq_e (h - 1 - u) (by omega)
        rwa [show a - 1 - (h - 1 - u) = a - h + u by omega,
             show b - 1 - (h - 1 - u) = b - h + u by omega] at this
      have hdiff_eq : pos a - pos (a - h) = pos b - pos (b - h) := by
        rw [hlen_sum (a - h) a (by omega) (by omega), hlen_sum (b - h) b (by omega) hb]
        have ha_id : Finset.Ico (a - h) a = Finset.Ico (a - h) ((a - h) + h) := by congr 2; omega
        have hb_id : Finset.Ico (b - h) b = Finset.Ico (b - h) ((b - h) + h) := by congr 2; omega
        rw [ha_id, hb_id, hsum_Ico_shift _ (a - h) h, hsum_Ico_shift _ (b - h) h]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [heq_step u (Finset.mem_range.mp hu)]
      have hv_eq : vtx (pos (a - h)) = vtx (pos (b - h)) := by
        rcases Nat.eq_zero_or_pos h with rfl | hh_pos
        · simp only [Nat.sub_zero]
          have h1 := congrArg (fun z : Vred => z.1.1) hva
          dsimp [vtxR] at h1
          rw [dif_pos (by omega), dif_pos hb] at h1
          exact h1
        · have he0 := heq_step 0 hh_pos
          simp only [Nat.add_zero] at he0
          have h1 := congrArg (fun z : Ered => src z.1.1) he0
          dsimp [edgR] at h1
          rw [dif_pos (by omega), dif_pos (by omega), (hw (pos (a - h))).1, (hw (pos (b - h))).1] at h1
          exact h1
      -- Show `∀ d < H, edg (pos (a - h) + d) = edg (pos (b - h) + d)` by induction on prefix `h_step ≤ h`.
      let H := pos a - pos (a - h)
      have he_match : ∀ t ≤ h, ∀ d < pos (a - h + t) - pos (a - h),
          edg (pos (a - h) + d) = edg (pos (b - h) + d) := by
        intro t
        induction t with
        | zero => intro _ d hd; simp at hd
        | succ t iht =>
            intro ht d hd
            have hpt : pos (a - h + t) - pos (a - h) = pos (b - h + t) - pos (b - h) := by
              rw [hlen_sum (a - h) (a - h + t) (by omega) (by omega),
                  hlen_sum (b - h) (b - h + t) (by omega) (by omega),
                  hsum_Ico_shift _ (a - h) t, hsum_Ico_shift _ (b - h) t]
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [heq_step u (by have := Finset.mem_range.mp hu; omega)]
            by_cases hd_old : d < pos (a - h + t) - pos (a - h)
            · exact iht (by omega) d hd_old
            · let u := d - (pos (a - h + t) - pos (a - h))
              have hm_a : pos (a - h) ≤ pos (a - h + t) := hpos_mono _ _ (by omega) (by omega)
              have hm_b : pos (b - h) ≤ pos (b - h + t) := hpos_mono _ _ (by omega) (by omega)
              have hlen_eq : chainLen (edgR (a - h + t)) = chainLen (edgR (b - h + t)) :=
                congrArg chainLen (heq_step t (by omega))
              have ha_succ : pos (a - h + t + 1) = pos (a - h + t) + chainLen (edgR (a - h + t)) :=
                hpos_succ (a - h + t) (by omega)
              have hb_succ : pos (b - h + t + 1) = pos (b - h + t) + chainLen (edgR (b - h + t)) :=
                hpos_succ (b - h + t) (by omega)
              have hu_lt : u < chainLen (edgR (a - h + t)) := by
                rw [show a - h + (t + 1) = a - h + t + 1 by omega, ha_succ] at hd
                omega
              have hca := hchain_on_w (a - h + t) (by omega) u hu_lt
              have hcb := hchain_on_w (b - h + t) (by omega) u (hlen_eq ▸ hu_lt)
              have he_ch : chainEdge (edgR (a - h + t)) u = chainEdge (edgR (b - h + t)) u := by
                rw [heq_step t (by omega)]
              have ha_idx : pos (a - h) + d = pos (a - h + t) + u := by omega
              have hb_idx : pos (b - h) + d = pos (b - h + t) + u := by omega
              rw [ha_idx, hb_idx]
              have h1 := congrArg (fun z : ESub => z.1) hca
              have h2 := congrArg (fun z : ESub => z.1) hcb
              have h3 := congrArg (fun z : ESub => z.1) he_ch
              exact h1.trans (h3.trans h2.symm)
      refine ⟨hdiff_eq, factor_match_of_edgK w k hv_eq fun d hd => ?_⟩
      have he_m := he_match h le_rfl d (by simpa [show a - h + h = a by omega] using hd)
      exact he_m
    rcases hgap with ⟨a, b, h, hab, hb, ha, hba, hva, heq_e⟩ |
        ⟨a₁, b₁, h₁, a₂, b₂, h₂, a₃, b₃, h₃, g₁, g₂, g₃, d12, d13, d23⟩
    · -- Subcase B1: `b - h ≤ a`, so `L - (j - i) ≥ k` directly!
      obtain ⟨hdiff, hm⟩ := hsuf_match a b h hab hb ha hva heq_e
      let i := pos (a - h)
      let j := pos (b - h)
      let H := pos a - pos (a - h)
      refine ⟨i, j, k + H, ?_, ?_, ?_, ?_, hm, ?_⟩
      · exact hAs.trans (hpos_ge (a - h) (by omega))
      · exact hpos_strict (a - h) (b - h) (by omega) (by omega)
      · have hjH : j + H = pos b := by
          have := hpos_mono (b - h) b (by omega) hb
          omega
        have hpb_le := hpos_lt b hb
        omega
      · have hij : j - i ≤ pos 32 - pos 0 := by
          have h1 := hpos_mono 0 (a - h) (Nat.zero_le _) (by omega)
          have h2 := hpos_mono (b - h) 32 (by omega) le_rfl
          omega
        have hpos0 : pos 0 = t0 := rfl
        have hpos32 := hpos_bound 32 le_rfl
        omega
      · have hj_le_a : pos (b - h) ≤ pos a := hpos_mono (b - h) a hba (by omega)
        have hia : pos (a - h) ≤ pos a := hpos_mono (a - h) a (by omega) (by omega)
        omega
    · -- Subcase B2: Three edge-disjoint positive gaps summing to `≤ p + 2`.
      let S1 := Finset.Ico a₁ (b₁ - h₁)
      let S2 := Finset.Ico a₂ (b₂ - h₂)
      let S3 := Finset.Ico a₃ (b₃ - h₃)
      let Sall := S1 ∪ S2 ∪ S3
      have hedgR_inj : Set.InjOn edgR Sall := by
        intro x hx y hy heq
        by_contra hne
        have hinj_self : ∀ (a bh : ℕ), (∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ < bh → edgR t₁ ≠ edgR t₂) →
            x ∈ Finset.Ico a bh → y ∈ Finset.Ico a bh → False := by
          intro a bh hdis hx' hy'
          rw [Finset.mem_Ico] at hx' hy'
          rcases lt_or_gt_of_ne hne with hxy | hyx
          · exact hdis x y hx'.1 hxy hy'.2 heq
          · exact hdis y x hy'.1 hyx hx'.2 heq.symm
        simp only [Sall, Finset.mem_coe, Finset.mem_union] at hx hy
        rcases hx with (hx1 | hx2) | hx3 <;> rcases hy with (hy1 | hy2) | hy3
        · exact hinj_self a₁ (b₁ - h₁) g₁.2.2.2.2.2.2 hx1 hy1
        · rw [Finset.mem_Ico] at hx1 hy2
          exact d12 x y hx1.1 hx1.2 hy2.1 hy2.2 heq
        · rw [Finset.mem_Ico] at hx1 hy3
          exact d13 x y hx1.1 hx1.2 hy3.1 hy3.2 heq
        · rw [Finset.mem_Ico] at hx2 hy1
          exact d12 y x hy1.1 hy1.2 hx2.1 hx2.2 heq.symm
        · exact hinj_self a₂ (b₂ - h₂) g₂.2.2.2.2.2.2 hx2 hy2
        · rw [Finset.mem_Ico] at hx2 hy3
          exact d23 x y hx2.1 hx2.2 hy3.1 hy3.2 heq
        · rw [Finset.mem_Ico] at hx3 hy1
          exact d13 y x hy1.1 hy1.2 hx3.1 hx3.2 heq.symm
        · rw [Finset.mem_Ico] at hx3 hy2
          exact d23 y x hy2.1 hy2.2 hx3.1 hx3.2 heq.symm
        · exact hinj_self a₃ (b₃ - h₃) g₃.2.2.2.2.2.2 hx3 hy3
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1 hx2
        exact d12 x x hx1.1 hx1.2 hx2.1 hx2.2 rfl
      have hdisj13 : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx3
        rw [Finset.mem_Ico] at hx1 hx3
        exact d13 x x hx1.1 hx1.2 hx3.1 hx3.2 rfl
      have hdisj23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]
        intro x hx2 hx3
        rw [Finset.mem_Ico] at hx2 hx3
        exact d23 x x hx2.1 hx2.2 hx3.1 hx3.2 rfl
      have hsum_all_le : ∑ u ∈ Sall, chainLen (edgR u) ≤ p + 2 := by
        calc ∑ u ∈ Sall, chainLen (edgR u)
            = ∑ e₀ ∈ Sall.image edgR, chainLen e₀ := by rw [Finset.sum_image hedgR_inj]
          _ ≤ ∑ e₀ : Ered, chainLen e₀ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ ≤ Fintype.card ESub := hsum_chainLen
          _ ≤ p + 2 := hcardE_p2
      have hsum_split : (pos (b₁ - h₁) - pos a₁) + (pos (b₂ - h₂) - pos a₂) + (pos (b₃ - h₃) - pos a₃) ≤
          p + 2 := by
        rw [hlen_sum a₁ (b₁ - h₁) g₁.2.2.2.1.le (by omega),
            hlen_sum a₂ (b₂ - h₂) g₂.2.2.2.1.le (by omega),
            hlen_sum a₃ (b₃ - h₃) g₃.2.2.2.1.le (by omega)]
        have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
        have hadd : ∑ u ∈ Sall, chainLen (edgR u) =
            (∑ u ∈ S1, chainLen (edgR u)) + (∑ u ∈ S2, chainLen (edgR u)) + (∑ u ∈ S3, chainLen (edgR u)) := by
          dsimp [Sall]
          rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
        rw [hadd] at hsum_all_le
        omega
      have hpick : ∀ a b h : ℕ, a < b → b ≤ 32 → h ≤ a → a < b - h → vtxR a = vtxR b →
          (∀ t < h, edgR (a - 1 - t) = edgR (b - 1 - t)) →
          3 * (pos (b - h) - pos a) ≤ p + 2 →
          ∃ i j L : ℕ, A ≤ i ∧ i < j ∧ j + L ≤ A + 110 * (p + 2) + k ∧
            j - i ≤ 32 * (p + 2) ∧ Match w i j L ∧
            3 * L + (p + 2) ≥ 3 * ((j - i) + k) := by
        intro a b h hab hb ha ha_bh hva heq_e hgap_small
        obtain ⟨hdiff, hm⟩ := hsuf_match a b h hab hb ha hva heq_e
        let i := pos (a - h)
        let j := pos (b - h)
        let H := pos a - pos (a - h)
        refine ⟨i, j, k + H, ?_, ?_, ?_, ?_, hm, ?_⟩
        · exact hAs.trans (hpos_ge (a - h) (by omega))
        · exact hpos_strict (a - h) (b - h) (by omega) (by omega)
        · have hjH : j + H = pos b := by
            have := hpos_mono (b - h) b (by omega) hb
            omega
          have hpb_lt := hpos_lt b hb
          omega
        · have hij : j - i ≤ pos 32 - pos 0 := by
            have h1 := hpos_mono 0 (a - h) (Nat.zero_le _) (by omega)
            have h2 := hpos_mono (b - h) 32 (by omega) le_rfl
            omega
          have hpos0 : pos 0 = t0 := rfl
          have hpos32 := hpos_bound 32 le_rfl
          omega
        · have hia : pos (a - h) ≤ pos a := hpos_mono (a - h) a (by omega) (by omega)
          have hj_gt : pos a ≤ pos (b - h) := hpos_mono a (b - h) ha_bh.le (by omega)
          omega
      rcases le_or_gt (3 * (pos (b₁ - h₁) - pos a₁)) (p + 2) with hg1 | hg1
      · exact hpick a₁ b₁ h₁ g₁.1 g₁.2.1 g₁.2.2.1 g₁.2.2.2.1 g₁.2.2.2.2.1 g₁.2.2.2.2.2.1 hg1
      · rcases le_or_gt (3 * (pos (b₂ - h₂) - pos a₂)) (p + 2) with hg2 | hg2
        · exact hpick a₂ b₂ h₂ g₂.1 g₂.2.1 g₂.2.2.1 g₂.2.2.2.1 g₂.2.2.2.2.1 g₂.2.2.2.2.2.1 hg2
        · have hg3 : 3 * (pos (b₃ - h₃) - pos a₃) ≤ p + 2 := by omega
          exact hpick a₃ b₃ h₃ g₃.1 g₃.2.1 g₃.2.2.1 g₃.2.2.2.1 g₃.2.2.2.2.1 g₃.2.2.2.2.2.1 hg3
  · -- Case A: pure cycle `∀ v : CSub, ¬ RedPred v`.
    push Not at hred_ne
    have hout_one : ∀ v : CSub, outdeg srcC v = 1 := by
      intro v
      have h1 := houtC_pos v
      have hn2 : ¬ (2 ≤ outdeg srcC v) := fun h => hred_ne v (Or.inl h)
      omega
    have uniq_out_C : ∀ v : CSub, ∃! e : ESub, srcC e = v := by
      intro v
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hout_one v)
      refine ⟨e, ?_, ?_⟩
      · have hm : e ∈ Finset.univ.filter (fun x => srcC x = v) := by rw [he]; simp
        exact (Finset.mem_filter.mp hm).2
      · intro y hy
        have hm : y ∈ Finset.univ.filter (fun x => srcC x = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [he, Finset.mem_singleton] at hm
        exact hm
    have hcardC_le : Fintype.card CSub ≤ p :=
      (Fintype.card_le_of_injective (Subtype.val : CSub → V) Subtype.val_injective).trans (by
        rw [card_Vk])
    have hsCp_lt : sC + p < eC := by omega
    let g : Fin (p + 1) → CSub := fun t =>
      ⟨vtx (sC + t.val), sameSCC_convex hw (by omega) (by omega) hSCsame⟩
    obtain ⟨da, db, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [Fintype.card_fin]; omega)
    wlog hlt : da < db generalizing da db with Hw
    · exact Hw db da hne.symm heq.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm)
    let a := sC + da.val
    let b := sC + db.val
    have hab : a < b := by omega
    have hb_lt : b < eC := by have := db.isLt; omega
    have hva_b : vtx a = vtx b := congrArg Subtype.val heq
    have hstep_match : ∀ u, b + u < eC →
        vtx (a + u) = vtx (b + u) ∧ edg (a + u) = edg (b + u) := by
      intro u hu
      induction u with
      | zero =>
          have hv0 : vtx a = vtx b := hva_b
          let ha_e : ESub := ⟨edg a, hwalkC a (by omega) (by omega)⟩
          let hb_e : ESub := ⟨edg b, hwalkC b (by omega) hu⟩
          have hsrc_eq : srcC ha_e = srcC hb_e := Subtype.ext (by dsimp [srcC, ha_e, hb_e]; rw [(hw a).1, (hw b).1, hv0])
          have he0 := (uniq_out_C (srcC ha_e)).unique rfl hsrc_eq.symm
          exact ⟨hv0, congrArg Subtype.val he0⟩
      | succ u ihu =>
          obtain ⟨_, heu⟩ := ihu (by omega)
          have hvu : vtx (a + (u + 1)) = vtx (b + (u + 1)) := by
            rw [show a + (u + 1) = a + u + 1 by omega, show b + (u + 1) = b + u + 1 by omega,
                ← (hw (a + u)).2, ← (hw (b + u)).2, heu]
          let ha_e : ESub := ⟨edg (a + (u + 1)), hwalkC _ (by omega) (by omega)⟩
          let hb_e : ESub := ⟨edg (b + (u + 1)), hwalkC _ (by omega) hu⟩
          have hsrc_eq : srcC ha_e = srcC hb_e := Subtype.ext (by
            dsimp [srcC, ha_e, hb_e]
            rw [(hw (a + (u + 1))).1, (hw (b + (u + 1))).1, hvu])
          have heu1 := (uniq_out_C (srcC ha_e)).unique rfl hsrc_eq.symm
          exact ⟨hvu, congrArg Subtype.val heu1⟩
    have hm : Match w a b (k + (eC - b)) :=
      factor_match_of_edgK w k hva_b fun u hu => (hstep_match u (by omega)).2
    refine ⟨a, b, k + (eC - b), by omega, hab, by omega, by have := db.isLt; omega, hm, ?_⟩
    have h1 : b - a ≤ p := by have := db.isLt; omega
    omega

end ReducedWalkExtraction

section MainComplexities

private theorem complexity_mono {α : Type*} [Finite α] (w : ℕ → α) (k : ℕ) :
    complexity w k ≤ complexity w (k + 1) := by
  let S1 := Set.range (fun i : ℕ => fun t : Fin (k + 1) => w (i + t))
  let S0 := Set.range (fun i : ℕ => fun t : Fin k => w (i + t))
  let proj : S1 → S0 := fun f =>
    ⟨fun t : Fin k => f.1 t.castSucc, by
      obtain ⟨i, hi⟩ := f.2
      exact ⟨i, funext fun t => congrFun hi t.castSucc⟩⟩
  have hsurj : Function.Surjective proj := by
    rintro ⟨f, i, rfl⟩
    refine ⟨⟨fun t : Fin (k + 1) => w (i + t), i, rfl⟩, Subtype.ext (funext fun t => rfl)⟩
  haveI : Finite S1 := Subtype.finite
  simpa [complexity] using Nat.card_le_card_of_surjective proj hsurj

/-- Local critical-exponent dichotomy on any low-complexity window `(k, k+1)` at starting index `A`. -/
theorem local_exponent_of_low_complexity {α : Type*} [Finite α] (w : ℕ → α) (k A : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδk : 2 ≤ δ * k)
    (hp : (complexity w k : ℝ) ≤ (3 - δ) * k)
    (hsur : complexity w (k + 1) ≤ complexity w k + 2) :
    ∃ i j L : ℕ, A ≤ i ∧ i < j ∧
      j + L ≤ A + 110 * (complexity w k + 2) + k ∧
      Match w i j L ∧
      (2 : ℝ) + δ / 288 - 1 / (144 * k) ≤ ((L + (j - i) : ℕ) : ℝ) / ((j - i : ℕ) : ℝ) := by
  obtain ⟨i, j, L, hAi, hij, hjL, hji, hm, hineq⟩ := complexity_three_window_match w k A hsur
  refine ⟨i, j, L, hAi, hij, hjL, hm, ?_⟩
  let p := complexity w k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hk_eq : k = 0 := by
      have : (k : ℝ) ≤ 0 := le_of_not_gt hk0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
    rw [hk_eq, Nat.cast_zero, mul_zero] at hδk
    linarith
  have hs_pos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - i by omega)
  have hp_add : (p : ℝ) + 2 ≤ 3 * (k : ℝ) := by
    change (complexity w k : ℝ) + 2 ≤ 3 * k
    linarith
  have hs_le : ((j - i : ℕ) : ℝ) ≤ 96 * (k : ℝ) := by
    have hj_R : ((j - i : ℕ) : ℝ) ≤ 32 * ((p : ℝ) + 2) := by exact_mod_cast hji
    linarith
  have hnum : δ * (k : ℝ) - 2 ≤ 3 * ((L : ℝ) - ((j - i : ℕ) : ℝ)) := by
    have hineq_R : 3 * (((j - i : ℕ) : ℝ) + k) ≤ 3 * (L : ℝ) + ((p : ℝ) + 2) := by exact_mod_cast hineq
    have hp_R : (p : ℝ) ≤ (3 - δ) * (k : ℝ) := hp
    linarith
  have hnum_nn : 0 ≤ δ * (k : ℝ) - 2 := sub_nonneg.mpr hδk
  have hstep1 : (δ * (k : ℝ) - 2) / (288 * (k : ℝ)) ≤
      (δ * (k : ℝ) - 2) / (3 * ((j - i : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left hnum_nn (by positivity)
    linarith
  have hstep2 : (δ * (k : ℝ) - 2) / (3 * ((j - i : ℕ) : ℝ)) ≤
      ((L : ℝ) - ((j - i : ℕ) : ℝ)) / ((j - i : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hs_pos]
    nlinarith
  have hLHS : (2 : ℝ) + δ / 288 - 1 / (144 * (k : ℝ)) = 2 + (δ * (k : ℝ) - 2) / (288 * (k : ℝ)) := by
    field_simp; ring
  have hRHS : ((L + (j - i) : ℕ) : ℝ) / ((j - i : ℕ) : ℝ) =
      2 + ((L : ℝ) - ((j - i : ℕ) : ℝ)) / ((j - i : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [hLHS, hRHS]
  linarith

/-- Main theorem of Paper 1: every aperiodic separated word has `liminf_{k → ∞} p_w(k) / k ≥ 3`. -/
theorem liminf_complexity_ge_three {α : Type*} [Finite α] {w : ℕ → α}
    (hsep : Separated w) (hap : Aperiodic w) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, (3 - δ) * (k : ℝ) ≤ (complexity w k : ℝ) := by
  classical
  intro δ hδ
  wlog hδ1 : δ ≤ 1 generalizing δ with Hw
  · filter_upwards [Hw 1 one_pos le_rfl] with k hk
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let ε : ℝ := δ / 3000
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := hsep ε hε
  -- By aperiodicity, bound `L` for all finitely many pairs `i < j < N₀`.
  let pairWit (i j : ℕ) : ℕ :=
    if hij : i < j then Nat.find (hap i (j - i) (by omega)) - i + 1 else 0
  let L_fin := (Finset.product (Finset.range (N₀ + 1)) (Finset.range (N₀ + 1))).sup
    (fun ij => pairWit ij.1 ij.2)
  have hL_fin_bound : ∀ i j L : ℕ, i < j → j < N₀ → Match w i j L → L ≤ L_fin := by
    intro i j L hij hj hm
    by_contra hgt
    have hn_ex := Nat.find_spec (hap i (j - i) (by omega))
    let m := Nat.find (hap i (j - i) (by omega))
    have hmem : (i, j) ∈ Finset.product (Finset.range (N₀ + 1)) (Finset.range (N₀ + 1)) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : pairWit i j ≤ L_fin := Finset.le_sup (f := fun ij : ℕ × ℕ => pairWit ij.1 ij.2) hmem
    have hpw : pairWit i j = m - i + 1 := by simp [pairWit, hij, m]
    have hm_ge : i ≤ m := hn_ex.1
    have hltL : m - i < L := by omega
    have hmatch := hm (m - i) hltL
    rw [show i + (m - i) = m by omega, show j + (m - i) = m + (j - i) by omega] at hmatch
    exact hn_ex.2 hmatch
  -- Choose `K₁` large enough so `(δ / 2) * K₁ > 6 * (L_fin + 1000)`.
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((12 : ℝ) * (L_fin + 1000) / δ)
  have hlow_imp : ∀ k ≥ K₁, complexity w (k + 1) ≤ complexity w k + 2 →
      (3 - δ / 2) * (k : ℝ) < (complexity w k : ℝ) := by
    intro k hk hsur
    by_contra hle
    push Not at hle
    obtain ⟨i, j, L, _, hij, hjL, hji, hm, hineq⟩ := complexity_three_window_match w k 0 hsur
    let p := complexity w k
    have hp_R : (p : ℝ) ≤ (3 - δ / 2) * (k : ℝ) := hle
    have hk_R : (12 : ℝ) * (L_fin + 1000) / δ < (k : ℝ) := by
      have : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hδk_big : (12 : ℝ) * (L_fin + 1000) < δ * (k : ℝ) := by
      rw [mul_comm δ (k : ℝ)]; exact (div_lt_iff₀ hδ).mp hk_R
    have h3L_big : (3 : ℝ) * (L : ℝ) ≥ δ / 2 * (k : ℝ) - 2 := by
      have h1 : 3 * (((j - i : ℕ) : ℝ) + k) ≤ 3 * (L : ℝ) + ((p : ℝ) + 2) := by
        dsimp [p]; exact_mod_cast hineq
      have h2 : (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hL_gt : L_fin < L := by
      have : (L_fin : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast this
    have hj_ge : N₀ ≤ j := by
      by_contra hlt
      exact absurd (hL_fin_bound i j L hij (Nat.not_le.mp hlt) hm) (not_le_of_gt hL_gt)
    have hsep_j := hN₀ i j L hij hj_ge hm
    have hj_R : (j : ℝ) ≤ 331 * (k : ℝ) + 220 := by
      have h1 : (j : ℝ) + (L : ℝ) ≤ 110 * ((p : ℝ) + 2) + (k : ℝ) := by
        exact_mod_cast (by simpa [Nat.zero_add] using hjL : j + L ≤ 110 * (p + 2) + k)
      have h2 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hineq_R : 3 * (((j - i : ℕ) : ℝ) + k) ≤ 3 * (L : ℝ) + ((p : ℝ) + 2) := by exact_mod_cast hineq
    have hcontra : δ / 2 * (k : ℝ) - 2 ≤ 3 * ε * (331 * (k : ℝ) + 220) := by
      have h3e : 3 * ε * (j : ℝ) ≤ 3 * ε * (331 * (k : ℝ) + 220) :=
        mul_le_mul_of_nonneg_left hj_R (by positivity)
      linarith
    have heps_simp : 3 * ε * (331 * (k : ℝ) + 220) = 993 / 3000 * δ * (k : ℝ) + 660 / 3000 * δ := by
      dsimp [ε]; ring
    rw [heps_simp] at hcontra
    linarith
  -- Pass from all `complexity w (k+1) ≤ complexity w k + 2` to all large `n` by induction.
  have hind : ∀ n ≥ K₁, (3 - δ / 2) * (n : ℝ) - 3 * (K₁ : ℝ) - 3 ≤ (complexity w n : ℝ) := by
    intro n hn
    induction n with
    | zero =>
        obtain rfl : K₁ = 0 := by omega
        have h0 : (0 : ℝ) ≤ (complexity w 0 : ℝ) := Nat.cast_nonneg _
        linarith
    | succ n ih =>
        by_cases hn_eq : n + 1 = K₁
        · rw [hn_eq]
          have : (0 : ℝ) ≤ (complexity w K₁ : ℝ) := Nat.cast_nonneg _
          nlinarith [Nat.cast_nonneg (α := ℝ) K₁]
        · have hn_ge : K₁ ≤ n := by omega
          have ih_n := ih hn_ge
          by_cases hgt : (3 - δ / 2) * (n : ℝ) < (complexity w n : ℝ)
          · have hmono : (complexity w n : ℝ) ≤ (complexity w (n + 1) : ℝ) := by
              exact_mod_cast complexity_mono w n
            push_cast
            have hK_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
            linarith
          · have hsur_not : ¬ (complexity w (n + 1) ≤ complexity w n + 2) := fun hs => hgt (hlow_imp n hn_ge hs)
            have hstep : complexity w n + 3 ≤ complexity w (n + 1) := by omega
            have hstep_R : (complexity w n : ℝ) + 3 ≤ (complexity w (n + 1) : ℝ) := by exact_mod_cast hstep
            push_cast
            linarith
  rw [eventually_atTop]
  refine ⟨max K₁ (Nat.ceil (((6 : ℝ) * (K₁ : ℝ) + 6) / δ)), fun n hn => ?_⟩
  have hn1 : K₁ ≤ n := le_of_max_le_left hn
  have hn2 : ((6 : ℝ) * (K₁ : ℝ) + 6) / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hdn : (6 : ℝ) * (K₁ : ℝ) + 6 ≤ δ * (n : ℝ) := by
    rw [mul_comm δ (n : ℝ)]; exact (div_le_iff₀ hδ).mp hn2
  have hba := hind n hn1
  linarith

/-- Base-`b` fractional digit sequence of an irrational real number is aperiodic. -/
theorem aperiodic_digit {x : ℝ} (hx : Irrational x) {b : ℕ} (hb : 2 ≤ b) :
    Aperiodic (digit x hb) := by
  intro M s hs
  by_contra! hper
  have hm_all : ∀ L : ℕ, Match (digit x hb) M (M + s) L := by
    intro L t _
    rw [show M + s + t = M + t + s by omega]
    exact hper (M + t) (by omega)
  have hb1 : 1 < b := by omega
  have hC : 1 ≤ b ^ s - 1 := by
    have : 2 ≤ b ^ s := le_trans hb (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hs)
    omega
  let C : ℕ := b ^ s - 1
  let q : ℕ := C * b ^ M
  let p : ℤ := ⌊x * (b : ℝ) ^ (M + s)⌋ - ⌊x * (b : ℝ) ^ M⌋
  have hne : x ≠ (p : ℝ) / (q : ℝ) := by
    intro heq
    have hrat : ∃ r : ℚ, (r : ℝ) = x := ⟨(p : ℚ) / (q : ℚ), by push_cast; exact heq.symm⟩
    exact hx (Set.mem_range.mpr hrat)
  have hdiff_pos : 0 < |x - (p : ℝ) / (q : ℝ)| := abs_sub_pos.mpr hne
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hbR
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / ((C : ℝ) * (b : ℝ) ^ M * |x - (p : ℝ) / (q : ℝ)|) + 1) hbR
  have hmL := hm_all L
  -- Identical rational approximation inequality as in `Separation.lean`!
  have hbM_pos : 0 < (b : ℝ) ^ M := pow_pos hb0 M
  have hbL_pos : 0 < (b : ℝ) ^ L := pow_pos hb0 L
  have hC_R : (C : ℝ) = (b : ℝ) ^ s - 1 := by
    dsimp [C]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  -- Wait: use `pref` telescoping via `Match` directly via induction on `L`!
  have hpref_diff : (⌊x * (b : ℝ) ^ (M + s + L)⌋ : ℤ) - ⌊x * (b : ℝ) ^ (M + L)⌋ =
      p * (b : ℤ) ^ L := by
    clear hL
    induction L with
    | zero => simp [p]
    | succ L ih =>
        have hd0 : ∀ n, ((digit x hb n).val : ℤ) = ⌊x * (b : ℝ) ^ (n + 1)⌋ - (b : ℤ) * ⌊x * (b : ℝ) ^ n⌋ := by
          intro n
          have hf0 := mul_le_mul_of_nonneg_right (Int.floor_le (x * (b : ℝ) ^ n)) hb0.le
          have h0 : (b : ℤ) * ⌊x * (b : ℝ) ^ n⌋ ≤ ⌊x * (b : ℝ) ^ (n + 1)⌋ := by
            apply Int.le_floor.mpr; push_cast; rw [pow_succ]; linarith
          change ((⌊x * (b : ℝ) ^ (n + 1)⌋ - (b : ℤ) * ⌊x * (b : ℝ) ^ n⌋).toNat : ℤ) = _
          exact Int.toNat_of_nonneg (by omega)
        have hm_eq := congrArg (fun z : Fin b => (z.val : ℤ)) (hm_all (L + 1) L (by omega))
        rw [hd0 (M + L), hd0 (M + s + L)] at hm_eq
        have ih' := ih (hm_all L) (pow_pos hb0 L)
        have hstep : (⌊x * (b : ℝ) ^ (M + s + L + 1)⌋ : ℤ) - ⌊x * (b : ℝ) ^ (M + L + 1)⌋ =
            (b : ℤ) * ((⌊x * (b : ℝ) ^ (M + s + L)⌋ : ℤ) - ⌊x * (b : ℝ) ^ (M + L)⌋) := by
          linarith [hm_eq]
        rw [show M + s + (L + 1) = M + s + L + 1 by omega,
            show M + (L + 1) = M + L + 1 by omega, hstep, ih']
        conv_rhs => rw [pow_succ]
        ring
  have hreal : (⌊x * (b : ℝ) ^ (M + s + L)⌋ : ℝ) - ⌊x * (b : ℝ) ^ (M + L)⌋ = (p : ℝ) * (b : ℝ) ^ L := by
    exact_mod_cast hpref_diff
  have hf1 := Int.floor_le (x * (b : ℝ) ^ (M + s + L))
  have hf2 := Int.floor_le (x * (b : ℝ) ^ (M + L))
  have hf3 := Int.lt_floor_add_one (x * (b : ℝ) ^ (M + s + L))
  have hf4 := Int.lt_floor_add_one (x * (b : ℝ) ^ (M + L))
  have hqR : (q : ℝ) = (C : ℝ) * (b : ℝ) ^ M := by simp [q]
  have hraw : |(x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (M + L))| ≤ 1 := by
    have hid : (x - (p : ℝ) / q) * ((C : ℝ) * (b : ℝ) ^ (M + L)) =
        (x * (b : ℝ) ^ (M + s + L) - ⌊x * (b : ℝ) ^ (M + s + L)⌋) -
          (x * (b : ℝ) ^ (M + L) - ⌊x * (b : ℝ) ^ (M + L)⌋) := by
      have h1 : (b : ℝ) ^ (M + s + L) - (b : ℝ) ^ (M + L) = (C : ℝ) * (b : ℝ) ^ (M + L) := by
        rw [hC_R, show M + s + L = s + (M + L) by omega, pow_add]; ring
      have hpow_ml : (b : ℝ) ^ (M + L) = (b : ℝ) ^ M * (b : ℝ) ^ L := by rw [pow_add]
      have hCR' : (C : ℝ) ≠ 0 := hCR.ne'
      have hbM' : (b : ℝ) ^ M ≠ 0 := hbM_pos.ne'
      have hdiv : (p : ℝ) / (q : ℝ) * ((C : ℝ) * (b : ℝ) ^ (M + L)) = (p : ℝ) * (b : ℝ) ^ L := by
        rw [hqR, hpow_ml]
        field_simp [hCR', hbM']
      rw [sub_mul, hdiv, ← h1, mul_sub]
      linarith [hreal]
    rw [hid, abs_le]
    constructor <;> linarith
  have hmul_pos : 0 < (C : ℝ) * (b : ℝ) ^ (M + L) := mul_pos hCR (pow_pos hb0 _)
  rw [abs_mul, abs_of_pos hmul_pos] at hraw
  have hinv : (b : ℝ) ^ L ≤ 1 / ((C : ℝ) * (b : ℝ) ^ M * |x - (p : ℝ) / (q : ℝ)|) := by
    rw [le_div_iff₀ (by positivity)]
    calc (b : ℝ) ^ L * ((C : ℝ) * (b : ℝ) ^ M * |x - (p : ℝ) / (q : ℝ)|)
        = |x - (p : ℝ) / (q : ℝ)| * ((C : ℝ) * (b : ℝ) ^ (M + L)) := by rw [pow_add]; ring
      _ ≤ 1 := hraw
  linarith

/-- Base-`b` subword complexity of any irrational real number satisfying `SmoothPartBound x b`
has `liminf_{k → ∞} p_b(k) / k ≥ 3`. -/
theorem liminf_complexity_ge_three_digit {x : ℝ} (hx : Irrational x) {b : ℕ} (hb : 2 ≤ b)
    (hbound : SmoothPartBound x b) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, (3 - δ) * (k : ℝ) ≤ (complexity (digit x hb) k : ℝ) :=
  liminf_complexity_ge_three (separated_of_smoothPartBound hb hbound) (aperiodic_digit hx hb)

/-- Binary first-difference complexity of any irrational real number satisfying `SmoothPartBound x 2`
has `liminf_{k → ∞} p_{Δ d_2}(k) / k ≥ 3`. -/
theorem liminf_complexity_ge_three_binDiff {x : ℝ} (hx : Irrational x)
    (hbound : SmoothPartBound x 2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
      (3 - δ) * (k : ℝ) ≤ (complexity (binDiff (digit x (by decide : 2 ≤ 2))) k : ℝ) :=
  liminf_complexity_ge_three
    (separated_binDiff_of_signedSeparated (signedSeparated_of_smoothPartBound (by decide : 2 ≤ 2) hbound))
    (aperiodic_binDiff (aperiodic_digit hx (by decide : 2 ≤ 2)))

/-- Uniform superlogarithmic Hamming distance from any separated word to all low-complexity words
with `complexity v k ≤ 2 * k` for all `k ≥ 1` (covering all binary Rote words and codings thereof). -/
theorem uniform_rote_hamming {α : Type*} [DecidableEq α] [Finite α]
    {w : ℕ → α} (hsep : Separated w) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (β : Type) [Finite β] (v : ℕ → β) (τ : β → α),
      (∀ k ≥ 1, complexity v k ≤ 2 * k) →
      C * Real.log (N : ℝ) ≤ (hamming w (fun n => τ (v n)) N : ℝ) := by
  let M : ℕ := Nat.ceil (2 * max C 0 * Real.log 2) + 1
  have hM_pos : 1 ≤ M := by omega
  let ε : ℝ := 1 / (50000 * (M : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N_sep, hN_sep⟩ := hsep ε hε
  let N₁ : ℕ := max (max N_sep 1) (200000 * M)
  have hN₁_pos : 1 ≤ N₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcomp_map : ∀ {β : Type} [Finite β] (v : ℕ → β) (τ : β → α) (k : ℕ),
      complexity (fun n => τ (v n)) k ≤ complexity v k := by
    intro β _ v τ k
    let S1 := Set.range (fun i : ℕ => fun t : Fin k => v (i + t))
    let S2 := Set.range (fun i : ℕ => fun t : Fin k => τ (v (i + t)))
    let mapT : S1 → S2 := fun f =>
      ⟨fun t => τ (f.1 t), by obtain ⟨i, hi⟩ := f.2; exact ⟨i, funext fun t => congrArg τ (congrFun hi t)⟩⟩
    have hsurj : Function.Surjective mapT := by
      rintro ⟨f, i, rfl⟩
      exact ⟨⟨fun t => v (i + t), i, rfl⟩, Subtype.ext rfl⟩
    have hfin1 : Finite S1 := Subtype.finite
    simpa [complexity] using Nat.card_le_card_of_surjective mapT hsurj
  have hstep : ∀ N ≥ N₁, ∀ (β : Type) [Finite β] (v : ℕ → β) (τ : β → α),
      (∀ k ≥ 1, complexity v k ≤ 2 * k) →
      hamming w (fun n => τ (v n)) N + M ≤ hamming w (fun n => τ (v n)) (2 * N) := by
    intro N hN β _ v τ hlow
    let u : ℕ → α := fun n => τ (v n)
    have hlow_u : ∀ k ≥ 1, complexity u k ≤ 2 * k :=
      fun k hk => (hcomp_map v τ k).trans (hlow k hk)
    have hN_big : 200000 * M ≤ N := le_trans (le_max_right _ _) hN
    have hN_sep' : N_sep ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    let k₁ : ℕ := N / (2000 * M)
    have hk₁_ge : 100 ≤ k₁ := by
      dsimp [k₁]
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
    have hex_low : ∃ k ∈ Finset.Ico k₁ (4 * k₁), complexity u (k + 1) ≤ complexity u k + 2 := by
      by_contra hnone
      push Not at hnone
      have hgrow : ∀ t ≤ 3 * k₁, complexity u k₁ + 3 * t ≤ complexity u (k₁ + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            have hstep_k := hnone (k₁ + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [show k₁ + (t + 1) = (k₁ + t) + 1 by omega]
            omega
      have h4 := hgrow (3 * k₁) le_rfl
      rw [show k₁ + 3 * k₁ = 4 * k₁ by omega] at h4
      have h4_le := hlow_u (4 * k₁) (by omega)
      omega
    obtain ⟨k, hk_mem, hsur⟩ := hex_low
    rw [Finset.mem_Ico] at hk_mem
    let p := complexity u k
    have hp_le : p ≤ 2 * k := hlow_u k (by omega)
    let W : ℕ := 110 * (p + 2) + k + 1
    have hW_pos : 1 ≤ W := by omega
    have hW_le : W ≤ 1000 * k₁ := by dsimp [W]; omega
    have hMW_le : M * W ≤ N := by
      have hk₁_mul : (2000 * M) * k₁ ≤ N := Nat.mul_div_le N (2000 * M)
      calc M * W ≤ M * (1000 * k₁) := Nat.mul_le_mul_left M hW_le
        _ ≤ (2000 * M) * k₁ := by nlinarith
        _ ≤ N := hk₁_mul
    -- Partition `[N, N + M * W)` inside `[N, 2 * N)` into `M` disjoint intervals `I m`.
    let I (m : ℕ) : Finset ℕ := Finset.Ico (N + m * W) (N + (m + 1) * W)
    have hI_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) I := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      simp only [I, Finset.mem_Ico] at hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right W hlt
        omega
      · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right W hgt
        omega
    have hI_sub : ∀ m ∈ Finset.range M, (I m).filter (fun n => w n ≠ u n) ⊆
        (Finset.Ico N (2 * N)).filter (fun n => w n ≠ u n) := by
      intro m hm x hx
      simp only [I, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm hx ⊢
      have hm1 : (m + 1) * W ≤ M * W := Nat.mul_le_mul_right W hm
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    have hsum_le : ∑ m ∈ Finset.range M, ((I m).filter (fun n => w n ≠ u n)).card ≤
        ((Finset.Ico N (2 * N)).filter (fun n => w n ≠ u n)).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_biUnion] at hx
        obtain ⟨m, hm, hxm⟩ := hx
        exact hI_sub m hm hxm
      · intro a ha b hb hab
        exact Finset.disjoint_filter_filter (hI_disj ha hb hab)
    have hIco_split : hamming w u (2 * N) = hamming w u N +
        ((Finset.Ico N (2 * N)).filter (fun n => w n ≠ u n)).card := by
      dsimp [hamming]
      have hU : Finset.range (2 * N) = Finset.range N ∪ Finset.Ico N (2 * N) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hU, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)
    suffices hmid : M ≤ ((Finset.Ico N (2 * N)).filter (fun n => w n ≠ u n)).card by
      change hamming w u N + M ≤ hamming w u (2 * N)
      rw [hIco_split]; omega
    by_contra hlt_M
    have hlt_sum : ∑ m ∈ Finset.range M, ((I m).filter (fun n => w n ≠ u n)).card <
        ∑ _m ∈ Finset.range M, 1 := by
      calc ∑ m ∈ Finset.range M, ((I m).filter (fun n => w n ≠ u n)).card
          ≤ ((Finset.Ico N (2 * N)).filter (fun n => w n ≠ u n)).card := hsum_le
        _ < M := Nat.lt_of_not_le hlt_M
        _ = ∑ _m ∈ Finset.range M, 1 := by simp
    obtain ⟨m, hm, hm0⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    have hzero : ∀ t, N + m * W ≤ t → t < N + (m + 1) * W → w t = u t := by
      intro t ht1 ht2
      by_contra hne
      have ht_mem : t ∈ (I m).filter (fun n => w n ≠ u n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, hne⟩
      have := Finset.card_pos.mpr ⟨t, ht_mem⟩
      omega
    obtain ⟨i, j, L, hAi, hij, hjL, _, hm_u, hineq⟩ :=
      complexity_three_window_match u k (N + m * W) hsur
    have hm_w : Match w i j L := by
      intro t ht
      have hm1 : (m + 1) * W ≤ M * W := Nat.mul_le_mul_right W (Finset.mem_range.mp hm)
      have hmW : (m + 1) * W = m * W + W := Nat.add_one_mul m W
      have hW_def : W = 110 * (p + 2) + k + 1 := rfl
      have hi_mem := hzero (i + t) (by omega) (by omega)
      have hj_mem := hzero (j + t) (by omega) (by omega)
      rw [hi_mem, hj_mem]
      exact hm_u t ht
    have hj_ge : N_sep ≤ j := by omega
    have hsep_j := hN_sep i j L hij hj_ge hm_w
    have hj_le_2N : (j : ℝ) ≤ 2 * (N : ℝ) := by
      have hm1 : (m + 1) * W ≤ M * W := Nat.mul_le_mul_right W (Finset.mem_range.mp hm)
      have hmW : (m + 1) * W = m * W + W := Nat.add_one_mul m W
      have hW_def : W = 110 * (p + 2) + k + 1 := rfl
      have hj_nat : j ≤ 2 * N := by omega
      exact_mod_cast hj_nat
    have hgap_lo : (k₁ : ℝ) - 2 ≤ 3 * ((L : ℝ) - ((j - i : ℕ) : ℝ)) := by
      have h1 : 3 * (((j - i : ℕ) : ℝ) + k) ≤ 3 * (L : ℝ) + ((p : ℝ) + 2) := by exact_mod_cast hineq
      have h2 : (p : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hp_le
      have h3 : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      linarith
    have hk₁_R : (N : ℝ) ≤ (2000 : ℝ) * (M : ℝ) * (k₁ + 1) := by
      have h1 : N < (2000 * M) * (k₁ + 1) := by
        dsimp [k₁]; exact Nat.lt_mul_div_succ N (by positivity)
      exact_mod_cast h1.le
    have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hgap_hi : 3 * ((L : ℝ) - ((j - i : ℕ) : ℝ)) ≤ 3 * ε * (2 * (N : ℝ)) := by
      have : 0 ≤ ε := hε.le
      nlinarith
    have heps_simp : 3 * ε * (2 * (N : ℝ)) = 6 * (N : ℝ) / (50000 * (M : ℝ)) := by
      dsimp [ε]; ring
    rw [heps_simp] at hgap_hi
    have hcomb : (N : ℝ) / (2000 * (M : ℝ)) - 3 ≤ 6 * (N : ℝ) / (50000 * (M : ℝ)) := by
      have : (N : ℝ) / (2000 * (M : ℝ)) - 1 ≤ (k₁ : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hN_R : (200000 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
    have hfin_lt : 6 * (N : ℝ) / (50000 * (M : ℝ)) < (N : ℝ) / (2000 * (M : ℝ)) - 3 := by
      rw [lt_sub_iff_add_lt]
      have hdiff : (N : ℝ) / (2000 * (M : ℝ)) - 6 * (N : ℝ) / (50000 * (M : ℝ)) =
          19 * (N : ℝ) / (50000 * (M : ℝ)) := by
        field_simp; ring
      have hgt3 : 3 < 19 * (N : ℝ) / (50000 * (M : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  have hdyadic : ∀ (k : ℕ) (β : Type) [Finite β] (v : ℕ → β) (τ : β → α),
      (∀ m ≥ 1, complexity v m ≤ 2 * m) →
      k * M ≤ hamming w (fun n => τ (v n)) (N₁ * 2 ^ k) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; simp
    | succ k ih =>
        intro β _ v τ hlow
        have hge : N₁ ≤ N₁ * 2 ^ k := by
          have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          nlinarith
        have h1 := hstep (N₁ * 2 ^ k) hge β v τ hlow
        have h2 := ih β v τ hlow
        rw [show N₁ * 2 ^ (k + 1) = 2 * (N₁ * 2 ^ k) by rw [pow_succ]; ring, Nat.succ_mul]
        omega
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * (Real.log (N₁ : ℝ) / Real.log 2 + 1) + 1)
  refine ⟨N₁ * 2 ^ k₀, fun N hN β _ v τ hlow => ?_⟩
  by_cases hC : C ≤ 0
  · have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have hp : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
      exact_mod_cast (show 1 ≤ N by nlinarith)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    exact (mul_nonpos_of_nonpos_of_nonneg hC hlog_nn).trans (Nat.cast_nonneg _)
  · push Not at hC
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
      (hdyadic k β v τ hlow).trans (hamming_mono w (fun n => τ (v n)) hk_le)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have hp : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
      exact_mod_cast (show 0 < N by nlinarith)
    have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
    have hlogN : Real.log (N : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
      have hN_lt_R : (N : ℝ) < (N₁ : ℝ) * (2 : ℝ) ^ (k + 1) := by
        rw [← hk_succ] at hm_gt
        exact_mod_cast hm_gt
      have h1 : Real.log (N : ℝ) ≤ Real.log ((N₁ : ℝ) * (2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log hN_pos hN_lt_R.le
      rw [Real.log_mul hN₁_posR.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne', Real.log_pow] at h1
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
        rw [hmaxC]; exact Nat.le_ceil _
      have hleM : (Nat.ceil (2 * max C 0 * Real.log 2) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * max C 0 * Real.log 2) ≤ M by dsimp [M]; omega)
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc C * Real.log (N : ℝ)
        ≤ C * (2 * (k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hlogN hC.le
      _ = (k : ℝ) * (2 * C * Real.log 2) := by ring
      _ ≤ (k : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge hk_nn
      _ = ((k * M : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (hamming w (fun n => τ (v n)) N : ℝ) := by exact_mod_cast hham_ge

end MainComplexities

end ComplexityThreshold
