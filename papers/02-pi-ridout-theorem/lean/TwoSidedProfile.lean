import TwoSidedSeeds

open Filter
open scoped Topology BigOperators
namespace PiNormality.Ridout

/-- A single profile controls arbitrarily late reduced two-sided counterexamples
at every precision. The fixed orientation U makes the two supports disjoint.
The total mass is at most two. -/
theorem twoSided_profile {ε : ℝ} (he : 0<ε) (P D : Finset ℕ)
    (hP : ∀ l∈P, Nat.Prime l) (hD : ∀ l∈D, Nat.Prime l)
    (bad : ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, p.natAbs.Coprime q ∧
      |Real.pi-(p:ℝ)/q| ≤ (primePart P p.natAbs:ℝ)*(primePart D q:ℝ)*(q:ℝ)^(-(2+ε))) :
    ∃ U ⊆ P, ∃ t : ℕ → ℝ, (∀ l∈P∪D, 0≤t l) ∧ (∑ l∈P∪D, t l) ≤ 2 ∧
      ∀ δ > (0:ℝ), ∀ Q : ℕ, ∃ q ≥ Q, ∃ p : ℤ, 2≤q ∧ p≠0 ∧
        |Real.pi-(p:ℝ)/q| ≤ (q:ℝ)^(-(2+ε/2-∑ l∈P∪D, t l)) ∧
        ∀ l∈P∪D, let v := if l∈U then p.natAbs.factorization l else q.factorization l
          max 0 (t l-δ)*(⌈Real.log q⌉₊:ℝ) ≤ (v:ℝ)*Real.log l ∧
          (v:ℝ)*Real.log l ≤ (t l+δ)*(⌈Real.log q⌉₊:ℝ) := by
  classical
  obtain ⟨U,hU,hB⟩ := cofinal_orientation he hP bad
  choose q hq p h8 hp hn hbad hor using hB
  let S := P∪D
  have hprime (l : ℕ) (hl : l∈S) : l.Prime := (Finset.mem_union.mp hl).elim (hP l) (hD l)
  have hq0 (n) : 0<(q n:ℝ) := by exact_mod_cast (show 0<q n by have := h8 n; omega)
  have hpn (n) : (p n).natAbs≠0 := by simpa using hp n
  have hlog (n) : 0<Real.log (q n) := Real.log_pos (by exact_mod_cast (show 1<q n by have := h8 n; omega))
  let W (n : ℕ) : ℝ := ⌈Real.log (q n)⌉₊
  have hW (n) : Real.log (q n) ≤ W n := Nat.le_ceil _
  have hW0 (n) := (hlog n).trans_le (hW n)
  let u (n l : ℕ) : ℝ := if l∈S then (localOrder P D (p n).natAbs (q n) l:ℝ)*Real.log l / W n else 0
  have hmass (n) : (∑ l∈S, u n l)*W n = Real.log (primePart P (p n).natAbs)+Real.log (primePart D (q n)) := by
    rw [←local_mass P D hP hD,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    simp [u,show l∈S from hl,(hW0 n).ne']
  have hnn (n l : ℕ) : 0 ≤ u n l := by
    dsimp [u]
    split_ifs with hl
    · exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hprime l hl).one_le))) (hW0 n).le
    · rfl
  have ppos (n : ℕ) : 0 < primePart P (p n).natAbs := Finset.prod_pos fun l hl => pow_pos (hP l hl).pos _
  have qpos (n : ℕ) : 0 < primePart D (q n) := Finset.prod_pos fun l hl => pow_pos (hD l hl).pos _
  have hpbound (n) : (primePart P (p n).natAbs:ℝ) ≤ 8*q n := by
    refine le_trans ?_ (hn n)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hpn n)) (primePart_dvd P (hpn n))
  have hqbound (n) : (primePart D (q n):ℝ) ≤ q n := by
    exact_mod_cast Nat.le_of_dvd (show 0<q n by have := h8 n; omega) (primePart_dvd D (by have := h8 n; omega))
  have hscale (n) : (∑ l∈S, u n l)*W n ≤ Real.log 8 + 2*Real.log (q n) := by
    have ll := Real.log_le_log (by exact_mod_cast ppos n) (hpbound n)
    have lr := Real.log_le_log (by exact_mod_cast qpos n) (hqbound n)
    rw [Real.log_mul (by norm_num) (hq0 n).ne'] at ll
    rw [hmass]
    linarith
  have hsum (n) : (∑ l ∈ S, u n l) ≤ 3 := by
    apply le_of_mul_le_mul_right ?_ (hW0 n)
    have ll := Real.log_le_log (by norm_num : (0:ℝ)<8) (show (8:ℝ)≤q n by exact_mod_cast h8 n)
    linarith [hscale n,hW n]
  have hbox (n) : u n ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 3) := by
    intro l _
    refine ⟨hnn n l,?_⟩
    by_cases hl : l∈S
    · exact (Finset.single_le_sum (fun j _ => hnn n j) hl).trans (hsum n)
    · simp [u,hl]
  obtain ⟨t,ht,φ,hφ,hlim⟩ :=
    (isCompact_univ_pi (fun _ : ℕ => isCompact_Icc (a:=(0:ℝ)) (b:=3))).tendsto_subseq hbox
  have hconv (l) : Tendsto (fun j => u (φ j) l) atTop (𝓝 (t l)) := tendsto_pi_nhds.mp hlim l
  have hSC := tendsto_finsetSum S (fun l _ => hconv l)
  have hqn : Tendsto (fun j => q (φ j)) atTop atTop :=
    tendsto_atTop_mono (f:=fun j : ℕ => j) (fun j => (hφ.id_le j).trans (hq (φ j))) tendsto_id
  have hLog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hqn)
  have hwlim : Tendsto (fun j => W (φ j)) atTop atTop := tendsto_atTop_mono (fun j => hW (φ j)) hLog
  have hzlim := tendsto_const_nhds.div_atTop (a:=Real.log 8) hwlim
  have hτ : (∑ l∈S, t l) ≤ 2 := by
    apply le_of_tendsto_of_tendsto' hSC (show Tendsto (fun j => Real.log 8 / W (φ j) + 2) atTop (𝓝 2) by
      simpa using hzlim.add_const 2)
    intro j
    apply le_of_mul_le_mul_right ?_ (hW0 (φ j))
    rw [add_mul,div_mul_cancel₀ _ (hW0 _).ne']
    linarith [hscale (φ j),hW (φ j)]
  refine ⟨U,hU,t,fun l _ => (ht l (Set.mem_univ _)).1,hτ,?_⟩
  intro δ hδ Q
  have hall : ∀ᶠ j in atTop, ∀ l∈S, dist (u (φ j) l) (t l)<δ :=
    eventually_all_finset S |>.mpr fun l _ => Metric.tendsto_nhds.mp (hconv l) δ hδ
  let τ := ∑ l∈S,t l
  have hslt : ∀ᶠ j in atTop, (∑ l∈S,u (φ j) l)<τ+ε/4 := hSC.eventually_lt_const (by dsimp [τ]; linarith)
  have hlarg : ∀ᶠ j in atTop, 12/ε ≤ Real.log (q (φ j)) := hLog.eventually_ge_atTop _
  obtain ⟨j,hj,hs,hL,hQ⟩ := (hall.and (hslt.and (hlarg.and (hqn.eventually_ge_atTop Q)))).exists
  let n := φ j
  have hs0 : 0 ≤ ∑ l∈S,u n l := Finset.sum_nonneg fun l _ => hnn n l
  have hw' : W n ≤ Real.log (q n)+1 := (Nat.ceil_lt_add_one (hlog n).le).le
  have hL' : 12≤Real.log (q n)*ε := (div_le_iff₀ he).mp hL
  have hbd : Real.log (primePart P (p n).natAbs)+Real.log (primePart D (q n)) ≤ Real.log (q n)*(τ+ε/2) := by
    rw [←hmass]
    calc
      _ ≤ (∑ l∈S,u n l)*(Real.log (q n)+1) := by gcongr
      _ = (∑ l∈S,u n l)*Real.log (q n)+(∑ l∈S,u n l) := by ring
      _ ≤ (τ+ε/4)*Real.log (q n)+3 := by gcongr; exact hsum n
      _ ≤ _ := by nlinarith
  refine ⟨q n,hQ,p n,by have := h8 n; omega,hp n,(hbad n).trans ?_,?_⟩
  · rw [Real.rpow_def_of_pos (hq0 n),Real.rpow_def_of_pos (hq0 n),
        ←Real.exp_log (by exact_mod_cast ppos n : 0<(primePart P (p n).natAbs:ℝ)),
        ←Real.exp_log (by exact_mod_cast qpos n : 0<(primePart D (q n):ℝ)),←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ Real.log (q n)*(-(2+ε/2-τ))
    linarith only [hbd]
  · intro l hl
    have hv := hj l hl
    rw [Real.dist_eq,abs_lt] at hv
    have hu : u n l * W n = (localOrder P D (p n).natAbs (q n) l:ℝ)*Real.log l := by
      simp [u,show l∈S from hl,(hW0 n).ne']
    rw [hor n l hl] at hu
    dsimp only
    rw [←hu]
    exact ⟨mul_le_mul_of_nonneg_right (max_le (hnn n l) (by dsimp [n]; linarith [hv.1])) (hW0 n).le,
      mul_le_mul_of_nonneg_right (by dsimp [n]; linarith [hv.2]) (hW0 n).le⟩

end PiNormality.Ridout
