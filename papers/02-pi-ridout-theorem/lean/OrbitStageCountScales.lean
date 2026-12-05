import OrbitStageCount

open MeasureTheory Filter
open scoped BigOperators
namespace PiOrbitPacking

private theorem fourth_le_sum_cubes (J : ℕ) :
    (J:ℝ)^4≤1+16*∑ i∈Finset.range J,(i:ℝ)^3 := by
  induction J with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    cases n with
    | zero => norm_num
    | succ n =>
      have hn : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast (show 1≤n+1 by omega)
      have h := mul_nonneg (sub_nonneg.mpr hn) (show (0:ℝ)≤12*((n+1:ℕ):ℝ)^2+6*(n+1:ℕ)+2 by positivity)
      nlinarith only [ih,h]

/-- A stage that has followed full stages of at least j³ digits cannot
have index larger than a constant times the fourth root of log Q. -/
theorem fourth_root_stage {C : ℝ} (hC : 0≤C) (J u : ℕ)
    (h : Real.log 2*(∑ i∈Finset.range J,(i:ℝ)^3) ≤ C*((u+3:ℕ):ℝ)) :
    (J:ℝ) ≤ (1+16*C/Real.log 2)^(1/4:ℝ)*((u+3:ℕ):ℝ)^(1/4:ℝ) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let x := ((u+3:ℕ):ℝ)
  have hx : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤u+3 by omega)
  have hsum : (∑ i∈Finset.range J,(i:ℝ)^3)≤C*x/Real.log 2 :=
    (le_div_iff₀ h2).mpr (by simpa only [mul_comm] using h)
  have hh : (J:ℝ)^4≤(1+16*C/Real.log 2)*x := by
    apply (fourth_le_sum_cubes J).trans
    calc
      _ ≤ 1+16*(C*x/Real.log 2) := by linarith
      _ ≤ (1+16*C/Real.log 2)*x := by linarith only [hx,show (1+16*C/Real.log 2)*x=x+16*(C*x/Real.log 2) by ring]
  let c := 1+16*C/Real.log 2
  have hc : 0≤c := by dsimp [c]; positivity
  have hx' : 0≤x := by linarith
  have root (a : ℝ) (ha : 0≤a) : (a^(1/4:ℝ))^(4:ℕ)=a := by
    rw [←Real.rpow_mul_natCast ha]
    norm_num
  change (J:ℝ) ≤ c^(1/4:ℝ)*x^(1/4:ℝ)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (4:ℕ)≠0 by decide)).mp
  simpa only [mul_pow,root c hc,root x hx'] using hh

/-- Independent branches multiply the number of equally weighted cells by
the base at each free position. This reads the entropy from actual counts. -/
theorem entropy_of_card_product {μ : Measure ℝ} (c f : GridLayer μ)
    {ι : Type*} (I : Finset ι) (S : ι → StageSlice) (hbase : ∀ i∈I, 2≤(S i).base)
    (hn : f.cells.card=c.cells.card*∏ i∈I, (S i).base^(S i).free) :
    Real.log f.cells.card - Real.log c.cells.card = ∑ i∈I,(S i).entropy := by
  have hc : (c.cells.card:ℝ)≠0 := by exact_mod_cast c.nonempty.card_pos.ne'
  have hr (i : ι) (hi : i∈I) : ((S i).base:ℝ)^(S i).free ≠0 :=
    pow_ne_zero _ (by exact_mod_cast (show (S i).base≠0 by have := hbase i hi; omega))
  rw [hn,Nat.cast_mul,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_mul hc (Finset.prod_ne_zero_iff.mpr hr),Real.log_prod hr]
  simp only [Real.log_pow,StageSlice.entropy]
  ring

/-- For all admissible dyadic shells the nominal log width gap from r to
delta=4 r Q^(-epsilon) grows linearly in u, uniformly even for large r. -/
theorem dyadic_gap {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ u : ℕ in atTop, ∀ r : ℝ, 0<r →
      (ε*Real.log 2/2)*((u+3:ℕ):ℝ) ≤
        -Real.log (4*r*(((2:ℝ)^u)^(-ε))) - (-Real.log r) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<ε*Real.log 2 := mul_pos hε h2
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (3+2*Real.log 4/(ε*Real.log 2))
  filter_upwards [ht] with u hu
  intro r hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hr.ne',
    Real.log_rpow (by positivity),Real.log_pow]
  push_cast
  have hh : 2*Real.log 4≤((u:ℝ)-3)*(ε*Real.log 2) :=
    (div_le_iff₀ ha).mp (by linarith)
  nlinarith

end PiOrbitPacking
