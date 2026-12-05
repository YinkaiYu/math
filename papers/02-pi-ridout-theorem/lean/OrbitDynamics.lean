import Mathlib

open Filter
open scoped Topology

namespace PiOrbitDynamics

/-- Indicator of a finite digit word at a specified start. -/
noncomputable def hit {A : Type*} (x : ℕ → A) {r : ℕ} (w : Fin r → A) (n : ℕ) : ℝ := by
  classical exact if ∀ i : Fin r, x (n+i)=w i then 1 else 0

noncomputable def blockSum (f : ℕ → ℝ) (a n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f (a+i)

noncomputable def freq {A : Type*} (x : ℕ → A) {r : ℕ} (w : Fin r → A) (N : ℕ) : ℝ :=
  blockSum (hit x w) 0 N/N

theorem bounds_hit {A : Type*} (x : ℕ → A) {r : ℕ} (w : Fin r → A) (n : ℕ) :
    0≤hit x w n ∧ hit x w n≤1 := by classical unfold hit;split <;> norm_num

theorem split_sum (f : ℕ → ℝ) (a n m : ℕ) :
    blockSum f a (n+m) = blockSum f a n + blockSum f (a+n) m := by
  simp only [blockSum,Finset.sum_range_add,Nat.add_assoc]

theorem bounds_sum {f : ℕ → ℝ} (h : ∀ i, 0≤f i ∧ f i≤1) (a n : ℕ) :
    0≤blockSum f a n ∧ blockSum f a n≤n := by
  unfold blockSum
  exact ⟨Finset.sum_nonneg (fun i _ => (h _).1),
    by simpa using Finset.sum_le_sum (s:=Finset.range n) (fun i _ => (h (a+i)).2)⟩

private theorem periodic_block (f : ℕ → ℝ) {l : ℕ} (h : ∀ a, f (a+l)=f a) (a : ℕ) :
    blockSum f a l=blockSum f 0 l := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have he : blockSum f a (l+1)=blockSum f a (1+l) := by rw [Nat.add_comm l 1]
    rw [split_sum,split_sum] at he
    simp only [blockSum,Finset.sum_range_one,Nat.add_zero] at he
    rw [h] at he
    change (∑ i∈Finset.range l,f (a+1+i))=_
    change (∑ i∈Finset.range l,f (a+i))=_ at ih
    linarith

private theorem periodic_discrepancy {f : ℕ → ℝ} {l : ℕ} (hl : 0<l)
    (hp : ∀ a, f (a+l)=f a) (hf : ∀ a, 0≤f a ∧ f a≤1) (a m : ℕ) :
    |blockSum f a m-(m:ℝ)*(blockSum f 0 l/l)| ≤ l := by
  let u := blockSum f 0 l/(l:ℝ)
  have hL : (0:ℝ)<l := by exact_mod_cast hl
  have hu0 : 0≤u := div_nonneg (bounds_sum hf 0 l).1 hL.le
  have hu1 : u≤1 := (div_le_one hL).mpr (bounds_sum hf 0 l).2
  have blocks (q : ℕ) : blockSum f a (q*l)=(q*l:ℕ)*u := by
    induction q with
    | zero => simp [blockSum]
    | succ q ih =>
      rw [Nat.succ_mul,split_sum,ih,periodic_block f hp]
      dsimp [u]
      push_cast
      field_simp
  have he : m=(m/l)*l+m%l := (Nat.div_add_mod' m l).symm
  have hh : blockSum f a m=(((m/l)*l:ℕ):ℝ)*u+blockSum f (a+(m/l)*l) (m%l) := by
    conv_lhs => rw [he,split_sum,blocks]
  rw [hh]
  change |_- (m:ℝ)*u| ≤ _
  have hcast := congrArg (fun n : ℕ => (n:ℝ)) he
  push_cast at hcast ⊢
  have hrem : ((m%l:ℕ):ℝ)≤l := by exact_mod_cast (Nat.mod_lt m hl).le
  obtain ⟨h0,h1⟩ := bounds_sum hf (a+m/l*l) (m%l)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (show 0≤((m%l:ℕ):ℝ) by positivity) hu0,
    mul_le_mul_of_nonneg_left hu1 (show 0≤((m%l:ℕ):ℝ) by positivity)]

/-- In a stage of complete j-digit blocks only the last digit of each block is free. -/
def CopiedStage {A : Type*} (x y : ℕ → A) (phase k j t : ℕ) : Prop :=
  ∀ i, i<t*j → (i+1)%j≠0 → x (k+i)=y (phase+i)

private theorem copied_block {A : Type*} {x y : ℕ → A} {phase k j t : ℕ}
    (hc : CopiedStage x y phase k j t) {q : ℕ} (hq : q<t)
    {r : ℕ} (w : Fin r → A) :
    |blockSum (hit x w) (k+q*j) j - blockSum (hit y w) (phase+q*j) j| ≤ r := by
  classical
  let good := j-r
  have hle : good≤j := Nat.sub_le _ _
  have hsum : blockSum (hit x w) (k+q*j) good=blockSum (hit y w) (phase+q*j) good := by
    apply Finset.sum_congr rfl
    intro i hi
    have hgi := Finset.mem_range.mp hi
    have hw (d : Fin r) : x ((k+q*j+i)+d)=y ((phase+q*j+i)+d) := by
      have hoff : i+d.val+1<j := by have := d.isLt;dsimp [good] at hgi;omega
      have hpos : i+d.val+1>0 := by omega
      have hmul : (q+1)*j≤t*j := Nat.mul_le_mul_right _ hq
      have hlt : q*j+i+d.val<t*j := by rw [Nat.succ_mul] at hmul;omega
      have hmod : (q*j+i+d.val+1)%j ≠ 0 := by
        rw [show q*j+i+d.val+1=q*j+(i+d.val+1) by omega,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hoff]
        omega
      simpa only [Nat.add_assoc] using hc (q*j+i+d.val) hlt hmod
    simp only [hit,hw]
  have he : j=good+(j-good) := (Nat.add_sub_of_le hle).symm
  have hsplit (f : ℕ → ℝ) (a : ℕ) : blockSum f a j=blockSum f a good+blockSum f (a+good) (j-good) := by
    conv_lhs => rw [he,split_sum]
  rw [hsplit,hsplit,hsum,add_sub_add_left_eq_sub]
  have hr : ((j-good:ℕ):ℝ)≤r := by exact_mod_cast (show j-good≤r by dsimp [good];omega)
  obtain ⟨x0,x1⟩ := bounds_sum (bounds_hit x w) (k+q*j+good) (j-good)
  obtain ⟨y0,y1⟩ := bounds_sum (bounds_hit y w) (phase+q*j+good) (j-good)
  rw [abs_le]
  constructor <;> linarith

/-- The exact old-prefix, free-digit, and unfinished-period error. -/
theorem stage_discrepancy {A : Type*} {x y : ℕ → A} {phase k j t l : ℕ}
    (hl : 0<l) (hy : ∀ n, y (n+l)=y n) (hc : CopiedStage x y phase k j t)
    {r : ℕ} (w : Fin r → A) :
    |blockSum (hit x w) 0 (k+t*j)-((k+t*j:ℕ):ℝ)*freq y w l| ≤ (k:ℝ)+t*r+l := by
  have hper (a : ℕ) : hit y w (a+l)=hit y w a := by
    classical
    unfold hit
    have e (i : Fin r) : y (a+l+i)=y (a+i) := by rw [show a+l+i=a+i+l by omega,hy]
    simp only [e]
  have hb (q : ℕ) (hq : q≤t) :
      |blockSum (hit x w) k (q*j)-blockSum (hit y w) phase (q*j)|≤(q:ℝ)*r := by
    induction q with
    | zero => simp [blockSum]
    | succ q ih =>
      rw [Nat.succ_mul,split_sum,split_sum]
      have h := copied_block hc (q:=q) hq w
      have h' := ih (by omega)
      rw [abs_le] at h h' ⊢
      push_cast;constructor <;> linarith
  have hp := periodic_discrepancy hl hper (bounds_hit y w) phase (t*j)
  have hL : 0<(l:ℝ) := by exact_mod_cast hl
  have hav : 0≤freq y w l ∧ freq y w l≤1 :=
    ⟨div_nonneg (bounds_sum (bounds_hit y w) 0 l).1 hL.le,
     (div_le_one hL).mpr (bounds_sum (bounds_hit y w) 0 l).2⟩
  have hold := bounds_sum (bounds_hit x w) 0 k
  have hold' : |blockSum (hit x w) 0 k - (k:ℝ)*freq y w l| ≤ k := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show (0:ℝ)≤k by positivity) hav.1,
      mul_le_mul_of_nonneg_left hav.2 (show (0:ℝ)≤k by positivity)]
  have h := hb t le_rfl
  change |blockSum (hit y w) phase (t*j)-((t*j:ℕ):ℝ)*freq y w l|≤ l at hp
  rw [abs_le] at hp h hold' ⊢
  rw [split_sum,Nat.zero_add]
  push_cast at hp ⊢
  constructor <;> nlinarith

/-- A stage has t=j²(k+l+1) consecutive j-digit blocks, exactly as in the
simultaneous base construction. The phase and the old prefix are arbitrary. -/
theorem stage_frequency_bound {A : Type*} {x y : ℕ → A} {phase k j l : ℕ}
    (hl : 0<l) (hj : 0<j) (hy : ∀ n, y (n+l)=y n)
    (hc : CopiedStage x y phase k j (j^2*(k+l+1))) {r : ℕ} (w : Fin r → A) :
    |freq x w (k+j^2*(k+l+1)*j)-freq y w l|≤((r:ℝ)+1)/j := by
  let t := j^2*(k+l+1)
  let N := k+t*j
  have ht : 0<t := by dsimp [t];positivity
  have hN : 0<N := by dsimp [N];positivity
  have hh := stage_discrepancy hl hy hc w
  change |blockSum (hit x w) 0 N-(N:ℝ)*freq y w l|≤(k:ℝ)+t*r+l at hh
  change |blockSum (hit x w) 0 N/(N:ℝ)-freq y w l|≤_
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hjR : (0:ℝ)<j := by exact_mod_cast hj
  rw [div_sub' (by positivity : (N:ℝ)≠0),abs_div,abs_of_pos hNR]
  rw [div_le_div_iff₀ hNR hjR]
  apply (mul_le_mul_of_nonneg_right hh hjR.le).trans
  have htge : k+l≤t := by
    dsimp [t]
    have : 1≤j^2 := Nat.succ_le_of_lt (pow_pos hj _)
    have h := Nat.mul_le_mul_right (k+l+1) this
    exact (Nat.le_succ (k+l)).trans (by simpa only [one_mul] using h)
  have htr : (k:ℝ)+l≤t := by exact_mod_cast htge
  have hk0 : (0:ℝ)≤k := by positivity
  have hr0 : (0:ℝ)≤r := by positivity
  dsimp [N];push_cast
  nlinarith [mul_le_mul_of_nonneg_right htr hjR.le,mul_nonneg hk0 hr0]

/-- Every finite test word has the cyclic frequency of the template as its
limit along the given subsequence of stage endpoints. -/
theorem periodic_word_frequency_limit {A : Type*} (x y : ℕ → A) {l : ℕ} (hl : 0<l)
    (hy : ∀ n, y (n+l)=y n) (j k phase : ℕ → ℕ) (hj : StrictMono j)
    (hc : ∀ i, CopiedStage x y (phase i) (k i) (j i) ((j i)^2*(k i+l+1))) {r : ℕ} (w : Fin r → A) :
    Tendsto (fun i => freq x w (k i+(j i)^2*(k i+l+1)*j i)) atTop (𝓝 (freq y w l)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _
    ((tendsto_const_div_atTop_nhds_zero_nat ((r:ℝ)+1)).comp hj.tendsto_atTop)
  filter_upwards [hj.tendsto_atTop.eventually_gt_atTop 0] with i hi
  simpa [Real.dist_eq] using stage_frequency_bound hl hi hy (hc i) w

end PiOrbitDynamics
