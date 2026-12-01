module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace CantorProfile
open Set Finset Filter Topology

def active (P : Set ℕ) (n : ℕ) : Finset ℕ := by classical exact (range n).filter (·∈P)
def count (P : Set ℕ) (n : ℕ) := (active P n).card
def weight (P : Set ℕ) (n : ℕ) : ℝ := (2⁻¹:ℝ)^(count P n)
def mesh (n : ℕ) : ℝ := (3⁻¹:ℝ)^n

theorem count_mono (P : Set ℕ) : Monotone (count P) := by
  classical
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

theorem count_step (P : Set ℕ) (n : ℕ) : count P (n+1)≤count P n+1 := by
  classical
  simp only [count,active,Finset.range_add_one,filter_insert]
  split
  · exact card_insert_le ..
  · omega

theorem count_add (P : Set ℕ) (n j : ℕ) : count P (n+j)≤count P n+j := by
  induction j with
  | zero=>simp
  | succ j ih=> simpa only [Nat.add_succ] using (count_step P (n+j)).trans (Nat.succ_le_succ ih)

theorem count_unbounded {P : Set ℕ} (hp : P.Infinite) : Tendsto (count P) atTop atTop := by
  classical
  apply (count_mono P).tendsto_atTop_atTop
  intro k
  obtain ⟨T,hT,hk⟩:=hp.exists_subset_card_eq k
  obtain ⟨n,hn⟩:=exists_nat_subset_range T
  exact ⟨n,hk ▸ card_le_card (show T⊆active P n from fun i hi=>mem_filter.mpr ⟨hn hi,hT hi⟩)⟩

theorem weight_pos (P : Set ℕ) (n : ℕ) : 0<weight P n := by unfold weight; positivity

theorem weight_anti (P : Set ℕ) : Antitone (weight P) := by
  intro a b h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (count_mono P h)

theorem weight_limit {P : Set ℕ} (hp : P.Infinite) : Tendsto (weight P) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp (count_unbounded hp)

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3⁻¹) (by norm_num)

def costLine (P : Set ℕ) (n : ℕ) (r : ℝ) := weight P n*(1+3^n*max 0 r)
def gauge (P : Set ℕ) (r : ℝ) := ⨅ n, costLine P n r

theorem cost_nonneg (P : Set ℕ) (n : ℕ) (r : ℝ) : 0≤costLine P n r := by
  unfold costLine;have := (weight_pos P n).le; positivity

theorem gauge_nonneg (P : Set ℕ) (r : ℝ) : 0≤gauge P r := le_ciInf (fun i=>cost_nonneg P i r)

theorem gauge_le (P : Set ℕ) (n : ℕ) (r : ℝ) : gauge P r≤costLine P n r :=
  ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact cost_nonneg P i r⟩ n

theorem gauge_mono (P : Set ℕ) : Monotone (gauge P) := by
  intro r t h
  apply le_ciInf;intro n
  apply (gauge_le P n r).trans
  unfold costLine;gcongr <;> exact (weight_pos ..).le

theorem mesh_cancel (n : ℕ) : (3:ℝ)^n*mesh n=1 := by simp [mesh,←mul_pow]

theorem gauge_mesh_upper (P : Set ℕ) (n : ℕ) : gauge P (mesh n)≤2*weight P n := by
  apply (gauge_le P n _).trans
  rw [costLine,max_eq_right (show 0≤mesh n by unfold mesh; positivity),mesh_cancel];ring_nf <;> rfl

theorem gauge_mesh_lower (P : Set ℕ) (n : ℕ) : weight P n≤gauge P (mesh n) := by
  apply le_ciInf;intro k
  have w:=weight_pos P k
  unfold costLine;rw [max_eq_right (show 0≤mesh n by unfold mesh;positivity)]
  rcases le_total k n with h|h
  · have := weight_anti P h; nlinarith [mul_nonneg (show 0≤(3:ℝ)^k by positivity) (show 0≤mesh n by unfold mesh;positivity)]
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
    have z : (2⁻¹:ℝ)^(count P n+j)≤weight P (n+j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (count_add P n j)
    have a : (2:ℝ)^j≤3^j := by gcongr <;> norm_num
    have term : (3:ℝ)^(n+j)*mesh n=3^j:=by rw [pow_add];calc _=3^j*(3^n*mesh n):=by ring
                                                               _=_:=by rw [mesh_cancel,mul_one]
    rw [term]
    calc weight P n = ((2⁻¹:ℝ)^(count P n+j))*2^j := by simp [weight,pow_add,mul_assoc,←mul_pow]
         _≤weight P (n+j)*3^j := mul_le_mul z a (by positivity) w.le
         _≤_:=by nlinarith

theorem gauge_pos (P : Set ℕ) {r : ℝ} (hr : 0<r) : 0<gauge P r := by
  obtain ⟨n,hn⟩:= (mesh_limit.eventually_lt_const hr).exists
  exact (weight_pos P n).trans_le ((gauge_mesh_lower P n).trans (gauge_mono P hn.le))

theorem gauge_zero {P : Set ℕ} (hp : P.Infinite) : gauge P 0=0 := by
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (weight_limit hp) (fun n=>?_)) (gauge_nonneg ..)
  simpa [costLine] using gauge_le P n 0

theorem gauge_concave (P : Set ℕ) : ConcaveOn ℝ (Ici 0) (gauge P) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  apply le_ciInf;intro n
  have z:=add_le_add (mul_le_mul_of_nonneg_left (gauge_le P n x) ha) (mul_le_mul_of_nonneg_left (gauge_le P n y) hb)
  change _≤costLine P n (a*x+b*y)
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul,costLine,max_eq_right hx,max_eq_right hy,max_eq_right (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))] at z ⊢
  refine z.trans (le_of_eq ?_)
  linear_combination (weight P n)*hab

theorem gauge_continuous {P : Set ℕ} (hp : P.Infinite) : Continuous (gauge P) := by
  rw [continuous_iff_continuousAt];intro x
  rcases lt_trichotomy x 0 with neg|rfl|pos
  · have eq : gauge P =ᶠ[𝓝 x] fun _=>gauge P 0 := by
      filter_upwards [gt_mem_nhds neg] with y hy
      simp [gauge,costLine,max_eq_left hy.le]
    exact continuousAt_const.congr_of_eventuallyEq eq
  · rw [ContinuousAt,gauge_zero hp]
    apply tendsto_order.mpr
    constructor
    · exact fun a ha=>Eventually.of_forall fun r=>ha.trans_le (gauge_nonneg P r)
    · intro b hb
      obtain ⟨n,hn⟩:=((weight_limit hp).eventually_lt_const hb).exists
      have c : Continuous (costLine P n):=by unfold costLine;fun_prop
      have hz : costLine P n 0<b:=by simpa [costLine] using hn
      exact (c.continuousAt.eventually_lt continuousAt_const hz).mono fun r hr=>(gauge_le P n r).trans_lt hr
  · apply ((gauge_concave P).continuousOn_interior).continuousAt
    simpa [interior_Ici] using (Ioi_mem_nhds pos)

end CantorProfile
