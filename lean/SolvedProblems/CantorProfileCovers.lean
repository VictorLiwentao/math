module

public import SolvedProblems.CantorProfileBlocks

@[expose] public section
noncomputable section
namespace CantorProfile
open Set Finset Filter Topology Real MeasureTheory Metric
open scoped Classical ENNReal NNReal

def ternary (b : Bool) : Fin 3 := if b then 2 else 0
def masked (P : Set ℕ) (d : Branch) (i : ℕ) : Fin 3 := if i∈P then ternary (d i) else 0
def fiber (P : Set ℕ) := Set.range fun d : Branch=>Real.ofDigits (masked P d)

theorem fiber_compact (P : Set ℕ) : IsCompact (fiber P) := by
  apply isCompact_range
  apply Real.continuous_ofDigits.comp
  apply continuous_pi;intro i
  by_cases h:i∈P
  · simpa [masked,h,Function.comp_def] using (continuous_of_discreteTopology (f:=ternary)).comp (continuous_apply i)
  · simp [masked,h,continuous_const]

theorem fiber_unit (P : Set ℕ) : fiber P⊆Set.Icc 0 1 := by
  rintro _ ⟨d,rfl⟩;exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

def cylinderStart (T : Finset ℕ) (n : ℕ) (w : T→Bool) : ℝ :=
  ∑i∈range n,Real.ofDigitsTerm (fun j=>if h:j∈T then ternary (w ⟨j,h⟩) else 0) i

def cylinder (T : Finset ℕ) (n : ℕ) (w : T→Bool) :=
  Set.Icc (cylinderStart T n w) (cylinderStart T n w+mesh n)

theorem cylinder_diam (T : Finset ℕ) (n : ℕ) (w : T→Bool) :
    ediam (cylinder T n w)=ENNReal.ofReal (mesh n) := by simp [cylinder,Real.ediam_Icc]

theorem fiber_cover (P : Set ℕ) (T : Finset ℕ) (n : ℕ)
    (inc : ∀i < n, i∈P→i∈T) : fiber P⊆⋃w:T→Bool,cylinder T n w := by
  rintro _ ⟨d,rfl⟩
  let w (i : T) := if (i:ℕ)∈P then d i else false
  apply Set.mem_iUnion.mpr;refine ⟨w,?_⟩
  have eq : (∑i∈range n,Real.ofDigitsTerm (masked P d) i)=cylinderStart T n w := by
    apply sum_congr rfl;intro i hi
    have h:=mem_range.mp hi
    by_cases a:i∈P
    · simp [Real.ofDigitsTerm,masked,w,a,inc i h a]
    · by_cases b:i∈T <;> simp [Real.ofDigitsTerm,masked,w,a,b,ternary]
  change Real.ofDigits (masked P d)∈cylinder T n w
  rw [Real.ofDigits_eq_sum_add_ofDigits _ n,eq]
  have lo:=Real.ofDigits_nonneg (fun i=>masked P d (i+n))
  have hi:=Real.ofDigits_le_one (fun i=>masked P d (i+n))
  change _≤_ ∧ _≤_
  norm_num only [Nat.cast_ofNat]
  rw [show ((3:ℝ)^n)⁻¹=mesh n by simp [mesh]]
  have hm : 0≤mesh n:=by unfold mesh;positivity
  constructor
  · linarith [mul_nonneg hm lo]
  · linarith [mul_le_mul_of_nonneg_left hi hm]

def gaugeCost (P : Set ℕ) (r : ℝ≥0∞) : ℝ≥0∞ := if r=⊤ then ⊤ else ENNReal.ofReal (gauge P r.toReal)
def H (P : Set ℕ) : Measure ℝ := Measure.mkMetric (gaugeCost P)

theorem cylinder_cost (P : Set ℕ) (T : Finset ℕ) (n : ℕ) :
    (∑w : T→Bool,gaugeCost P (ediam (cylinder T n w)))≤
      ENNReal.ofReal ((2:ℝ)^T.card*(2*weight P n)) := by
  have pos : 0≤mesh n:=by unfold mesh;positivity
  simp only [cylinder_diam,gaugeCost,ENNReal.ofReal_ne_top,if_false,ENNReal.toReal_ofReal pos,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
  norm_num only [ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (gauge_mesh_upper P n)) _

theorem cover_bound (P : Set ℕ) (E : Set ℝ) (T : ℕ→Finset ℕ) (n : ℕ→ℕ)
    (hn : Tendsto n atTop atTop) (cover : ∀ᶠ k in atTop,E⊆⋃w:(T k)→Bool,cylinder (T k) (n k) w) :
    H P E≤liminf (fun k=>ENNReal.ofReal ((2:ℝ)^(T k).card*(2*weight P (n k)))) atTop := by
  have hm:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (mesh_limit.comp hn)
  have mesh0 : Tendsto (fun k=>ENNReal.ofReal (mesh (n k))) atTop (𝓝 0):=by simpa [Function.comp_def] using hm
  apply (Measure.mkMetric_le_liminf_sum E _ mesh0 (fun k=>cylinder (T k) (n k)) ?_ cover (gaugeCost P)).trans
  · exact liminf_le_liminf (Eventually.of_forall fun k=>cylinder_cost P (T k) (n k))
  · exact Eventually.of_forall fun k i=>(cylinder_diam ..).le

theorem fiber_finite (P : Set ℕ) : H P (fiber P)≤2 := by
  have b:=cover_bound P (fiber P) (active P) id tendsto_id (Eventually.of_forall fun k=>
    fiber_cover P _ k (fun i hi hP=>mem_filter.mpr ⟨mem_range.mpr hi,hP⟩))
  have e (k : ℕ) : (2:ℝ)^(active P k).card*(2*weight P k)=2 := by
    rw [weight,count]
    have h : (2:ℝ)^(active P k).card*(2⁻¹)^(active P k).card=1:=by rw [←mul_pow];norm_num
    linarith
  simpa [e] using b

def away (s : Branch) (a : ℕ) := ⋃t : Branch,⋃ (_ : t a≠s a),fiber (positions t)

theorem away_null (s : Branch) (a : ℕ) : H (positions s) (away s a)=0 := by
  let c:=code s
  let n (k : ℕ):=boundary (c k+1)
  let T (k : ℕ):=range (boundary (c k))
  have hc : Tendsto c atTop atTop := (code_inj s).nat_tendsto_atTop
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono (fun k=>show c k≤n k by exact (Nat.le_succ _).trans (boundary_ge _)) hc
  have covers : ∀ᶠ k in atTop,away s a⊆⋃w:(T k)→Bool,cylinder (T k) (n k) w := by
    filter_upwards [eventually_gt_atTop a] with k hk
    apply Set.iUnion_subset;intro t
    apply Set.iUnion_subset;intro ne
    apply fiber_cover;intro i hi h
    apply Finset.mem_range.mpr
    by_contra! ge
    exact block_excluded hk ne.symm ge hi h
  have bd:=cover_bound (positions s) _ T n hn covers
  have small (k : ℕ) : (2:ℝ)^(T k).card*(2*weight (positions s) (n k))≤(2⁻¹:ℝ)^(c k) := by
    simp only [T,card_range]
    have h : boundary (c k)+1+c k≤count (positions s) (n k) := by have z:=block_weight s k;dsimp [c,n];omega
    have w : weight (positions s) (n k)≤(2⁻¹:ℝ)^(boundary (c k)+1+c k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    calc _≤(2:ℝ)^boundary (c k)*(2*(2⁻¹:ℝ)^(boundary (c k)+1+c k)):=by gcongr
         _=_:=by simp [pow_add,←inv_pow];field_simp;rw [←mul_pow];norm_num
  have conv : Tendsto (fun k=>ENNReal.ofReal ((2⁻¹:ℝ)^(c k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp hc)
  apply le_antisymm _ bot_le
  exact bd.trans ((liminf_le_liminf (Eventually.of_forall fun k=>ENNReal.ofReal_le_ofReal (small k))).trans (le_of_eq conv.liminf_eq))

theorem all_other_null (s : Branch) :
    H (positions s) (⋃t : Branch,⋃ (_ : t≠s),fiber (positions t))=0 := by
  apply measure_mono_null (t:=⋃a,away s a)
  · apply Set.iUnion_subset;intro t;apply Set.iUnion_subset;intro ne
    obtain ⟨a,ha⟩:=Function.ne_iff.mp ne
    intro x hx
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ha,hx⟩⟩⟩
  · exact measure_iUnion_null fun a=>away_null s a

end CantorProfile
