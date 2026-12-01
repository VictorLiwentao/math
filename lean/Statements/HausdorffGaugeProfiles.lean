module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Real.Cardinality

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
end

noncomputable section
namespace CantorProfile
open Set Finset Filter Topology

abbrev Branch := ℕ→Bool
def word (s : Branch) (n : ℕ) := List.ofFn (fun i : Fin n=>s i)
def code (s : Branch) (n : ℕ) := Encodable.encode (word s n)

theorem code_inj (s : Branch) : Function.Injective (code s) := by
  intro i j eq
  have := congrArg List.length (Encodable.encode_injective eq)
  simpa [word] using this

theorem prefix_of_code_eq {s t : Branch} {i j : ℕ} (eq : code s i=code t j) :
    i=j ∧ ∀k < i,s k=t k := by
  have e : word s i=word t j := Encodable.encode_injective eq
  have len:=congrArg List.length e
  have h : i=j := by simpa [word] using len
  subst j
  refine ⟨rfl,?_⟩
  intro k hk
  have z:=List.ofFn_injective e
  exact congrFun z ⟨k,hk⟩

def boundary : ℕ→ℕ
  | 0=>0
  | j+1=>3*boundary j+j+2

theorem boundary_step (j : ℕ) : boundary j < boundary (j+1) := by rw [boundary];omega
theorem boundary_mono : StrictMono boundary := strictMono_nat_of_lt_succ boundary_step
theorem boundary_ge (j : ℕ) : j≤boundary j := boundary_mono.id_le j

def positions (s : Branch) : Set ℕ :=
  {i | ∃k, i∈Set.Ico (boundary (code s k)) (boundary (code s k+1))}

theorem block_active (s : Branch) (k : ℕ) :
    Finset.Ico (boundary (code s k)) (boundary (code s k+1))⊆active (positions s) (boundary (code s k+1)) := by
  classical
  intro i hi
  obtain ⟨a,b⟩:=Finset.mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr b,k,a,b⟩

theorem block_weight (s : Branch) (k : ℕ) :
    2*boundary (code s k)+code s k+2≤count (positions s) (boundary (code s k+1)) := by
  have h:=Finset.card_le_card (block_active s k)
  rw [Nat.card_Ico] at h
  have len : boundary (code s k+1)-boundary (code s k)=2*boundary (code s k)+code s k+2 := by rw [boundary]; omega
  rw [len] at h
  exact h

theorem positions_infinite (s : Branch) : (positions s).Infinite := by
  have inc : Set.range (fun k=>boundary (code s k))⊆positions s := by
    rintro _ ⟨k,rfl⟩
    exact ⟨k,le_rfl,boundary_step _⟩
  exact (Set.infinite_range_of_injective (boundary_mono.injective.comp (code_inj s))).mono inc

theorem block_excluded {t s : Branch} {k i a : ℕ} (ha : a < k) (ne : s a≠t a)
    (lo : boundary (code s k)≤ i) (hi : i < boundary (code s k+1)) :
    i∉positions t := by
  rintro ⟨j,hj,hj'⟩
  have e : code s k=code t j := by
    rcases lt_trichotomy (code s k) (code t j) with h|e|h
    · exact False.elim ((hi.trans_le ((boundary_mono.monotone (Nat.succ_le_of_lt h)).trans hj)).false)
    · exact e
    · exact False.elim ((hj'.trans_le ((boundary_mono.monotone (Nat.succ_le_of_lt h)).trans lo)).false)
  exact ne ((prefix_of_code_eq e).2 a ha)

end CantorProfile
end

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
end

noncomputable section
namespace CantorProfile
open Set Finset Filter Topology Real MeasureTheory Metric
open scoped Classical ENNReal NNReal

def encodeReal (P : Set ℕ) (d : Branch) := Real.ofDigits (masked P d)
def binary (b : Bool) : Fin 2 := if b then 1 else 0
def readDigits (P : Set ℕ) (d : Branch) : ℕ→Fin 2 := fun j=>binary (d (Nat.nth (·∈P) j))
def readReal (P : Set ℕ) (d : Branch) := Real.ofDigits (readDigits P d)

theorem count_nat (P : Set ℕ) (n : ℕ) : count P n=Nat.count (·∈P) n := by
  simp [count,active,Nat.count_eq_card_filter_range]

theorem decoded_range {P : Set ℕ} (hp : P.Infinite) : Set.Ico 0 1⊆Set.range (readReal P) := by
  intro x hx
  let v:=Real.digits x 2
  let d (i : ℕ) : Bool := decide (v (Nat.count (·∈P) i)=1)
  refine ⟨d,?_⟩
  have eq : readDigits P d=v := by
    funext j
    simp only [readDigits,d,Nat.count_nth_of_infinite (p:=(·∈P)) hp]
    generalize v j=z;fin_cases z <;> rfl
  rw [readReal,eq];exact Real.ofDigits_digits (by decide) hx

theorem weight_next (P : Set ℕ) (k : ℕ) : weight P k≤2*weight P (k+1) := by
  have z : (2⁻¹:ℝ)^(count P k+1)≤weight P (k+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (count_step P k)
  rw [pow_succ] at z;change _≤2*_;unfold weight at *;linarith

/-- At the first differing ternary digit the open middle third separates the
two possible continuations, including their endpoints. -/
theorem first_separation {a b : ℕ→Fin 3} {n : ℕ}
    (before : ∀i < n,a i=b i) (ha : a n=0) (hb : b n=2) :
    mesh (n+1)≤Real.ofDigits b-Real.ofDigits a := by
  have eq : (∑i∈range n,Real.ofDigitsTerm a i)=(∑i∈range n,Real.ofDigitsTerm b i):=
    sum_congr rfl fun i hi=>by simp [Real.ofDigitsTerm,before i (mem_range.mp hi)]
  have l:=Real.ofDigits_nonneg (fun i=>b (i+(n+1)))
  have u:=Real.ofDigits_le_one (fun i=>a (i+(n+1)))
  have p : 0≤mesh (n+1):=by unfold mesh;positivity
  rw [Real.ofDigits_eq_sum_add_ofDigits a (n+1),Real.ofDigits_eq_sum_add_ofDigits b (n+1),
    sum_range_succ,sum_range_succ,eq]
  simp only [Real.ofDigitsTerm,ha,hb,Fin.val_zero,Fin.isValue,Nat.cast_zero,zero_mul,
    Fin.val_ofNat,show 2%3=2 by decide,Nat.cast_ofNat]
  rw [show ((3:ℝ)^(n+1))⁻¹=mesh (n+1) by simp [mesh]]
  norm_num only [show ((2:Fin 3):ℕ)=2 by decide,Nat.cast_ofNat]
  linarith [mul_nonneg p l,mul_le_mul_of_nonneg_left u p]

theorem first_gap {P : Set ℕ} {d e : Branch} {n : ℕ}
    (before : ∀i < n,masked P d i=masked P e i) (ne : masked P d n≠masked P e n) :
    mesh (n+1)≤|encodeReal P d-encodeReal P e| := by
  have vals (a : Branch) : masked P a n=0 ∨ masked P a n=2 := by
    by_cases h:n∈P <;> cases v:a n <;> simp [masked,h,v,ternary]
  rcases vals d with x|x <;> rcases vals e with y|y
  · exact False.elim (ne (x.trans y.symm))
  · rw [abs_sub_comm];exact (first_separation before x y).trans (le_abs_self _)
  · exact (first_separation (fun i hi=>(before i hi).symm) y x).trans (le_abs_self _)
  · exact False.elim (ne (x.trans y.symm))

theorem read_prefix {P : Set ℕ} (hp : P.Infinite) {d e : Branch} {n : ℕ}
    (before : ∀i < n,masked P d i=masked P e i) :
    |readReal P d-readReal P e|≤weight P n := by
  have pref (j : ℕ) (hj : j < count P n) : readDigits P d j=readDigits P e j := by
    rw [count_nat] at hj
    let i:=Nat.nth (·∈P) j
    have im : i∈P := Nat.nth_mem_of_infinite (p:=(·∈P)) hp j
    have z:=before i (Nat.nth_lt_of_lt_count hj)
    simp only [masked,im,ite_true] at z
    change binary (d i)=binary (e i)
    cases hd:d i <;> cases he:e i <;> simp_all [ternary]
  simpa [readReal,weight] using Real.abs_ofDigits_sub_ofDigits_le pref

theorem read_modulus {P : Set ℕ} (hp : P.Infinite) (d e : Branch) :
    |readReal P d-readReal P e|≤2*gauge P |encodeReal P d-encodeReal P e| := by
  by_cases h:∃n,masked P d n≠masked P e n
  · let k:=Nat.find h
    have pre : ∀i < k,masked P d i=masked P e i := fun i hi=>not_not.mp (Nat.find_min h hi)
    have radius:=first_gap pre (Nat.find_spec h)
    exact (read_prefix hp pre).trans ((weight_next P k).trans
      (mul_le_mul_of_nonneg_left ((gauge_mesh_lower P (k+1)).trans (gauge_mono P radius)) (by norm_num)))
  · push_neg at h
    have le0 : |readReal P d-readReal P e|≤0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (weight_limit hp) (fun n=>read_prefix hp (fun i _=>h i))
    linarith [gauge_nonneg P |encodeReal P d-encodeReal P e|]

def sourceMass (P : Set ℕ) : OuterMeasure ℝ :=
  OuterMeasure.map (encodeReal P) (OuterMeasure.comap (readReal P) (volume : Measure ℝ).toOuterMeasure)

theorem mass_image (P : Set ℕ) (U : Set ℝ) :
    sourceMass P U=volume (readReal P '' (encodeReal P ⁻¹' U)) := rfl

theorem mass_bound {P : Set ℕ} (hp : P.Infinite) (U : Set ℝ) (hf : ediam U≠⊤) :
    sourceMass P U≤2*gaugeCost P (ediam U) := by
  rw [mass_image]
  apply (Real.volume_le_diam _).trans
  apply ediam_le
  rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩
  have b:=edist_le_ediam_of_mem (show encodeReal P d∈U from hd) (show encodeReal P e∈U from he)
  have small:=ENNReal.toReal_mono hf b
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg,Real.dist_eq] at small
  have z:=(read_modulus hp d e).trans (mul_le_mul_of_nonneg_left (gauge_mono P small) (by norm_num))
  rw [edist_dist,Real.dist_eq,gaugeCost,if_neg hf,←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal z

theorem fiber_positive {P : Set ℕ} (hp : P.Infinite) : 0 < H P (fiber P) := by
  have bd : ((2:ℝ≥0∞)⁻¹ • sourceMass P)≤OuterMeasure.mkMetric (gaugeCost P) :=
    OuterMeasure.le_mkMetric _ _ 1 (by norm_num) (by
      intro U hU
      have fin : ediam U≠⊤ := ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞)≠⊤) hU
      change (2:ℝ≥0∞)⁻¹*sourceMass P U≤_
      exact (mul_le_mul_right (mass_bound hp U fin) _).trans (by rw [←mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]))
  have mass : (1:ℝ≥0∞)≤sourceMass P (fiber P) := by
    rw [mass_image]
    have inc : Set.Ico 0 1⊆readReal P '' (encodeReal P ⁻¹' fiber P) := by
      intro x hx;obtain ⟨d,rfl⟩:=decoded_range hp hx
      exact ⟨d,⟨d,rfl⟩,rfl⟩
    simpa [Real.volume_Ico] using measure_mono (μ:=volume) inc
  have z:=bd (fiber P)
  change (2:ℝ≥0∞)⁻¹*sourceMass P (fiber P)≤OuterMeasure.mkMetric (gaugeCost P) (fiber P) at z
  change 0 < Measure.mkMetric (gaugeCost P) (fiber P)
  rw [←Measure.coe_toOuterMeasure,Measure.mkMetric_toOuterMeasure]
  exact (ENNReal.mul_pos (by norm_num) (ne_of_gt (zero_lt_one.trans_le mass))).trans_le z

end CantorProfile
end

noncomputable section
namespace CantorProfile
open Filter Set Topology

/-- The finitely many codes below a given integer can involve only bounded word lengths. -/
def prefixBound (n : ℕ) : ℕ :=
  ∑ j∈Finset.range n, ((Encodable.decode (α:=List Bool) j).getD []).length

theorem length_le_of_code_lt {s : Branch} {k n : ℕ} (h : code s k<n) : k≤prefixBound n := by
  have H := Finset.single_le_sum (s:=Finset.range n)
    (f:=fun j=>((Encodable.decode (α:=List Bool) j).getD []).length)
    (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr h)
  simpa [prefixBound,code,word] using H

theorem prefix_code_eq {s t : Branch} {k N : ℕ} (h : ∀ i<N,s i=t i) (hk : k≤N) :
    code s k=code t k := by
  unfold code word
  congr 2
  funext i
  exact h i (i.isLt.trans_le hk)

theorem prefix_active_eq {s t : Branch} {n N : ℕ} (hn : n≤N)
    (h : ∀ i<prefixBound N,s i=t i) : active (positions s) n=active (positions t) n := by
  classical
  have inc {v w : Branch} (hp : ∀ i<prefixBound N,v i=w i) (j : ℕ)
      (hj : j<n) (hv : j∈positions v) : j∈positions w := by
    obtain ⟨k,lo,hi⟩:=hv
    have below : code v k<N := ((boundary_ge _).trans lo).trans_lt (hj.trans_le hn)
    have eq := prefix_code_eq hp (length_le_of_code_lt below)
    exact ⟨k,eq ▸ lo,eq ▸ hi⟩
  ext j
  simp only [active,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun ⟨hj,hv⟩=>⟨hj,inc h j hj hv⟩,fun ⟨hj,hw⟩=>⟨hj,inc (fun i hi=>(h i hi).symm) j hj hw⟩⟩

theorem prefix_nhds (s : Branch) (N : ℕ) : ∀ᶠ t in 𝓝 s, ∀ k<N,s k=t k := by
  induction N with
  | zero => simp
  | succ n ih =>
    have step : ∀ᶠ t in 𝓝 s,t n=s n :=
      ((continuous_apply n).continuousAt : ContinuousAt (fun t : Branch=>t n) s) (IsOpen.mem_nhds (isOpen_discrete ({s n}:Set Bool)) (mem_singleton _))
    filter_upwards [ih,step] with t ht hN
    intro k hk;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with z|rfl
    · exact ht _ z
    · exact hN.symm

theorem local_weights (s : Branch) (N : ℕ) :
    ∀ᶠ t in 𝓝 s, ∀ n≤N,weight (positions s) n=weight (positions t) n := by
  filter_upwards [prefix_nhds s (prefixBound N)] with t ht
  intro n hn
  simp only [weight,count,prefix_active_eq hn ht]

theorem cost_geometric (P : Set ℕ) (n : ℕ) {r : ℝ} (hr : 0≤r) :
    (3/2:ℝ)^n*r ≤ costLine P n r := by
  classical
  have card : count P n≤n := by simpa [count,active] using Finset.card_filter_le (Finset.range n) (·∈P)
  have step : (2⁻¹:ℝ)^n≤weight P n := pow_le_pow_of_le_one (by norm_num) (by norm_num) card
  rw [costLine,max_eq_right hr]
  calc
    _ = (2⁻¹:ℝ)^n*(3^n*r) := by rw [show (3/2:ℝ)=2⁻¹*3 by norm_num,mul_pow];ring
    _ ≤ weight P n*(3^n*r) := mul_le_mul_of_nonneg_right step (by positivity)
    _ ≤ _ := by linarith [weight_pos P n]

theorem cost_zero_level (P : Set ℕ) (r : ℝ) : costLine P 0 r=1+max 0 r := by
  simp [costLine,weight,count,active]

theorem joint_gauge_continuous :
    Continuous (fun p : Branch×ℝ=>gauge (positions p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,r⟩
  rcases le_or_gt r 0 with hr|hr
  · have hzero : gauge (positions s) r=0 := le_antisymm ((gauge_mono _ hr).trans_eq (gauge_zero (positions_infinite s))) (gauge_nonneg ..)
    change Tendsto _ _ (𝓝 (gauge (positions s) r));rw [hzero]
    apply tendsto_order.mpr
    refine ⟨fun a ha=>Eventually.of_forall (fun _=>ha.trans_le (gauge_nonneg ..)),?_⟩
    intro b hb
    obtain ⟨n,hn⟩:=((weight_limit (positions_infinite s)).eventually_lt_const hb).exists
    have hline : Continuous (fun p : Branch×ℝ=>costLine (positions s) n p.2) := by unfold costLine;fun_prop
    have near := hline.continuousAt.eventually_lt continuousAt_const (x₀:= (s,r)) (show costLine (positions s) n r<b by simpa [costLine,max_eq_left hr] using hn)
    filter_upwards [near,continuous_fst.continuousAt (local_weights s n)] with p hp h
    apply (gauge_le _ n _).trans_lt
    simpa only [costLine,←h n le_rfl] using hp
  · have grow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)).atTop_mul_const (show 0<r/2 by linarith)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop (1+2*r))
    have near : (fun p : Branch×ℝ=>gauge (positions p.1) p.2) =ᶠ[𝓝 (s,r)] fun p=>gauge (positions s) p.2 := by
      have dn : ∀ᶠ p : Branch×ℝ in 𝓝 (s,r),r/2<p.2 := continuous_snd.continuousAt (lt_mem_nhds (show r/2<r by linarith))
      have up : ∀ᶠ p : Branch×ℝ in 𝓝 (s,r),p.2<2*r := continuous_snd.continuousAt (gt_mem_nhds (show r<2*r by linarith))
      filter_upwards [dn,up,continuous_fst.continuousAt (local_weights s N)] with p lo hi eq
      have cmp {v w : Branch} (same : ∀ n≤N,weight (positions v) n=weight (positions w) n) :
          gauge (positions v) p.2≤gauge (positions w) p.2 := by
        apply le_ciInf;intro n
        by_cases early:n≤N
        · simpa only [costLine,←same n early] using gauge_le (positions v) n p.2
        · calc
            _ ≤ costLine (positions v) 0 p.2 := gauge_le _ _ _
            _ ≤ 1+2*r := by rw [cost_zero_level,max_eq_right (by linarith)];linarith
            _ ≤ (3/2:ℝ)^n*(r/2) := hN n (by omega)
            _ ≤ (3/2:ℝ)^n*p.2 := by gcongr
            _ ≤ _ := cost_geometric _ _ (by linarith)
      exact le_antisymm (cmp (fun n hn=>(eq n hn).symm)) (cmp eq)
    exact ((gauge_continuous (positions_infinite s)).comp continuous_snd).continuousAt.congr_of_eventuallyEq near

def intervalGauge (s : Branch) : C(Set.Icc (0:ℝ) 1,ℝ) :=
  ⟨fun r=>gauge (positions s) r, (gauge_continuous (positions_infinite s)).comp continuous_subtype_val⟩

/-- The interval gauges depend continuously on the Cantor parameter in the uniform norm. -/
theorem intervalGauge_continuous : Continuous intervalGauge := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Branch×Set.Icc (0:ℝ) 1=>gauge (positions p.1) (p.2:ℝ))
  have hc : Continuous (fun p : Branch×Set.Icc (0:ℝ) 1=>(p.1,(p.2:ℝ))) := by fun_prop
  exact Continuous.comp (f:=fun p : Branch×Set.Icc (0:ℝ) 1=>(p.1,(p.2:ℝ))) (g:=fun p : Branch×ℝ=>gauge (positions p.1) p.2) joint_gauge_continuous hc

theorem gauges_uniformly_close (s : Branch) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t in 𝓝 s,∀ r∈Set.Icc (0:ℝ) 1, |gauge (positions t) r-gauge (positions s) r|<ε := by
  have h := intervalGauge_continuous.continuousAt (Metric.ball_mem_nhds (intervalGauge s) hε)
  filter_upwards [h] with t ht
  intro r hr
  exact (ContinuousMap.dist_apply_le_dist (f:=intervalGauge t) (g:=intervalGauge s) ⟨r,hr⟩).trans_lt ht
end CantorProfile
end

noncomputable section
namespace CantorProfile
open Set Filter Topology MeasureTheory Cardinal
open scoped Cardinal ENNReal NNReal

/-- Gauges on positive radii, with the continuous zero extension on the
nonpositive half-line. -/
abbrev Gauge := ℝ→ℝ

def Valid (h : Gauge) : Prop :=
  Continuous h ∧ Monotone h ∧ (∀r≤0,h r=0) ∧ ∀r>0,0<h r

def named (s : Branch) : Gauge := gauge (positions s)

theorem named_valid (s : Branch) : Valid (named s) := by
  refine ⟨gauge_continuous (positions_infinite s),gauge_mono _,?_,fun _ h=>gauge_pos _ h⟩
  intro r hr
  simpa [named,gauge,costLine,max_eq_left hr] using gauge_zero (positions_infinite s)

def gaugeMeasure (h : Gauge) : Measure ℝ :=
  Measure.mkMetric (fun r=>if r=⊤ then ⊤ else ENNReal.ofReal (h r.toReal))

def profile (E : Set ℝ) : Set Gauge := {h | Valid h ∧ 0<gaugeMeasure h E}
def coded (S : Set Branch) := ⋃s∈S,fiber (positions s)

theorem test_read (S : Set Branch) (s : Branch) : named s∈profile (coded S) ↔ s∈S := by
  constructor
  · intro positive
    by_contra missing
    have subset : coded S ⊆ ⋃t : Branch,⋃ (_ : t≠s),fiber (positions t) := by
      apply Set.iUnion_subset;intro t;apply Set.iUnion_subset;intro ht
      exact Set.subset_iUnion_of_subset t (Set.subset_iUnion_of_subset (show t≠s from fun e=>missing (e▸ht)) Subset.rfl)
    have z:=measure_mono_null subset (all_other_null s)
    exact ne_of_gt (show 0<H (positions s) (coded S) from positive.2) z
  · intro mem
    refine ⟨named_valid s,?_⟩
    exact (fiber_positive (positions_infinite s)).trans_le
      (measure_mono (μ:=H (positions s)) (Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset mem Subset.rfl)))

theorem profile_mono : Monotone profile := fun _ _ inc _ pos=>⟨pos.1,pos.2.trans_le (measure_mono inc)⟩

def profileEmbedding : Set Branch ↪o Set Gauge :=
  OrderEmbedding.ofMapLEIff (fun S=>profile (coded S)) (by
    intro S T
    constructor
    · intro h s hs;exact (test_read T s).mp (h ((test_read S s).mpr hs))
    · intro h
      apply profile_mono
      apply Set.iUnion_subset;intro s;apply Set.iUnion_subset;intro hs
      exact Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset (h hs) Subset.rfl))

/-- Inclusion of the arbitrary coded sets' profiles reflects and preserves
inclusion of the corresponding sets of branches. -/
theorem exact_order (S T : Set Branch) :
    profile (coded S)⊆profile (coded T) ↔ S⊆T :=
  profileEmbedding.le_iff_le

/-- The separated family consists of real compact sets in the unit interval
and continuous positive gauges. The null conclusion concerns the entire
union of the other fibers, including arbitrary nonmeasurable subunions. -/
theorem separated_gauges :
    ∃(K : Branch→Set ℝ) (h : Branch→Gauge),∀s,
      Valid (h s) ∧ IsCompact (K s) ∧ K s⊆Set.Icc 0 1 ∧
      0<gaugeMeasure (h s) (K s) ∧ gaugeMeasure (h s) (K s)<⊤ ∧
      gaugeMeasure (h s) (⋃t : Branch,⋃ (_ : t≠s),K t)=0 := by
  exact ⟨fun s=>fiber (positions s),named,fun s=>⟨named_valid s,fiber_compact _,fiber_unit _,
    fiber_positive (positions_infinite s),(fiber_finite _).trans_lt (by norm_num),all_other_null s⟩⟩

/-- The range of the Hausdorff gauge profile on arbitrary real subsets has
cardinality two to the continuum. -/
theorem profile_cardinality : #(Set.range profile)=2^𝔠 := by
  have cb : #Branch=𝔠 := by
    change #(ℕ→Bool)=2^ℵ₀
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool]
  let f (S : Set Branch) : Set.range profile:=⟨profileEmbedding S,⟨coded S,rfl⟩⟩
  have inj : Function.Injective f := fun S T h=>profileEmbedding.injective (congrArg Subtype.val h)
  apply le_antisymm
  · simpa only [Cardinal.mk_set,Cardinal.mk_real] using (Cardinal.mk_range_le (f:=profile))
  · simpa only [Cardinal.mk_set,cb] using Cardinal.mk_le_of_injective inj

end CantorProfile
end
