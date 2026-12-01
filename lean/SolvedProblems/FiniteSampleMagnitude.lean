module

public import SolvedProblems.FiniteWeightingMagnitude

@[expose] public section
noncomputable section
namespace SampleStar
open SparseCube CutMagnitude MeasureTheory Set Metric Filter Topology

def levels (L : ℝ) (m : ℕ) : Set (Ambient L) := Set.range (fun a : Vertex (m+1) 1 => site L a.val)
def body (L : ℝ) := closure (convexHull ℝ (⋃ m,levels L m))

theorem finite_levels (L : ℝ) (m : ℕ) : (levels L m).Finite := Set.finite_range _
theorem zero_in_levels (L : ℝ) (m : ℕ) : 0∈levels L m :=
  ⟨⟨∅,by simp [layer]⟩,site_empty _ _⟩

theorem site_radius {L : ℝ} (hl : 0<L) (m : ℕ) {x : Ambient L} (hx : x∈levels L m) :
    ‖x‖ ≤ L/(m+1) := by
  obtain ⟨a,rfl⟩ := hx
  have hc : (a.val.card:ℝ)≤1:=by exact_mod_cast (Finset.mem_filter.mp a.property).2
  rw [site_norm hl]
  simpa using mul_le_mul_of_nonneg_right hc (show 0≤L/((m+1:ℕ):ℝ) by positivity)

theorem collapse_hausdorff {L : ℝ} (hl : 0<L) :
    Tendsto (fun m => hausdorffDist (levels L m) ({0} : Set (Ambient L))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) _ (SparseCube.radius_zero L)
  intro m
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    exact ⟨0,by simp,by simpa using site_radius hl m hx⟩
  · rintro x (rfl : x=0)
    exact ⟨0,zero_in_levels _ _,by simp; positivity⟩

theorem bounded_union {L : ℝ} (hl : 0<L) : TotallyBounded (⋃ m,levels L m) := by
  rw [Metric.totallyBounded_iff]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((SparseCube.radius_zero L).eventually_lt_const he)
  let early := ⋃ m∈Finset.range N,levels L m
  have ef : early.Finite := (Finset.finite_toSet _).biUnion fun _ _ => finite_levels _ _
  refine ⟨insert 0 early,ef.insert _,?_⟩
  rintro x hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  by_cases e : m<N
  · have xe : x∈early := Set.mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr e,hm⟩
    exact Set.mem_iUnion₂.mpr ⟨x,Set.mem_insert_of_mem _ xe,by simpa [Metric.mem_ball] using he⟩
  · exact Set.mem_iUnion₂.mpr ⟨0,Set.mem_insert _ _,by simpa [Metric.mem_ball] using (site_radius hl m hm).trans_lt (hN m (by omega))⟩

theorem body_compact {L : ℝ} (hl : 0<L) : IsCompact (body L) :=
  (bounded_union hl).convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete

theorem body_convex (L : ℝ) : Convex ℝ (body L) := (convex_convexHull ℝ _).closure

theorem levels_in (L : ℝ) (m : ℕ) : levels L m⊆body L :=
  (subset_iUnion (levels L) m).trans ((subset_convexHull ℝ _).trans subset_closure)
theorem body_box (L : ℝ) : body L⊆box (domain L) := by
  letI : PosSMulMono ℝ (Ambient L) := by
    constructor
    intro c hc f g h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul c f,Lp.coeFn_smul c g,(Lp.coeFn_le _ _).mpr h] with x hf hg hfg
    rw [hf,hg]
    exact mul_le_mul_of_nonneg_left hfg hc
  apply closure_minimal _ isClosed_Icc
  apply convexHull_min _ (convex_Icc _ _)
  intro x hx
  obtain ⟨m,a,rfl⟩ := Set.mem_iUnion.mp hx
  let μ := domain L
  have ha : ⇑(site L a.val) =ᵐ[μ] (support (L/((m+1:ℕ):ℝ)) a.val).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hi := (memLp_const (μ:=μ) (p:=1) (1:ℝ)).coeFn_toLp
  constructor
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [ha] with x h
    change 0 ≤ site L a.val x
    rw [h]
    unfold Set.indicator;split <;> norm_num
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha,hi] with x h hu
    change site L a.val x ≤ (memLp_const (μ:=μ) (p:=1) (1:ℝ)).toLp _ x
    rw [h,hu]
    unfold Set.indicator;split <;> norm_num

theorem body_tractable {L : ℝ} (hl : 0<L) {t : ℝ} (ht : 0<t) :
    (∀ (ι : Type) [Fintype ι] (p : ι→Ambient L), (∀ i,p i∈body L) → Function.Injective p →
      ∀ a : ι→ℝ,(∃ i,a i≠0) → 0 < energy t p a) ∧
    ∀ (x : Ambient L) (r : ℝ), IsCompact (body L∩closedBall x r) ∧
      magnitude t (body L∩closedBall x r) ≤ Real.exp (t*L/2) := by
  classical
  constructor
  · intro ι _ p h hi a nz
    exact (box_energy (domain L) p (fun i => body_box L (h i)) ht a).2 hi nz
  · intro x r
    exact ⟨(body_compact hl).inter_right isClosed_closedBall,by
      simpa [SparseCube.domain_length hl] using magnitude_upper (inter_subset_left.trans (body_box L)) ht⟩


theorem level_value {L t : ℝ} (hl : 0<L) (ht : 0<t) (m : ℕ) :
    magnitude t (levels L m)=1+((m+1:ℕ):ℝ)*activity (t*L/(m+1)) := by
  let n:=m+1
  let q:=Real.exp (-(t*L/n))
  have hn : 0<(n:ℝ):=by dsimp [n];positivity
  have q1 : q<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  obtain ⟨w,W,M⟩:=exact_weight n 1 (Real.exp_pos _) q1
  let p (i : Vertex n 1):=site L i.val
  have sim (i j : Vertex n 1) : Real.exp (-(t*dist (p i) (p j)))=similarity n 1 q i j := by
    rw [show dist (p i) (p j)=_ from site_dist hl i.val j.val]
    change Real.exp _=(Real.exp (-(t*L/n)))^_;rw [←Real.exp_nat_mul];congr 1;ring
  have form : magValue n 1 q=1+(n:ℝ)*activity (t*L/n) := by
    have mn : min n 1=1:=Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le _))
    simp [magValue,mn,Finset.sum_range_succ,activity,q]
  have pos : 0<∑i,w i:=by rw [M,form];have:=activity_nonneg (show 0≤t*L/(n:ℝ) by positivity);positivity
  have val:=magnitude_of_weighting p (fun i=>body_box L (levels_in L m (show p i∈levels L m from ⟨i,rfl⟩))) ht w
    (fun i=>by simp_rw [sim];exact congrFun W i) pos
  rw [M,form] at val
  change magnitude t (range p)=_
  simpa [n] using val

theorem activity_tanh (x : ℝ) : activity x=Real.tanh (x/2) := by
  rw [activity,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  have h : Real.exp (-x)*Real.exp (x/2)=Real.exp (-(x/2)) := by rw [←Real.exp_add];congr 1;ring
  field_simp
  nlinarith only [h]

theorem singleton_value : magnitude 1 ({0} : Set (Ambient 1))=1 := by
  let p : Unit→Ambient 1:=fun _=>0
  have r : range p=({0} : Set (Ambient 1)):=by ext x;simp [p]
  rw [←r]
  have b:=body_box 1 (levels_in 1 0 (zero_in_levels 1 0))
  simpa using magnitude_of_weighting p (fun _=>b) one_pos (fun _=>1) (by simp [p]) (by simp)

/-- A single compact convex tractable subset of L¹, containing finite sets which
converge to zero with limiting magnitude 3/2. The sequence starts at n=1. -/
theorem finite_sample_discontinuity :
    IsCompact (body 1) ∧ Convex ℝ (body 1) ∧
    (∀t>0,(∀ (ι : Type) [Fintype ι] (p : ι→Ambient 1), (∀i,p i∈body 1) → Function.Injective p →
      ∀a : ι→ℝ,(∃i,a i≠0) → 0<energy t p a) ∧
      ∀ (x : Ambient 1) (r : ℝ), IsCompact (body 1∩closedBall x r) ∧ magnitude t (body 1∩closedBall x r)≤Real.exp (t/2)) ∧
    (∀m,(levels 1 m).Finite ∧ 0∈levels 1 m ∧ levels 1 m⊆body 1 ∧
      magnitude 1 (levels 1 m)=1+((m+1:ℕ):ℝ)*Real.tanh (1/(2*((m+1:ℕ):ℝ)))) ∧
    Tendsto (fun m=>hausdorffDist (levels 1 m) ({0} : Set (Ambient 1))) atTop (𝓝 0) ∧
    Tendsto (fun m=>magnitude 1 (levels 1 m)) atTop (𝓝 (3/2)) ∧
    magnitude 1 ({0} : Set (Ambient 1))=1 := by
  refine ⟨body_compact one_pos,body_convex 1,fun t ht=>by simpa using body_tractable one_pos ht,
    fun m=>⟨finite_levels ..,zero_in_levels ..,levels_in ..,?_⟩,collapse_hausdorff one_pos,?_,singleton_value⟩
  · rw [level_value one_pos one_pos,activity_tanh];push_cast;congr 3 <;> field_simp <;> ring
  · have h:=(norm_limit activity deriv_activity activity_zero (s:=1) one_pos).comp (tendsto_add_atTop_nat 1)
    convert (tendsto_const_nhds (x:=(1:ℝ))).add h using 1
    · funext m;simpa [Function.comp_def] using level_value (L:=1) (t:=1) one_pos one_pos m
    · norm_num

end SampleStar
