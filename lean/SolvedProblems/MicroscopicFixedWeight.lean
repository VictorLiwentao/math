module
public import SolvedProblems.MicroscopicPositiveWeight
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

/-- Closure of the pairs of coordinates of the same atomic signed distribution.
The first coordinate uses the fixed Sobolev norm, the second the kernel norm at scale t. -/
def transportGraph (K : Set (V d)) (t : ℝ) : Submodule ℝ (H d×H d) :=
  ((field K 1).prod (field K t)).range.topologicalClosure
def isWeighting (K : Set (V d)) (t : ℝ) (u : H d) : Prop :=
  ∃ v : H d,(u,v)∈transportGraph K t ∧ ∀ x : K,inner ℝ v (feature (t • x.val))=1

theorem graph_atom (t : ℝ) (c : Atom K) : (field K 1 c,field K t c)∈transportGraph K t :=
  Submodule.le_topologicalClosure _ ⟨c,rfl⟩

theorem graph_comparison {t : ℝ} (ht : 0<t) (small : t≤1) {p : H d×H d}
    (mem : p∈transportGraph K t) : t*‖p.1‖^2≤‖p.2‖^2 := by
  change p∈{p : H d×H d | t*‖p.1‖^2≤‖p.2‖^2}
  apply (closure_minimal (t:={p : H d×H d | t*‖p.1‖^2≤‖p.2‖^2}) _ (isClosed_le (by fun_prop) (by fun_prop))) mem
  rintro _ ⟨c,rfl⟩
  exact (scale_bounds ht small c).1

theorem graph_inner {t : ℝ} {p : H d×H d} (mem : p∈transportGraph K t) {v : H d}
    (h : ∀ x : K,inner ℝ v (feature (t • x.val))=0) : inner ℝ v p.2=0 := by
  apply (closure_minimal (t:={p : H d×H d | inner ℝ v p.2=0}) _ (isClosed_eq (by fun_prop) continuous_const)) mem
  rintro _ ⟨c,rfl⟩
  obtain ⟨n,s,a,rfl⟩ := bundle_exists c
  change inner ℝ v (field K t (bundle s a))=0
  simp [field_bundle,inner_sum,real_inner_smul_right,h]

theorem weighting_unique {t : ℝ} (ht : 0<t) (small : t≤1) {u z : H d}
    (hu : isWeighting K t u) (hz : isWeighting K t z) : u=z := by
  obtain ⟨v,hv,eval⟩ := hu
  obtain ⟨w,hw,other⟩ := hz
  have sub := (transportGraph K t).sub_mem hv hw
  have orth (x : K) : inner ℝ (v-w) (feature (t • x.val))=0 := by rw [inner_sub_left,eval,other,sub_self]
  have a := graph_inner sub orth
  change inner ℝ (v-w) (v-w)=0 at a
  rw [real_inner_self_eq_norm_sq] at a
  have b := graph_comparison ht small sub
  change t*‖u-z‖^2≤‖v-w‖^2 at b
  rw [a] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right b ht,sq_nonneg ‖u-z‖,norm_nonneg (u-z)]))

theorem transport_normalized {t : ℝ} (ht : 0<t) (small : t≤1) {q : H d}
    (mem : q∈closure (unitFields K t)) :
    ∃ u : H d, (u,q)∈transportGraph K t ∧ u∈closure (unitFields K 1) := by
  obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp mem
  choose c mc eq using ms
  have lc : CauchySeq (fun n => field K 1 (c n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ls.cauchySeq (sqrt t*ε) (mul_pos (sqrt_pos.mpr ht) hp)
    refine ⟨N,fun n hn m hm => ?_⟩
    have b := (scale_bounds ht small (c n-c m)).1
    simp only [map_sub,eq,←dist_eq_norm] at b
    have h := hN n hn m hm
    have hsq := (sq_lt_sq₀ dist_nonneg (mul_pos (sqrt_pos.mpr ht) hp).le).mpr h
    rw [mul_pow,sq_sqrt ht.le] at hsq
    exact (sq_lt_sq₀ dist_nonneg hp.le).mp ((mul_lt_mul_iff_right₀ ht).mp (b.trans_lt hsq))
  obtain ⟨u,lu⟩ := cauchySeq_tendsto_of_complete lc
  refine ⟨u,?_,mem_closure_iff_seq_limit.mpr ⟨_,fun n=>⟨c n,mc n,rfl⟩,lu⟩⟩
  apply Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto (lu.prodMk_nhds ls)
  exact .of_forall fun n => eq n ▸ graph_atom t (c n)

theorem positive_fixed_weight (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0<t) (small : t≤1) :
    ∃ u q : H d,(u,q)∈transportGraph K t ∧ u∈closure (unitFields K 1) ∧
      0<‖q‖^2 ∧ FirstMagnitude.magnitude K t=(‖q‖^2)⁻¹ ∧
      isWeighting K t (FirstMagnitude.magnitude K t • u) ∧
      ∀ c : Atom K,mass K c=1 →
        t*dist (field K 1 c) u^2 ≤ exponentialForm K t c c-‖q‖^2 := by
  obtain ⟨q,mem,opt⟩ := normalized_minimizer (⟨hn.choose,hn.choose_spec⟩ : K) t
  obtain ⟨u,graph,mu⟩ := transport_normalized ht small mem
  obtain ⟨qp,mag⟩ := minimized_magnitude hc hn ht.le mem opt
  refine ⟨u,q,graph,mu,qp,mag,?_,?_⟩
  · let m := FirstMagnitude.magnitude K t
    refine ⟨m • q,(transportGraph K t).smul_mem m graph,fun x => ?_⟩
    have e := (opt (unitAtom x) (mass_unit x)).1
    rw [field_unit] at e
    rw [real_inner_smul_left,e,show m=(‖q‖^2)⁻¹ from mag,inv_mul_cancel₀ qp.ne']
  · intro c mc
    have b := graph_comparison ht small ((transportGraph K t).sub_mem (graph_atom t c) graph)
    change t*‖field K 1 c-u‖^2 ≤ ‖field K t c-q‖^2 at b
    rw [(opt c mc).2,←real_inner_self_eq_norm_sq (x:=field K t c),field_pair ht.le,←dist_eq_norm] at b
    exact b

end MicroscopicWeight
