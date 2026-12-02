module
public import SolvedProblems.MicroscopicSpectralComparison
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Finset Topology Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isolate_site (p : ι→V d) (hp : Function.Injective p) (i : ι) :
    ∃ v : H d,∀ j,inner ℝ v (feature (p j))=if j=i then 1 else 0 := by
  let S := (univ.erase i).image p
  have off : p i∉S := by
    rintro hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp hi
    exact (mem_erase.mp hj).1 (hp eq)
  have openS := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp openS (p i) off
  let b : ContDiffBump (p i) := ⟨r/2,r,by positivity,by linarith⟩
  let g : SchwartzMap (V d) ℂ := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := 𝓕 g
  let h := schwartz_spectrum f
  refine ⟨h.toLp _,fun j=>?_⟩
  rw [vec_eval f.integrable h]
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  rw [show 𝓕⁻ (f : V d→ℂ) (p j)=g (p j) from congrFun inv _]
  change b (p j)=_
  by_cases hji : j=i
  · subst j;rw [if_pos rfl];exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  · rw [if_neg hji]; apply b.zero_of_le_dist
    apply le_of_not_gt;intro hdist
    exact (ball hdist) (mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩)

theorem field_injective {K : Set (V d)} : Function.Injective (field K 1) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  let e := (Fintype.equivFin c.support).symm
  have bundle_eq : c = bundle (fun i => (e i).val) (fun i => c (e i).val) := by
    unfold bundle
    rw [e.sum_comp (fun i : c.support => Finsupp.single i.val (c i.val)),←Finset.attach_eq_univ,
      c.support.sum_attach (fun i => Finsupp.single i (c i))]
    exact (Finsupp.sum_single c).symm
  have pinj : Function.Injective (fun i => ((e i).val:K).val) := fun i j eq =>
    e.injective (Subtype.ext (Subtype.ext eq))
  ext x
  by_cases hx : x∈c.support
  · let i := e.symm (⟨x,hx⟩ : c.support)
    obtain ⟨v,test⟩ := isolate_site _ pinj i
    have h := congrArg (fun w : H d=>inner ℝ v w) hc
    rw [bundle_eq,field_bundle] at h
    simp only [inner_sum,real_inner_smul_right,one_smul,test,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_univ,ite_true,inner_zero_right] at h
    simpa [i] using h
  · exact Finsupp.notMem_support_iff.mp hx

theorem strictly_negative {K : Set (V d)} {c : Atom K} (hc : c≠0) (mc : mass K c=0) :
    distanceForm K c c<0 := by
  have h := infinitesimal_coercive c mc
  have ne : field K 1 c≠0 := by simpa only [←LinearMap.map_zero (field K 1)] using field_injective.ne hc
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]

end MicroscopicWeight
