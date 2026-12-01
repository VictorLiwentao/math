module
public import SolvedProblems.MicroscopicFiniteSeparation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
noncomputable section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Real Matrix
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def realKernel (p : ι→V d) (t : ℝ) : Matrix ι ι ℝ := .of fun i j=>exp (-(t*dist (p i) (p j)))
def distances (p : ι→V d) : Matrix ι ι ℝ := .of fun i j=>dist (p i) (p j)
def realSystem (p : ι→V d) (o : ι) (t : ℝ) : Matrix ι ι ℝ := .of fun i j=>
  if i=o then realKernel p t o j else if t=0 then distances p o j-distances p i j else
    (realKernel p t i j-realKernel p t o j)/t
def sites (p : ι→V d) (i : ι) : Set.range p := ⟨p i,⟨i,rfl⟩⟩
theorem bundle_at (p : ι→V d) (hp : Function.Injective p) (a : ι→ℝ) (i : ι) :
    bundle (sites p) a (sites p i)=a i := by
  have inj : Function.Injective (sites p) := fun j k eq=>hp (congrArg Subtype.val eq)
  simp [bundle,Finsupp.finsetSum_apply,Finsupp.single_apply,inj.eq_iff]

theorem zero_system_kernel {p : ι→V d} (hp : Function.Injective p) (o : ι)
    (x : ι→ℝ) (hx : realSystem p o 0 *ᵥ x=0) : x=0 := by
  have row (i : ι) := congrFun hx i
  have m : (∑ j,x j)=0 := by simpa [realSystem,realKernel,Matrix.mulVec,dotProduct] using row o
  let b := (distances p *ᵥ x) o
  have constant (i : ι) : (distances p *ᵥ x) i=b := by
    by_cases eq : i=o
    · subst i;rfl
    · have e := row i
      simp only [realSystem,Matrix.mulVec,dotProduct,Matrix.of_apply,if_neg eq,ite_true,ite_false,Pi.zero_apply,
        sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at e
      exact e.symm
  let c := bundle (sites p) x
  have z : mass _ c=0 := (mass_bundle _ _).trans m
  have dc : distanceForm _ c c=0 := by
    rw [distanceForm,form_bundle]
    change (∑ i,∑ j,x i*x j*dist (p i) (p j))=0
    calc
      _ = ∑ i,x i*(distances p *ᵥ x) i := by
        simp only [distances,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intros;ring
      _ = 0 := by simp_rw [constant,←Finset.sum_mul,m,zero_mul]
  have cz : c=0 := by
    by_contra! ne
    exact (strictly_negative ne z).ne dc
  funext i
  have e := congrArg (fun v : Atom (Set.range p)=>v (sites p i)) cz
  simpa [c,bundle_at p hp] using e

theorem positive_kernel {p : ι→V d} (hp : Function.Injective p) {t : ℝ} (ht : 0<t)
    (x : ι→ℝ) (hx : realKernel p t *ᵥ x=0) : x=0 := by
  let F := ∑ i,x i • feature (t • p i)
  have e : ‖F‖^2= x ⬝ᵥ (realKernel p t *ᵥ x) := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [F,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,feature_inner,
      dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,realKernel,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have z : F=0 := by rw [hx,dotProduct_zero] at e;exact norm_eq_zero.mp (by nlinarith [norm_nonneg F])
  have inj : Function.Injective (fun i=>t • p i) := fun i j eq=>hp ((smul_right_injective _ ht.ne') eq)
  funext i
  obtain ⟨v,test⟩ := isolate_site _ inj i
  have h := congrArg (fun w : H d=>inner ℝ v w) z
  simpa only [F,inner_sum,real_inner_smul_right,test,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,inner_zero_right,Pi.zero_apply] using h

theorem positive_system_rows (p : ι→V d) (o : ι) {t : ℝ} (ht : 0<t) (x : ι→ℝ) (c : ℝ) :
    realSystem p o t *ᵥ x = Pi.single o c ↔ realKernel p t *ᵥ x=fun _=>c := by
  have base : (realSystem p o t *ᵥ x) o=(realKernel p t *ᵥ x) o := by
    simp [realSystem,Matrix.mulVec,dotProduct]
  have row (i : ι) (hi : i≠o) : (realSystem p o t *ᵥ x) i=
      ((realKernel p t *ᵥ x) i-(realKernel p t *ᵥ x) o)/t := by
    change (∑ j,realSystem p o t i j*x j)=(_-_)/t
    simp only [realSystem,Matrix.of_apply,if_neg hi,if_neg ht.ne',ite_false,div_mul_eq_mul_div,
      ←Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
    rfl
  constructor
  · intro H; funext i
    have h0 : (realKernel p t *ᵥ x) o=c := by simpa only [base,Pi.single_eq_same] using congrFun H o
    by_cases eq : i=o
    · simpa [eq] using h0
    · have h := congrFun H i
      rw [row i eq,Pi.single_eq_of_ne eq,div_eq_zero_iff] at h
      exact (sub_eq_zero.mp (h.resolve_right ht.ne')).trans h0
  · intro H;funext i
    by_cases eq : i=o
    · subst i;rw [base,Pi.single_eq_same];exact congrFun H o
    · rw [row i eq,Pi.single_eq_of_ne eq,H,sub_self,zero_div]

theorem system_det_nonzero {p : ι→V d} (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0≤t) :
    (realSystem p o t).det≠0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).1
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro x y h
  have z : realSystem p o t *ᵥ (x-y)=0 := by rw [Matrix.mulVec_sub,h,sub_self]
  apply sub_eq_zero.mp
  rcases ht.eq_or_lt with eq|pos
  · subst t;exact zero_system_kernel hp o _ z
  · apply positive_kernel hp pos
    apply (positive_system_rows p o pos (x-y) 0).1
    simpa using z
end EuclideanMeromorphic
