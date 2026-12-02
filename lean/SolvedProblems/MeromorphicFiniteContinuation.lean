module
public import SolvedProblems.MeromorphicFiniteSystem
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
@[expose] public section
noncomputable section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def entry (p : ι→V d) (i j : ι) (z : ℂ) : ℂ := exp (-(z*(dist (p i) (p j):ℝ)))
def system (p : ι→V d) (o : ι) (z : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j=>
  if i=o then entry p o j z else dslope (fun u=>entry p i j u-entry p o j u) 0 z
def weights (p : ι→V d) (o : ι) (z : ℂ) (i : ι) : ℂ :=
  (system p o z).cramer (Pi.single o 1) i/(system p o z).det
def massFunction (p : ι→V d) (o : ι) (z : ℂ) := ∑ i,weights p o z i
def weightingFunction (p : ι→V d) (o : ι) (z : ℂ) : H d := ∑ i,weights p o z i • feature (p i)
def realWeights (p : ι→V d) (o : ι) (t : ℝ) (i : ι) : ℝ :=
  (realSystem p o t).cramer (Pi.single o 1) i/(realSystem p o t).det

theorem entry_differentiable (p : ι→V d) (i j : ι) : Differentiable ℂ (entry p i j) := by
  unfold entry;fun_prop
theorem system_analytic (p : ι→V d) (o i j : ι) (z : ℂ) :
    AnalyticAt ℂ (fun u=>system p o u i j) z := by
  by_cases eq : i=o
  · subst i;simp only [system,Matrix.of_apply,if_pos rfl]
    exact (entry_differentiable p _ _).analyticAt _
  · simp only [system,Matrix.of_apply,if_neg eq]
    have h := (Complex.differentiableOn_dslope (s:=Set.univ) (c:=(0:ℂ)) univ_mem).2
      ((entry_differentiable p i j).sub (entry_differentiable p o j)).differentiableOn
    exact (differentiableOn_univ.mp h).analyticAt _
theorem det_analytic (A : ℂ→Matrix ι ι ℂ) {z : ℂ}
    (h : ∀ i j,AnalyticAt ℂ (fun u=>A u i j) z) :
    AnalyticAt ℂ (fun u=>(A u).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _=>h _ _))
theorem numerator_analytic (p : ι→V d) (o i : ι) (z : ℂ) :
    AnalyticAt ℂ (fun u=>(system p o u).cramer (Pi.single o 1) i) z := by
  simp only [Matrix.cramer_apply]
  apply det_analytic; intro j k
  by_cases eq : k=i
  · subst k;simp [Matrix.updateCol_self];fun_prop
  · simpa only [Matrix.updateCol_ne eq] using system_analytic p o j k z

theorem real_system_eq (p : ι→V d) (o : ι) (t : ℝ) :
    system p o t = (realSystem p o t).map Complex.ofRealHom := by
  ext i j
  by_cases eq : i=o
  · subst i;simp [system,realSystem,entry,realKernel,Complex.ofReal_exp]
  · simp only [system,realSystem,Matrix.map_apply,Matrix.of_apply,if_neg eq,Complex.ofRealHom_eq_coe]
    by_cases z : t=0
    · subst t
      have D (i j : ι) : HasDerivAt (entry p i j) (-(dist (p i) (p j):ℂ)) 0 := by
        unfold entry
        simpa using (((hasDerivAt_id (0:ℂ)).mul_const ((dist (p i) (p j):ℝ):ℂ)).neg).cexp
      rw [Complex.ofReal_zero,dslope_same,if_pos rfl]
      change deriv (entry p i j - entry p o j) 0 = ↑(dist (p o) (p j)-dist (p i) (p j))
      rw [((D i j).sub (D o j)).deriv]; push_cast; ring
    · rw [dslope_of_ne _ (by exact_mod_cast z),slope_def_module]
      simp [z,entry,realKernel,Complex.ofReal_exp,div_eq_inv_mul]
theorem real_det_eq (p : ι→V d) (o : ι) (t : ℝ) :
    (system p o t).det=((realSystem p o t).det:ℂ) := by
  rw [real_system_eq]
  exact (Complex.ofRealHom.map_det _).symm
theorem real_weights_eq (p : ι→V d) (o : ι) (t : ℝ) (i : ι) :
    weights p o t i=((realWeights p o t i):ℂ) := by
  rw [weights,realWeights,Complex.ofReal_div,real_det_eq,Matrix.cramer_apply,Matrix.cramer_apply,
    real_system_eq]
  congr 1
  rw [show (((realSystem p o t).updateCol i (Pi.single o 1)).det:ℂ)=
    ((((realSystem p o t).updateCol i (Pi.single o 1)).map Complex.ofRealHom).det) from
      Complex.ofRealHom.map_det _]
  congr 1;ext j k
  by_cases eq : k=i
  · subst k;simp [Matrix.updateCol_self,Pi.single_apply]
  · simp [Matrix.updateCol_ne eq]

theorem continuation (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    Meromorphic (massFunction p o) ∧ Meromorphic (weightingFunction p o) ∧
      AnalyticAt ℂ (massFunction p o) 0 ∧ AnalyticAt ℂ (weightingFunction p o) 0 := by
  have mh (i : ι) (z : ℂ) : MeromorphicAt (fun u=>weights p o u i) z :=
    (numerator_analytic p o i z).meromorphicAt.div (det_analytic _ (fun j k=>system_analytic p o j k z)).meromorphicAt
  have ne : (system p o 0).det≠0 := by
    have hz := real_det_eq p o 0
    rw [Complex.ofReal_zero] at hz
    rw [hz];exact_mod_cast system_det_nonzero hp o (le_refl (0:ℝ))
  have ah (i : ι) : AnalyticAt ℂ (fun u=>weights p o u i) 0 :=
    (numerator_analytic p o i 0).div (det_analytic _ (fun j k=>system_analytic p o j k 0)) ne
  refine ⟨fun z=>?_,fun z=>?_,?_,?_⟩
  · exact MeromorphicAt.fun_sum (fun i _=>mh i z)
  · exact MeromorphicAt.fun_sum (fun i _=>(mh i z).smul analyticAt_const.meromorphicAt)
  · exact Finset.analyticAt_fun_sum _ (fun i _=>ah i)
  · exact Finset.analyticAt_fun_sum _ (fun i _=>(ah i).smul analyticAt_const)

theorem real_rows (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0≤t) :
    (realSystem p o t) *ᵥ realWeights p o t=Pi.single o 1 := by
  let A := realSystem p o t
  have ne := system_det_nonzero hp o ht
  funext i
  have e := congrFun (A.mulVec_cramer (Pi.single o (1:ℝ))) i
  change (∑ j,A i j*(A.cramer (Pi.single o 1) j/A.det))=_
  simp only [←mul_div_assoc,←Finset.sum_div]
  rw [div_eq_iff ne]
  simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm (Pi.single ..)] using e

theorem mass_zero (p : ι→V d) (hp : Function.Injective p) (o : ι) : massFunction p o 0=1 := by
  have S := congrFun (real_rows p hp o (le_refl (0:ℝ))) o
  simp [realSystem,realKernel,Matrix.mulVec,dotProduct] at S
  change (∑ i,weights p o ((0:ℝ):ℂ) i)=1
  simp only [real_weights_eq,←Complex.ofReal_sum,S,Complex.ofReal_one]

end EuclideanMeromorphic
