module

public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Polynomial

@[expose] public section
namespace SparseGeneric
noncomputable section
open MvPolynomial MeasureTheory Filter Set
abbrev Poly (T : Type) := MvPolynomial T ℝ

theorem some_nonzero {T : Type} {p : Poly T} (h : p ≠ 0) : ∃ x, eval x p ≠ 0 := by
  by_contra! hz
  exact h (MvPolynomial.funext (by simpa using hz))

/-- A nonzero real polynomial vanishes on a Lebesgue-null set. Splitting off
the first coordinate reduces this to finitely many scalar roots and Fubini. -/
theorem ae_poly_fin (n : ℕ) (p : Poly (Fin n)) (hp : p≠0) :
    ∀ᵐ x : Fin n→ℝ, eval x p≠0 := by
  classical
  induction n with
  | zero =>
    obtain ⟨y,hy⟩ := some_nonzero hp
    exact Eventually.of_forall (fun x => (Subsingleton.elim x y) ▸ hy)
  | succ n ih =>
    let Q := finSuccEquiv ℝ n p
    have qne : Q≠0 := (map_ne_zero_iff _ (finSuccEquiv ℝ n).injective).mpr hp
    have finite : {t : ℝ | Q.eval (C t)=0}.Finite :=
      (Polynomial.finite_setOfPred_isRoot qne).preimage (C_injective (Fin n) ℝ).injOn
    have hscalar : ∀ᵐ t : ℝ, Q.eval (C t)≠0 := by
      rw [ae_iff]; simpa using finite.measure_zero (volume : Measure ℝ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    rw [← mp.map_eq, e.symm.measurableEmbedding.ae_map_iff]
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hscalar] with t ht
      filter_upwards [ih _ ht] with x hx
      have eq := eval_polynomial_eval_finSuccEquiv (x:=x) p (C t)
      change eval x (Polynomial.eval (C t) ((finSuccEquiv ℝ n) p))≠0 at hx
      rw [eq,eval_C] at hx
      have insert : e.symm (t,x)=Fin.cons t x := by
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero',Fin.consEquiv]
      rw [insert]; exact hx
    · exact (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const).measurableSet.preimage e.symm.measurable

theorem ae_poly {T : Type} [Fintype T] (p : Poly T) (hp : p≠0) :
    ∀ᵐ x : T→ℝ, eval x p≠0 := by
  classical
  let e := Fintype.equivFin T
  let q := rename e p
  have hq : q≠0 := (map_ne_zero_iff _ (rename_injective (R:=ℝ) e e.injective)).mpr hp
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have m := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have all := m.quasiMeasurePreserving.ae (ae_poly_fin _ q hq)
  filter_upwards [all] with x hx
  change eval (E x) (rename e p)≠0 at hx
  rw [eval_rename] at hx
  have back : E x ∘ e=x := by
    funext t
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) e x t
  rwa [back] at hx

end
end SparseGeneric

noncomputable section
namespace RecycledSimplex
open MeasureTheory Matrix

abbrev Point := Fin 3 → ℝ
abbrev Sample (n : ℕ) := Fin n × Fin 3 → ℝ

/-- Barycentric membership in the closed sample triangle with vertices a, b, c. -/
def triangle (a b c : Point) : Set Point :=
  {y | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧
    ∀ k, y k = a k + s * (b k-a k) + t * (c k-a k)}

def point {n : ℕ} (x : Sample n) (i : Fin n) : Point := fun k => x (i,k)

/-- Nagy's four (one-based) groups are 123, 145, 267 and 347. -/
def groups : Fin 4 → Fin 3 → Fin 7 := ![![0,1,2], ![0,3,4], ![1,5,6], ![2,3,6]]

def normal {R : Type*} [CommRing R] (a b c : Fin 3 → R) : Fin 4 → R :=
  let u := b-a
  let v := c-a
  let r := u 1*v 2-u 2*v 1
  let s := u 2*v 0-u 0*v 2
  let t := u 0*v 1-u 1*v 0
  ![r,s,t,-(r*a 0+s*a 1+t*a 2)]

private def normals {R : Type*} [CommRing R] (x : Fin 7 × Fin 3 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i => normal (fun k => x (groups i 0,k)) (fun k => x (groups i 1,k))
    (fun k => x (groups i 2,k))

private lemma normal_zero (a b c y : Point) (h : y ∈ triangle a b c) :
    normal a b c ⬝ᵥ ![y 0,y 1,y 2,1] = 0 := by
  obtain ⟨s,t,_,_,_,hy⟩ := h
  simp [normal, dotProduct, Fin.sum_univ_succ,hy,Matrix.cons_val_succ]
  ring

private def witness : Sample 7 := fun (i,k) =>
  (![![0,0,0], ![6,0,0], ![0,6,0], ![2,2,1], ![2,2,-1], ![1,2,1], ![1,2,-1]]
    : Fin 7 → Point) i k

private lemma witness_det : (normals witness).det ≠ 0 := by
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_succ,
    Matrix.submatrix, normals, normal, groups, witness, Fin.succAbove, Fin.predAbove,
    Fin.insertNth, Fin.castPred, Matrix.cons_val_succ, Fin.succ]

private lemma eval_det (x : Sample 7) :
    MvPolynomial.eval x (normals (fun i => MvPolynomial.X i : _ → MvPolynomial _ ℝ)).det =
      (normals x).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases j <;> simp [normals, normal]

/-- Under any jointly Lebesgue-absolutely-continuous law the four proposed
sample triangles almost surely have empty common intersection. -/
theorem seven_point_empty (μ : Measure (Sample 7)) (ac : μ ≪ volume) :
    ∀ᵐ x ∂μ, ¬ ∃ y : Point, ∀ i : Fin 4,
      y ∈ triangle (point x (groups i 0)) (point x (groups i 1)) (point x (groups i 2)) := by
  let p := (normals (fun i => MvPolynomial.X i : _ → MvPolynomial _ ℝ)).det
  have nz : p ≠ 0 := by
    intro hz
    apply witness_det
    rw [← eval_det]
    change MvPolynomial.eval witness p = 0
    simp [hz]
  apply ac.ae_le
  filter_upwards [SparseGeneric.ae_poly p nz] with x hx
  intro ⟨y,hy⟩
  have hn : (normals x).det ≠ 0 := by simpa only [p,eval_det] using hx
  have ker : (normals x) *ᵥ ![y 0,y 1,y 2,1] = 0 :=
    funext fun i => normal_zero _ _ _ _ (hy i)
  have last := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn ker) (3 : Fin 4)
  norm_num at last


open Filter Topology ProbabilityTheory

/-- The four index triples are abc, abd, efg and abh, respectively. -/
def retained (x : Sample 8) : Prop :=
  let p := point x
  Function.Injective p ∧ ∃ y : Point,
    (∀ i, y ≠ p i) ∧
    triangle (p 0) (p 1) (p 2) ∩ triangle (p 0) (p 1) (p 3) ∩
      triangle (p 4) (p 5) (p 6) = {y} ∧ y ∈ triangle (p 0) (p 1) (p 7)

private def columns (u v w : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i => ![u i,v i,w i]

private def basis (x : Sample 8) :=
  columns (point x 1-point x 0) (point x 2-point x 0) (point x 3-point x 0)

private def crossing (x : Sample 8) :=
  columns (point x 1-point x 0) (point x 4-point x 5) (point x 4-point x 6)

private def rhs (x : Sample 8) : Point := point x 4-point x 0

/-- The segment parameter followed by the two triangle parameters. -/
private def coeff (x : Sample 8) : Point :=
  ((crossing x).det)⁻¹ • Matrix.cramer (crossing x) (rhs x)

private def hit (x : Sample 8) : Point := fun k =>
  point x 0 k + coeff x 0 * (point x 1 k-point x 0 k)

private lemma columns_mul (u v w t : Point) (i : Fin 3) :
    (columns u v w *ᵥ t) i = u i*t 0 + v i*t 1 + w i*t 2 := by
  simp [columns,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

private lemma solve_crossing (x : Sample 8) (hx : (crossing x).det ≠ 0) :
    (crossing x) *ᵥ coeff x = rhs x := by
  rw [coeff,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hx,one_smul]

private lemma on_base (a b c : Point) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (fun k => a k + s*(b k-a k)) ∈ triangle a b c :=
  ⟨s,0,h0,le_rfl,by simpa using h1,by simp⟩

private lemma retained_of_parameters (x : Sample 8)
    (basis_ne : (basis x).det ≠ 0) (cross_ne : (crossing x).det ≠ 0)
    (s0 : 0 < coeff x 0) (s1 : coeff x 0 < 1)
    (v0 : 0 < coeff x 1) (w0 : 0 < coeff x 2) (vw : coeff x 1 + coeff x 2 < 1)
    (off : ∀ i, hit x ≠ point x i) (distinct : Function.Injective (point x)) : retained x := by
  have hsolve := solve_crossing x cross_ne
  refine ⟨distinct,hit x,off,?_,on_base _ _ _ _ s0.le s1.le⟩
  ext z
  constructor
  · rintro ⟨⟨⟨s,t,_,_,_,hc⟩,⟨u,v,_,_,_,hd⟩⟩,⟨q,r,_,_,_,hg⟩⟩
    have hk : basis x *ᵥ ![s-u,t,-v] = 0 := by
      funext k
      rw [basis,columns_mul]
      change (point x 1 k-point x 0 k)*(s-u)+(point x 2 k-point x 0 k)*t+(point x 3 k-point x 0 k)*(-v) = 0
      linarith only [hc k,hd k]
    have ht := congrFun (Matrix.eq_zero_of_mulVec_eq_zero basis_ne hk) (1 : Fin 3)
    change t = 0 at ht
    subst t
    have hcross : crossing x *ᵥ ![s,q,r] = rhs x := by
      funext k
      rw [crossing,columns_mul]
      change (point x 1 k-point x 0 k)*s+(point x 4 k-point x 5 k)*q+(point x 4 k-point x 6 k)*r = point x 4 k-point x 0 k
      linarith only [hc k,hg k]
    have hs := congrFun (Matrix.mulVec_injective_of_det_ne_zero cross_ne (hcross.trans hsolve.symm)) (0 : Fin 3)
    change s = coeff x 0 at hs
    subst s
    apply Set.mem_singleton_iff.mpr
    funext k
    simpa [hit] using hc k
  · rintro rfl
    refine ⟨⟨on_base _ _ _ _ s0.le s1.le,on_base _ _ _ _ s0.le s1.le⟩,coeff x 1,coeff x 2,
      v0.le,w0.le,vw.le,?_⟩
    intro k
    have h := congrFun hsolve k
    rw [crossing,columns_mul] at h
    simp only [Pi.sub_apply,rhs,hit] at h ⊢
    linarith

private def model : Sample 8 := fun (i,k) =>
  (![![-2,0,0], ![2,0,0], ![0,2,0], ![0,0,2], ![0,-1,-1], ![0,2,-1], ![0,-1,2], ![2,2,2]]
    : Fin 8 → Point) i k

private lemma cont_basis : Continuous basis := by
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [basis,columns,point] <;> fun_prop

private lemma cont_cross : Continuous crossing := by
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [crossing,columns,point] <;> fun_prop

private lemma model_values :
    (basis model).det ≠ 0 ∧ (crossing model).det ≠ 0 ∧
    coeff model 0 = 1/2 ∧ coeff model 1 = 1/3 ∧ coeff model 2 = 1/3 := by
  norm_num [basis,crossing,coeff,Matrix.cramer_apply,Matrix.updateCol,Function.update,
    Matrix.det_fin_three,columns,model,point,rhs]

private lemma coeff_cont (j : Fin 3) : ContinuousAt (fun x => coeff x j) model := by
  have cb : Continuous rhs := by unfold rhs point; fun_prop
  have h := (cont_cross.matrix_cramer cb).continuousAt (x:=model)
  exact (cont_cross.matrix_det.continuousAt.inv₀ model_values.2.1).mul
    ((continuous_apply j).continuousAt.comp h)

private lemma hit_cont : ContinuousAt hit model := by
  apply continuousAt_pi.mpr
  intro k
  unfold hit point
  exact (continuous_apply _).continuousAt.add ((coeff_cont 0).mul
    ((continuous_apply _).continuousAt.sub (continuous_apply _).continuousAt))

private lemma retained_nhds : ∀ᶠ x in 𝓝 model, retained x := by
  obtain ⟨bn,cn,c0,c1,c2⟩ := model_values
  have hi (i : Fin 8) : hit model ≠ point model i := by
    intro he
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hz := congrFun he 2
    fin_cases i <;> solve | norm_num [hit,c0,point,model] at hx | norm_num [hit,c0,point,model] at hy | norm_num [hit,c0,point,model] at hz
  have hinj : Function.Injective (point model) := by
    intro i j h
    have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    fin_cases i <;> fin_cases j <;> solve | rfl | norm_num [point,model] at hx | norm_num [point,model] at hy | norm_num [point,model] at hz
  have pc (i : Fin 8) : Continuous (fun x : Sample 8 => point x i) := by unfold point; fun_prop
  have alloff : ∀ᶠ x in 𝓝 model, ∀ i, hit x ≠ point x i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hit_cont.ne_iff_eventually_ne (pc i).continuousAt).mp (hi i)
  have allinj : ∀ᶠ x in 𝓝 model, Function.Injective (point x) := by
    have hpair : ∀ i j : Fin 8, ∀ᶠ x in 𝓝 model, i ≠ j → point x i ≠ point x j := by
      intro i j
      by_cases h : i = j
      · exact .of_forall fun _ hij => (hij h).elim
      · exact ((((pc i).continuousAt.ne_iff_eventually_ne (pc j).continuousAt).mp (hinj.ne h))).mono fun _ e _ => e
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)] with x hx
    exact fun i j hij => by_contra fun ne => hx i j ne hij
  filter_upwards [cont_basis.matrix_det.continuousAt.eventually_ne bn,
    cont_cross.matrix_det.continuousAt.eventually_ne cn,
    continuousAt_const.eventually_lt (coeff_cont 0) (by linarith only [c0] : (0:ℝ) < coeff model 0),
    (coeff_cont 0).eventually_lt continuousAt_const (by linarith only [c0] : coeff model 0 < (1:ℝ)),
    continuousAt_const.eventually_lt (coeff_cont 1) (by linarith only [c1] : (0:ℝ) < coeff model 1),
    continuousAt_const.eventually_lt (coeff_cont 2) (by linarith only [c2] : (0:ℝ) < coeff model 2),
    ((coeff_cont 1).add (coeff_cont 2)).eventually_lt continuousAt_const (by linarith only [c1,c2] : coeff model 1+coeff model 2 < (1:ℝ)),
    alloff,allinj] with x hb hc h0 h1 hv hw hvw hoff hinject
  exact retained_of_parameters x hb hc h0 h1 hv hw hvw hoff hinject

/-- Indices for the positive-probability construction, in order. -/
def retainedGroups : Fin 4 → Fin 3 → Fin 8 := ![![0,1,2],![0,1,3],![4,5,6],![0,1,7]]

def sampleTriangle (x : Sample 8) (i : Fin 4) : Set Point :=
  let p := fun j => point x (retainedGroups i j)
  triangle (p 0) (p 1) (p 2)

/-- Nonvanishing of a component of the cross product of the two triangle edges. -/
def nondegenerate (x : Sample 8) (i : Fin 4) : Prop :=
  let p := fun j => point x (retainedGroups i j)
  ∃ k : Fin 3, normal (p 0) (p 1) (p 2) k.castSucc ≠ 0

private def testVertex (x : Sample 8) (i j : Fin 4) (l : Fin 3) : ℝ :=
  let p := fun k => point x (retainedGroups i k)
  let a := point x (retainedGroups j l)
  normal (p 0) (p 1) (p 2) ⬝ᵥ ![a 0,a 1,a 2,1]

private lemma vertex_mem (x : Sample 8) (j : Fin 4) (l : Fin 3) :
    point x (retainedGroups j l) ∈ sampleTriangle x j := by
  fin_cases l
  · exact ⟨0,0,le_rfl,le_rfl,by norm_num,by simp⟩
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simp⟩
  · exact ⟨0,1,le_rfl,by norm_num,by norm_num,by simp⟩

private lemma separated_nhds :
    ∀ᶠ x in 𝓝 model, (∀ i, nondegenerate x i) ∧ Function.Injective (sampleTriangle x) := by
  have nondeg (i : Fin 4) : nondegenerate model i := by
    fin_cases i <;> unfold nondegenerate <;>
      solve | (use 0; norm_num [retainedGroups,model,point,normal])
            | (use 1; norm_num [retainedGroups,model,point,normal])
            | (use 2; norm_num [retainedGroups,model,point,normal])
  have nd : ∀ᶠ x in 𝓝 model, ∀ i, nondegenerate x i := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨k,hk⟩ := nondeg i
    let f (x : Sample 8) := normal (point x (retainedGroups i 0)) (point x (retainedGroups i 1))
        (point x (retainedGroups i 2)) k.castSucc
    have cf : Continuous f := by fin_cases k <;> simp [f,normal,point] <;> fun_prop
    exact (cf.continuousAt.eventually_ne hk).mono fun _ h => ⟨k,h⟩
  have apart (i j : Fin 4) (ij : i ≠ j) : ∃ l, testVertex model i j l ≠ 0 := by
    fin_cases i <;> fin_cases j <;>
      solve | exact (ij rfl).elim
            | (use 0; norm_num [testVertex,normal,point,model,retainedGroups,dotProduct,Fin.sum_univ_succ])
            | (use 1; norm_num [testVertex,normal,point,model,retainedGroups,dotProduct,Fin.sum_univ_succ])
            | (use 2; norm_num [testVertex,normal,point,model,retainedGroups,dotProduct,Fin.sum_univ_succ])
  have ap (i j : Fin 4) : ∀ᶠ x in 𝓝 model, i ≠ j → sampleTriangle x i ≠ sampleTriangle x j := by
    by_cases ij : i = j
    · exact .of_forall fun _ h => (h ij).elim
    obtain ⟨l,hl⟩ := apart i j ij
    have cont : Continuous (fun x => testVertex x i j l) := by
      simp [testVertex,normal,point,dotProduct,Fin.sum_univ_succ]; fun_prop
    filter_upwards [cont.continuousAt.eventually_ne hl] with x hx
    intro _ eq
    have hm := vertex_mem x j l
    rw [← eq] at hm
    exact hx (normal_zero _ _ _ _ hm)
  filter_upwards [nd, Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (ap i)] with x hnd hx
  exact ⟨hnd,fun i j eq => by_contra fun hij => hx i j hij eq⟩

/-- Eight independent three-dimensional standard Gaussian observations have
positive probability of a singleton off-sample intersection retained by a fourth triangle. -/
theorem gaussian_retention :
    0 < (Measure.pi fun _ : Fin 8 × Fin 3 => gaussianReal 0 1) (interior {x | retained x ∧ (∀ i, nondegenerate x i) ∧ Function.Injective (sampleTriangle x)}) := by
  let _ : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact isOpen_interior.measure_pos _ ⟨model, mem_interior_iff_mem_nhds.mpr (retained_nhds.and separated_nhds)⟩

end RecycledSimplex
