module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section

section
namespace SampleTransversality
open Finset

/-- A relation space stable under diagonal coordinate multipliers whose joint eigenvalues are
distinct contains each individual coordinate of each relation. -/
theorem isolate_component {I J E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
    (w : I→J→ℝ) (separates : Function.Injective w) (W : Submodule ℝ (I→E))
    (stable : ∀v∈W,∀j,(fun i => w i j • v i)∈W) {v : I→E} (hv : v∈W) (i : I) :
    Pi.single i (v i)∈W := by
  classical
  have mask (s : Finset I) : ∃g∈W,g i=v i ∧ ∀k∈s,k≠i → g k=0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,hv,rfl,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨g,hg,hi,other⟩ := ih
      by_cases eq : k=i
      · subst k
        exact ⟨g,hg,hi,fun t ht hti => other t ((mem_insert.mp ht).resolve_left hti) hti⟩
      obtain ⟨j,diff⟩ : ∃j,w i j ≠ w k j := by
        by_contra! no
        exact eq (separates (funext no)).symm
      let d := w i j - w k j
      have dn : d ≠ 0 := sub_ne_zero.mpr diff
      let f := d⁻¹ • ((fun t => w t j • g t) - w k j • g)
      have hf : f∈W := W.smul_mem _ (W.sub_mem (stable g hg j) (W.smul_mem _ hg))
      have val (t : I) : f t=(d⁻¹*(w t j-w k j)) • g t := by
        change d⁻¹ • (w t j • g t - w k j • g t) = _
        rw [←sub_smul,smul_smul]
      refine ⟨f,hf,by rw [val,show w i j-w k j=d from rfl,inv_mul_cancel₀ dn,one_smul,hi],?_⟩
      intro t ht hti
      rcases mem_insert.mp ht with rfl | ht
      · simp [val]
      · simp [val,other t ht hti]
  obtain ⟨g,hg,hi,ho⟩ := mask univ
  have ge : g=Pi.single i (v i) := by
    funext t
    by_cases eq : t=i
    · subst t; simpa using hi
    · simp [Pi.single_eq_of_ne eq,ho t (mem_univ _) eq]
  exact ge ▸ hg
end SampleTransversality
end

section
namespace SampleTransversality
open Finset
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

def evaluation (u x : D→ℝ) := ∑r,u r*x r

/-- Normal covectors of each face annihilate differences between its vertices and a shared point. -/
def faceNormals (x : J→D→ℝ) (y : D→ℝ) (A : Set J) : Submodule ℝ (D→ℝ) where
  carrier := {u | ∀j∈A,evaluation u (x j-y)=0}
  zero_mem' := by simp [evaluation]
  add_mem' := by
    intro u v hu hv j hj
    change ∑r,(u r+v r)*(x j r-y r)=0
    simp only [add_mul,sum_add_distrib]
    change evaluation u (x j-y) + evaluation v (x j-y)=0; rw [hu j hj,hv j hj,add_zero]
  smul_mem' := by
    intro c u hu j hj
    change ∑r,(c*u r)*(x j r-y r)=0
    simp only [mul_assoc,←mul_sum]
    exact mul_eq_zero_of_right _ (hu j hj)

def normalRelations (x : J→D→ℝ) (y : D→ℝ) (A : I→Set J) : Submodule ℝ (I→D→ℝ) where
  carrier := {u | (∀i,u i∈faceNormals x y (A i)) ∧ ∀r,∑i,u i r=0}
  zero_mem' := ⟨fun i => (faceNormals x y (A i)).zero_mem,by simp⟩
  add_mem' := by
    rintro u v ⟨un,us⟩ ⟨vn,vs'⟩
    exact ⟨fun i => (faceNormals x y (A i)).add_mem (un i) (vn i),fun r => by
      change ∑i,(u i r+v i r)=0; rw [sum_add_distrib,us,vs',add_zero]⟩
  smul_mem' := by
    rintro c u ⟨un,us⟩
    exact ⟨fun i => (faceNormals x y (A i)).smul_mem c (un i),fun r => by
      change ∑i,c*u i r=0; rw [←mul_sum,us,mul_zero]⟩

/-- The differentiated incidence equations imply invariance of the normal-relation space under
each diagonal multiplier of barycentric coefficients. -/
theorem diagonal_stability [DecidableEq J] [DecidableEq D] (x : J→D→ℝ) (y : D→ℝ) (A : I→Set J)
    (w : I→J→ℝ) (supp : ∀i j,j∉A i → w i j=0) (total : ∀i,∑j,w i j=1)
    (point : ∀i r,∑j,w i j*x j r=y r) (derivations : ∀p:J×D,∃δ : Derivation ℚ ℝ ℝ,∀s : J×D,δ (x s.1 s.2)=if p=s then 1 else 0) :
    ∀u∈normalRelations x y A,∀j,(fun i => w i j • u i)∈normalRelations x y A := by
  classical
  rintro u ⟨un,us⟩ j
  refine ⟨fun i => (faceNormals x y (A i)).smul_mem _ (un i),fun r => ?_⟩
  obtain ⟨δ,dcoord⟩ := derivations (j,r)
  have dsum (i : I) : ∑l,δ (w i l)=0 := by rw [←map_sum,total,Derivation.map_one_eq_zero]
  have dpoint (i : I) (k : D) : δ (y k)=(∑l,δ (w i l)*(x l k-y k))+
      w i j*(if r=k then 1 else 0) := by
    have H := congrArg δ (point i k)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib] at H
    have part : ∑l,w i l*δ (x l k) = w i j*(if r=k then 1 else 0) := by
      rw [sum_eq_single j]
      · rw [dcoord (j,k)]; simp
      · intro l _ lj
        rw [dcoord (l,k),if_neg (fun eq => lj (congrArg Prod.fst eq).symm),mul_zero]
      · simp
    rw [part] at H
    simp only [mul_sub,sum_sub_distrib,←sum_mul,dsum,zero_mul,sub_zero]
    rw [H.symm,add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have weighted (i : I) : ∑k,u i k*δ (y k)=w i j*u i r := by
    simp_rw [dpoint i,mul_add]
    rw [sum_add_distrib]
    have vanish : ∑k,u i k*(∑l,δ (w i l)*(x l k-y k))=0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro l _
      calc
        _ = δ (w i l)*evaluation (u i) (x l-y) := by unfold evaluation; rw [mul_sum]; apply sum_congr rfl; intro k _; change _=δ (w i l)*(u i k*(x l k-y k)); ring
        _ = 0 := by
          by_cases mem : l∈A i
          · rw [un i l mem,mul_zero]
          · rw [supp i l mem,map_zero,zero_mul]
    rw [vanish,zero_add,sum_eq_single r]
    · simp [mul_comm]
    · intro k _ kr; simp [Ne.symm kr]
    · simp
  change ∑i,w i j*u i r=0
  simp_rw [←weighted]
  rw [sum_comm]
  simp only [←sum_mul,us,zero_mul,sum_const_zero]

/-- With independent coordinate derivations, the normal spaces of any collection of distinct sample
faces sharing a point with strictly positive barycentric coordinates form a direct sum. -/
theorem independent_face_normals [DecidableEq I] [DecidableEq J] [DecidableEq D]
    (x : J→D→ℝ) (y : D→ℝ) (A : I→Set J) (distinct : Function.Injective A)
    (w : I→J→ℝ) (positive : ∀i j,j∈A i ↔ 0<w i j) (supp : ∀i j,j∉A i → w i j=0)
    (total : ∀i,∑j,w i j=1) (point : ∀i r,∑j,w i j*x j r=y r)
    (derivations : ∀p:J×D,∃δ : Derivation ℚ ℝ ℝ,∀s : J×D,δ (x s.1 s.2)=if p=s then 1 else 0) :
    ∀u : I→D→ℝ,(∀i,u i∈faceNormals x y (A i)) → (∀r,∑i,u i r=0) → ∀i,u i=0 := by
  classical
  intro u normals zero i
  have sep : Function.Injective w := by
    intro i k eq
    apply distinct; ext j; rw [positive,positive,eq]
  have rel : u∈normalRelations x y A := ⟨normals,zero⟩
  obtain ⟨_,sumzero⟩ := isolate_component w sep _ (diagonal_stability x y A w supp total point derivations) rel i
  funext r
  have H := sumzero r
  rw [sum_eq_single i] at H
  · simpa using H
  · intro k _ ne; simp [Pi.single_eq_of_ne ne]
  · simp
end SampleTransversality
end

section
namespace SampleTransversality
open Finset Module Submodule
variable {𝕜 I V : Type*} [Field 𝕜] [Fintype I] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

def componentSum (U : I→Submodule 𝕜 V) : (∀i,U i)→ₗ[𝕜]V :=
  ∑i,(U i).subtype.comp (LinearMap.proj i)

theorem componentSum_apply (U : I→Submodule 𝕜 V) (v : ∀i,U i) :
    componentSum U v=∑i,(v i:V) := by simp [componentSum,LinearMap.sum_apply]

theorem componentSum_range (U : I→Submodule 𝕜 V) : LinearMap.range (componentSum U)=⨆i,U i := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [componentSum_apply]
    exact Submodule.sum_mem _ fun i _ => le_iSup U i (v i).property
  · apply iSup_le
    intro i v hv
    refine ⟨Pi.single i ⟨v,hv⟩,?_⟩
    rw [componentSum_apply,sum_eq_single i]
    · simp
    · intro j _ ne; simp [Pi.single_eq_of_ne ne]
    · simp

set_option backward.isDefEq.respectTransparency false in
/-- The dimension identity for the common tangent space whenever the normal spaces meet
the transversality criterion. -/
theorem tangent_dimension (L : I→Submodule 𝕜 V)
    (ind : ∀f : ∀i,(L i).dualAnnihilator,(∑i,(f i:Module.Dual 𝕜 V))=0 → ∀i,f i=0) :
    finrank 𝕜 (⨅i,L i : Submodule 𝕜 V) + (∑i,finrank 𝕜 (L i).dualAnnihilator)=finrank 𝕜 V := by
  let U := fun i => (L i).dualAnnihilator
  have inj : Function.Injective (componentSum U) := by
    intro f g eq
    have h : (∑i,((f i:Module.Dual 𝕜 V)-(g i:Module.Dual 𝕜 V)))=0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (by simpa only [componentSum_apply] using eq)
    have zero := ind (f-g) h
    funext i
    exact sub_eq_zero.mp (zero i)
  have h := LinearMap.finrank_range_of_inj inj
  rw [componentSum_range] at h
  letI : ∀i,Module.Free 𝕜 (U i) := fun i => Module.Free.of_basis (Basis.ofVectorSpace 𝕜 (U i))
  have prod : finrank 𝕜 (∀i,U i) = ∑i,finrank 𝕜 (U i) := Module.finrank_pi_fintype 𝕜
  rw [prod] at h
  have dims := Subspace.finrank_add_finrank_dualAnnihilator_eq (⨅i,L i)
  rw [Subspace.dualAnnihilator_iInf_eq,h] at dims
  exact dims
end SampleTransversality
end

section
namespace SampleTransversality
open Finset MvPolynomial Function Module
/-- Every list of at most d distinct observed vertices is affinely independent at a
configuration with algebraically independent real coordinates. -/
theorem linearly_independent_vertices {J D : Type*} [Fintype D] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun p : J×D => x p.1 p.2)) (A : Finset J)
    (size : A.card≤Fintype.card D) :
    LinearIndependent ℝ (fun i : A => x i.val) := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ D) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let P : Matrix A A (MvPolynomial (J×D) ℚ) := fun i j => X (i.val,e j)
  let z : J×D→ℚ := fun t => if ∃ i : A,t=(i.val,e i) then 1 else 0
  have spec : P.map (MvPolynomial.eval z)=1 := by
    ext i j
    change MvPolynomial.eval z (X (i.val,e j))=_
    rw [eval_X]
    by_cases eq : i=j
    · subst j; simp [z,Matrix.one_apply]
    · have no : ¬∃l : A,(i.val,e j)=(l.val,e l) := by
        rintro ⟨l,h⟩
        have il : i=l := Subtype.ext (congrArg Prod.fst h)
        have jl : j=l := e.injective (congrArg Prod.snd h)
        exact eq (il.trans jl.symm)
      simp [z,no,Matrix.one_apply,eq,Ne.symm eq]
  have pn : P.det≠0 := by
    intro hz
    have h := congrArg (MvPolynomial.eval z) hz
    rw [RingHom.map_det,map_zero] at h
    change (P.map (MvPolynomial.eval z)).det=0 at h
    rw [spec,Matrix.det_one] at h
    exact one_ne_zero h
  let E := MvPolynomial.aeval (R:=ℚ) (fun p : J×D => x p.1 p.2)
  have hn : E P.det ≠ 0 := fun hx => pn (ind.eq_zero_of_aeval_eq_zero _ hx)
  have he : (P.map E).det ≠ 0 := by rw [AlgHom.map_det] at hn; exact hn
  have rows := Matrix.linearIndependent_rows_of_det_ne_zero he
  let π : (D→ℝ) →ₗ[ℝ] (A→ℝ) := LinearMap.pi fun j => LinearMap.proj (e j)
  have pr : LinearIndependent ℝ (π ∘ fun i : A => x i.val) := by
    convert rows using 1
    funext i j; change x i.val (e j) = E (X (i.val,e j)); simp [E]
  exact LinearIndependent.of_comp π pr

theorem independent_vertices {J D : Type*} [Fintype D] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun p : J×D => x p.1 p.2)) (A : Finset J)
    (size : A.card≤Fintype.card D) : AffineIndependent ℝ (fun i : A => x i.val) :=
  (linearly_independent_vertices x ind A size).affineIndependent
end SampleTransversality
end

section
namespace SampleTransversality
open Set AffineSubspace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Whenever finitely many relative interiors meet, their intersection spans the whole
intersection of the individual affine hulls. -/
theorem affineSpan_common_interior (C : I→Set E) {y : E} (hy : ∀i,y∈intrinsicInterior ℝ (C i)) :
    affineSpan ℝ (⋂i,intrinsicInterior ℝ (C i)) = ⨅i,affineSpan ℝ (C i) := by
  let T := ⋂i,intrinsicInterior ℝ (C i)
  let F := ⨅i,affineSpan ℝ (C i)
  have sub : T⊆(F:Set E) := by
    intro x hx
    exact (mem_iInf_iff _ _).mpr fun i => subset_affineSpan ℝ _ (intrinsicInterior_subset (mem_iInter.mp hx i))
  have yt : y∈T := mem_iInter.mpr hy
  letI : Nonempty F := ⟨⟨y,sub yt⟩⟩
  let U := (Subtype.val : F→E) ⁻¹' T
  have op : IsOpen U := by
    change IsOpen ((Subtype.val : F→E) ⁻¹' ⋂i,intrinsicInterior ℝ (C i))
    rw [preimage_iInter]
    apply isOpen_iInter_of_finite
    intro i
    let f : F→affineSpan ℝ (C i) := fun v => ⟨v.val,iInf_le (fun k => affineSpan ℝ (C k)) i v.property⟩
    have pre : (Subtype.val : F→E) ⁻¹' intrinsicInterior ℝ (C i)=
        f ⁻¹' interior ((Subtype.val : affineSpan ℝ (C i)→E) ⁻¹' C i) := by
      ext z
      constructor
      · rintro ⟨a,ha,eq⟩
        change f z ∈ interior _
        rwa [←show a=f z from Subtype.ext eq]
      · intro hz; exact ⟨f z,hz,rfl⟩
    rw [pre]
    exact isOpen_interior.preimage (continuous_subtype_val.subtype_mk _)
  have full := op.affineSpan_eq_top (show U.Nonempty from ⟨⟨y,sub yt⟩,yt⟩)
  have image : F.subtype '' U=T := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hx; exact ⟨⟨x,sub hx⟩,hx,rfl⟩
  change affineSpan ℝ T=F
  rw [←image,←AffineSubspace.map_span,full]
  ext x
  constructor
  · rintro ⟨z,_,rfl⟩; exact z.property
  · intro hx; exact ⟨⟨x,hx⟩,by simp,rfl⟩
end SampleTransversality
end

section
namespace SampleTransversality
open Finset Set Filter
open scoped Topology
variable {J D : Type*} [Fintype J] [Fintype D]

theorem convex_weights (x : J→D→ℝ) {y : D→ℝ} (hy : y∈convexHull ℝ (range x)) :
    ∃w : J→ℝ,(∀j,0≤w j) ∧ (∑j,w j)=1 ∧ ∀r,(∑j,w j*x j r)=y r := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s,w,wp,total,point⟩ := hy
  refine ⟨fun j => if j∈s then w j else 0,fun j => by dsimp only; split <;> first | apply wp _ ‹_› | exact le_rfl,?_,?_⟩
  · simpa using total
  · intro r
    rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at point
    have h := congrFun point r
    simpa [ite_mul,Finset.sum_apply] using h

/-- A point in the actual relative interior of a finite hull has a barycentric representation
strictly positive at every listed vertex. The proof also works for affinely dependent generators. -/
theorem strictly_positive_weights [Nonempty J] (x : J→D→ℝ) {y : D→ℝ}
    (hy : y∈intrinsicInterior ℝ (convexHull ℝ (range x))) :
    ∃w : J→ℝ,(∀j,0<w j) ∧ (∑j,w j)=1 ∧ ∀r,(∑j,w j*x j r)=y r := by
  classical
  let N : ℝ := Fintype.card J
  have np : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=J))
  have uns : (∑_j : J,N⁻¹) = 1 := by simp [N,nsmul_eq_mul,mul_inv_cancel₀ (ne_of_gt np)]
  let c := ∑j,N⁻¹ • x j
  let C := convexHull ℝ (range x)
  let F := affineSpan ℝ C
  have cm : c∈C := by
    have q := affineCombination_mem_convexHull (v:=x) (s:=univ) (w:=fun _ => N⁻¹)
      (fun _ _ => (inv_pos.mpr np).le) uns
    simpa [Finset.affineCombination_eq_linear_combination _ _ _ uns,c] using q
  obtain ⟨y',oy,eqy⟩ := mem_intrinsicInterior.mp hy
  have yf : y∈F := eqy ▸ y'.property
  let path : ℝ→F := fun t => ⟨t • (y-c)+y,F.smul_vsub_vadd_mem t yf (subset_affineSpan ℝ C cm) yf⟩
  have cont : Continuous path := by
    apply Continuous.subtype_mk
    exact (continuous_id.smul continuous_const).add continuous_const
  have at0 : path 0=y' := Subtype.ext (by simp [path,eqy])
  obtain ⟨t,tp,hit⟩ := (cont.tendsto' 0 y' at0).eventually_mem (mem_interior_iff_mem_nhds.mp oy) |>.exists_gt
  obtain ⟨u,up,us,uq⟩ := convex_weights x (y:=(path t).val) hit
  have den : 0<1+t := by linarith
  let w := fun j => (u j+t*N⁻¹)/(1+t)
  refine ⟨w,fun j => div_pos (add_pos_of_nonneg_of_pos (up j) (mul_pos tp (inv_pos.mpr np))) den,?_,?_⟩
  · change (∑j,(u j+t*N⁻¹)/(1+t))=1
    simp_rw [div_eq_mul_inv]; rw [←sum_mul,sum_add_distrib,←mul_sum,uns,us,mul_one,mul_inv_cancel₀ den.ne']
  · intro r
    have cr : c r=(∑j,N⁻¹*x j r) := by simp [c,Finset.sum_apply]
    have zr : (∑j,u j*x j r)=t*(y r-c r)+y r := uq r
    have expand (j : J) : w j*x j r=(u j*x j r+t*(N⁻¹*x j r))/(1+t) := by dsimp [w]; ring
    simp_rw [expand,div_eq_mul_inv]
    rw [←sum_mul,sum_add_distrib,←mul_sum,←cr,zr,←div_eq_mul_inv,div_eq_iff den.ne']
    ring
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module AffineSubspace
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]

def vertices (x : J→D→ℝ) (A : Finset J) := range (fun j : A => x j.val)

theorem normal_iff_dual (x : J→D→ℝ) (A : Finset J) {y : D→ℝ} (hy : y∈affineSpan ℝ (vertices x A))
    (u : D→ℝ) : u∈faceNormals x y A ↔ (dotProductEquiv ℝ D u)∈(affineSpan ℝ (vertices x A)).direction.dualAnnihilator := by
  let f := dotProductEquiv ℝ D u
  let F := affineSpan ℝ (vertices x A)
  constructor
  · intro hu
    have incl : F≤AffineSubspace.mk' y (LinearMap.ker f) := by
      apply affineSpan_le.mpr
      rintro z ⟨i,rfl⟩
      exact AffineSubspace.mem_mk'.mpr (hu _ i.property)
    have dirs := AffineSubspace.direction_le incl
    rw [AffineSubspace.direction_mk'] at dirs
    exact (Submodule.mem_dualAnnihilator _).mpr fun z hz => dirs hz
  · intro hf j hj
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (vertices x A) (mem_range.mpr ⟨⟨j,hj⟩,rfl⟩)) hy)

def expanded {s : Finset J} [DecidableEq J] (f : s→ℝ) (j : J) := if h : j∈s then f ⟨j,h⟩ else 0

theorem expanded_total [DecidableEq J] (s : Finset J) (u : s→ℝ) :
    (∑j,expanded u j)=∑j,u j := by
  have inside (j:s) : expanded u j.val=u j := dif_pos j.property
  have outside (j:{j:J // j∉s}) : expanded u j.val=0 := dif_neg j.property
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j∈s)]
  simp only [inside,outside,sum_const_zero,add_zero]
  congr 2 <;> apply Subsingleton.elim

/-- At each algebraically generic configuration the intersection of the true relative interiors
has the dimension prescribed by the vertex cardinalities, for every pattern of overlaps. -/
theorem dimension_of_coordinate_derivations [DecidableEq I] [DecidableEq J] (x : J→D→ℝ)
    (derivations : ∀p:J×D,∃δ : Derivation ℚ ℝ ℝ,∀s : J×D,δ (x s.1 s.2)=if p=s then 1 else 0) (A : I→Finset J)
    (frames : ∀i,AffineIndependent ℝ (fun j : A i => x j.val))
    (diff : Function.Injective A) (nonempty : ∀i,(A i).Nonempty) (size : ∀i,(A i).card≤Fintype.card D)
    {y : D→ℝ} (hy : ∀i,y∈intrinsicInterior ℝ (convexHull ℝ (vertices x (A i)))) :
    finrank ℝ (affineSpan ℝ (⋂i,intrinsicInterior ℝ (convexHull ℝ (vertices x (A i))))).direction +
      (∑i,(Fintype.card D+1-(A i).card)) = Fintype.card D := by
  classical
  let C := fun i => convexHull ℝ (vertices x (A i))
  let F := fun i => affineSpan ℝ (vertices x (A i))
  let L := fun i => (F i).direction
  have yf (i : I) : y∈F i := convexHull_subset_affineSpan _ (intrinsicInterior_subset (hy i))
  haveI : ∀i,Nonempty (A i) := fun i => (nonempty i).to_subtype
  choose u pos total pt using fun i => strictly_positive_weights (fun j : A i => x j.val) (hy i)
  let w := fun i => expanded (u i)
  have wp (i : I) (j : J) : j∈(A i:Set J) ↔ 0<w i j := by
    by_cases h : j∈A i <;> simp [w,expanded,h,pos]
  have wz (i : I) (j : J) (h : j∉(A i:Set J)) : w i j=0 := by change j∉A i at h; exact dif_neg h
  have ws (i : I) : ∑j,w i j=1 := (expanded_total _ _).trans (total i)
  have wq (i : I) (r : D) : ∑j,w i j*x j r=y r := by
    have eq (j : J) : w i j*x j r=expanded (fun l : A i => u i l*x l.val r) j := by
      by_cases h : j∈A i <;> simp [w,expanded,h]
    simp_rw [eq]; rw [expanded_total]; exact pt i r
  have distinct : Function.Injective (fun i => (A i:Set J)) := fun _ _ h => diff (Finset.coe_injective h)
  have direct := independent_face_normals x y (fun i => (A i:Set J)) distinct w wp wz ws wq derivations
  have dual (f : ∀i,(L i).dualAnnihilator) (sum0 : (∑i,(f i:Module.Dual ℝ (D→ℝ)))=0) : ∀i,f i=0 := by
    let e := dotProductEquiv ℝ D
    let v := fun i => e.symm (f i)
    have mem (i : I) : v i∈faceNormals x y (A i) := (normal_iff_dual x (A i) (yf i) _).mpr (by
      change e (e.symm (f i))∈_; rw [e.apply_symm_apply]; exact (f i).property)
    have zs : (∑i,v i)=0 := by simpa only [map_sum,map_zero] using congrArg e.symm sum0
    have vanish := direct v mem (fun r => by simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun zs r)
    intro i
    apply Subtype.ext
    apply e.symm.injective
    simpa [v] using vanish i
  have dims := tangent_dimension L dual
  have each (i : I) : finrank ℝ (L i).dualAnnihilator=Fintype.card D+1-(A i).card := by
    have row := (frames i).finrank_vectorSpan_add_one
    have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (L i)
    rw [Module.finrank_pi] at dim
    change finrank ℝ (vectorSpan ℝ (vertices x (A i)))+1=Fintype.card (A i) at row
    rw [Fintype.card_coe] at row
    have dir : L i=vectorSpan ℝ (vertices x (A i)) := direction_affineSpan ℝ _
    rw [←dir] at row
    omega
  simp_rw [each] at dims
  rw [Module.finrank_pi] at dims
  rw [affineSpan_common_interior C hy,AffineSubspace.direction_iInf_of_mem _ y (fun i => subset_affineSpan ℝ _ (intrinsicInterior_subset (hy i)))]
  change finrank ℝ (⨅i,(affineSpan ℝ (convexHull ℝ (vertices x (A i)))).direction : Submodule ℝ (D→ℝ)) + _ = _
  have de (i:I) : (affineSpan ℝ (convexHull ℝ (vertices x (A i)))).direction=L i := congrArg AffineSubspace.direction (affineSpan_convexHull (vertices x (A i)))
  rw [iInf_congr de]; exact dims

end SampleTransversality
end

section
namespace SampleTransversality
open KaehlerDifferential
open scoped TensorProduct

/-- Extend a derivation through a formally étale algebra while retaining values in a common module. -/
theorem extend_etale (R S T M : Type*) [CommRing R] [CommRing S] [CommRing T] [AddCommGroup M]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module R M] [Module S M] [Module T M] [IsScalarTower R S M] [IsScalarTower R T M]
    [IsScalarTower S T M] [Algebra.FormallyEtale S T] (d : Derivation R S M) :
    ∃ D : Derivation R T M, ∀s, D (algebraMap S T s)=d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let l := (d.liftKaehlerDifferential.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨l.compDer (KaehlerDifferential.D R T),fun s => ?_⟩
  change (d.liftKaehlerDifferential.liftBaseChange T) (e.symm (KaehlerDifferential.D R T (algebraMap S T s)))=_
  rw [show e.symm (KaehlerDifferential.D R T (algebraMap S T s)) = 1 ⊗ₜ KaehlerDifferential.D R S s from
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R S T s]
  simp

end SampleTransversality
end

section
namespace SampleTransversality
open MvPolynomial KaehlerDifferential Set
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

/-- Algebraic independence of the observed real coordinates permits differentiating each as
a separate variable even if barycentric weights and normals are arbitrary real numbers. -/
theorem coordinate_derivation {I : Type*} [DecidableEq I] {x : I→ℝ} (ind : AlgebraicIndependent ℚ x) (i : I) :
    ∃D : Derivation ℚ ℝ ℝ,∀j,D (x j)=if i=j then 1 else 0 := by
  classical
  obtain ⟨s,inc,basis⟩ := exists_isTranscendenceBasis_superset (R:=ℚ) ind.to_subtype_range
  let y := fun j : s => (j:ℝ)
  let t := range y
  let A := Algebra.adjoin ℚ t
  let K := IntermediateField.adjoin ℚ t
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] A := basis.1.aevalEquiv
  let idx (j : I) : s := ⟨x j,inc (mem_range_self j)⟩
  let d₀ := MvPolynomial.pderiv (R:=ℚ) (idx i)
  let f := MvPolynomial.aeval (R:=ℚ) y
  let lin := f.toLinearMap.comp (d₀.toLinearMap.comp e.symm.toLinearMap)
  let d : Derivation ℚ A ℝ := {
    toLinearMap := lin
    map_one_eq_zero' := by simp [lin]
    leibniz' := fun u v => by
      simp only [lin,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,AlgHom.toLinearMap_apply,
        map_mul,Derivation.leibniz,smul_eq_mul,map_add]
      have fu : f (e.symm u)=(u:ℝ) := by simpa [e,f,y] using (basis.1.algebraMap_aevalEquiv (e.symm u)).symm
      have fv : f (e.symm v)=(v:ℝ) := by simpa [e,f,y] using (basis.1.algebraMap_aevalEquiv (e.symm v)).symm
      change f (d₀ (e.symm u*e.symm v))=(u:ℝ)*f (d₀ (e.symm v))+(v:ℝ)*f (d₀ (e.symm u))
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,fu,fv] }
  letI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  letI : Algebra.IsAlgebraic K ℝ := basis.isAlgebraic_field
  letI : Algebra.FormallyEtale K ℝ := Algebra.FormallyEtale.of_isSeparable K ℝ
  obtain ⟨dK,dKok⟩ := extend_etale ℚ A K ℝ d
  obtain ⟨D,Dok⟩ := extend_etale ℚ K ℝ ℝ dK
  refine ⟨D,fun j => ?_⟩
  let p : MvPolynomial s ℚ := X (idx j)
  have ev : algebraMap K ℝ (algebraMap A K (e p))=x j := by
    change algebraMap A ℝ (e p)=x j
    rw [show algebraMap A ℝ (e p)=MvPolynomial.aeval y p from basis.1.algebraMap_aevalEquiv p]
    simp [p,y,idx]
  rw [←ev,Dok,dKok]
  change f (d₀ (e.symm (e p)))=_
  rw [e.symm_apply_apply]
  by_cases same : i=j
  · subst j; simp [p,d₀]
  · have ne : idx i≠idx j := fun eq => same (ind.injective (congrArg Subtype.val eq))
    simp [p,d₀,same,ne,Ne.symm ne]
end SampleTransversality
end

section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Topology

namespace SampleTransversality.PolynomialLocus

abbrev Params (p : ℕ) := Fin p → ℝ
abbrev Coeff (p : ℕ) := MvPolynomial (Fin p) ℝ

/-- A proper real polynomial hypersurface has Lebesgue measure zero. This also
covers parameter dimension zero. -/
theorem ae_polynomial_ne {p : ℕ} (q : Coeff p) (hq : q ≠ 0) :
    ∀ᵐ x : Params p ∂volume, MvPolynomial.eval x q ≠ 0 := by
  induction p with
  | zero =>
    obtain ⟨r,hr⟩ := (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm.surjective q
    rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at hr
    subst q
    have hr' : r ≠ 0 := fun e => hq (e ▸ map_zero _)
    exact Eventually.of_forall fun x => by simpa using hr'
  | succ p ih =>
    let f := MvPolynomial.finSuccEquiv ℝ p q
    have hf : f ≠ 0 := by simpa [f] using hq
    obtain ⟨i,hi⟩ : ∃ i, f.coeff i ≠ 0 := by
      by_contra! hz
      apply hf
      apply Polynomial.ext
      intro i
      simpa using hz i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) 0
    have hm : MeasurableSet {u : ℝ × Params p | MvPolynomial.eval (Fin.cons (α:=fun _ => ℝ) u.1 u.2) q ≠ 0} := by
      have hc : Continuous fun u : ℝ × Params p => Fin.cons (α:=fun _ => ℝ) u.1 u.2 := by
        apply continuous_pi
        intro j
        induction j using Fin.cases with
        | zero => exact continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
      exact (isOpen_ne_fun (q.continuous_eval.comp hc) continuous_const).measurableSet
    have hp : ∀ᵐ u : ℝ × Params p ∂volume, MvPolynomial.eval (Fin.cons (α:=fun _ => ℝ) u.1 u.2) q ≠ 0 := by
      apply (ae_prod_iff_ae_ae hm).mpr
      apply (ae_ae_comm (p:=fun z x => MvPolynomial.eval (Fin.cons z x) q ≠ 0) hm).mpr
      filter_upwards [ih _ hi] with x hx
      have hmap : f.map (MvPolynomial.eval x) ≠ 0 := by
        intro he
        apply hx
        simpa using congrArg (fun t : Polynomial ℝ => t.coeff i) he
      have hfin := (Polynomial.finite_setOfPred_isRoot hmap).measure_zero (volume : Measure ℝ)
      rw [ae_iff]
      simpa only [MvPolynomial.eval_eq_eval_mv_eval',not_not,Polynomial.IsRoot,f] using hfin
    have hall := (volume_preserving_piFinSuccAbove (fun _ : Fin (p+1) => ℝ) 0).quasiMeasurePreserving.ae hp
    filter_upwards [hall] with x hx
    convert hx using 3
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp [MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.tail]

end SampleTransversality.PolynomialLocus
end

section
namespace SampleTransversality
open MeasureTheory Filter Set MvPolynomial

/-- All sample coordinates are algebraically independent over the rationals under every
joint law absolutely continuous with respect to product Lebesgue measure. -/
theorem generic_coordinates (p : ℕ) (μ : Measure (Fin p→ℝ)) (ac : μ ≪ volume) :
    ∀ᵐ x ∂μ,AlgebraicIndependent ℚ x := by
  apply ac.ae_le
  have all (q : MvPolynomial (Fin p) ℚ) :
      ∀ᵐ x : Fin p→ℝ ∂volume,aeval x q=0 → q=0 := by
    by_cases h : q=0
    · exact Eventually.of_forall fun _ _ => h
    have nz : MvPolynomial.map (algebraMap ℚ ℝ) q ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective)).mpr h
    filter_upwards [SampleTransversality.PolynomialLocus.ae_polynomial_ne _ nz] with x hx hq
    exact (hx (by simpa only [eval_map,aeval_def] using hq)).elim
  letI : Countable (MvPolynomial (Fin p) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  filter_upwards [ae_all_iff.mpr all] with x hx
  exact algebraicIndependent_iff.mpr hx
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module AffineSubspace MeasureTheory
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]

/-- At each algebraically generic configuration the intersection of the true relative interiors
has the dimension prescribed by the vertex cardinalities, for every pattern of overlaps. -/
theorem incidence_dimension [DecidableEq I] [DecidableEq J] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun p : J×D => x p.1 p.2)) (A : I→Finset J)
    (diff : Function.Injective A) (nonempty : ∀i,(A i).Nonempty) (size : ∀i,(A i).card≤Fintype.card D)
    {y : D→ℝ} (hy : ∀i,y∈intrinsicInterior ℝ (convexHull ℝ (vertices x (A i)))) :
    finrank ℝ (affineSpan ℝ (⋂i,intrinsicInterior ℝ (convexHull ℝ (vertices x (A i))))).direction +
      (∑i,(Fintype.card D+1-(A i).card)) = Fintype.card D :=
  dimension_of_coordinate_derivations x (coordinate_derivation ind) A
    (fun i => independent_vertices x ind (A i) (size i)) diff nonempty size hy

/-- The generic result under every absolutely continuous joint sample law; flattening the n×d
coordinate array identifies its sample space with ordinary Euclidean coordinate space. -/
theorem almost_sure_incidence (n d : ℕ) (μ : MeasureTheory.Measure (Fin (n*d)→ℝ)) (ac : μ ≪ MeasureTheory.volume) :
    ∀ᵐ z ∂μ,let x := fun (j : Fin n) (r : Fin d) => z (finProdFinEquiv (j,r))
      ∀m : ℕ,∀A : Fin m→Finset (Fin n),Function.Injective A → (∀i,(A i).Nonempty) → (∀i,(A i).card≤d) →
      ∀y : Fin d→ℝ,(∀i,y∈intrinsicInterior ℝ (convexHull ℝ (vertices x (A i)))) →
      finrank ℝ (affineSpan ℝ (⋂i,intrinsicInterior ℝ (convexHull ℝ (vertices x (A i))))).direction +
        (∑i,(d+1-(A i).card))=d := by
  filter_upwards [generic_coordinates _ μ ac] with z ind
  dsimp only
  intro m A distinct nonempty sizes y interior
  have h := ind.comp (fun q : Fin n × Fin d => finProdFinEquiv q) finProdFinEquiv.injective
  simpa using incidence_dimension (fun (j : Fin n) (r : Fin d) => z (finProdFinEquiv (j,r))) h A distinct nonempty
    (fun i => by simpa using sizes i) interior
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module
/-- No further distinct sample simplex can have the singleton intersection of the given
relative interiors in its own relative interior. -/
theorem no_extra_simplex {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun p : J×D => x p.1 p.2)) (A : I→Finset J)
    (diff : Function.Injective A) (nonempty : ∀i,(A i).Nonempty) (size : ∀i,(A i).card≤Fintype.card D)
    {y : D→ℝ} (singleton : (⋂i,intrinsicInterior ℝ (convexHull ℝ (vertices x (A i))))={y})
    (extra : Finset J) (new : ∀i,A i≠extra) (has : extra.Nonempty) (proper : extra.card≤Fintype.card D) :
    y∉intrinsicInterior ℝ (convexHull ℝ (vertices x extra)) := by
  classical
  have hy : ∀i,y∈intrinsicInterior ℝ (convexHull ℝ (vertices x (A i))) :=
    mem_iInter.mp (singleton.symm ▸ mem_singleton y)
  have full := incidence_dimension x ind A diff nonempty size hy
  rw [singleton] at full
  rw [direction_affineSpan,vectorSpan_singleton,finrank_bot,zero_add] at full
  intro he
  let B : Option I→Finset J := fun q => q.elim extra A
  have bi : Function.Injective B := by
    intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (new j eq.symm).elim
    | some i =>
      cases b with
      | none => exact (new i eq).elim
      | some j => exact congrArg some (diff eq)
  have all := incidence_dimension x ind B bi (fun q => by cases q <;> first | exact has | apply nonempty)
    (fun q => by cases q <;> first | exact proper | apply size) (y:=y) (fun q => by cases q <;> first | exact he | apply hy)
  rw [Fintype.sum_option] at all
  change _+((Fintype.card D+1-extra.card)+∑i,(Fintype.card D+1-(A i).card))=Fintype.card D at all
  omega
end SampleTransversality
end

section
namespace SamplePolytope
open Finset Module

/-- Eliminate a single real variable from finitely many weak inequalities. -/
theorem eliminate_coordinate {I : Type*} [Fintype I] (a q : I→ℝ) :
    (∃t : ℝ,∀i,a i*t+q i≤0) ↔
    (∀i,a i=0 → q i≤0) ∧ (∀i j,a i<0 → 0<a j → a j*q i-a i*q j≤0) := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨fun i eq => by simpa [eq] using ht i,fun i j hi hj => ?_⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hj.le (ht i),mul_nonneg_of_nonpos_of_nonpos hi.le (ht j)]
  · rintro ⟨zero,pairs⟩
    let lo := (univ.filter fun i => a i<0).image fun i => q i/(-a i)
    let hi := (univ.filter fun i => 0<a i).image fun i => (-q i)/a i
    have ordered {l h : ℝ} (ll : l∈lo) (hh : h∈hi) : l≤h := by
      obtain ⟨i,im,rfl⟩ := mem_image.mp ll
      obtain ⟨j,jm,rfl⟩ := mem_image.mp hh
      have ip := (mem_filter.mp im).2
      have jp := (mem_filter.mp jm).2
      apply (div_le_div_iff₀ (neg_pos.mpr ip) jp).mpr
      nlinarith [pairs i j ip jp]
    obtain ⟨t,tlo,thi⟩ : ∃t:ℝ,(∀l∈lo,l≤t) ∧ ∀h∈hi,t≤h := by
      by_cases lne : lo.Nonempty
      · exact ⟨lo.max' lne,fun l hl => le_max' _ _ hl,fun _ hh => ordered (max'_mem _ _) hh⟩
      · by_cases hne : hi.Nonempty
        · exact ⟨hi.min' hne,by simp [not_nonempty_iff_eq_empty.mp lne],fun h hh => min'_le _ _ hh⟩
        · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp lne],by simp [not_nonempty_iff_eq_empty.mp hne]⟩
    refine ⟨t,fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with neg | eq | pos
    · have H := tlo _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,neg⟩,rfl⟩)
      have G := (div_le_iff₀ (neg_pos.mpr neg)).mp H
      nlinarith
    · simpa [eq] using zero i eq
    · have H := thi _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pos⟩,rfl⟩)
      have G := (le_div_iff₀ pos).mp H
      nlinarith

variable (E : Type*) [AddCommGroup E] [Module ℝ E]
/-- One affine halfspace inequality on observable x and m auxiliary real weights. -/
structure Row (m : ℕ) where
  weights : Fin m→ℝ
  normal : Dual ℝ E
  bound : ℝ

variable {E}
def Row.value {m : ℕ} (r : Row E m) (x : E) (w : Fin m→ℝ) :=
  (∑j,r.weights j*w j)+r.normal x-r.bound

def Row.tail {m : ℕ} (r : Row E (m+1)) : Row E m := ⟨fun j => r.weights j.succ,r.normal,r.bound⟩

def Row.mix {m : ℕ} (r s : Row E (m+1)) : Row E m where
  weights j := s.weights 0*r.weights j.succ-r.weights 0*s.weights j.succ
  normal := s.weights 0 • r.normal - r.weights 0 • s.normal
  bound := s.weights 0*r.bound-r.weights 0*s.bound

theorem Row.mix_value {m : ℕ} (r s : Row E (m+1)) (x : E) (w : Fin m→ℝ) :
    (r.mix s).value x w=s.weights 0*r.tail.value x w-r.weights 0*s.tail.value x w := by
  simp only [value,mix,tail,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [sub_mul,mul_assoc]
  rw [sum_sub_distrib,←mul_sum,←mul_sum]
  ring

def projection {m : ℕ} (s : Finset (Row E (m+1))) : Finset (Row E m) := by
  classical
  exact (s.filter fun r => r.weights 0=0).image Row.tail ∪
    (((s.filter fun r => r.weights 0<0) ×ˢ (s.filter fun r => 0<r.weights 0)).image fun p => p.1.mix p.2)

theorem projection_spec {m : ℕ} (s : Finset (Row E (m+1))) (x : E) (w : Fin m→ℝ) :
    (∀r∈projection s,r.value x w≤0) ↔ (∃t : ℝ,∀r∈s,r.value x (Fin.cons t w)≤0) := by
  classical
  let a := fun r:s => r.val.weights 0
  let q := fun r:s => r.val.tail.value x w
  have first (r : s) (t : ℝ) : r.val.value x (Fin.cons t w)=a r*t+q r := by
    simp [a,q,Row.value,Row.tail,Fin.sum_univ_succ]; ring
  have split : (∃t : ℝ,∀r∈s,r.value x (Fin.cons t w)≤0) ↔ ∃t:ℝ,∀r:s,a r*t+q r≤0 := by
    constructor
    · rintro ⟨t,h⟩; exact ⟨t,fun r => (first r t) ▸ h r.val r.property⟩
    · rintro ⟨t,h⟩; exact ⟨t,fun r hr => (first ⟨r,hr⟩ t).symm ▸ h ⟨r,hr⟩⟩
  rw [split,eliminate_coordinate]
  constructor
  · intro h
    refine ⟨fun r zero => h r.val.tail (mem_union_left _ (mem_image.mpr ⟨r.val,mem_filter.mpr ⟨r.property,zero⟩,rfl⟩)),?_⟩
    intro i j neg pos
    rw [show a j*q i-a i*q j=(i.val.mix j.val).value x w from (Row.mix_value ..).symm]
    exact h _ (mem_union_right _ (mem_image.mpr ⟨(i.val,j.val),mem_product.mpr
      ⟨mem_filter.mpr ⟨i.property,neg⟩,mem_filter.mpr ⟨j.property,pos⟩⟩,rfl⟩))
  · rintro ⟨zero,mix⟩ r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      have zs : z∈s := (mem_filter.mp hz).1
      have ze : z.weights 0=0 := (mem_filter.mp hz).2
      exact zero ⟨z,zs⟩ ze
    · obtain ⟨⟨i,j⟩,pr,rfl⟩ := mem_image.mp h
      obtain ⟨ip,jp⟩ := mem_product.mp pr
      rw [Row.mix_value]
      exact mix ⟨i,(mem_filter.mp ip).1⟩ ⟨j,(mem_filter.mp jp).1⟩ (mem_filter.mp ip).2 (mem_filter.mp jp).2

/-- Projection of a finite real affine-inequality system again has a finite halfspace description. -/
theorem eliminate_all (m : ℕ) (s : Finset (Row E m)) :
    ∃H : Finset (Row E 0),∀x : E,(∀r∈H,r.normal x≤r.bound) ↔ ∃w : Fin m→ℝ,∀r∈s,r.value x w≤0 := by
  induction m with
  | zero =>
    refine ⟨s,fun x => ⟨fun h => ⟨0,fun r hr => by simpa [Row.value] using (sub_nonpos.mpr (h r hr))⟩,?_⟩⟩
    rintro ⟨w,h⟩ r hr
    simpa [Row.value] using h r hr
  | succ m ih =>
    obtain ⟨H,ok⟩ := ih (projection s)
    refine ⟨H,fun x => ?_⟩
    rw [ok]
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨t,ht⟩ := (projection_spec s x w).mp h
      exact ⟨Fin.cons t w,ht⟩
    · rintro ⟨w,h⟩
      refine ⟨Fin.tail w,(projection_spec s x _).mpr ⟨w 0,?_⟩⟩
      simpa using h
end SamplePolytope
end

section
namespace SamplePolytope
open Set Finset Module

variable {n : ℕ} {D : Type*} [Fintype D]
abbrev CloudRow (D : Type*) (n : ℕ) := Row (D→ℝ) n

def leftWeight (j : Fin n) : CloudRow D n := ⟨fun i => if i=j then -1 else 0,0,0⟩

def totalWeight (a : ℝ) : CloudRow D n := ⟨fun _ => a,0,a⟩

def coordWeight (x : Fin n→D→ℝ) (k : D) (a : ℝ) : CloudRow D n :=
  ⟨fun i => -a*x i k,a • LinearMap.proj k,0⟩

def hullConstraints (x : Fin n→D→ℝ) : Finset (CloudRow D n) := by
  classical
  exact (univ.image leftWeight) ∪ {totalWeight 1,totalWeight (-1)} ∪
    univ.image (fun k => coordWeight x k 1) ∪ univ.image (fun k => coordWeight x k (-1))

theorem left_value (j : Fin n) (v : D→ℝ) (w : Fin n→ℝ) :
    (leftWeight j).value v w= -w j := by
  classical
  simp [leftWeight,Row.value,ite_mul]

theorem total_value (a : ℝ) (v : D→ℝ) (w : Fin n→ℝ) :
    (totalWeight a).value v w=a*((∑i,w i)-1) := by
  simp [totalWeight,Row.value,←mul_sum]; ring

theorem coord_value (x : Fin n→D→ℝ) (j : D) (a : ℝ) (v : D→ℝ) (w : Fin n→ℝ) :
    (coordWeight x j a).value v w=a*(v j-∑i,w i*x i j) := by
  simp only [coordWeight,Row.value,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,sub_zero]
  simp_rw [mul_assoc,show ∀i : Fin n,x i j*w i=w i*x i j from fun i => mul_comm ..]
  rw [←mul_sum]; ring

theorem hullConstraints_iff (x : Fin n→D→ℝ) (v : D→ℝ) (w : Fin n→ℝ) :
    (∀r∈hullConstraints x,r.value v w≤0) ↔ (∀i,0≤w i) ∧ (∑i,w i)=1 ∧ ∀k,(∑i,w i*x i k)=v k := by
  classical
  have chars : (∀r∈hullConstraints x,r.value v w≤0) ↔
      (∀i,(leftWeight i).value v w≤0) ∧ (totalWeight 1).value v w≤0 ∧
      (totalWeight (-1)).value v w≤0 ∧ (∀i,(coordWeight x i 1).value v w≤0) ∧
      (∀i,(coordWeight x i (-1)).value v w≤0) := by
    simp [hullConstraints,Finset.forall_mem_union, and_assoc] <;> grind
  rw [chars]; simp only [left_value,total_value,coord_value,neg_nonpos,one_mul,neg_one_mul,neg_sub,sub_nonpos]
  constructor
  · rintro ⟨p,s,t,f,g⟩; exact ⟨p,le_antisymm s t,fun i => le_antisymm (g i) (f i)⟩
  · rintro ⟨p,eq,eqv⟩; exact ⟨p,eq.le,eq.ge,fun i => (eqv i).ge,fun i => (eqv i).le⟩

/-- Every finite convex hull in a real coordinate space admits a finite affine inequality
description, including rank-deficient hulls. -/
theorem finite_hull_halfspaces {J : Type*} [Fintype J] (x : J→D→ℝ) :
    ∃H : Finset (CloudRow D 0),∀v : D→ℝ,v∈convexHull ℝ (range x) ↔ ∀r∈H,r.normal v≤r.bound := by
  classical
  let e := Fintype.equivFin J
  let f := x ∘ e.symm
  obtain ⟨H,ok⟩ := eliminate_all _ (hullConstraints f)
  refine ⟨H,fun v => ?_⟩
  rw [ok]
  have ran : range f=range x := by exact e.symm.surjective.range_comp x
  rw [←ran]
  constructor
  · intro h
    obtain ⟨w,p,s,q⟩ := SampleTransversality.convex_weights f h
    exact ⟨w,(hullConstraints_iff f v w).mpr ⟨p,s,q⟩⟩
  · rintro ⟨w,good⟩
    obtain ⟨p,total,point⟩ := (hullConstraints_iff f v w).mp good
    have eq : (∑i,w i • f i)=v := funext fun k => by simpa using point k
    have mem := affineCombination_mem_convexHull (s:=univ) (v:=f) (fun i _ => p i) total
    simpa [Finset.affineCombination_eq_linear_combination _ _ _ total,eq] using mem
end SamplePolytope
end

section
namespace SampleTransversality
open Set Finset Module
/-- The empirical Tukey region of count-depth at least k is the intersection of the
convex hulls of all subclouds of size n-k+1, including for samples with repeated points. -/
theorem empirical_region {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : J→E) (y : E) {k : ℕ} (kp : 0<k) (kn : k≤Fintype.card J) :
    (∀u : Module.Dual ℝ E,k≤(univ.filter fun j => 0≤u (x j-y)).card) ↔
    ∀S : Finset J,S.card=Fintype.card J-k+1 → y∈convexHull ℝ (x '' (S:Set J)) := by
  classical
  constructor
  · intro h S card
    by_contra miss
    obtain ⟨u,t,below,above⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((S.finite_toSet.image x).isClosed_convexHull ℝ) miss
    let P := univ.filter fun j => 0≤u (x j-y)
    have inc : P⊆Sᶜ := by
      intro j hj
      apply mem_compl.mpr
      intro js
      have lt := (below _ (subset_convexHull ℝ _ (Set.mem_image_of_mem x js))).trans above
      have g := (mem_filter.mp hj).2
      rw [map_sub] at g
      linarith
    have upper := Finset.card_le_card inc
    rw [Finset.card_compl,card] at upper
    have lower : k≤P.card := h u.toLinearMap
    omega
  · intro h u
    let P := univ.filter fun j => 0≤u (x j-y)
    by_contra! bad
    change P.card<k at bad
    have enough : Fintype.card J-k+1≤Pᶜ.card := by rw [Finset.card_compl]; omega
    obtain ⟨S,inc,card⟩ := exists_subset_card_eq enough
    have neg : x '' (S:Set J) ⊆ {v | u v < u y} := by
      rintro v ⟨j,hj,rfl⟩
      have hn := mem_compl.mp (inc hj)
      change u (x j)<u y
      by_contra! notlt
      apply hn
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub]; exact sub_nonneg.mpr notlt⟩
    have no := convexHull_min neg (convex_halfSpace_lt u.isLinear _) (h S card)
    exact (lt_irrefl (u y)) no
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]

/-- A linear functional on a distinguished summand extends across independent normal spaces
to the whole ambient space, killing every other group. -/
theorem isolate_functional [FiniteDimensional ℝ V] (U : I→Submodule ℝ V) (ind : Function.Injective (componentSum U))
    (i : I) (φ : V→ₗ[ℝ]ℝ) : ∃g : V→ₗ[ℝ]ℝ,∀j v,v∈U j → g v=if j=i then φ v else 0 := by
  classical
  let e := LinearEquiv.ofInjective (componentSum U) ind
  let f := (φ.comp (U i).subtype).comp ((LinearMap.proj i).comp e.symm.toLinearMap)
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g,fun j v hv => ?_⟩
  let coeff : ∀k,U k := Pi.single j ⟨v,hv⟩
  have sum : componentSum U coeff=v := by
    rw [componentSum_apply,sum_eq_single j]
    · simp [coeff]
    · intro k _ ne; simp [coeff,Pi.single_eq_of_ne ne]
    · simp
  have H := DFunLike.congr_fun hg (e coeff)
  change g (componentSum U coeff) = φ (((e.symm (e coeff)) i):V) at H
  rw [e.symm_apply_apply,sum] at H
  by_cases ji : j=i
  · subst j; simpa [coeff] using H
  · simpa [coeff,ji,Ne.symm ji,Pi.single_eq_of_ne] using H

/-- A finite system of supporting normals which excludes every nonzero displacement
restricts to a covering by the normals of each individual, nonzero direct summand. -/
theorem group_covers {B : Type*} [FiniteDimensional ℝ V]
    (U : I→Submodule ℝ (Dual ℝ V)) (ind : Function.Injective (componentSum U))
    (owner : B→I) (row : B→Dual ℝ V) (inside : ∀b,row b∈U (owner b))
    (active : ∀q : V,(∀b,row b q≤0) → q=0) (i : I) (nonzero : ∃u∈U i,u≠0) :
    ∀v : V,∃b,owner b=i ∧ 0≤row b v := by
  classical
  let test := fun (v:V) => Module.Dual.eval ℝ V v
  have restricted (v:V) : ∃q:V,∀j u,u∈U j → u q=if j=i then u v else 0 := by
    obtain ⟨g,hg⟩ := isolate_functional U ind i (test v)
    refine ⟨(Module.evalEquiv ℝ V).symm g,fun j u hu => ?_⟩
    rw [Module.apply_evalEquiv_symm_apply]
    exact hg j u hu
  have represented : ∃b,owner b=i := by
    by_contra! none
    obtain ⟨u,hu,uz⟩ := nonzero
    obtain ⟨v,uv⟩ : ∃v,u v≠0 := by
      by_contra! van
      exact uz (LinearMap.ext van)
    obtain ⟨q,hq⟩ := restricted v
    have zero := active q fun b => by rw [hq _ _ (inside b),if_neg (none b)]
    have z := hq i u hu
    simp [zero] at z
    exact uv z.symm
  intro v
  by_contra! neg
  obtain ⟨q,hq⟩ := restricted v
  have zero := active q fun b => by
    rw [hq _ _ (inside b)]
    split
    · exact (neg _ ‹_›).le
    · exact le_rfl
  obtain ⟨b,bi⟩ := represented
  have h := hq _ _ (inside b)
  have bad := neg b bi
  simp [zero,bi] at h
  linarith
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module Filter
open scoped Topology

/-- The nonzero tight rows of any finite inequality representation of a singleton
exclude every nonzero feasible displacement. -/
theorem active_excludes {B V : Type*} [Fintype B] [AddCommGroup V] [Module ℝ V]
    (row : B→Dual ℝ V) (bound : B→ℝ) (y : V)
    (singleton : ∀z,(∀b,row b z≤bound b) ↔ z=y) (q : V)
    (good : ∀b,row b≠0 → row b y=bound b → row b q≤0) : q=0 := by
  have feasible := (singleton y).mpr rfl
  have near (b:B) : ∀ᶠt : ℝ in 𝓝 0,0<t → row b (y+t • q)≤bound b := by
    rcases (feasible b).lt_or_eq with lt | eq
    · have cont : Continuous (fun t:ℝ => row b y+t*row b q) := by fun_prop
      have h : ∀ᶠt : ℝ in 𝓝 0,row b y+t*row b q<bound b := cont.continuousAt.eventually_lt continuousAt_const (by simpa using lt)
      exact h.mono fun t ht _ => by simpa [map_add,map_smul] using ht.le
    · by_cases zero : row b=0
      · exact Eventually.of_forall fun _ _ => by simpa [zero] using feasible b
      · exact Eventually.of_forall fun t tp => by
          simp only [map_add,map_smul,smul_eq_mul,eq,add_le_iff_nonpos_right]
          exact mul_nonpos_of_nonneg_of_nonpos tp.le (good b zero eq)
  obtain ⟨t,tp,all⟩ := (eventually_all.mpr near).exists_gt
  have same := (singleton _).mp (fun b => all b tp)
  have tz : t • q=0 := add_left_cancel (a:=y) (by simpa using same)
  exact (smul_eq_zero.mp tz).resolve_left tp.ne'

/-- A finite positive barycentric representation at a supporting level uses only boundary points. -/
theorem positive_on_boundary {J D : Type*} [Fintype J] [Fintype D] (x : J→D→ℝ)
    (y : D→ℝ) (w : J→ℝ) (wn : ∀j,0≤w j) (ws : ∑j,w j=1) (rep : ∀r,(∑j,w j*x j r)=y r)
    (u : Dual ℝ (D→ℝ)) (upper : ∀j,0<w j → u (x j)≤u y) :
    ∀j,0<w j → u (x j-y)=0 := by
  have p : (∑j,w j • x j)=y := by ext r; simpa using rep r
  have sum : (∑j,w j*(u y-u (x j)))=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,ws,one_mul]
    have H := congrArg u p
    simp only [map_sum,map_smul,smul_eq_mul] at H
    rw [H,sub_self]
  have each (j:J) : 0≤w j*(u y-u (x j)) := by
    rcases (wn j).lt_or_eq with h | h
    · exact mul_nonneg h.le (sub_nonneg.mpr (upper j h))
    · simp [←h]
  intro j pos
  have h := Finset.single_le_sum (s:=univ) (fun k _ => each k) (mem_univ j)
  rw [sum] at h
  rw [map_sub]
  nlinarith [upper j pos,mul_nonneg pos.le (sub_nonneg.mpr (upper j pos)),mul_eq_zero.mp (le_antisymm h (each j))]

end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module
variable {I J D:Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]
/-- Nonnegative weighted representation of the shared point, indexed by all sample labels. -/
structure Representation (x : J→D→ℝ) (y : D→ℝ) where
  weights : J→ℝ
  nonneg : ∀j,0≤weights j
  total : ∑j,weights j=1
  point : ∀r,(∑j,weights j*x j r)=y r

def Representation.support {x : J→D→ℝ} {y : D→ℝ} (w : Representation x y) :=
  Finset.univ.filter fun j => 0<w.weights j

theorem Representation.mem_support {x : J→D→ℝ} {y : D→ℝ} (w : Representation x y) (j : J) :
    j∈w.support ↔ 0<w.weights j := by simp [support]

theorem Representation.zero_off {x : J→D→ℝ} {y : D→ℝ} (w : Representation x y) {j : J} (miss : j∉w.support) :
    w.weights j=0 := le_antisymm (not_lt.mp (miss ∘ (w.mem_support j).mpr)) (w.nonneg j)

def representation_on (x : J→D→ℝ) (y : D→ℝ) (A : Finset J) (u : A→ℝ) (up : ∀a,0≤u a)
    (us : ∑a,u a=1) (uv : ∀r,(∑a,u a*x a.val r)=y r) : Representation x y where
  weights := expanded u
  nonneg j := by by_cases h : j∈A <;> simp [expanded,h,up]
  total := (expanded_total A u).trans us
  point r := by
    have each (j:J) : expanded u j*x j r=expanded (fun a:A => u a*x a.val r) j := by by_cases h:j∈A <;> simp [expanded,h]
    simp_rw [each]; rw [expanded_total]; exact uv r

theorem hull_representation (x : J→D→ℝ) (y : D→ℝ) (A : Finset J) (h : y∈convexHull ℝ (vertices x A)) :
    ∃w : Representation x y,w.support⊆A := by
  obtain ⟨u,up,us,uv⟩ := convex_weights (fun j:A => x j.val) h
  let w := representation_on x y A u up us uv
  refine ⟨w,fun j hj => ?_⟩
  by_contra hn
  have pos := (w.mem_support j).mp hj
  simp [w,representation_on,expanded,hn] at pos

theorem interior_representation (x : J→D→ℝ) (y : D→ℝ) (A : Finset J) (ne : A.Nonempty)
    (h : y∈intrinsicInterior ℝ (convexHull ℝ (vertices x A))) : ∃w : Representation x y,w.support=A := by
  letI := ne.to_subtype
  obtain ⟨u,up,us,uv⟩ := strictly_positive_weights (fun j:A => x j.val) h
  let w := representation_on x y A u (fun j => (up j).le) us uv
  refine ⟨w,?_⟩
  ext j
  rw [w.mem_support]
  by_cases hj:j∈A <;> simp [w,representation_on,expanded,hj,up]

/-- A representation supported on A belongs to its actual convex hull. -/
theorem Representation.in_hull {x:J→D→ℝ} {y:D→ℝ} (w : Representation x y) {A : Finset J} (incl : w.support⊆A) :
    y∈convexHull ℝ (vertices x A) := by
  let u := fun j:A => w.weights j.val
  have restore (j:J) : expanded u j=w.weights j := by
    by_cases h:j∈A
    · simp [u,expanded,h]
    · simp [expanded,h,w.zero_off (fun hs => h (incl hs))]
  have total : (∑j,u j)=1 := by rw [←expanded_total A u]; simp_rw [restore]; exact w.total
  have uv (r:D) : (∑j:A,u j*x j.val r)=y r := by
    rw [←expanded_total A (fun j:A => u j*x j.val r)]
    have each (j:J) : expanded (fun a:A => u a*x a.val r) j=w.weights j*x j r := by
      rw [←restore j]
      by_cases h:j∈A <;> simp [expanded,h]
    simp_rw [each]; exact w.point r
  have eq : (∑j:A,u j • x j.val)=y := funext fun r => by simpa using uv r
  have hh := affineCombination_mem_convexHull (s:=univ) (v:=fun j:A => x j.val) (w:=u) (fun j _ => w.nonneg _) total
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total,eq] at hh
  exact hh

theorem grouped_dual_injective [Fintype I] [DecidableEq I] (x:J→D→ℝ) (y:D→ℝ) (A:I→Finset J)
    (distinct : Function.Injective A) (reps : ∀i,∃w : Representation x y,w.support=A i)
    (derivations : ∀p:J×D,∃δ : Derivation ℚ ℝ ℝ,∀s : J×D,δ (x s.1 s.2)=if p=s then 1 else 0) :
    Function.Injective (componentSum (fun i => (faceNormals x y (A i)).map (dotProductEquiv ℝ D).toLinearMap)) := by
  choose w support using reps
  let e := dotProductEquiv ℝ D
  let U := fun i => (faceNormals x y (A i)).map e.toLinearMap
  have direct := independent_face_normals x y (fun i => (A i:Set J)) (fun _ _ h => distinct (Finset.coe_injective h))
    (fun i => (w i).weights) (fun i j => by change j∈A i ↔ _; rw [←support i]; exact (w i).mem_support j)
    (fun i j miss => (w i).zero_off (by simpa [support i] using miss)) (fun i => (w i).total) (fun i => (w i).point) derivations
  intro f g eq
  have equal : (∑i,(f i:Dual ℝ (D→ℝ)))=(∑i,(g i:Dual ℝ (D→ℝ))) := by simpa only [componentSum_apply] using eq
  let v := fun i => e.symm (f i)-e.symm (g i)
  have mem (h : ∀i,U i) (i:I) : e.symm (h i) ∈faceNormals x y (A i) := by
    obtain ⟨z,hz,ev⟩ := (h i).property
    rw [←ev]; exact (show e.symm (e z)=z from e.symm_apply_apply z).symm ▸ hz
  have zero : (∑i,v i)=0 := by
    change (∑i,(e.symm (f i)-e.symm (g i)))=0
    rw [sum_sub_distrib,←map_sum,←map_sum,equal,sub_self]
  have vanish := direct v (fun i => (faceNormals ..).sub_mem (mem f i) (mem g i))
    (fun r => by simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun zero r)
  funext i
  exact Subtype.ext (e.symm.injective (sub_eq_zero.mp (vanish i)))
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module
variable {J D:Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]

def boundaryOn (x : J→D→ℝ) (y : D→ℝ) (A : Finset J) (u : Dual ℝ (D→ℝ)) := ∀j∈A,u (x j-y)=0

def openCount (x : J→D→ℝ) (y : D→ℝ) (u : Dual ℝ (D→ℝ)) := (univ.filter fun j => 0<u (x j-y)).card

/-- A set of tight normals decomposes into groups indexed by positive sample supports.
Every prescribed support through the median with a nonzero normal receives a finite cover. -/
theorem cover_from_active {B : Type*} [Fintype B] (x : J→D→ℝ) (y : D→ℝ) (w : B→Representation x y)
    (row : B→Dual ℝ (D→ℝ)) (nonzero : ∀b,row b≠0) (boundary : ∀b,boundaryOn x y (w b).support (row b))
    (k : ℕ) (counts : ∀b,openCount x y (row b)=k-1)
    (block : ∀q,(∀b,row b q≤0) → q=0) (target : Representation x y) (cert : Dual ℝ (D→ℝ))
    (cp : cert≠0) (cb : boundaryOn x y target.support cert)
    (derivations : ∀p:J×D,∃δ : Derivation ℚ ℝ ℝ,∀s : J×D,δ (x s.1 s.2)=if p=s then 1 else 0) :
    ∃bank : Finset (Dual ℝ (D→ℝ)),(∀u∈bank,u≠0 ∧ boundaryOn x y target.support u ∧ openCount x y u=k-1) ∧
      ∀v,∃u∈bank,0≤u (v-y) := by
  classical
  let labels : Finset (Finset J) := insert target.support (Finset.univ.image fun b => (w b).support)
  let i₀ : labels := ⟨target.support,mem_insert_self ..⟩
  let owner := fun b => (⟨(w b).support,mem_insert_of_mem (mem_image.mpr ⟨b,mem_univ _,rfl⟩)⟩:labels)
  let A := fun i:labels => i.val
  let e := dotProductEquiv ℝ D
  let U := fun i:labels => (faceNormals x y (A i)).map e.toLinearMap
  have reps (i:labels) : ∃z:Representation x y,z.support=A i := by
    rcases mem_insert.mp i.property with h | h
    · exact ⟨target,h.symm⟩
    · rcases mem_image.mp h with ⟨b,_,h⟩; exact ⟨w b,h⟩
  have same {a : labels} {u : Dual ℝ (D→ℝ)} (h : boundaryOn x y (A a) u) : u∈U a := by
    refine ⟨e.symm u,?_,e.apply_symm_apply _⟩
    intro j hj
    change (e (e.symm u)) (x j-y)=0
    rw [e.apply_symm_apply]; exact h j hj
  have independent := grouped_dual_injective x y A Subtype.val_injective reps derivations
  have cover := group_covers U independent owner row (fun b => same (boundary b)) block i₀ ⟨cert,same cb,cp⟩
  let good := Finset.univ.filter fun b => owner b=i₀
  refine ⟨good.image row,?_,?_⟩
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have eq : (w b).support=target.support := congrArg Subtype.val (mem_filter.mp hb).2
    exact ⟨nonzero b,eq ▸ boundary b,counts b⟩
  · intro v
    obtain ⟨b,eq,h⟩ := cover (v-y)
    exact ⟨row b,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩,h⟩
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module Filter
open scoped Topology
variable {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]

/-- A covector whose zero sample signs form A admits a tilt retaining all strictly negative
signs and excluding every boundary sample in A except one. This gives the precise open-side
count required in the median-covering theorem. -/
theorem tight_halfspace_count (x : J→D→ℝ) (A : Finset J) (has : A.Nonempty)
    (lin : LinearIndependent ℝ (fun j:A => x j.val)) {y : D→ℝ}
    (hy : y∈convexHull ℝ (range (fun j:A => x j.val)))
    (u : Module.Dual ℝ (D→ℝ)) (contact : ∀j,u (x j-y)=0 ↔ j∈A)
    (k : ℕ) (depth : ∀v : Module.Dual ℝ (D→ℝ), k≤(Finset.univ.filter (fun j => 0≤v (x j-y))).card) :
    k≤(Finset.univ.filter (fun j => 0<u (x j-y))).card+1 := by
  classical
  letI : Nonempty A := has.to_subtype
  obtain ⟨w,wp,ws,point⟩ := convex_weights (fun j:A => x j.val) hy
  obtain ⟨i,wi⟩ : ∃i,0<w i := by
    by_contra! never
    have h := Finset.sum_nonpos (s:=univ) (fun j _ => never j)
    linarith
  let b := Basis.span lin
  obtain ⟨g,hg⟩ := (b.coord i).exists_extend
  have val (j:A) : g (x j.val)=if j=i then 1 else 0 := by
    have H := DFunLike.congr_fun hg (b j)
    change g ((b j:D→ℝ))=b.coord i (b j) at H
    rw [show (b j:D→ℝ)=x j.val from Basis.coe_span_apply lin j] at H
    simpa [Basis.coord_apply,Basis.repr_self_apply,Finsupp.single_apply] using H
  have yp : (∑j : A,w j • x j.val)=y := by funext r; simpa using point r
  have gy : g y=w i := by
    rw [←yp,map_sum]
    simp only [map_smul,smul_eq_mul,val]
    simp
  have neg (j:J) (hj : u (x j-y)<0) : ∀ᶠ t:ℝ in 𝓝 0,u (x j-y)+t*g (x j-y)<0 := by
    have h : Continuous (fun t:ℝ => u (x j-y)+t*g (x j-y)) := by fun_prop
    exact h.continuousAt.eventually_lt continuousAt_const (by simpa using hj)
  have all : ∀ᶠ t : ℝ in 𝓝 0,∀j,u (x j-y)<0 → u (x j-y)+t*g (x j-y)<0 := by
    apply eventually_all.mpr
    intro j
    by_cases h : u (x j-y)<0
    · exact (neg j h).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ bad => (h bad).elim
  obtain ⟨t,tp,small⟩ := all.exists_gt
  let v := u+t • g
  have incl : univ.filter (fun j => 0≤v (x j-y)) ⊆ insert i.val (univ.filter fun j => 0<u (x j-y)) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    change 0≤u (x j-y)+t*g (x j-y) at h
    by_cases ji : j=i.val
    · exact mem_insert.mpr (Or.inl ji)
    apply mem_insert.mpr; right; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    by_contra! nonpos
    rcases nonpos.lt_or_eq with neg' | eq
    · exact (small j neg').not_ge h
    · have ja := (contact j).mp eq
      have gj := val ⟨j,ja⟩
      have diff : (⟨j,ja⟩ : A)≠i := fun eq => ji (congrArg Subtype.val eq)
      rw [if_neg diff] at gj
      rw [eq,map_sub,gy,gj] at h
      nlinarith [mul_pos tp wi]
  exact (depth v).trans ((Finset.card_le_card incl).trans (card_insert_le _ _))
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module MvPolynomial Function

/-- Subtracting one sampled base point preserves algebraic genericity of all other differences. -/
theorem generic_differences {J D : Type*} (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun q:J×D => x q.1 q.2)) (j₀ : J) :
    AlgebraicIndependent ℚ (fun q : {j:J // j≠j₀}×D => x q.1.val q.2-x j₀ q.2) := by
  classical
  let T := {j:J // j≠j₀}×D
  let σ : MvPolynomial T ℚ→ₐ[ℚ]MvPolynomial (J×D) ℚ :=
    aeval fun q:T => X (q.1.val,q.2)-X (j₀,q.2)
  let τ : MvPolynomial (J×D) ℚ→ₐ[ℚ]MvPolynomial T ℚ :=
    aeval fun q:J×D => if h:q.1≠j₀ then X (⟨q.1,h⟩,q.2) else 0
  have inv : τ.comp σ = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨j,h⟩,r⟩
    simp [σ,τ,h]
  let f := aeval (R:=ℚ) (fun q:J×D => x q.1 q.2)
  have comp : f.comp σ=aeval (R:=ℚ) (fun q:T => x q.1.val q.2-x j₀ q.2) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [f,σ]
  apply algebraicIndependent_iff.mpr
  intro p hp
  have eq : f (σ p)=0 := by change f.comp σ p=0; rw [comp]; exact hp
  have zero := ind.eq_zero_of_aeval_eq_zero (σ p) eq
  have h := congrArg (fun a => τ a) zero
  change (τ.comp σ) p=τ 0 at h
  simpa [inv] using h

theorem affine_general_position {J D : Type*} [Fintype J] [Fintype D] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun q:J×D => x q.1 q.2))
    (size : Fintype.card J≤Fintype.card D+1) : AffineIndependent ℝ x := by
  classical
  cases isEmpty_or_nonempty J with
  | inl empty => exact affineIndependent_of_subsingleton ℝ x 
  | inr ne =>
    let j₀ := Classical.choice ne
    let T := {j:J // j≠j₀}
    let z := fun j:T => x j.val-x j₀
    have ind' := generic_differences x ind j₀
    have small : (univ:Finset T).card≤Fintype.card D := by
      rw [Finset.card_univ,show Fintype.card T=Fintype.card J-1 from Set.card_ne_eq j₀]
      omega
    have lin := linearly_independent_vertices z ind' univ small
    rw [affineIndependent_iff_linearIndependent_vsub ℝ x j₀]
    exact lin.comp (fun j:T => ⟨j,mem_univ _⟩) (fun _ _ eq => congrArg Subtype.val eq)

/-- A nonzero functional takes a fixed value on at most d of the generic sample points. -/
theorem hyperplane_contacts {J D : Type*} [Fintype J] [Fintype D] (x : J→D→ℝ)
    (ind : AlgebraicIndependent ℚ (fun q:J×D => x q.1 q.2))
    (u : Dual ℝ (D→ℝ)) (nonzero : u≠0) (y : D→ℝ) :
    (univ.filter fun j => u (x j-y)=0).card ≤ Fintype.card D := by
  classical
  let S := univ.filter fun j => u (x j-y)=0
  by_contra! large
  change Fintype.card D < S.card at large
  obtain ⟨A,inc,card⟩ := Finset.exists_subset_card_eq (s:=S) (n:=Fintype.card D+1) (by omega)
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  letI := ne.to_subtype
  have inj : Injective (fun q:A×D => (q.1.val,q.2)) := fun a b h =>
    Prod.ext (Subtype.ext (congrArg (fun q:J×D => q.1) h)) (congrArg (fun q:J×D => q.2) h)
  let p := fun j:A => x j.val
  have ca : Fintype.card A=Fintype.card D+1 := (Fintype.card_coe A).trans card
  have hi : AlgebraicIndependent ℚ (fun q:A×D => p q.1 q.2) := ind.comp (fun q:A×D => (q.1.val,q.2)) inj
  have hai := affine_general_position p hi ca.le
  have dim := hai.finrank_vectorSpan ca
  have full : (affineSpan ℝ (range p)).direction=⊤ := by
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (dim.trans (Module.finrank_pi (R:=ℝ)).symm)
  have incl : affineSpan ℝ (range p)≤AffineSubspace.mk' y (LinearMap.ker u) := by
    apply affineSpan_le.mpr
    rintro _ ⟨j,rfl⟩
    exact AffineSubspace.mem_mk'.mpr ((mem_filter.mp (inc j.property)).2)
  have dirs := AffineSubspace.direction_le incl
  rw [full,AffineSubspace.direction_mk'] at dirs
  exact nonzero (LinearMap.ker_eq_top.mp (top_unique dirs))
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module
variable {J D:Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]

theorem vertices_image (x:J→D→ℝ) (S:Finset J) : vertices x S=x '' (S:Set J) := by
  ext v; constructor
  · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩
  · rintro ⟨j,h,rfl⟩; exact ⟨⟨j,h⟩,rfl⟩

/-- Every proper sample simplex has a nonzero normal at every point of its affine hull. -/
theorem proper_certificate (x:J→D→ℝ) (ind : AlgebraicIndependent ℚ (fun p:J×D => x p.1 p.2))
    (A:Finset J) (ne : A.Nonempty) (size : A.card≤Fintype.card D) {y:D→ℝ} (hy : y∈affineSpan ℝ (vertices x A)) :
    ∃u : Dual ℝ (D→ℝ),u≠0 ∧ boundaryOn x y A u := by
  letI := ne.to_subtype
  let L := (affineSpan ℝ (vertices x A)).direction
  have rank := (independent_vertices x ind A size).finrank_vectorSpan_add_one
  have ed : L=vectorSpan ℝ (vertices x A) := direction_affineSpan ℝ _
  change finrank ℝ (vectorSpan ℝ (vertices x A))+1=Fintype.card A at rank
  rw [←ed,Fintype.card_coe] at rank
  obtain ⟨u,mem,un⟩ : ∃u∈L.dualAnnihilator,u≠0 := by
    by_contra! zero
    have H := Subspace.finrank_add_finrank_dualAnnihilator_eq L
    have bot : L.dualAnnihilator=⊥ := le_antisymm (fun u hu => by simpa using zero u hu) bot_le
    rw [bot,finrank_bot,add_zero,Module.finrank_pi] at H
    omega
  exact ⟨u,un,fun j hj => (Submodule.mem_dualAnnihilator _).mp mem _ (AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ (vertices x A) (mem_range.mpr ⟨⟨j,hj⟩,rfl⟩)) hy)⟩

/-- A supporting row through the median of a large subcloud exposes the positive barycentric
support and has exactly k−1 samples on its strict outer side. -/
theorem contributing_row (x:J→D→ℝ) (ind : AlgebraicIndependent ℚ (fun p:J×D => x p.1 p.2)) (y:D→ℝ)
    (w : Representation x y) (S : Finset J) (included : w.support⊆S) (k : ℕ)
    (kp : 0<k) (kn : k≤Fintype.card J) (large : S.card=Fintype.card J-k+1)
    (depth : ∀v:Dual ℝ (D→ℝ),k≤(univ.filter fun j => 0≤v (x j-y)).card)
    (u : Dual ℝ (D→ℝ)) (un : u≠0) (side : ∀j∈S,u (x j)≤u y) :
    boundaryOn x y w.support u ∧ openCount x y u=k-1 := by
  classical
  have zero := positive_on_boundary x y w.weights w.nonneg w.total w.point u
    (fun j pos => side j (included ((w.mem_support j).mpr pos)))
  have boundary : boundaryOn x y w.support u := fun j hj => zero j ((w.mem_support j).mp hj)
  let T := univ.filter fun j => u (x j-y)=0
  have ct (j:J) : u (x j-y)=0 ↔ j∈T := by simp [T]
  have st : w.support⊆T := fun j hj => (ct j).mp (boundary j hj)
  have ne : T.Nonempty := by
    by_contra! empty
    have all (j:J) : w.weights j=0 := w.zero_off (fun hj => by simpa [empty] using st hj)
    have bad := w.total; simp [all] at bad
  have rank := linearly_independent_vertices x ind T (hyperplane_contacts x ind u un y)
  have lower := tight_halfspace_count x T ne rank (w.in_hull st) u ct k depth
  let outer := univ.filter fun j => 0<u (x j-y)
  have inc : outer⊆Sᶜ := by
    intro j hj
    apply mem_compl.mpr
    intro inside
    have pos := (mem_filter.mp hj).2
    exact (side j inside).not_gt (sub_pos.mp (by simpa only [map_sub] using pos))
  have upper := Finset.card_le_card inc
  rw [Finset.card_compl,large] at upper
  change k≤outer.card+1 at lower
  change _ ∧ outer.card=k-1
  exact ⟨boundary,by omega⟩
end SampleTransversality
end

section
namespace SampleTransversality
open Set Finset Module MeasureTheory
variable {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]

/-- Every proper sample simplex containing a unique empirical depth maximizer in its relative
interior has its own finite cover by closed halfspaces through that point. Each has exactly k−1
samples on its strict outer side. -/
theorem constrained_median_cover (x:J→D→ℝ) (ind : AlgebraicIndependent ℚ (fun p:J×D => x p.1 p.2)) (y:D→ℝ)
    {k : ℕ} (kp : 0<k) (kn : k≤Fintype.card J)
    (unique : ∀z,(∀u:Dual ℝ (D→ℝ),k≤(univ.filter fun j => 0≤u (x j-z)).card) ↔ z=y)
    (A : Finset J) (an : A.Nonempty) (size : A.card≤Fintype.card D)
    (interior : y∈intrinsicInterior ℝ (convexHull ℝ (vertices x A))) :
    ∃bank : Finset (Dual ℝ (D→ℝ)),(∀u∈bank,u≠0 ∧ boundaryOn x y A u ∧ openCount x y u=k-1) ∧
      ∀v,∃u∈bank,0≤u (v-y) := by
  classical
  let S := {s : Finset J // s.card=Fintype.card J-k+1}
  have region (z:D→ℝ) : (∀s:S,z∈convexHull ℝ (vertices x s.val)) ↔ z=y := by
    rw [←unique z,empirical_region x z kp kn]
    simp_rw [vertices_image]
    constructor
    · exact fun h s hs => h ⟨s,hs⟩
    · exact fun h s => h s.val s.property
  choose H specs using fun s:S => SamplePolytope.finite_hull_halfspaces (fun j:s.val => x j.val)
  let R := (s:S) × (H s)
  let row := fun a:R => a.2.val.normal
  let bound := fun a:R => a.2.val.bound
  have poly (z:D→ℝ) : (∀a:R,row a z≤bound a) ↔ z=y := by
    rw [←region]
    constructor
    · intro h s
      exact (specs s z).mpr fun r hr => h ⟨s,⟨r,hr⟩⟩
    · intro h a
      exact (specs a.1 z).mp (h a.1) a.2.val a.2.property
  let B := {a:R // row a≠0 ∧ row a y=bound a}
  have excluded (q : D→ℝ) (side : ∀b:B,row b.val q≤0) : q=0 :=
    active_excludes row bound y poly q (fun a nz tight => side ⟨a,nz,tight⟩)
  choose w supp using fun s:S => hull_representation x y s.val ((region y).mpr rfl s)
  have depth := (unique y).mpr rfl
  have parts (b:B) : boundaryOn x y (w b.val.1).support (row b.val) ∧ openCount x y (row b.val)=k-1 := by
    apply contributing_row x ind y (w b.val.1) b.val.1.val (supp b.val.1) k kp kn b.val.1.property depth (row b.val) b.property.1
    intro j hj
    have inside : x j∈convexHull ℝ (vertices x b.val.1.val) := subset_convexHull ℝ _ (mem_range.mpr ⟨⟨j,hj⟩,rfl⟩)
    have hh := (specs b.val.1 (x j)).mp inside b.val.2.val b.val.2.property
    exact hh.trans_eq b.property.2.symm
  obtain ⟨target,support⟩ := interior_representation x y A an interior
  obtain ⟨cert,cp,cb⟩ := proper_certificate x ind A an size (convexHull_subset_affineSpan _ (intrinsicInterior_subset interior))
  have result := cover_from_active x y (fun b:B => w b.val.1) (fun b:B => row b.val) (fun b => b.property.1)
    (fun b => (parts b).1) k (fun b => (parts b).2) excluded target cert cp (support.symm ▸ cb) (coordinate_derivation ind)
  simpa only [support] using result


/-- The constrained median cover holds simultaneously for all eligible medians and sample
simplices under every absolutely continuous joint law of all nd coordinates. -/
theorem almost_sure_median_cover (n d : ℕ) (μ : Measure (Fin (n*d)→ℝ)) (ac : μ ≪ volume) :
    ∀ᵐ z ∂μ,let x := fun (j : Fin n) (r : Fin d) => z (finProdFinEquiv (j,r))
      ∀y : Fin d→ℝ,∀k : ℕ,0<k → k≤n →
      (∀p,(∀u:Dual ℝ (Fin d→ℝ),k≤(univ.filter fun j => 0≤u (x j-p)).card) ↔ p=y) →
      ∀A : Finset (Fin n),A.Nonempty → A.card≤d → y∈intrinsicInterior ℝ (convexHull ℝ (vertices x A)) →
      ∃bank : Finset (Dual ℝ (Fin d→ℝ)),(∀u∈bank,u≠0 ∧ boundaryOn x y A u ∧ openCount x y u=k-1) ∧
        ∀v,∃u∈bank,0≤u (v-y) := by
  filter_upwards [generic_coordinates _ μ ac] with z ind
  dsimp only
  intro y k kp kn uniq A an small inner
  let x (j:Fin n) (r:Fin d) := z (finProdFinEquiv (j,r))
  have alg : AlgebraicIndependent ℚ (fun p : Fin n × Fin d => x p.1 p.2) :=
    ind.comp (fun q:Fin n×Fin d => finProdFinEquiv q) finProdFinEquiv.injective
  exact constrained_median_cover (J:=Fin n) (D:=Fin d) x alg y (k:=k) kp ((Fintype.card_fin n).symm ▸ kn) uniq A an ((Fintype.card_fin d).symm ▸ small) inner
end SampleTransversality
end
