module

public import SolvedProblems.TwinPerturbations
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

def hyperplane {d} (a : Row d) := { x : V d | affine a x=0 }

/-- Distinct affine hyperplanes with nonzero normals cannot contain one another. -/
theorem hyperplane_escape {d} {f g : Row d} (hf : ∃j, f (some j)≠0)
    (hg : ∃j, g (some j)≠0) (h : hyperplane f ≠ hyperplane g) :
    ∃x, affine f x=0 ∧ affine g x≠0 := by
  by_contra! no
  obtain ⟨j,hj⟩ := hf
  have eval (x : V d) : affine g x=(g (some j)/f (some j))*affine f x := by
    have q : affine f (step x j (-affine f x/f (some j)))=0 := by rw [affine_step]; field_simp; ring
    have e := no _ q
    rw [affine_step] at e; field_simp at e ⊢; linarith
  have scale : g (some j)/f (some j)≠0 := by
    intro z
    obtain ⟨k,hk⟩ := hg
    have e := eval (step 0 k 1); have e0 := eval 0
    rw [affine_step,z,zero_mul,mul_one] at e; rw [z,zero_mul] at e0
    exact hk (by linarith)
  apply h
  ext x; change affine f x=0 ↔ affine g x=0
  rw [eval,mul_eq_zero,or_iff_right scale]

theorem normals_iff {n d} (a : Fin n → Row d) :
    IndependentNormals a ↔ LinearIndependent ℝ (fun j k => a j (some k)) := by
  rw [Fintype.linearIndependent_iff]; unfold IndependentNormals
  have eq (c : V n) : (∑j,c j • (fun k => a j (some k)))=0 ↔
      ∀k, (∑j,c j*a j (some k))=0 := by simp [funext_iff,Finset.sum_apply]
  simp_rw [eq]

theorem outputs_iff {b} (u v : V b) (hu : ∃i,u i≠0) :
    Independent u v ↔ LinearIndependent ℝ ![u,v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have eq := linear_comb h (x:=c 0) (y:=c 1) (by
      intro i
      have hi := congrFun hc i
      simpa [Fin.sum_univ_succ,mul_comm] using hi)
    intro i; fin_cases i
    · exact eq.1
    · exact eq.2
  · intro h; by_contra dep
    obtain ⟨a,e⟩ := dependent_multiple dep hu
    have z : (∑ j : Fin 2, (![(-a),1] : V 2) j • (![u,v] : Fin 2 → V b) j)=0 := by
      ext i; simp [Fin.sum_univ_succ,e]
    have := h ![-a,1] z 1
    simpa using this

/-- Finitely many off-hyperplane inputs identify all nearby unit factors up to
positive scaling if and only if the opposite-pair normals are independent and
each pair's two outgoing vectors are independent. Singletons have no additional
independence condition. -/
theorem opposite_pair_criterion {n m d b} (p : Params n m d b)
    (opposite : ∀j,p.negA j= -p.posA j)
    (normal : ∀g,∃k, posRow p g (some k)≠0)
    (planes : Function.Injective (fun g => hyperplane (posRow p g)))
    (positiveOut : ∀j,∃i,p.posV j i≠0)
    (negativeOut : ∀j,∃i,p.negV j i≠0)
    (singleOut : ∀j,∃i,p.singV j i≠0) :
    LocallyIdentifiable p ↔
      LinearIndependent ℝ (fun j k => p.posA j (some k)) ∧
      ∀j, LinearIndependent ℝ ![p.posV j,p.negV j] := by
  have hp : Regular p := ⟨opposite,normal,fun i j hij =>
    hyperplane_escape (normal j) (normal i) (planes.ne hij.symm),positiveOut,negativeOut,singleOut⟩
  rw [finite_local_identification p hp,normals_iff]
  simp_rw [outputs_iff _ _ (positiveOut _)]

end
end TwinReLU
