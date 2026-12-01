module

public import SolvedProblems.PairConflictTheta
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Finset Set Matrix
open scoped InnerProductSpace MatrixOrder
variable {I : Type*} [Fintype I]

/-- The distinguished row is the handle; the remaining diagonal agrees with that row. -/
def SDP (R : I→I→Prop) (M : Matrix (Option I) (Option I) ℝ) : Prop :=
  M.PosSemidef ∧ M none none=1 ∧ (∀ i,M none (some i)=M (some i) (some i)) ∧
    ∀ i j,R i j → M (some i) (some j)=0
def matrixObjective (w : I→ℝ) (M : Matrix (Option I) (Option I) ℝ) := ∑ i,w i*M (some i) (some i)

theorem gram_iff_posSemidef (M : Matrix (Option I) (Option I) ℝ) :
    M.PosSemidef ↔ ∃ n : ℕ, ∃ v : Option I → E n, ∀ i j, M i j=⟪v i,v j⟫_ℝ := by
  classical
  constructor
  · intro h
    obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    let e := (Fintype.equivFin (Option I)).symm
    let v (i : Option I) : E (Fintype.card (Option I)) := WithLp.toLp 2 (fun k => B (e k) i)
    refine ⟨_,v,fun i j => ?_⟩
    have eq := congrArg (fun X : Matrix (Option I) (Option I) ℝ => X i j) hb
    change M i j=(Bᴴ*B) i j at eq
    rw [eq,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,star_trivial,PiLp.inner_apply,v,Real.inner_apply]
    exact (e.sum_comp (fun k => B k i*B k j)).symm.trans (by simp [mul_comm])
  · rintro ⟨k,v,h⟩
    let B : Matrix (Fin k) (Option I) ℝ := fun j i => v i j
    have eq : M=Bᴴ*B := by
      ext i j; rw [h,Matrix.mul_apply]
      have ax (x : Fin k) : Bᴴ i x = v i x := by change star (B x i)=_; simp [B]
      simp_rw [ax]
      simp [B,PiLp.inner_apply,Real.inner_apply,mul_comm]
    rw [eq]; exact Matrix.posSemidef_conjTranspose_mul_self B

theorem theta_objectives (R : I→I→Prop) (w : I→ℝ) :
    values R w = {a | ∃ M, SDP R M ∧ matrixObjective w M=a} := by
  classical
  ext a
  constructor
  · rintro ⟨W,rfl⟩
    let v := Option.elim' W.handle W.vec
    let M : Matrix (Option I) (Option I) ℝ := fun i j => ⟪v i,v j⟫_ℝ
    refine ⟨M,⟨(gram_iff_posSemidef M).2 ⟨W.dim,v,fun _ _ => rfl⟩,?_,?_,?_⟩,?_⟩
    · change ⟪W.handle,W.handle⟫_ℝ=1
      rw [real_inner_self_eq_norm_sq,W.norm_handle]; norm_num
    · intro i; change ⟪W.handle,W.vec i⟫_ℝ=⟪W.vec i,W.vec i⟫_ℝ
      rw [W.touch,real_inner_self_eq_norm_sq]
    · exact W.ortho
    · unfold matrixObjective score; apply sum_congr rfl
      intro i _; change w i*⟪W.vec i,W.vec i⟫_ℝ=_; rw [real_inner_self_eq_norm_sq]
  · rintro ⟨M,⟨pos,handle,touch,orth⟩,rfl⟩
    obtain ⟨k,v,hv⟩ := (gram_iff_posSemidef _).1 pos
    let W : Witness R := ⟨k,v none,fun i => v (some i),by
      rw [hv,real_inner_self_eq_norm_sq] at handle; nlinarith [norm_nonneg (v none)],by
      intro i; rw [←real_inner_self_eq_norm_sq,←hv,←hv,touch],fun i j h => (hv _ _).symm.trans (orth i j h)⟩
    refine ⟨W,?_⟩
    apply sum_congr rfl
    intro i _
    change w i*‖v (some i)‖^2 = w i*M (some i) (some i)
    rw [hv,real_inner_self_eq_norm_sq]

theorem theta_SDP (R : I→I→Prop) (w : I→ℝ) : theta R w=sSup {a | ∃ M,SDP R M ∧ matrixObjective w M=a} :=
  congrArg sSup (theta_objectives R w)

end PairConflictDiversity
