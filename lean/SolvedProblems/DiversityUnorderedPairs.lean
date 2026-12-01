module

public import SolvedProblems.DiversityThetaMatrix
public import SolvedProblems.DiversityThresholdIntegral
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Set Finset Matrix
variable {I : Type*} [Fintype I]

theorem discard {R : I→I→Prop} {w : I→ℝ} (p : I→Prop) [DecidablePred p] (zero : ∀ i,¬p i→w i=0) :
    theta R w = theta (fun i j : Subtype p => R i j) (fun i : Subtype p => w i) := by
  classical
  apply le_antisymm _ (theta_embed (Function.Embedding.subtype p) (fun _ _ h => h) (fun _ => rfl))
  apply theta_le
  intro W
  let X : Witness (fun i j : Subtype p => R i j) :=
    ⟨W.dim,W.handle,fun i => W.vec i,W.norm_handle,fun i => W.touch i,fun i j h => W.ortho i j h⟩
  apply le_trans _ (le_theta X _)
  apply le_of_eq
  have s := Fintype.sum_subtype_add_sum_subtype p (fun i => w i*‖W.vec i‖^2)
  have z : ∑ i : {i // ¬p i}, w i.1 * ‖W.vec i.1‖^2=0 := sum_eq_zero fun i _ => by rw [zero _ i.2,zero_mul]
  rw [z,add_zero] at s
  exact s.symm

namespace Dissimilarity
abbrev Ordered (I : Type*) := {p : I×I // p.1≠p.2}
abbrev Unordered (I : Type*) := {p : Sym2 I // ¬p.IsDiag}
def forgetOrder (e : Ordered I) : Unordered I := ⟨s(e.val.1,e.val.2),fun h => e.2 (Sym2.mk_isDiag_iff.mp h)⟩
def orient (q : Unordered I) : Ordered I := ⟨q.val.out,fun h => q.2 (Sym2.mk_fst_out_snd_out q.val ▸ Sym2.mk_isDiag_iff.mpr h)⟩
theorem forget_orient (q : Unordered I) : forgetOrder (orient q)=q := Subtype.ext (Sym2.mk_fst_out_snd_out _)
theorem orient_inj : Function.Injective (orient (I:=I)) := Function.LeftInverse.injective forget_orient
theorem same_order {e f : Ordered I} (h : forgetOrder e=forgetOrder f) : e.val=f.val ∨ e.val=f.val.swap :=
  Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
theorem right_swap (D : Dissimilarity I) (e f : I×I) : D.bottleneck e f.swap=D.bottleneck e f := min_comm ..
theorem left_swap (D : Dissimilarity I) (e f : I×I) : D.bottleneck e.swap f=D.bottleneck e f := by
  simp [bottleneck,max_comm,min_comm]
theorem same_bottleneck (D : Dissimilarity I) {e e' f f' : Ordered I} (h : forgetOrder e=forgetOrder e') (h' : forgetOrder f=forgetOrder f') :
    D.bottleneck e.val f.val=D.bottleneck e'.val f'.val := by
  rcases same_order h with a|a <;> rcases same_order h' with b|b <;> simp [a,b,left_swap,right_swap]

def uw (D : Dissimilarity I) (i : Unordered I) := D.weight (orient i).val
def ug (D : Dissimilarity I) (t : ℝ) (i j : Unordered I) := i≠j ∧ D.bottleneck (orient i).val (orient j).val<t

theorem unordered_theta (D : Dissimilarity I) [DecidableEq I] {t : ℝ} (ht : 0<t) :
    D.integrand t=theta (D.ug t) D.uw := by
  change theta (D.conflict t) D.weight=_
  rw [discard (fun p : I×I => p.1≠p.2) (by intro i h; change D.dist i.1 i.2=0; rw [not_not.mp h,D.diag])]
  apply le_antisymm
  · apply theta_collapse forgetOrder
    · intro i j ne eq
      refine ⟨fun h => ne (Subtype.ext h),?_⟩
      rw [D.same_bottleneck eq (rfl : forgetOrder j=forgetOrder j),D.self_bottleneck]; exact ht
    · intro i j e
      have same : D.bottleneck i.val j.val=D.bottleneck (orient (forgetOrder i)).val (orient (forgetOrder j)).val :=
        D.same_bottleneck (forget_orient _).symm (forget_orient _).symm
      exact ⟨fun h => e.1 (congrArg forgetOrder (Subtype.ext h)),same.trans_lt e.2⟩
    · intro i
      rcases same_order (forget_orient (forgetOrder i)) with eq|eq
      · exact congrArg D.weight eq.symm
      · exact (D.swapWeight i.val).symm.trans (congrArg D.weight eq.symm)
  · let incl : Unordered I ↪ Ordered I := ⟨orient,orient_inj⟩
    apply theta_embed incl
    · intro i j h; exact ⟨fun eq => h.1 (congrArg (fun q => (orient q).val) eq),h.2⟩
    · exact fun _ => rfl

theorem unordered_SDP (D : Dissimilarity I) [DecidableEq I] {t : ℝ} (ht : 0<t) :
    D.integrand t = sSup {a | ∃ M,SDP (D.ug t) M ∧ matrixObjective D.uw M=a} :=
  (D.unordered_theta ht).trans (theta_SDP ..)

theorem program_order [DecidableEq I] : Fintype.card (Option (Unordered I))=(Fintype.card I).choose 2 + 1 := by
  rw [Fintype.card_option]
  exact congrArg (· + 1) (Sym2.card_subtype_not_diag (α:=I))

end Dissimilarity
end PairConflictDiversity
