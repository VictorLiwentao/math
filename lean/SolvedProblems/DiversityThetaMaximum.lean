module

public import SolvedProblems.DiversityThetaMatrix
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Set Matrix
open scoped MatrixOrder InnerProductSpace
variable {I : Type*} [Fintype I]
local notation "Mat" => Matrix (Option I) (Option I) ℝ

theorem SDP_entry_bound {R : I→I→Prop} {M : Mat} (h : SDP R M) (i j) : |M i j|≤1 := by
  obtain ⟨_,v,eq⟩ := (gram_iff_posSemidef _).1 h.1
  have hn : ‖v none‖=1 := by
    have e := h.2.1
    rw [eq,real_inner_self_eq_norm_sq] at e
    nlinarith [norm_nonneg (v none)]
  have bound (i : Option I) : ‖v i‖ ≤ 1 := by
    cases i with
    | none => exact hn.le
    | some i =>
      have e := h.2.2.1 i
      rw [eq,eq,real_inner_self_eq_norm_sq] at e
      have b := real_inner_le_norm (v none) (v (some i))
      rw [e,hn,one_mul] at b
      nlinarith [sq_nonneg (1-‖v (some i)‖)]
  rw [eq]
  exact (abs_real_inner_le_norm ..).trans (by simpa using mul_le_mul (bound i) (bound j) (norm_nonneg _) zero_le_one)

theorem SDP_compact (R : I→I→Prop) : IsCompact {M : Mat | SDP R M} := by
  classical
  have cont (i j : Option I) : Continuous (fun M : Mat => M i j) := by fun_prop
  have closed : IsClosed {M : Mat | SDP R M} := by
    have h₁ : IsClosed {M : Mat | ∀ (i : I),M none (some i)=M (some i) (some i)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (cont none (some i)) (cont (some i) (some i))
    have h₂ : IsClosed {M : Mat | ∀ (i j : I),R i j → M (some i) (some j)=0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (cont (some i) (some j)) continuous_const
    exact Matrix.posSemidef_is_closed.inter ((isClosed_eq (cont none none) continuous_const).inter (h₁.inter h₂))
  let box := univ.pi (fun _ : Option I => univ.pi (fun _ : Option I => Icc (-1:ℝ) 1))
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset closed
  exact fun M h i _ j _ => abs_le.mp (SDP_entry_bound h i j)

theorem theta_attained (R : I→I→Prop) (w : I→ℝ) :
    ∃ M,SDP R M ∧ matrixObjective w M=theta R w := by
  have nonempty := score_zero R w
  rw [theta_objectives] at nonempty
  obtain ⟨A,hA,_⟩ := nonempty
  have cont : Continuous (matrixObjective (I:=I) w) := by unfold matrixObjective; fun_prop
  obtain ⟨M,hM,hi⟩ := (SDP_compact R).exists_isMaxOn ⟨A,hA⟩ cont.continuousOn
  refine ⟨M,hM,le_antisymm ?_ ?_⟩
  · apply le_csSup (values_bounded R w)
    rw [theta_objectives]; exact ⟨M,hM,rfl⟩
  · apply csSup_le ⟨0,score_zero R w⟩
    intro a ha
    rw [theta_objectives] at ha
    obtain ⟨B,hB,rfl⟩ := ha
    exact hi hB

end PairConflictDiversity
