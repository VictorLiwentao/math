module

public import SolvedProblems.AdaptiveMatchingAverage
public import SolvedProblems.ResistanceSwitchCounting

@[expose] public section
noncomputable section
namespace ResistanceQuery
open Finset

/-- At most one quarter of the hidden matching and five-edge mark pairs can
change the decision of a fixed adaptive strategy with subthreshold budget. -/
theorem few_changed {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S)) :
    4*(∑σ : Perm m,((fiveMarks m).filter (fun S=>eval A (sw σ S)≠eval A (base σ))).card) ≤
      m.factorial*m.choose 5 := by
  classical
  let M:=m.choose 5
  let C:=(m-1).choose 4
  let F:=(m-2).choose 3
  let P:=m.factorial
  let D:=∑σ : Perm m,(discoveries σ A ∅).card
  have h1 : m*C=5*M:=by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    simpa [C,M,Nat.mul_comm] using Nat.add_one_mul_choose_eq n 4
  have h2 : (m-1)*F=4*C:=by
    have h:=Nat.add_one_mul_choose_eq (m-2) 3
    rw [show m-2+1=m-1 by omega] at h
    simpa [C,F,Nat.mul_comm] using h
  have h3 : m*(m-1)*F=20*M:=by
    calc _=m*((m-1)*F):=by ring
         _=4*(m*C):=by rw [h2];ring
         _=20*M:=by rw [h1];ring
  have avg : 50*D≤m*P:=discoveries_average hm budget A
  have first : 8*(D*C)≤P*M := by
    apply Nat.le_of_mul_le_mul_left (c:=m) _ (by omega)
    calc m*(8*(D*C))=40*D*M:=by calc
          _=8*D*(m*C):=by ring
          _=40*D*M:=by rw [h1];ring
         _≤(m*P)*M:=Nat.mul_le_mul_right _ (by omega)
         _=m*(P*M):=by ring
  have qsmall : 160*q≤m*(m-1) := by
    have z:=Nat.mul_le_mul_left m (show m≤2*(m-1) by omega)
    nlinarith
  have second : 8*(P*(q*F))≤P*M := by
    apply Nat.le_of_mul_le_mul_left (c:=m*(m-1)) _ (Nat.mul_pos (by omega) (by omega))
    calc _=8*P*q*(m*(m-1)*F):=by ring
         _=P*M*(160*q):=by rw [h3];ring
         _≤P*M*(m*(m-1)):=Nat.mul_le_mul_left _ qsmall
         _=_:=by ring
  have b:=sum_le_sum (s:=univ) (fun σ _=>count_changed σ A (sw σ) (agree σ))
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin] at b
  change _≤D*C+P*(q*F) at b
  have fin : 4*(D*C+P*(q*F))≤P*M := by omega
  exact (Nat.mul_le_mul_left 4 b).trans fin

end ResistanceQuery
