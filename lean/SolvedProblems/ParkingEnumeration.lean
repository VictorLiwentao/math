module

public import SolvedProblems.ParkingTransition
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Parking
open Finset
noncomputable section
variable {R : Type*} [CommSemiring R] {s : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_cards (I : Type*) [Fintype I] (v : ℕ→R) :
    (∑ t : Finset I, v t.card) =
    ∑ j ∈ range (Fintype.card I+1), ((Fintype.card I).choose j:R)*v j := by
  classical
  rw [← Finset.powerset_univ,Finset.sum_powerset]
  simp only [Finset.sum_powersetCard,Finset.card_univ,nsmul_eq_mul]

theorem choose_count (I : Type*) [Fintype I] (b : ℕ) (c : R) :
    (∑ t : Finset I, if t.card=b then c else 0) = ((Fintype.card I).choose b:R)*c := by
  classical
  rw [← Finset.sum_filter]
  have eq : (univ : Finset (Finset I)).filter (fun i => i.card=b) = univ.powersetCard b := by ext z; simp
  rw [eq,sum_const,card_powersetCard,card_univ,nsmul_eq_mul]

theorem head_choices (x : R) (b : ℕ) (S : Finset I) (e : S→Fin s) (f : Fin s→Option (Fin s))
    (h : Fintype.card I ≤ b) :
    (∑ y : Option (Fin (s+1)), ∑ t : Finset (marks f),
       weight x b (filled S e) (Fin.cons y (restore f t))) =
      (((marks f).card+1).choose b:R)*reward x e f +
      ((marks f).card.choose b:R)*x*(∑ v : Fin s, reward x (attach v e) f) := by
  classical
  simp_rw [weight_step,h,true_and]
  rw [Fintype.sum_option,Fin.sum_univ_succ]
  simp only [Option.some_ne_none,ite_false,zero_add,droppedHead,Option.bind_some,finSuccEquiv_zero,
    finSuccEquiv_succ,Option.bind_none,ite_true,choose_count,Fintype.card_coe]
  simp_rw [← mul_assoc,← Finset.mul_sum]
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.add_comm 1, Nat.add_right_cancel_iff,choose_count,Fintype.card_coe]
    rw [Nat.choose_succ_succ',Nat.cast_add,add_mul]
    ac_rfl

theorem sum_attached (v : (Option I→Fin s)→R) :
    (∑ x : Fin s, ∑ e : I→Fin s, v (attach x e)) = ∑ e, v e := by
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (Equiv.piOptionEquivProd (α := I) (β := fun _ => Fin s)).symm v]
  apply sum_congr rfl
  rintro ⟨x,e⟩ _
  congr 1
  funext i
  cases i <;> rfl

theorem group_marks (x : R) (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) (h : ℕ→R) :
    (∑ f : Fin s→Option (Fin s), h (marks f).card*(∑ u : I→Fin s, reward x u f)) =
    ∑ b ∈ range (s+1), h b * total x I s b := by
  classical
  unfold total weight
  simp_rw [mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro f _
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  have hz : (marks f).card ∈ range (s+1) := by
    have := Finset.card_le_univ (marks f)
    simpa using this
  simp [mul_ite,Finset.sum_ite_eq,hz,eq_comm]

theorem sum_early (v : (I→Fin (s+1))→R) :
    (∑ u,v u) = ∑ S : Finset I, ∑ e : S→Fin s, v (filled S e) := by
  rw [← Equiv.sum_comp (earlyEquiv I s).symm v,Fintype.sum_sigma]
  simp only [early_inverse]

theorem sum_late_tail (v : (Fin s→Option (Fin (s+1)))→R) :
    (∑ w,v w) = ∑ f : Fin s→Option (Fin s), ∑ t : Finset (marks f), v (restore f t) := by
  rw [← Equiv.sum_comp (tailEquiv s).symm v,Fintype.sum_sigma]
  rfl

theorem sum_late (v : (Fin (s+1)→Option (Fin (s+1)))→R) :
    (∑ w,v w) = ∑ y : Option (Fin (s+1)), ∑ f : Fin s→Option (Fin s),
      ∑ t : Finset (marks f), v (Fin.cons y (restore f t)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => Option (Fin (s+1)))) v,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  exact sum_late_tail (fun w => v (Fin.cons y w))

theorem raw_step (x : R) (I : Type*) [Fintype I] [DecidableEq I] (s b : ℕ) :
    total x I (s+1) b =
    ∑ S : Finset I, ∑ f : Fin s→Option (Fin s), ∑ e : S→Fin s, ∑ y : Option (Fin (s+1)), ∑ t : Finset (marks f),
       weight x b (filled S e) (Fin.cons y (restore f t)) := by
  classical
  unfold total
  rw [sum_late (fun w => ∑ u : I→Fin (s+1), weight x b u w)]
  have early (w : Fin (s+1)→Option (Fin (s+1))) := sum_early (fun u : I→Fin (s+1) => weight x b u w)
  simp only [early]
  conv_lhs =>
    enter [2,y,2,f]; rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  conv_lhs =>
    enter [2,y]; rw [Finset.sum_comm]
  rw [sum_comm]

end
end Parking
