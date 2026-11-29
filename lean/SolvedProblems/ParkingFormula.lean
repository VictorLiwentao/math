module

public import SolvedProblems.ParkingEnumeration
public import SolvedProblems.ParkingCounts
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Parking
open Finset
noncomputable section
variable {R : Type*} [CommSemiring R] {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_F (x : R) (S : Finset I) (s b : ℕ) :
    (∑ f : Fin s→Option (Fin s), ∑ e : S→Fin s,
      ((((marks f).card+1).choose b:R)*reward x e f +
      ((marks f).card.choose b:R)*x*(∑ v : Fin s, reward x (attach v e) f))) =
    ∑ z∈range (s+1), (((z+1).choose b:R)*total x S s z +
      (z.choose b:R)*x*total x (Option S) s z) := by
  simp_rw [sum_add_distrib]
  congr 1
  · simp_rw [← mul_sum]
    exact group_marks x S s (fun z => ((z+1).choose b:R))
  · simp_rw [← mul_sum]
    have perm (f : Fin s→Option (Fin s)) : (∑ e : S→Fin s, ∑ v : Fin s, reward x (attach v e) f) =
        ∑ u : Option S→Fin s, reward x u f := by
      rw [sum_comm]; exact sum_attached (fun u => reward x u f)
    simp_rw [perm]
    exact group_marks x (Option S) s (fun z => (z.choose b:R)*x)

theorem total_count (x : R) (s : ℕ) (I : Type*) [Fintype I] [DecidableEq I] (b : ℕ) :
    total x I s b = count 1 x s (Fintype.card I) b := by
  classical
  induction s generalizing I b with
  | zero =>
    by_cases h : IsEmpty I
    · haveI := h
      have eq : ∀ (u : I→Fin 0) (f : Fin 0→Option (Fin 0)), legal u f := by
        intro u f j; simp [tally]
      simp [total,weight,reward,eq,marks,ex,count,eq_comm]
    · haveI := not_isEmpty_iff.mp h
      haveI : IsEmpty (I→Fin 0) := ⟨fun u => Fin.elim0 (u (Classical.arbitrary I))⟩
      have ne : Fintype.card I ≠ 0 := Fintype.card_ne_zero
      simp [total,count,ne]
  | succ s ih =>
    rw [raw_step]
    by_cases h : Fintype.card I ≤ b
    · simp_rw [head_choices x b _ _ _ h]
      simp_rw [sum_F,ih,Fintype.card_option,Fintype.card_coe]
      let V (j : ℕ) := ∑ z∈range (s+1), (((z+1).choose b:R)*count 1 x s j z +
          (z.choose b:R)*x*count 1 x s (j+1) z)
      change (∑ t : Finset I, V t.card) = _
      rw [sum_cards I V]
      unfold V
      simp [count,layer,h]
    · simp [weight_step,h,count,layer]

theorem scaled_count (D x : R) (s a b : ℕ) :
    count D (D*x) s a b = D^s * count 1 x s a b := by
  induction s generalizing a b with
  | zero =>
    by_cases h : a=0 ∧ b=0 <;> simp [count,h]
  | succ s ih =>
    by_cases h : a≤b
    · simp only [count,layer,h,ite_true,ih,mul_one,Finset.mul_sum,pow_succ]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro z _
      ring
    · simp [count,layer,h]

/-- A parking word has at most n-j entries at least j, for every j. This
is precisely the usual condition that the sorted zero-based preferences
are bounded by their positions. -/
def parking {n} (w : Fin n→Fin n) := ∀ j : ℕ, (univ.filter (fun i => j≤(w i).val)).card ≤ n-j

def excedances {n} (w : Fin n→Fin n) := (univ.filter (fun i => i<w i)).card

def wordSum (x : R) (n : ℕ) : R := by
  classical
  exact ∑ w : Fin n→Fin n, if parking w then x^(excedances w) else 0

theorem words_eq (x : R) (n : ℕ) : wordSum x n = total x (Fin 0) n 0 := by
  classical
  let pack (w : Fin n→Fin n) (i : Fin n) := some (w i)
  let full := {f : Fin n→Option (Fin n) // (marks f).card=0}
  have complete (f : full) (i : Fin n) : (f.val i).isSome := by
    by_contra hn
    have eq : f.val i=none := by simpa using hn
    have mem : i∈marks f.val := by simp [marks,eq]
    exact notMem_empty i ((Finset.card_eq_zero.mp f.2) ▸ mem)
  let E : (Fin n→Fin n) ≃ full :=
    { toFun := fun w => ⟨pack w,by simp [pack,marks]⟩
      invFun := fun f i => (f.val i).get (complete f i)
      left_inv := by intro w; rfl
      right_inv := by intro f; apply Subtype.ext; funext i; simp [pack] }
  have leg (w : Fin n→Fin n) (u : Fin 0→Fin n) : legal u (pack w) ↔ parking w := by
    unfold legal tally parking
    simp only [pack,Option.some.injEq,exists_eq_left',Finset.sum_empty,Finset.univ_eq_empty,
      zero_add,Finset.card_filter]
  have exc (w : Fin n→Fin n) : ex (pack w) = excedances w := by
    unfold ex excedances
    simp [pack]
  have packw (w : Fin n→Fin n) :
      (∑ u : Fin 0→Fin n, reward x u ((E w).val)) = if parking w then x^(excedances w) else 0 := by
    change (∑ u : Fin 0→Fin n, reward x u (pack w)) = _
    simp [reward,leg,exc]
  unfold wordSum total weight
  simp_rw [← packw]
  rw [Equiv.sum_comp E (fun f => ∑ u : Fin 0→Fin n, reward x u f.val)]
  rw [← Finset.sum_subtype (univ.filter (fun f : Fin n→Option (Fin n) => (marks f).card=0))
    (fun _ => by simp) (fun f => ∑ u : Fin 0→Fin n, reward x u f)]
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : (marks f).card=0 <;> simp [h]

end
end Parking
