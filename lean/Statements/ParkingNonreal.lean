module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

section

namespace Parking
open Finset
noncomputable section
variable {I X : Type*} [Fintype I]

theorem supp_ext {p q : Σ S : Finset I, S→X} (h : p.1=q.1)
    (e : ∀ i hi hj, p.2 ⟨i,hi⟩ = q.2 ⟨i,hj⟩) : p=q := by
  rcases p with ⟨s,f⟩
  rcases q with ⟨t,g⟩
  dsimp at h
  subst t
  congr 1
  funext i
  exact e i i.2 i.2

/-- Choose the places at which a function takes a value, then fill them. -/
def optional (I X : Type*) [Fintype I] : (I→Option X) ≃ (Σ S : Finset I, S→X) := by
  classical
  let supp (f : I→Option X) := univ.filter (fun i => (f i).isSome)
  let enc (f : I→Option X) : (Σ S : Finset I, S→X) :=
    ⟨supp f, fun i => (f i).get ((mem_filter.mp i.2).2)⟩
  let dec (p : Σ S : Finset I, S→X) (i : I) := if h : i∈p.1 then some (p.2 ⟨i,h⟩) else none
  refine ⟨enc, dec,?_,?_⟩
  · intro f; funext i
    cases h : f i <;> simp [enc,dec,supp,h]
  · rintro ⟨s,f⟩
    have hs : supp (dec ⟨s,f⟩) = s := by ext i; by_cases h : i∈s <;> simp [supp,dec,h]
    apply supp_ext hs
    intro i hi hj
    simp [enc,dec,hj]

def marks {s : ℕ} (f : Fin s→Option (Fin s)) := univ.filter (fun i => f i=none)

theorem marks_ext {s} {p q : Σ f : Fin s→Option (Fin s), Finset (marks f)} (e : p.1=q.1)
    (h : ∀ i hi hj, (⟨i,hi⟩ : marks p.1)∈p.2 ↔ (⟨i,hj⟩ : marks q.1)∈q.2) : p=q := by
  rcases p with ⟨f,t⟩
  rcases q with ⟨g,v⟩
  dsimp at e
  subst g
  congr 1
  ext i
  exact h i i.2 i.2

def shrink {s} (f : Fin s→Option (Fin (s+1))) (i : Fin s) := (f i).bind (finSuccEquiv s)

def restore {s} (g : Fin s→Option (Fin s)) (t : Finset (marks g)) (i : Fin s) : Option (Fin (s+1)) :=
  if h : i∈marks g then if (⟨i,h⟩ : marks g)∈t then none else some 0 else (g i).map Fin.succ

def oldMarks {s} (f : Fin s→Option (Fin (s+1))) : Finset (marks (shrink f)) :=
  univ.filter (fun i => f i.val=none)

theorem shrink_restore {s} (g : Fin s→Option (Fin s)) (t : Finset (marks g)) :
    shrink (restore g t)=g := by
  funext i
  cases h : g i with
  | none =>
    have hm : i∈marks g := by simp [marks,h]
    by_cases ht : (⟨i,hm⟩ : marks g)∈t <;> simp [shrink,restore,hm,ht]
  | some v =>
    have hm : i∉marks g := by simp [marks,h]
    simp [shrink,restore,hm,h]

theorem restore_shrink {s} (f : Fin s→Option (Fin (s+1))) :
    restore (shrink f) (oldMarks f)=f := by
  funext i
  cases h : f i with
  | none =>
    have hm : i∈marks (shrink f) := by simp [marks,shrink,h]
    have ht : (⟨i,hm⟩ : marks (shrink f))∈oldMarks f := mem_filter.mpr ⟨mem_univ _,h⟩
    simp [restore,hm,ht]
  | some x =>
    cases x using Fin.cases with
    | zero =>
      have hm : i∈marks (shrink f) := by simp [marks,shrink,h]
      have ht : (⟨i,hm⟩ : marks (shrink f))∉oldMarks f := fun e => by
        have he : f i=none := (mem_filter.mp e).2
        simp [h] at he
      simp [restore,hm,ht]
    | succ v =>
      have hm : i∉marks (shrink f) := by simp [marks,shrink,h]
      simp [restore,hm,shrink,h]

/-- When the least preference is removed, distinguish old reservations
from freshly zero preferences among the new reservations. -/
def tailEquiv (s : ℕ) :
    (Fin s → Option (Fin (s+1))) ≃ (Σ f : Fin s→Option (Fin s), Finset (marks f)) where
  toFun f := ⟨shrink f,oldMarks f⟩
  invFun p := restore p.1 p.2
  left_inv := restore_shrink
  right_inv := by
    rintro ⟨g,t⟩
    apply marks_ext (shrink_restore g t)
    intro i hi hj
    change (⟨i,hi⟩ : marks (shrink (restore g t)))∈oldMarks (restore g t) ↔ _
    simp only [oldMarks,mem_filter,mem_univ,true_and]
    simp [restore,hj]

end
end Parking

end

section

namespace Parking
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}

def filled (S : Finset I) (e : S→Fin s) (i : I) : Fin (s+1) :=
  if h : i∈S then (e ⟨i,h⟩).succ else 0

def earlyEquiv (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    (I→Fin (s+1)) ≃ (Σ S : Finset I, S→Fin s) :=
  (Equiv.arrowCongr (Equiv.refl I) (finSuccEquiv s)).trans (optional I (Fin s))

theorem early_inverse (S : Finset I) (e : S→Fin s) :
    (earlyEquiv I s).symm ⟨S,e⟩ = filled S e := by
  classical
  funext i
  by_cases h : i∈S <;> simp [earlyEquiv,optional,filled,Equiv.arrowCongr,h]

/-- Number of pending preferences at least j. An absent value in a late
car is a reservation from a previous step, hence contributes nothing. -/
def tally (j : ℕ) (u : I→Fin s) (f : Fin s→Option (Fin s)) : ℕ :=
  (∑ i, if j≤(u i).val then 1 else 0) +
   ∑ i, if ∃ v, f i=some v ∧ j≤v.val then 1 else 0

def legal (u : I→Fin s) (f : Fin s→Option (Fin s)) :=
  ∀ j : ℕ, tally j u f ≤ s-j

def ex (f : Fin s→Option (Fin s)) : ℕ :=
  ∑ i, if ∃ v, f i=some v ∧ i<v then 1 else 0

def attach (v : Fin s) (e : I→Fin s) : Option I→Fin s := fun i => i.elim v e

theorem tally_zero (u : I→Fin s) (f : Fin s→Option (Fin s)) :
    tally 0 u f ≤ s ↔ Fintype.card I ≤ (marks f).card := by
  have point (i : Fin s) :
      (if ∃ v, f i=some v ∧ 0≤v.val then 1 else 0) + (if f i=none then 1 else 0) = 1 := by
    cases h : f i <;> simp [h]
  have h : (∑ i,if ∃ v, f i=some v ∧ 0≤v.val then 1 else 0) +
      (∑ i,if f i=none then 1 else 0) = s := by
    rw [← Finset.sum_add_distrib]
    simp only [point,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  unfold tally marks
  rw [Finset.card_filter]
  simp only [Nat.zero_le,ite_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h ⊢
  omega

theorem early_sum (S : Finset I) (e : S→Fin s) (j : ℕ) :
    (∑ i, if j+1≤(filled S e i).val then 1 else 0) = ∑ i : S, if j≤(e i).val then 1 else 0 := by
  classical
  let w (i : I) := if j+1≤(filled S e i).val then 1 else 0
  change ∑ i,w i = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => show w x=0 by simp [w,filled,hx]), Finset.sum_subtype S (fun _ => Iff.rfl) w]
  apply Finset.sum_congr rfl
  intro i _; simp [w,filled]

theorem restore_tally (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (i : Fin s) (j : ℕ) :
    (∃ v, restore f t i=some v ∧ j+1≤v.val) ↔ ∃ v, f i=some v ∧ j≤v.val := by
  by_cases h : i∈marks f
  · have eq : f i=none := (mem_filter.mp h).2
    by_cases ht : (⟨i,h⟩ : marks f)∈t <;> simp [restore,h,ht,eq]
  · cases eq : f i with
    | none => exact False.elim (h (by simp [marks,eq]))
    | some x => simp [restore,h,eq]

theorem restore_ex (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (i : Fin s) :
    (∃ v, restore f t i=some v ∧ i.succ<v) ↔ ∃ v, f i=some v ∧ i<v := by
  by_cases h : i∈marks f
  · have eq : f i=none := (mem_filter.mp h).2
    by_cases ht : (⟨i,h⟩ : marks f)∈t <;> simp [restore,h,ht,eq]
  · cases eq : f i with
    | none => exact False.elim (h (by simp [marks,eq]))
    | some x => simp [restore,h,eq]

theorem mark_count (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (y : Option (Fin (s+1))) :
    (marks (Fin.cons y (restore f t))).card = (if y=none then 1 else 0) + t.card := by
  classical
  have rest : ∑ i : Fin s, (if restore f t i=none then 1 else 0) = t.card := by
    let w (i : Fin s) := if restore f t i=none then 1 else 0
    change ∑ i,w i = _
    have vanish (i : Fin s) (_ : i∈univ) (hi : i∉marks f) : w i=0 := by
      have ne : f i≠none := fun eq => hi (by simp [marks,eq])
      simp [w,restore,hi,ne]
    rw [← Finset.sum_subset (Finset.subset_univ (marks f)) vanish,
      Finset.sum_subtype (F := (marks f).fintypeCoeSort) (marks f) (fun i => Iff.rfl) w]
    have point (i : marks f) : w i = if i∈t then 1 else 0 := by
      by_cases ht : i∈t <;> simp [w,restore,i.2,ht]
    simp only [point]
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
  unfold marks
  rw [Finset.card_filter,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,rest]
  congr 1

end
end Parking

end

section

namespace Parking
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}

def droppedHead (y : Option (Fin (s+1))) := y.bind (finSuccEquiv s)

theorem tally_step (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (j : ℕ) :
    tally (j+1) (filled S e) (Fin.cons y (restore f t)) =
    (if ∃ v, droppedHead y=some v ∧ j≤v.val then 1 else 0) + tally j e f := by
  unfold tally
  rw [early_sum,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,restore_tally]
  have p : (∃ v, y=some v ∧ j+1≤v.val) ↔ ∃ v, droppedHead y=some v ∧ j≤v.val := by
    rcases y with _ | x
    · simp [droppedHead]
    · cases x using Fin.cases <;> simp [droppedHead]
  simp only [p]; omega

theorem ex_step (y : Option (Fin (s+1))) (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    ex (Fin.cons y (restore f t)) = (if (droppedHead y).isSome then 1 else 0) + ex f := by
  unfold ex
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,restore_ex]
  rcases y with _ | x
  · simp [droppedHead]
  · cases x using Fin.cases <;> simp [droppedHead]

theorem tally_attach (v : Fin s) (e : I→Fin s) (f : Fin s→Option (Fin s)) (j : ℕ) :
    tally j (attach v e) f = (if j≤v.val then 1 else 0) + tally j e f := by
  simp only [tally,Fintype.sum_option,attach,Option.elim,add_assoc]
  congr 2

theorem legal_step (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    legal (filled S e) (Fin.cons y (restore f t)) ↔
    Fintype.card I ≤ (if y=none then 1 else 0) + t.card ∧
    match droppedHead y with
    | none => legal e f
    | some v => legal (attach v e) f := by
  have zero := tally_zero (filled S e) (Fin.cons y (restore f t))
  rw [mark_count] at zero
  constructor
  · intro h
    refine ⟨zero.mp (by simpa using h 0),?_⟩
    cases eq : droppedHead y with
    | none =>
      intro j; have v := h (j+1)
      simpa [tally_step,eq] using v
    | some v =>
      intro j; have w := h (j+1)
      simpa [tally_step,eq,tally_attach] using w
  · rintro ⟨z,h⟩ (_|j)
    · simpa using zero.mpr z
    · rw [tally_step]
      cases eq : droppedHead y with
      | none =>
        simp [eq] at h ⊢
        exact h j
      | some v =>
        simp [eq] at h ⊢
        simpa [tally_attach] using h j

variable {R : Type*} [CommSemiring R]
def reward (x : R) (u : I→Fin s) (f : Fin s→Option (Fin s)) : R := by
  classical exact if legal u f then x^(ex f) else 0

def weight (x : R) (b : ℕ) (u : I→Fin s) (f : Fin s→Option (Fin s)) : R :=
  if (marks f).card=b then reward x u f else 0

def total (x : R) (I : Type*) [Fintype I] [DecidableEq I] (s b : ℕ) : R :=
  ∑ f : Fin s→Option (Fin s), ∑ u : I→Fin s, weight x b u f

theorem weight_step (x : R) (b : ℕ) (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    weight x b (filled S e) (Fin.cons y (restore f t)) =
    if Fintype.card I≤b ∧ (if y=none then 1 else 0)+t.card=b then
      match droppedHead y with
      | none => reward x e f
      | some v => x * reward x (attach v e) f
    else 0 := by
  classical
  unfold weight
  rw [mark_count]
  by_cases c : (if y=none then 1 else 0)+t.card=b
  · simp only [c,ite_true,and_true]
    by_cases h : Fintype.card I≤b
    · simp only [h,ite_true]
      unfold reward
      rw [legal_step,ex_step,c]
      simp only [h,true_and]
      cases d : droppedHead y with
      | none => simp
      | some v => by_cases hv : legal (attach v e) f <;> simp [hv,pow_add]
    · simp [reward,legal_step,c,h]
  · simp [c]

end
end Parking

end

section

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

end

section

namespace Parking
open Finset
variable {R : Type*} [CommSemiring R]

def layer (D Z : R) (s : ℕ) (p : ℕ→ℕ→R) (a b : ℕ) : R :=
  if a≤b then
    ∑ h ∈ range (a+1), (a.choose h:R) * ∑ z ∈ range (s+1),
      (((z+1).choose b:R)*D*p h z + (z.choose b:R)*Z*p (h+1) z)
  else 0

def count (D Z : R) : ℕ→ℕ→ℕ→R
  | 0,a,b => if a=0 ∧ b=0 then 1 else 0
  | s+1,a,b => layer D Z s (count D Z s) a b

theorem count_out (D Z : R) (s a b : ℕ) (h : b<a) : count D Z s a b=0 := by
  cases s with
  | zero => simp [count,show a≠0 by omega]
  | succ s => simp [count,layer,h.not_ge]

theorem map_count {T : Type*} [CommSemiring T] (F : R→+*T) (D Z : R) (s a b : ℕ) :
    F (count D Z s a b) = count (F D) (F Z) s a b := by
  induction s generalizing a b with
  | zero => by_cases h : a=0 ∧ b=0 <;> simp [count,h]
  | succ s ih =>
    by_cases h : a≤b <;> simp [count,layer,h,map_sum,ih]

end Parking

end

section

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

end

section

namespace Parking
open Finset
abbrev Values := ℤ × GaussianInt

/-- Simultaneous evaluation at -9 and -9+i, with one factor 45 per
preference value. Each table is checked against the exact recurrence. -/
def denom : Values := (45,45)
def numer : Values := (-9,⟨-9,1⟩)


end Parking

end

section

namespace Parking
open Finset
def table0 : List (List Values) :=
 [[(1,⟨1,0⟩)]]

def table1 : List (List Values) :=
 [[(45,⟨45,0⟩)],
 [(45,⟨45,0⟩),(45,⟨45,0⟩)]]

def table2 : List (List Values) :=
 [[(3645,⟨3645,45⟩)],
 [(5670,⟨5670,45⟩),(9720,⟨9720,45⟩)],
 [(2025,⟨2025,0⟩),(4050,⟨4050,0⟩),(6075,⟨6075,0⟩)]]

def table3 : List (List Values) :=
 [[(386370,⟨386325,17415⟩)],
 [(787320,⟨787275,23490⟩),(2099520,⟨2099475,39690⟩)],
 [(492075,⟨492075,6075⟩),(1421550,⟨1421550,14175⟩),(3171150,⟨3171150,22275⟩)],
 [(91125,⟨91125,0⟩),(273375,⟨273375,0⟩),(729000,⟨729000,0⟩),(1458000,⟨1458000,0⟩)]]

def table4 : List (List Values) :=
 [[(44910045,⟨44852535,5423715⟩)],
 [(119213370,⟨119139660,8868240⟩),(472523220,⟨472400910,22482315⟩)],
 [(106288200,⟨106272000,3991275⟩),(418263750,⟨418223250,12848625⟩),(1315808550,⟨1315743750,29087100⟩)],
 [(36085500,⟨36085500,546750⟩),(142701750,⟨142701750,1913625⟩),(510117750,⟨510117750,5740875⟩),(1400773500,⟨1400773500,12028500⟩)],
 [(4100625,⟨4100625,0⟩),(16402500,⟨16402500,0⟩),(61509375,⟨61509375,0⟩),(205031250,⟨205031250,0⟩),(512578125,⟨512578125,0⟩)]]

def table5 : List (List Values) :=
 [[(4527877320,⟨4485464145,1561876425⟩)],
 [(18292199220,⟨18228699720,2996724600⟩),(106989702120,⟨106835496795,10828456650⟩)],
 [(22798818900,⟨22775089950,1862953425⟩),(117501605100,⟨117421178175,7924266450⟩),(506356984800,⟨506175026400,24570112725⟩)],
 [(11248834500,⟨11246191875,469111500⟩),(56332746000,⟨56322540000,2096239500⟩),(260140369500,⟨260107655625,8178286500⟩),(948622185000,⟨948552018750,22930695000⟩)],
 [(2398865625,⟨2398865625,41006250⟩),(11957422500,⟨11957422500,188628750⟩),(56465606250,⟨56465606250,799621875⟩),(240477052500,⟨240477052500,2927846250⟩),(783875475000,⟨783875475000,7627162500⟩)],
 [(184528125,⟨184528125,0⟩),(922640625,⟨922640625,0⟩),(4428675000,⟨4428675000,0⟩),(19929037500,⟨19929037500,0⟩),(79716150000,⟨79716150000,0⟩),(239148450000,⟨239148450000,0⟩)]]

def table6 : List (List Values) :=
 [[(31963518945,⟨7176680595,416046204945⟩)],
 [(2471344139070,⟨2429432381970,944761200570⟩),(22672293426720,⟨22531093428870,4757679516195⟩)],
 [(4834983787875,⟨4813864040250,760721159250⟩),(31696974711450,⟨31603920666075,4153099331250⟩),(185161763580525,⟨184878913433400,17140986203625⟩)],
 [(3275802324000,⟨3271499948250,274447632375⟩),(20141879620500,⟨20121038604000,1521111534750⟩),(117026231125500,⟨116940764259000,7503323807250⟩),(555437686914000,⟨555196368413250,27324225912375⟩)],
 [(1021363171875,⟨1021055625000,45209390625⟩),(6162058395000,⟨6160491956250,253394021250⟩),(35642087116875,⟨35634861815625,1323288090000⟩),(189066778762500,⟨189038709984375,6059350040625⟩),(785460165631875,⟨785385284118750,20177892129375⟩)],
 [(149467781250,⟨149467781250,2767921875⟩),(896806687500,⟨896806687500,15684890625⟩),(5201478787500,⟨5201478787500,84513881250⟩),(28548346218750,⟨28548346218750,420724125000⟩),(141067691943750,⟨141067691943750,1818155615625⟩),(532105301250000,⟨532105301250000,5653019109375⟩)],
 [(8303765625,⟨8303765625,0⟩),(49822593750,⟨49822593750,0⟩),(290631796875,⟨290631796875,0⟩),(1627538062500,⟨1627538062500,0⟩),(8544574828125,⟨8544574828125,0⟩),(39874682531250,⟨39874682531250,0⟩),(139561388859375,⟨139561388859375,0⟩)]]

def table7 : List (List Values) :=
 [[(-203883236925480,⟨-216433524689775,95032358223615⟩)],
 [(155697502713120,⟨131960903953950,273822036905340⟩),(3719633106870720,⟨3611673733784175,1926032015854440⟩)],
 [(967457835786600,⟨952511737818600,286627615586100⟩),(7872258066098400,⟨7788871298218275,1966668545781900⟩),(63200070817891200,⟨62869226465027700,10646060276961450⟩)],
 [(921639862548000,⟨917329074593625,136972077907500⟩),(6775266907260000,⟨6749700104520000,920338435710000⟩),(48536258878494000,⟨48405485858009625,5624655217470000⟩),(297009652202460000,⟨296537457090780000,26106713748607500⟩)],
 [(388646124806250,⟨388065599325000,32796101643750⟩),(2771228323755000,⟨2767676674027500,219136091900625⟩),(19202209559145000,⟨19182304731735000,1380639119602500⟩),(124479111879810000,⟨124383702277080000,7749712228713750⟩),(649478571320115000,⟨649157622364226250,32330304117151875⟩)],
 [(83403021937500,⟨83373497437500,3836339718750⟩),(587408380312500,⟨587223852187500,25658635781250⟩),(4029531808275000,⟨4028446413843750,164374701300000⟩),(26432839030050000,⟨26427025656000000,982222542225000⟩),(158386822692750000,⟨158360350287937500,5160823551000000⟩),(738861093697500000,⟨738776904585750000,19864865999250000⟩)],
 [(8893332984375,⟨8893332984375,174379078125⟩),(62328064781250,⟨62328064781250,1170830953125⟩),(426730515468750,⟨426730515468750,7597945546875⟩),(2822549581125000,⟨2822549581125000,46932883312500⟩),(17650949223375000,⟨17650949223375000,268344489937500⟩),(99243019523250000,⟨99243019523250000,1336640545125000⟩),(425070825225750000,⟨425070825225750000,4826215011375000⟩)],
 [(373669453125,⟨373669453125,0⟩),(2615686171875,⟨2615686171875,0⟩),(17936133750000,⟨17936133750000,0⟩),(119574225000000,⟨119574225000000,0⟩),(765275040000000,⟨765275040000000,0⟩),(4591650240000000,⟨4591650240000000,0⟩),(24488801280000000,⟨24488801280000000,0⟩),(97955205120000000,⟨97955205120000000,0⟩)]]

def table8 : List (List Values) :=
 [[(-91616381718590655,⟨-97216466189758515,13355789317701615⟩)],
 [(-73597522573786230,⟨-85564018254613140,67887403844269590⟩),(1311798027344220,⟨-71383840594462890,698501084216926365⟩)],
 [(161314511259284550,⟨152116094812709250,100168021599881850⟩),(1586668738261512150,⟨1522848540825288000,850055750913895425⟩),(18911878675058740500,⟨18586854136827157500,6022171556401339125⟩)],
 [(248681531394454500,⟨245242889003457000,62377598871792000⟩),(2129734595134235250,⟨2105225504855671500,498181959505010250⟩),(18497174776106771250,⟨18343575330667908750,3714869171462484375⟩),(146310462473307097500,⟨145614231624527066250,21740308318842001875⟩)],
 [(139787608014146250,⟨139118352163486875,19852383040650000⟩),(1153700442744322500,⟨1148868507484091250,155241794159240625⟩),(9392275593978345000,⟨9359940436045695000,1160062988031590625⟩),(73296434382279378750,⟨73108535699886210000,7862794777588303125⟩),(476468816718032088750,⟨475686906634397266875,40541305001315090625⟩)],
 [(40206982624031250,⟨40141864494000000,3398393583843750⟩),(326304906860250000,⟨325829948074031250,26369611575187500⟩),(2600022486484012500,⟨2596737413836068750,197529821130290625⟩),(20045153050506393750,⟨20024261908827525000,1394566540724896875⟩),(143568413088382518750,⟨143454006980961243750,8776736169202771875⟩),(819065341598497312500,⟨818619993077260500000,41215577288336578125⟩)],
 [(6299618576343750,⟨6297119142890625,297665086359375⟩),(50691549607593750,⟨50673148462968750,2305017388546875⟩),(400495930503750000,⟨400365852015234375,17339757302812500⟩),(3077886288641062500,⟨3077018810853750000,124978531566656250⟩),(22574277587503406250,⟨22568989143378515625,840918367340015625⟩),(150777673987621781250,⟨150750080541234843750,4984993912969265625⟩),(780482038243865062500,⟨780380297941563984375,21755138843174343750⟩)],
 [(511179811875000,⟨511179811875000,10462744687500⟩),(4096164545156250,⟨4096164545156250,81086271328125⟩),(32264862599531250,⟨32264862599531250,613191572578125⟩),(248191250765625000,⟨248191250765625000,4484033437500000⟩),(1843516183125937500,⟨1843516183125937500,31238018942343750⟩),(12936878144481093750,⟨12936878144481093750,201724333261171875⟩),(81535002753654843750,⟨81535002753654843750,1137869446108359375⟩),(390820224859877812500,⟨390820224859877812500,4677584498812968750⟩)],
 [(16815125390625,⟨16815125390625,0⟩),(134521003125000,⟨134521003125000,0⟩),(1059352899609375,⟨1059352899609375,0⟩),(8172150939843750,⟨8172150939843750,0⟩),(61291132048828125,⟨61291132048828125,0⟩),(441296150751562500,⟨441296150751562500,0⟩),(2978749017573046875,⟨2978749017573046875,0⟩),(17872494105438281250,⟨17872494105438281250,0⟩),(80426223474472265625,⟨80426223474472265625,0⟩)]]

def table9 : List (List Values) :=
 [[(-27851589032560145280,⟨-29977496401008259755,-2959686927601991775⟩)],
 [(-45019769561158722480,⟨-50377736799123232230,10848470191081731450⟩),(-400863546491263267680,⟨-444621342437272496205,205886081125453333050⟩)],
 [(11176635651571747800,⟨6086697426017980650,31597211994219338850⟩),(121920404542276777200,⟨78569917360880484600,327313572866515095525⟩),(4005446817314483301600,⟨3724224321282471301050,3084080267529075095325⟩)],
 [(61835331924214200000,⟨59447545855731562500,26460152337893400000⟩),(598712151134208168000,⟨578576859528253331250,246470147952939418500⟩),(6202904009214037896000,⟨6050308061918839376250,2215647580831638799500⟩),(64989328082140638864000,⟨64131067017035272777500,16294780768067959248000⟩)],
 [(48124627359138675000,⟨47514256124572096875,10839843472112268750⟩),(450876672024043500000,⟨445753762438142953125,97561856045584968750⟩),(4232157562545184935000,⟨4191793483764930885000,851880106234664150625⟩),(39258277171048470600000,⟨38977635215872145334375,6890651997038528146875⟩),(317652732311010303240000,⟨316226837156971122821250,43546485977104035915000⟩)],
 [(17966920585497862500,⟨17880225975777909375,2464881849725062500⟩),(165315392963675325000,⟨164587777817535309375,21858946459269187500⟩),(1505465829929650050000,⟨1499628579996841003125,188728820251316437500⟩),(13438887696162775350000,⟨13395393267901554318750,1553547592948375406250⟩),(113715426863898299250000,⟨113432712133041485578125,11575505245807032187500⟩),(788112496771211643300000,⟨786783794258660016206250,65641371054657267375000⟩)],
 [(3753160200968062500,⟨3746735552592703125,317134568558390625⟩),(34170269205774937500,⟨34116213659548640625,2793209155310812500⟩),(307006281614131875000,⟨306567232711471406250,24028647526627031250⟩),(2702683589037288750000,⟨2699296838938245937500,199450557213073593750⟩),(22944382463030234625000,⟨22920297100551883406250,1559779304500268859375⟩),(180007826374908573750000,⟨179859603246250632187500,10877223499914221718750⟩),(1116251141437671367500000,⟨1115596824639112524375000,56739742806949320937500⟩)],
 [(448197078211875000,⟨448003517435156250,21604073101875000⟩),(4055202899704687500,⟨4053568095847265625,189741874907812500⟩),(36193911702505312500,⟨36180498090146484375,1632129878815312500⟩),(316952334117984375000,⟨316846529612332031250,13639757111859375000⟩),(2697013205905162500000,⟨2696224419583171875000,109242354301762500000⟩),(21866540259576262500000,⟨21861148642824234375000,817278049813837500000⟩),(161059729017449812500000,⟨161028030712475109375000,5394779191343812500000⟩),(916113055416335325000000,⟨915980216433939843750000,26307014540735025000000⟩)],
 [(28602528289453125,⟨28602528289453125,605344514062500⟩),(257876762990625000,⟨257876762990625000,5313579623437500⟩),(2294558380553906250,⟨2294558380553906250,45787586438671875⟩),(20065354607629687500,⟨20065354607629687500,385100001696093750⟩),(171306444034546875000,⟨171306444034546875000,3133330465289062500⟩),(1411639193013187500000,⟨1411639193013187500000,24303909634593750000⟩),(10983261901137468750000,⟨10983261901137468750000,174946582379109375000⟩),(76679691795933187500000,⟨76679691795933187500000,1102274516076468750000⟩),(406600612004045250000000,⟨406600612004045250000000,5081703079930875000000⟩)],
 [(756680642578125,⟨756680642578125,0⟩),(6810125783203125,⟨6810125783203125,0⟩),(60534451406250000,⟨60534451406250000,0⟩),(529676449804687500,⟨529676449804687500,0⟩),(4540083855468750000,⟨4540083855468750000,0⟩),(37834032128906250000,⟨37834032128906250000,0⟩),(302672257031250000000,⟨302672257031250000000,0⟩),(2270041927734375000000,⟨2270041927734375000000,0⟩),(15133612851562500000000,⟨15133612851562500000000,0⟩),(75668064257812500000000,⟨75668064257812500000000,0⟩)]]

def table10 : List (List Values) :=
 [[(-5599231794838044217755,⟨-6187900288483230252705,-3675848617522541070405⟩)],
 [(-16173831939161716630530,⟨-18211117052396285088480,-1684932135341578885530⟩),(-248319442208367388934280,⟨-271538122599855424423980,30276606981965136985845⟩)],
 [(-7813265901721182886275,⟨-10358899321848501828150,8256254344407616119750⟩),(-111866388378797399718150,⟨-138227224779715365979650,103117005723577375675125⟩),(-254327816279931705767025,⟨-472538864993708263247775,1374591889519843215175875⟩)],
 [(12550996141372382139000,⟨11052111578563710229500,10420936879784315125500⟩),(130992624403628165379000,⟨116253554429031968794500,110876650362345659474250⟩),(1584797869990404158220000,⟨1451057736077903948073750,1189577452884734949024375⟩),(24228217733821228609542000,⟨23300418894598004641854750,11064295620855502720979625⟩)],
 [(15673034536881944906250,⟨15189896924761959140625,5503750376368652859375⟩),(163572274400203808145000,⟨158922132916437417571875,56104689186846517815000⟩),(1734136456311171514991250,⟨1691515746728633799450000,564335216655001107963750⟩),(18893958303765598097040000,⟨18542962812931766517909375,5396139726343376411317500⟩),(192100298170235716782011250,⟨189941673941788461373068750,41652913937295258776778750⟩)],
 [(7626467917127904637500,⟨7535910773593397700000,1594483883925740184375⟩),(78407193557656363500000,⟨77543486721561973500000,15941832329967099890625⟩),(803624497867977695100000,⟨795682576771791906318750,156571309439863235943750⟩),(8187275603112520136062500,⟨8118701299124604424968750,1485163372480772772093750⟩),(81032021583886486420987500,⟨80508317773061390537925000,12979412211123338697393750⟩),(680777026262911361009700000,⟨677834449863843563599950000,88289152500165080319168750⟩)],
 [(2037609792306693281250,⟨2027760194102324062500,272178554382949921875⟩),(20721857052927195562500,⟨20628238311828823921875,2693394888361984687500⟩),(208959801250329373218750,⟨208095970341154324078125,26178133212212823984375⟩),(2080046341684001364750000,⟨2072422719114441447796875,247366666873779063046875⟩),(20198631774052392230531250,⟨20136047721722987840296875,2224700327762619107343750⟩),(184403992507087092575062500,⟨183954337213399041356156250,18081381256798935447421875⟩),(1362210096188113727831718750,⟨1359858164772165995406093750,111834532314233596172812500⟩)],
 [(323394894712248750000,⟨322818566378560312500,27300672135493593750⟩),(3264898517161863750000,⟨3259423451800224843750,268640488333541953125⟩),(32626671930692488125000,⟨32575943710659442500000,2598964794171452812500⟩),(321420274224956184375000,⟨320966235134990346093750,24549061235694331640625⟩),(3097417010964419773125000,⟨3093552910828077062343750,223653932465417235703125⟩),(28708215651367091589375000,⟨28677834968457238613437500,1919161445700798198281250⟩),(244884979531631696726250000,⟨244677519498101233796718750,14687575745109082251328125⟩),(1641246335485273898516250000,⟨1640223254253251063542500000,84219977714660593821562500⟩)],
 [(30412659722628515625,⟨30398635908052734375,1488693496208203125⟩),(305573067942637500000,⟨305439690368039062500,14606357779814062500⟩),(3037845927094526953125,⟨3036604483202062500000,141080381758378125000⟩),(29779644910828218750000,⟨29768412154840400390625,1334632560698654296875⟩),(286252448260281556640625,⟨286154647119077080078125,12267299767350779296875⟩),(2671303088766619743750000,⟨2670497079709388941406250,108082822568588163281250⟩),(23720689617677889373828125,⟨23714585062509631183593750,889958061816912583593750⟩),(190977666168267357243750000,⟨190937745970818552052734375,6472777076509600325390625⟩),(1183972036925970080384765625,⟨1183784717136867145576171875,34867324821900582087890625⟩)],
 [(1566328930136718750,⟨1566328930136718750,34050628916015625⟩),(15690529804500000000,⟨15690529804500000000,333696163376953125⟩),(155543272888359375000,⟨155543272888359375000,3223459537382812500⟩),(1521559163237941406250,⟨1521559163237941406250,30572924682726562500⟩),(14625494233264863281250,⟨14625494233264863281250,283085578598115234375⟩),(137215453773056132812500,⟨137215453773056132812500,2536647001937138671875⟩),(1242119844026333367187500,⟨1242119844026333367187500,21681311194390535156250⟩),(10611012730385450917968750,⟨10611012730385450917968750,172138891109866347656250⟩),(81276143829783681339843750,⟨81276143829783681339843750,1198239822331173439453125⟩),(472308846026063510390625000,⟨472308846026063510390625000,6121984671668615712890625⟩)],
 [(34050628916015625,⟨34050628916015625,0⟩),(340506289160156250,⟨340506289160156250,0⟩),(3371012262685546875,⟨3371012262685546875,0⟩),(32961008790703125000,⟨32961008790703125000,0⟩),(317249709610517578125,⟨317249709610517578125,0⟩),(2991211547756308593750,⟨2991211547756308593750,0⟩),(27419439187766162109375,⟨27419439187766162109375,0⟩),(241291064852342226562500,⟨241291064852342226562500,0⟩),(1990651285031823369140625,⟨1990651285031823369140625,0⟩),(14598109423566704707031250,⟨14598109423566704707031250,0⟩),(80289601829616875888671875,⟨80289601829616875888671875,0⟩)]]

def table11 : List (List Values) :=
 [[(55721807832245857261920,⟨39355724942954423983125,-1974276779358553506991935⟩)],
 [(-4199562914731567112854080,⟨-4757669844293458656339750,-2611172056839097537366560⟩),(-102638757462037001358238080,⟨-112863374901703468086564375,-18284528704951804281595560⟩)],
 [(-5723865741960810542700000,⟨-6853003854701717531148750,1221671900281718830974750⟩),(-87539722069206787363224000,⟨-101651786029487648857683375,18123119134843430082620250⟩),(-970021144044323518885956000,⟨-1121498840501573930535236625,468554691399809155795422000⟩)],
 [(923331586103919343116000,⟨60650579603668423446000,3705328042748469214515000⟩),(7188036919002093386448000,⟨-2556019818718793086605750,43815816441594416585407500⟩),(87632153461441811787624000,⟨-17411806070943209560571625,555783785587324512020160000⟩),(5705640953019507833423424000,⟨4806953092141319109758594625,6700959170116876898773470000⟩)],
 [(4617454458068447985450000,⟨4271248154150004263428125,2620440742151740258040625⟩),(52694120898873563137740000,⟨48923162468734254758510625,29762878945238260355205000⟩),(614268573564914141588820000,⟨574511874915170683559722500,339683550131983846614643125⟩),(7754058647031264619208760000,⟨7369320708824405468850348750,3808634660781058813210920000⟩),(102374876161502441550475380000,⟨99524714675504548153391330625,35994081652768495136849647500⟩)],
 [(3081554145533356197750000,⟨2999849921028681983015625,954508232599877821781250⟩),(34941560343589988838000000,⟨34066188234271329724546875,10622474113543660526062500⟩),(396995518011458804492700000,⟨387869866859704534949390625,117173200072163435494087500⟩),(4545446982674332193674200000,⟨4455017886091663768120593750,1266480058163994291610181250⟩),(52128972018016413386207400000,⟨51324078306013903802692968750,12882271346867028466574550000⟩),(532900906610530497438690000000,⟨527530493545976642407540453125,104769657207705057286639781250⟩)],
 [(1041289952303487741750000,⟨1029543295824726907218750,206123949565672816125000⟩),(11695573950926886150750000,⟨11570759125634014205203125,2266377147487214399109375⟩),(130780969355409833304000000,⟨129485882747835462707437500,24611995699264591779937500⟩),(1453843022477675845747500000,⟨1440892425844523253615468750,261942013043929235098125000⟩),(15964213320090444059905500000,⟨15842583924294298402945968750,2683492296066390428851359375⟩),(168227860331494832144967000000,⟨167215885144424487765586687500,25226567075083094978660437500⟩),(1476708927434566694686948500000,⟨1470485137954810579318578656250,183995903895047584427731078125⟩)],
 [(209510113567732413750000,⟨208498059229967408671875,27402954866337346875000⟩),(2335769228746561072500000,⟨2325059521407300460781250,299060546875756903125000⟩),(25856624942843372111250000,⟨25745640256503003586640625,3221222619503324615625000⟩),(283466157378813767970000000,⟨282349441406714566530937500,34049776910965291434375000⟩),(3060888714920617243132500000,⟨3050136451602575599664531250,349533452806704021206250000⟩),(32118995865140084835360000000,⟨32022586029984846523110000000,3410377104821077054800000000⟩),(314875941857726893316235000000,⟨314117504886966145816789687500,30031481217487658403487500000⟩),(2474755097976497957362740000000,⟨2470389576669049632678821250000,201181018464433623044250000000⟩)],
 [(26135543880185913281250,⟨26087520235187921484375,2203894267985351953125⟩),(289809773306169131250000,⟨289302435279622378125000,23941391707322500781250⟩),(3187404428756003662500000,⟨3182143527591020163281250,256754955133693135546875⟩),(34680057635436700893750000,⟨34626833037448969978125000,2706513402097148252343750⟩),(371649499242229204171875000,⟨371129032396412812300781250,27846844086571489740234375⟩),(3890513758919938464037500000,⟨3885669837060397752065625000,276253380933789363426562500⟩),(39085414360524177543450000000,⟨39043698465935910451725000000,2580613305803633916900000000⟩),(360191572080283572634575000000,⟨359878650782431382580318750000,21502051121251603271728125000⟩),(2595553609503409441905600000000,⟨2593849657564569300692175000000,134384227565736641452762500000⟩)],
 [(1985832678382031250000,⟨1984867910562744140625,98406317567285156250⟩),(21936831653860171875000,⟨21926641435646572265625,1066097950857316406250⟩),(240268102238195718750000,⟨240162248669744179687500,11408976484097062500000⟩),(2603161863668392031250000,⟨2602085349251808984375000,120193544377939921875000⟩),(27800677819893769031250000,⟨27790029389176972382812500,1240201050226161187500000⟩),(290978766809510020312500000,⟨290877329531960824218750000,12434328090368317968750000⟩),(2954484048642589699875000000,⟨2953568304903018637968750000,119521363388659292250000000⟩),(28513143535758522903000000000,⟨28505531694073845898125000000,1074097108475888942250000000⟩),(249082840337508479947500000000,⟨249028042554700783846875000000,8533536425241612345000000000⟩),(1671521642603426260899000000000,⟨1671237092486612006122500000000,50311760529129464200500000000⟩)],
 [(84275306567138671875,⟨84275306567138671875,1872784590380859375⟩),(928560650539746093750,⟨928560650539746093750,20260124205029296875⟩),(10144295265401542968750,⟨10144295265401542968750,216664151792607421875⟩),(109662093461763281250000,⟨109662093461763281250000,2284116187686328125000⟩),(1169677512374553984375000,⟨1169677512374553984375000,23645710136890898437500⟩),(12257221235200024218750000,⟨12257221235200024218750000,239023156764019921875000⟩),(125341125049890921093750000,⟨125341125049890921093750000,2338955406568149609375000⟩),(1236312172027278118125000000,⟨1236312172027278118125000000,21842168726233397812500000⟩),(11502753092921504868750000000,⟨11502753092921504868750000000,189617601042100546875000000⟩),(95897664763806402652500000000,⟨95897664763806402652500000000,1445169696847279121250000000⟩),(605987835377984358862500000000,⟨605987835377984358862500000000,8104317314506898006250000000⟩)],
 [(1532278301220703125,⟨1532278301220703125,0⟩),(16855061313427734375,⟨16855061313427734375,0⟩),(183873396146484375000,⟨183873396146484375000,0⟩),(1985832678382031250000,⟨1985832678382031250000,0⟩),(21182215236075000000000,⟨21182215236075000000000,0⟩),(222413259978787500000000,⟨222413259978787500000000,0⟩),(2287679245496100000000000,⟨2287679245496100000000000,0⟩),(22876792454961000000000000,⟨22876792454961000000000000,0⟩),(219617207567625600000000000,⟨219617207567625600000000000,0⟩),(1976554868108630400000000000,⟨1976554868108630400000000000,0⟩),(15812438944869043200000000000,⟨15812438944869043200000000000,0⟩),(94874633669214259200000000000,⟨94874633669214259200000000000,0⟩)]]

def table12 : List (List Values) :=
 [[(730610362113606491365992645,⟨858432667210704760529292435,-712690963104771891718874235⟩)],
 [(-661492089878933803514605830,⟨-669954898860703577100597690,-1475699660061771519698697810⟩),(-28305081863086616670451386780,⟨-31260462819629170059186332940,-21957309446102668028359424835⟩)],
 [(-2757252683090203423726841100,⟨-3174963253617851663606075250,-417580272808879080229429950⟩),(-41407115523693718324465827450,⟨-47666397288459373821039976875,-7218866585530131565898059650⟩),(-722446971822488485441344725550,⟨-813973629201756659721641557125,47705613242417751609066315150⟩)],
 [(-1073035088194054386657604500,⟨-1527674927593130554521447000,1090639542557514594171078000⟩),(-15147737930802908280932399250,⟨-20939504278233325726874988000,13656544330748927003609955750⟩),(-248959895866293800747733851250,⟨-322661627605882049007440970000,202547409563269122099662778750⟩),(-1369611125674760256577512070500,⟨-2153268179094380909534148978000,3431800859562020961769262753250⟩)],
 [(1058206370282795999052669375,⟨829101191254797811840925625,1160084850050581608621403125⟩),(12972558722327003454775402500,⟨10187105045946878799741521250,14426417223259966751058534375⟩),(158033141440629931360781938125,⟨124638908372152572863763444375,183413872592808996233390231250⟩),(2256998260834823633168747186250,⟨1879685953440188528752924033125,2393067404484598233176632912500⟩),(43911669568917631571912219056875,⟨40548052224931819521880556656875,28014921156354923280382030715625⟩)],
 [(1163692159002646764767437500,⟨1097047110870310095608062500,536822605786111771089093750⟩),(14394773519432275476053250000,⟨13601606154204723161854781250,6569131688220575814869390625⟩),(178538762862671213981477475000,⟨169263365172278159769361143750,80330533063221996578149340625⟩),(2255207334707975185932699712500,⟨2150672030382135013188572981250,977872342069233095577072300000⟩),(29664494197545351858215561662500,⟨28587127565702502075478623862500,11499507006939511399808072325000⟩),(374308029455497980578680280625000,⟨365806490855984803339646236031250,111880621165535350922501308828125⟩)],
 [(506178287505741439641375000,⟨494145196892943774193828125,143584798379846474419312500⟩),(6217711176761162785703812500,⟨6076161445534703068477500000,1736327865517011392868562500⟩),(76241024353549940887755562500,⟨74605110341806481724665156250,20845809852782435480186437500⟩),(934816424424410642488144875000,⟨916446311462592872896761562500,247295230459025480285252484375⟩),(11468156960047880780451371250000,⟨11272338476884042887609198984375,2859717179455898646129281015625⟩),(138429581001581860080668598937500,⟨136555336441838448723784093593750,30895313193206767765936182093750⟩),(1445749812380680633605716090437500,⟨1432269960314707518286787458593750,264938579831441653374995429625000⟩)],
 [(126602199761084551788750000,⟨125231067519820129493437500,24033360911101009800468750⟩),(1544568962279734378791562500,⟨1528548711981702671255625000,288243732840213976599375000⟩),(18758386290433472724467812500,⟨18574317728305494478363125000,3424530460510070720136562500⟩),(226536486563884861745775000000,⟨224472040016906058477665625000,40134544639852887940542187500⟩),(2712913892956471552476834375000,⟨2690605606676812225335682031250,460122532419630429699331640625⟩),(31928699655103435542143468437500,⟨31702265741611749488934356718750,5064504891990127346822652421875⟩),(357311650013589993664090148437500,⟨355273215850799494716958664062500,50991261923420758505974844531250⟩),(3284995092465226514788830301875000,⟨3271384656108157108216978136250000,397259995472821548631468501875000⟩)],
 [(19907769052930329123046875,⟨19811766847732618500000000,2560065079079642150390625⟩),(241552588239742100737500000,⟨240435278730851880487500000,30531098592697574707031250⟩),(2913265663722321319248046875,⟨2900462896096177634701171875,360443508529394699349609375⟩),(34864450281963473510179687500,⟨34720783796789080675664062500,4197742129807763091275390625⟩),(412757248819831857009151171875,⟨411191715595407624900766406250,47943399117299100553054687500⟩),(4804053258355591445883900000000,⟨4787722138256757721302946875000,531287368049370079701544921875⟩),(54165469311494345724357301171875,⟨54006679739325563244710187890625,5589735336738101475309304687500⟩),(567708363404272991450969029687500,⟨566351223228877882411791787500000,53019763203237304602659273437500⟩),(4735765379139495830235556266796875,⟨4727245858702011595227127120312500,382402841782420744013330419921875⟩)],
 [(2004129920032567910156250,⟨2000357723259993867187500,168814210402925859375000⟩),(24215779855013652210937500,⟨24171968912964395167968750,2005602398619286306640625⟩),(290627720134548659859375000,⟨290126149712489713992187500,23587261486269444035156250⟩),(3458376534803300870730468750,⟨3452739123494445067582031250,273809080088872703033203125⟩),(40691733690579515252824218750,⟨40629897570260659382964843750,3123549170168960637826171875⟩),(471210724664647754978671875000,⟨470554825272060246401250000000,34770704219528437094062500000⟩),(5323858125644608980289523437500,⟨5317231475170709885167769531250,373100559999342792041302734375⟩),(57620869184429824857257566406250,⟨57558836013915206646014906250000,3769003971473808680314839843750⟩),(570501863979708667401463675781250,⟨569994901647563954347201828125000,33961154162147280056353816406250⟩),(4399577208094940795526937945312500,⟨4396557319727492507700907722656250,229714242462319866595494591796875⟩)],
 [(125603916907663476562500,⟨125540242231590527343750,6286937869908544921875⟩),(1512956271842310058593750,⟨1512217373194832519531250,74507032396856689453125⟩),(18096347094108895722656250,⟨18087885444722008007812500,874329031080301992187500⟩),(214574582647410108046875000,⟨214479261861632676562500000,10134970432571634257812500⟩),(2516244615112515032812500000,⟨2515193007406792926855468750,115651881197550998876953125⟩),(29076387571823088741503906250,⟨29065098122580662990332031250,1292602968504726141357421875⟩),(329142089230950839251464843750,⟨329025292153383231043945312500,14038486470743481997558593750⟩),(3612061671412021872746835937500,⟨3610915377198067658323828125000,146193907848430196894941406250⟩),(37640272698592508654144648437500,⟨37629897889626063863218652343750,1423810535752823392419521484375⟩),(354551069271481693311166699218750,⟨354469540232345879646489550781250,12267804671517311841240087890625⟩),(2560384104471391142476171582031250,⟨2559920017395501441086310351562500,78559644073734430884759375000000⟩)],
 [(4468123526359570312500,⟨4468123526359570312500,101130367880566406250⟩),(53700225344580761718750,⟨53700225344580761718750,1196709353253369140625⟩),(640844753919534667968750,⟨640844753919534667968750,14028007847675537109375⟩),(7582405624232190820312500,⟨7582405624232190820312500,162562469533106835937500⟩),(88767051695789860546875000,⟨88767051695789860546875000,1857237754230384960937500⟩),(1025244619535707636816406250,⟨1025244619535707636816406250,20838683037776222021484375⟩),(11632121403900126283300781250,⟨11632121403900126283300781250,228351226062427933447265625⟩),(128760222534731791488281250000,⟨128760222534731791488281250000,2422960986185924400878906250⟩),(1374417669694479488892773437500,⟨1374417669694479488892773437500,24544880268680486779980468750⟩),(13833301302530680045358496093750,⟨13833301302530680045358496093750,231299082193532801129736328125⟩),(124687599164081656913572558593750,⟨124687599164081656913572558593750,1915721899835017056942919921875⟩),(851180817174949232066304492187500,⟨851180817174949232066304492187500,11698277115438380089979296875000⟩)],
 [(68952523554931640625,⟨68952523554931640625,0⟩),(827430282659179687500,⟨827430282659179687500,0⟩),(9860210868355224609375,⟨9860210868355224609375,0⟩),(116529764807834472656250,⟨116529764807834472656250,0⟩),(1363398248251663330078125,⟨1363398248251663330078125,0⟩),(15754824202019220703125000,⟨15754824202019220703125000,0⟩),(179211125297968635498046875,⟨179211125297968635498046875,0⟩),(1996923967605936224121093750,⟨1996923967605936224121093750,0⟩),(21633342982397642427978515625,⟨21633342982397642427978515625,0⟩),(224986767016935481250976562500,⟨224986767016935481250976562500,0⟩),(2193620978415120942197021484375,⟨2193620978415120942197021484375,0⟩),(19011381812931048165707519531250,⟨19011381812931048165707519531250,0⟩),(123573981784051813077098876953125,⟨123573981784051813077098876953125,0⟩)]]

def table13 : List (List Values) :=
 [[(405366703848934761745994469120,⟨518726606110621469925604555095,-120167851151128484839145703975⟩)],
 [(16039884338026403176147216320,⟨141461097608809388905569060570,-565747499430402883132221551700⟩),(-949685745785318267758415268480,⟨-502082285478407429131852667955,-13936670902101604238112358950300⟩)],
 [(-1170606423677733490081033252800,⟨-1273561117319082442152250110150,-527131883494101995822951713350⟩),(-14356078413015650435356089931200,⟨-16189427663684738876952221483475,-10151042640623234702928496013400⟩),(-366504172033048549052267595081600,⟨-410674068797180671896257343601800,-103361048867815484501991335134950⟩)],
 [(-964091465425674569776847400000,⟨-1179438890621244780291886125000,172778009025635907501622387500⟩),(-12878072469624548731771790424000,⟨-15891663238776507118142218286250,1810905134778836927695755274500⟩),(-222191524689281459644294175112000,⟨-267169912455825983081589750568125,30631021517718250767882825043500⟩),(-3045863558549816742841473597264000,⟨-3653763630192808343852511526942500,1233979504876140598629828170644500⟩)],
 [(32003279152282543539745800000,⟨-108980954290042333557576496875,461256310787418548965689159375⟩),(407021629715752295473947000000,⟨-1477453915540091006418321281250,6161494921549787463683387203125⟩),(-1305044801854977594559302720000,⟨-26657865473216743806570577254375,84972478200895265789650085533125⟩),(-61082402639579194855181605560000,⟨-393666753668616356916657186725625,1278903706650172873969385190840000⟩),(9832668619489543870513588907280000,⟨6250885733801877943628567453917500,19162406972489871732571468680283125⟩)],
 [(387473955044120437935890700000,⟨337157609259894268264448793750,283838602609936316893172906250⟩),(5192670721027076416523604600000,⟨4534814207455004879348425396875,3775804452371986338945678750000⟩),(69242450522982495226501962600000,⟨60707038415471094879127795443750,50479886924995481688537468843750⟩),(939657213735788018443820009400000,⟨831247500333543520126434164915625,682752239469079096437732008812500⟩),(13975870274999991864794157251400000,⟨12689189681689934875764399186478125,9223577563876432638761386643062500⟩),(226978353437963469551840619061200000,⟨214986330904492920564813565344543750,107997264833498220290010954633000000⟩)],
 [(232788607883109482475332250000,⟨221677399381151005253826046875,93815117118851843639901375000⟩),(3102194557846507374850252500000,⟨2958823993550387357846562890625,1236095957146549883711231953125⟩),(41295977914500291554976609000000,⟨39467465486218589921721479812500,16238544854887217218193140500000⟩),(551415277238423853476765241000000,⟨528559074192479283427372144171875,212454066972376480151280485671875⟩),(7452993249610669953264293559000000,⟨7178521919616980192753730403171875,2747327450016180032468880973312500⟩),(102219590497219135633580697243000000,⟨99213990356941876290392205686578125,33918507849413950251076404502875000⟩),(1279012696531356291811221763062000000,⟨1253820495653449988114182200258656250,341862944262526919220489861649312500⟩)],
 [(72519288835377614519205000000,⟨70932944474193984164574609375,19264987946523305982720937500⟩),(960625060121005929262035000000,⟨940327389668705799855983203125,251818677121183032033762187500⟩),(12689134207910292674567295000000,⟨12432679802085187344333476953125,3271316075644204558660969687500⟩),(167189462358263604546282720000000,⟨164009007725164963787207573437500,42129222200775238066901049375000⟩),(2197664184917190128158446165000000,⟨2159382889998539296510290155859375,534753273382821798440036115937500⟩),(28726947963812039453640774315000000,⟨28290009453052818696808539758203125,6589947421526037284944950184687500⟩),(364653067561223588130229327665000000,⟨360176686021248194974060741988671875,75451895404186878000008643822187500⟩),(3921747380469298211313000764970000000,⟨3887232402899626865625819091549218750,681775768291428949103235973186875000⟩)],
 [(14022608674686413365434375000,⟨13875687279946951172500781250,2575226319501658384311328125⟩),(184786919307070084383750000000,⟨182917263608935847462636718750,33459184171852176312316406250⟩),(2424693317985574744993171875000,⟨2401197527221611925092644531250,431446704047508582920935546875⟩),(31652243981622342904962150000000,⟨31361968424539917331225316015625,5507285318896987598819101171875⟩),(410400715327452132179826487500000,⟨406901166909294458199028542187500,69274731402162929437254341015625⟩),(5264998507870025752163553075000000,⟨5224358232055853501042054067187500,851119547837176570547045946093750⟩),(66102310173169710816366163162500000,⟨65658955983884034662965852525781250,10018601052372508435427515601953125⟩),(783475071654763446630679842975000000,⟨779181760110729826156001012592187500,107601245695712235185003701877343750⟩),(7547848474436735031941493265650000000,⟨7516935348990085189765299472790625000,892157425368692425254793083782812500⟩)],
 [(1772702729433163718226562500,⟨1764171854448027374935546875,224811949177840374843750000⟩),(23261429617653076229671875000,⟨23153249706707863185257812500,2907986674965409519277343750⟩),(303658538870525520249562500000,⟨302303151960545453105285156250,37311531700563801816328125000⟩),(3938694149056526711666718750000,⟨3921975205035562631695429687500,473765367750875745921386718750⟩),(50663359267190558770063218750000,⟨50461389928977001842735123046875,5931749130788009824147617187500⟩),(644049771671585076425962312500000,⟨641680203251425938092753660156250,72792410784366614455025859375000⟩),(8036074515356195147880651000000000,⟨8009452619164942877062557562500000,866061630698410598477056875000000⟩),(96878840723923864655176076250000000,⟨96599860762273026690133384453125000,9774045134614481219900296875000000⟩),(1081252234649178505101780837000000000,⟨1078678564653320053303279037625000000,99352427536891619656617082500000000⟩),(9548589262614585480787381794000000000,⟨9531097818592395793609223570250000000,767537528593342521736891890000000000⟩)],
 [(147093108778605032226562500,⟨146810820211727744531250000,12377523639438608642578125⟩),(1923687534086574368554687500,⟨1920115516024056388623046875,159595056991418798144531250⟩),(25015382929128354945468750000,⟨24970696725605595364335937500,2040963680746451366279296875⟩),(323039026334209606320937500000,⟨322487917164261078223359375000,25834394289538418281523437500⟩),(4134920573281461636738515625000,⟨4128246853371701497787519531250,322727338755980752301982421875⟩),(52309620422765794931210156250000,⟨52230730704382237286019726562500,3961181250090559772297753906250⟩),(650841666417307583293176562500000,⟨649939517209994389328773828125000,47433431685669219079307226562500⟩),(7892665398229011597220747500000000,⟨7882832493552468975162451875000000,547381636208523972479393437500000⟩),(91545917702916838021911540000000000,⟨91446507171671469935850888750000000,5945655659136433658444486250000000⟩),(969125438992519279921823415000000000,⟨968246384526196401564763413750000000,57605258884432070584954361250000000⟩),(7964867081766303013750108650000000000,⟨7959182566745120491513894612500000000,419192643288777789359516175000000000⟩)],
 [(7734321824128416210937500,⟨7730259754351880126953125,390381607358600976562500⟩),(100887250476181524609375000,⟨100835909959420823730468750,5022336329684688867187500⟩),(1308214440410274659179687500,⟨1307572484754586739501953125,64091922264497399414062500⟩),(16842940146247456339453125000,⟨16835017565646683345214843750,809869233312134321484375000⟩),(214940309480122369978125000000,⟨214844108561860868261718750000,10108621767167088159375000000⟩),(2712182662474810086614062500000,⟨2711038340331495869009765625000,124208130721343741493750000000⟩),(33714085340127551571942187500000,⟨33700834465306649569564453125000,1494843421816699582064062500000⟩),(410379281861668304829328125000000,⟨410231325515469621843339843750000,17482539359433340752328125000000⟩),(4839916211191588534737975000000000,⟨4838347645359136139123156250000000,196073508973800420917325000000000⟩),(54156938688961378029290475000000000,⟨54141583128905282739523593750000000,2057136975021272670738450000000000⟩),(547113350431907121954701925000000000,⟨546982556931126308427137718750000000,19105028153437487511525975000000000⟩),(4230188941199395751363200050000000000,⟨4229379157024621813433271187500000000,132032063668897909308232350000000000⟩)],
 [(233955912421883056640625,⟨233955912421883056640625,5378296837284667968750⟩),(3045770870468440429687500,⟨3045770870468440429687500,69090428602041503906250⟩),(39415055229611354003906250,⟨39415055229611354003906250,880592678320031982421875⟩),(506449390258617407226562500,⟨506449390258617407226562500,11118594423232727050781250⟩),(6451568240945847169921875000,⟨6451568240945847169921875000,138792328182968141601562500⟩),(81312182865605625046875000000,⟨81312182865605625046875000000,1708193411617439460937500000⟩),(1010967031991848517824218750000,⟨1010967031991848517824218750000,20649576849939936896484375000⟩),(12345809621529740047945312500000,⟨12345809621529740047945312500000,243828158539509653238281250000⟩),(147067974094394750857031250000000,⟨147067974094394750857031250000000,2788485395740925269921875000000⟩),(1688983492247366649917625000000000,⟨1688983492247366649917625000000000,30456551573221595609812500000000⟩),(18283272835755956689871437500000000,⟨18283272835755956689871437500000000,309628121756630330463468750000000⟩),(177158185095786547460983875000000000,⟨177158185095786547460983875000000000,2769227186480445707371687500000000⟩),(1299175776709939883780912250000000000,⟨1299175776709939883780912250000000000,18290729545373600478379125000000000⟩)],
 [(3102863559971923828125,⟨3102863559971923828125,0⟩),(40337226279635009765625,⟨40337226279635009765625,0⟩),(521281078075283203125000,⟨521281078075283203125000,0⟩),(6689773835299467773437500,⟨6689773835299467773437500,0⟩),(85142576085629589843750000,⟨85142576085629589843750000,0⟩),(1072796458678932832031250000,⟨1072796458678932832031250000,0⟩),(13350355930226719687500000000,⟨13350355930226719687500000000,0⟩),(163541860145277316171875000000,⟨163541860145277316171875000000,0⟩),(1962502321743327794062500000000,⟨1962502321743327794062500000000,0⟩),(22895860420338824264062500000000,⟨22895860420338824264062500000000,0⟩),(256433636707794831757500000000000,⟨256433636707794831757500000000000,0⟩),(2692553185431845733453750000000000,⟨2692553185431845733453750000000000,0⟩),(25130496397363893512235000000000000,⟨25130496397363893512235000000000000,0⟩),(175913474781547254585645000000000000,⟨175913474781547254585645000000000000,0⟩)]]

def table14 : List (List Values) :=
 [[(121036227114217501204217996197545,⟨183051785134513922146804862788995,63849333143300435734740766540245⟩)],
 [(28856227039915415710062146295870,⟨135896619043531734263393492906820,-133839124609743347745301447964130⟩),(4886552869642750057028574503544720,⟨6410396522133975773364691824176670,-6026116914119943924577635399691005⟩)],
 [(-471309774237828922494326135830425,⟨-460222335322525672626485271109050,-344417227417303249603501120308750⟩),(-3304544514556093126415369414043750,⟨-3068949072884296925687149092910500,-6779062245507749639002472960003625⟩),(-124298541506214362799547473561832575,⟨-135759365691592790661289338098347200,-120963826462050318875054820955817625⟩)],
 [(-589979387283238011194178449310000,⟨-676693275901922223232384547655000,-93175823966190797293322749357500⟩),(-7647451194905563110721374307918500,⟨-8917446632523975380938954913185500,-1786659445164290469708015139110750⟩),(-127621202162794451063381853388885500,⟨-149647162708801487027437012963865250,-35027322398375363685204408681757875⟩),(-2552828138948931520455035872959186000,⟨-2955875119320232845112985383453881750,-47454290686208355715538492964748875⟩)],
 [(-186406117033737473330495355421875,⟨-266716106660169509378698647984375,146906636077746286155655575890625⟩),(-2558333383202280424345780072725000,⟨-3718210730692119022710508095843750,2061872447584116564987307648565625⟩),(-40363262899147673503149041452996875,⟨-57569844944881870833228085686375000,29209182951783369938748963946959375⟩),(-753450171769312884901247030013262500,⟨-1014042125462264595995357438790750000,500022591546887419340291102073225000⟩),(-6819605275911929891529789536062171875,⟨-10249994436382956828139136508447703125,10706199484127839997741707784353593750⟩)],
 [(91623806442012362079940477818750,⟨56069614837355516523972208068750,138877120785377816388898796475000⟩),(1339338567335297049690735214012500,⟨834318079549067150689781928262500,1988439194310731001632684871309375⟩),(18927897161411064514478675703862500,⟨11744603081282531162306188970550000,28626667182038287166666428246753125⟩),(259484230290991692759037022991881250,⟨157710713980724150756641928135100000,422591951554958020385735156115928125⟩),(4215808616008870213068121964703506250,⟨2831503337877317095112819465435006250,6512189554476967608901332371741850000⟩),(105247261903097778376053326280821100000,⟨89979584629947454502738950751341818750,93255063519078619997458523314663912500⟩)],
 [(98622404700023200040131654546875,⟨89130463543992255161470339078125,57848869664396327311712677265625⟩),(1417893231103184855322228376406250,⟨1284729475726651294046268585703125,823615501119484492124161559296875⟩),(20327526313130969639276708183765625,⟨18470674429991902562813624794078125,11722269838582115849775844097578125⟩),(291773145344248227312050244877687500,⟨266168473478694332629739025313078125,167238075258112475181602637364218750⟩),(4267569158604038783587317736687734375,⟨3923774512273289488319771193253828125,2392929014643585438726726705064921875⟩),(65824028946048928783888819951474218750,⟨61536928773215639403468365843927109375,33579350821978028917244490447476718750⟩),(1005166902329649792762104098430800453125,⟨963350573329630495505557163125012640625,399049559712403145966269021499867109375⟩)],
 [(39463643483453765714598405000000,⟨37815450617139838581431600156250,14439026988086557027904484609375⟩),(563901250048561931414628290625000,⟨540982563831451327667016269531250,204168846019937424242129040234375⟩),(8041310198027991376789226641875000,⟨7725385982876015771630802859218750,2876582771841440670496235179453125⟩),(114562574956653842797387185262500000,⟨110264185737386717625795117916406250,40352873989149525950963158398046875⟩),(1635328779998591159118758254995000000,⟨1578123601876259903324276432333437500,562095057230649567541897453700156250⟩),(23481920789151235054808547959308125000,⟨22752304930357926013140139372976718750,7695595762119091413317785865693203125⟩),(335865379058752537083930215875644375000,⟨327398491395198214821573223152512812500,99714667297335191804503378511630156250⟩),(4240250540379200602654166911034677500000,⟨4165085004226824717933627876093431718750,1044227740021924141286457207252933515625⟩)],
 [(9320459525015183562507535546875,⟨9129546021818969830293521484375,2352863322780324150211867968750⟩),(132530032651093304217146831250000,⟨129891978013634003091987421875000,33075807420485312267996228906250⟩),(1878812127906483566622891399609375,⟨1842708760723171043836210634765625,462485644310917739746062172265625⟩),(26549787643804101351637273331250000,⟨26062175749311803052665872453125000,6422025654849084624463474051171875⟩),(373881609413516687562657253810546875,⟨367422265077471165650302220361328125,88290768630258667053210576058593750⟩),(5240792157532764651949930643671875000,⟨5157819432224323417808704657441406250,1193857314838004648143672006904296875⟩),(72676538318171073623915258807762109375,⟨71666701312605593332352779799894531250,15622283536084625555800489218672656250⟩),(968867959823132358421889535242221875000,⟨957840232628794854281042478710126953125,189103820302952511858440264588621484375⟩),(10773338899232200582728657291456798046875,⟨10682608371518623807979532015636427734375,1798075814860869508512965169577596093750⟩)],
 [(1438451787365006810603378906250,⟨1423787700907236041172421875000,257163757016070363853623046875⟩),(20369774854626955443913078125000,⟨20168044339941763611371613281250,3598373971144950499608820312500⟩),(287333343475644886505633109375000,⟨284585251913782664495721468750000,50036201856030395398567464843750⟩),(4034426356593382035319916449218750,⟨3997464703006277535542750707031250,690239201440721495119895091796875⟩),(56322631290374998753100610480468750,⟨55834026397416220948299572238281250,9420064202263848786406489376953125⟩),(780142415503204058241035291835937500,⟨773841016038975877039490902968750000,126576020780572774827510733535156250⟩),(10670800695815673034656153237773437500,⟨10592533346365391249755599988359375000,1659113139275497594681988188798828125⟩),(142339527859303919443551989908394531250,⟨141426260690876242610739652129605468750,20799485924654961465336032687613281250⟩),(1782056156479148407810189250903519531250,⟨1772590728181805523183241365377132812500,237417272437289373969969116010287109375⟩),(17981599519454304941283291115547531250000,⟨17908515943560277060750677807432433593750,2087916245965752803448543019736437500000⟩)],
 [(149490387048068650282939453125,⟨148772530634713231347685546875,18739325294269238819531250000⟩),(2109725248326138199476386718750,⟨2099880301143715407273603515625,261271440203301298382519531250⟩),(29640505936529842649150185546875,⟨29506782743509198371588369140625,3618506738171925643314111328125⟩),(414185499619999541896534453125000,⟨412390970339860156522707597656250,49700263955996147471352246093750⟩),(5748711391924980260120531103515625,⟨5725002207632500292348873144531250,675367642537955948761938720703125⟩),(79083056459341784045590863222656250,⟨78776279077432743984186729140625000,9046093313833181209884861474609375⟩),(1074236698002449092943222213818359375,⟨1070381185694140085576738229199218750,118700022327594144503731725585937500⟩),(14302255101565921074266932787695312500,⟨14255841749579403939451305660498046875,1509109439291734171871496974853515625⟩),(183569476507688218254567606060205078125,⟨183048013107836785958159965191064453125,18185079110302541723389058017089843750⟩),(2173856045633786819072549297474121093750,⟨2168692178107511978170071697553466796875,197213256338709701804791305937500000000⟩),(20270826341113520790016430582435888671875,⟨20233063791101041134940912367233740234375,1624610515425993698413161160790771484375⟩)],
 [(10402488596635191780468750000,⟨10382202736624321469824218750,874541124445922058251953125⟩),(146402227164174362049023437500,⟨146124595178796257660742187500,12160169473443420670312500000⟩),(2050436206582308798829101562500,⟨2046671704117983832488281250000,167934263090148246010253906250⟩),(28550661902338684795136718750000,⟨28500194577428722967277832031250,2300037098457514415877685546875⟩),(394709606803104029200800000000000,⟨394042560831997287903926367187500,31176960615819018579991113281250⟩),(5407330735643740270508592773437500,⟨5398672550131452179947724121093750,417015175653179389183585693359375⟩),(73183551840812318378431649414062500,⟨73073824835959404215302064941406250,5479651358267718170780492431640625⟩),(973555624089503836395293320312500000,⟨972209904188638559916636210937500000,70233377747179506774128876953125000⟩),(12611608843958944277563910214843750000,⟨12595869637743336089629501164550781250,867344947913975533754112147216796875⟩),(156050107338746998820850928866210937500,⟨155879201443101514160193277013671875000,10080182441703005698549979570800781250⟩),(1758859839743037611618512709165039062500,⟨1757234147277964285166146294877929687500,104492499811693677898149162348632812500⟩),(15348061392237241865538870126621093750000,⟨15336722039918113517554709649821777343750,813883412349313456778410681373291015625⟩)],
 [(465483523821732085693359375,⟨465231640253185920410156250,23661816935633896728515625⟩),(6536641312887733388671875000,⟨6533198513386635651855468750,328351227643348923339843750⟩),(91329154193399426769287109375,⟨91282513879036588348388671875,4525672957379081578125000000⟩),(1268417050332803564721679687500,⟨1267791897449432043621826171875,61873411019192340216064453125⟩),(17489187723072141546800537109375,⟨17480916199377011631445312500000,837595637059562759915771484375⟩),(238991095285198861052988281250000,⟨238883395681228155516430664062500,11200217206050406996040039062500⟩),(3228618491247704142038323974609375,⟨3227244425095961331903131103515625,147434255067510188174157714843750⟩),(42956961723694384882561801757812500,⟨42939889852763588143975982666015625,1900916146027757293646033935546875⟩),(559469934453099048833026702880859375,⟨559265305422781014707934997558593750,23818183864480936075847442626953125⟩),(7056294124762550861067261181640625000,⟨7053963579764808842724390197753906250,286222926820948313323617883300781250⟩),(84376779644756285640655863519287109375,⟨84352242019567797709696389495849609375,3218310572293418832416760424804687500⟩),(909961111858527249647234742553710937500,⟨909735929175998917173398203948974609375,32047756330947636098801675445556640625⟩),(7499677878315765390574781663323974609375,⟨7498171408235538255514453427124023437500,237708338659431240160779999774169921875⟩)],
 [(12119785065250334472656250,⟨12119785065250334472656250,282360583957445068359375⟩),(169900397089822661132812500,⟨169900397089822661132812500,3912710949124595947265625⟩),(2369557609116639125976562500,⟨2369557609116639125976562500,53859505673992653808593750⟩),(32849588314251481442871093750,⟨32849588314251481442871093750,735602069889663925781250000⟩),(452153715053999500085449218750,⟨452153715053999500085449218750,9953070955639739923095703125⟩),(6169887680566205548388671875000,⟨6169887680566205548388671875000,133147707394891816790771484375⟩),(83291839976701515376318359375000,⟨83291839976701515376318359375000,1756290341145123457250976562500⟩),(1109129750472381418883166503906250,⟨1109129750472381418883166503906250,22756415342748744828845214843750⟩),(14504876564068281817077648925781250,⟨14504876564068281817077648925781250,288052169734908081608807373046875⟩),(185009369045243741981678100585937500,⟨185009369045243741981678100585937500,3532163010679124737365509033203125⟩),(2274509715219716203200760620117187500,⟨2274509715219716203200760620117187500,41378598967468176488744934082031250⟩),(26349410014873629863985906921386718750,⟨26349410014873629863985906921386718750,451413391742316567387688842773437500⟩),(273115466583709757586904612243652343750,⟨273115466583709757586904612243652343750,4335960464923657174857526519775390625⟩),(2141200464941601365371667947265625000000,⟨2141200464941601365371667947265625000000,30800546717227832821248423797607421875⟩)],
 [(139628860198736572265625,⟨139628860198736572265625,0⟩),(1954804042782312011718750,⟨1954804042782312011718750,0⟩),(27227627738753631591796875,⟨27227627738753631591796875,0⟩),(376997922536588745117187500,⟨376997922536588745117187500,0⟩),(5183721434878095245361328125,⟨5183721434878095245361328125,0⟩),(70687110475610389709472656250,⟨70687110475610389709472656250,0⟩),(954275991420740261077880859375,⟨954275991420740261077880859375,0⟩),(12723679885609870147705078125000,⟨12723679885609870147705078125000,0⟩),(166998298498629545688629150390625,⟨166998298498629545688629150390625,0⟩),(2147120980696665587425231933593750,⟨2147120980696665587425231933593750,0⟩),(26839012258708319842815399169921875,⟨26839012258708319842815399169921875,0⟩),(322068147104499838113784790039062500,⟨322068147104499838113784790039062500,0⟩),(3623266654925623178780078887939453125,⟨3623266654925623178780078887939453125,0⟩),(36232666549256231787800788879394531250,⟨36232666549256231787800788879394531250,0⟩),(271744999119421738408505916595458984375,⟨271744999119421738408505916595458984375,0⟩)]]

def table15 : List (List Values) :=
 [[(7754508826517885139871373477992320,⟨27720631389251207081426131732115025,72199616371899407143053276226941765⟩)],
 [(1117137938279191352819006738238720,⟨57834705329014386722650496360603550,-1077873671462717712299434365093210⟩),(3636607834095014941601444378540997120,⟨5044058266034213244749030551495910325,-1209369077411638813293816223732137060⟩)],
 [(-167412061098388121948660784226665600,⟨-130565905772208875176389065890885350,-189712786692508207745102144874064350⟩),(-196677706233951486542357195674118400,⟨682677620281927249321179711046040100,-3181164590250743411777260081110995025⟩),(-6767207558078722498447379820843091200,⟨523343164336505096048826411403773675,-85924107702705193691838163807481131950⟩)],
 [(-306996834840771511605356692278912000,⟨-330986288408346870136402624990789500,-134179023011397900132077882530920000⟩),(-3988912420497385369147621261361760000,⟨-4301414352824290971600189926736866250,-2180761209071125155473731459041600000⟩),(-54973112421524509387650855445599168000,⟨-61088217069322454230175050238644199250,-45948277850587063070881989217551232500⟩),(-1499580891888442389367803078579887616000,⟨-1701304471445322525940785904360945050375,-625809546363772974912346050821489677500⟩)],
 [(-175431448304951520633644172997800000,⟨-216836652945427617033595472412009375,17064768816194532585757120430634375⟩),(-2540654316414855307717824113651520000,⟨-3173942857209266112590609345701738125,234005034391031858999129216070266250⟩),(-38298408913317237600522746330229600000,⟨-48380632933271210632670078161449534375,1762539818563766588344802101292175000⟩),(-731912862669580193534507487865412160000,⟨-906862413012538613760040703112635045625,29366669726061758008370438359729708125⟩),(-12149168055208399115353328697275836320000,⟨-15045705521138785849979709693316276513125,3630699756141678098820794554801243306875⟩)],
 [(-8871798340071224356645037278800000,⟨-32418675840115276148382454617187500,59805431401270541475499673097150000⟩),(-106555257896507350286604401196000000,⟨-466011507804454147254793508084484375,915739788947310140887413713723343750⟩),(-1597486203975018297080317440765600000,⟨-7126984570645299298050697402111640625,13961532406271759435586244604056425000⟩),(-42493865421578621358692203734636000000,⟨-128773043466535989095823281895555515625,218738813430287687605418742361420781250⟩),(-951762595709043393607161800873856000000,⟨-2290090055147818173198800994401225859375,3806553693348792487433413723179314250000⟩),(16607056012553096546140594560372163200000,⟨-975648821348653840849003434635392546875,69559612811623848671433941171977782056250⟩)],
 [(35578987955632012423441484232000000,⟨27973809513272047616001097049109375,33456588611280672369069476693015625⟩),(551357776126981682926232327010000000,⟨436314403344176679338300226235781250,511227756980766276333203835177187500⟩),(8483622286713908279472582798357000000,⟨6746144570773025514931269280093640625,7810790167830408134053029033219890625⟩),(129259858018697318612799630003780000000,⟨103086611489328295905204923835637031250,120022568847777561328834563863932031250⟩),(1989399488777129227909267195869528000000,⟨1599683860071846375987441703256533546875,1875446815940504772933736906444485421875⟩),(33914848399629725949559279381764000000000,⟨28404191184927999288046063297346397656250,29738525023270137001717785169989395156250⟩),(666767581468054261544172339961258248000000,⟨604164720563529409781164211472133323468750,420379058676659750972966679878107273078125⟩)],
 [(20160561701347186556054905830000000,⟨18579307850522221167128761847578125,10219196719563990183126643471875000⟩),(309212163575491558061214133200000000,⟨285486451328094856150543994288671875,155300947696660654047922119309375000⟩),(4732337078143812705162473923950000000,⟨4378235718558251968770609170064843750,2355419718544691884456131110212500000⟩),(72331072644456234102279188742660000000,⟨67087031106410987966350200795626015625,35682401666569750533031826721290625000⟩),(1108883068699861675337026852758240000000,⟨1032299066178473349673379462385978281250,540339015318537747777150146646712500000⟩),(17257157301907666568787133645703340000000,⟨16172532044410488546086066385468044296875,8148773832586763864582688534349059375000⟩),(275912292445598084236629082848333720000000,⟨261712900845281648939669767927263455156250,118940010192294160462609315748360962500000⟩),(4127634982440018580329289865709434880000000,⟨3982708890899599832064681748984980869062500,1445908438361932238395622196344150859375000⟩)],
 [(5888123593754007910520703853125000,⟨5666248734416498131121797428515625,2002387438063006949508254497265625⟩),(89847385370764752286935765450000000,⟨86539589576365357493202045002343750,30269580055597990716857797503515625⟩),(1367885216239715383262477440200000000,⟨1318913854389655154639029033432031250,455925038657769454412758431730078125⟩),(20782265630104439630272689710400000000,⟨20064116850719751312533678265778125000,6837954048132301551721132478362500000⟩),(315336984987218004095299080284137500000,⟨304954249422631827079200826868269921875,101974690919978357765978388470874609375⟩),(4785887620945608692055646140647100000000,⟨4639291663862924672320790769518936718750,1506211906295741670724496923011754687500⟩),(72650110173856781391981534145253400000000,⟨70670319368519274901661735226598633593750,21768236948907719611403023458767731640625⟩),(1083301167770472877964028356856309000000000,⟨1059018571799821003210392906758645367187500,295736883683306129741148916731499406250000⟩),(13927179238466808919281059335834596150000000,⟨13699483510825341465373772783437687094531250,3221664266556243518904237939990699891796875⟩)],
 [(1096054150714830607301443125000000,⟨1074769507075755492812441601562500,265599087329713024666516816406250⟩),(16658137411144272093260648250000000,⟨16342367880871513793092793466796875,3996853015221881983808721949218750⟩),(252435707527289826372272636625000000,⟨247786925913774737587578641484375000,59866174529364437499656675671875000⟩),(3812976817297773322476985573500000000,⟨3745217991307247278967930777226562500,891525036775471279755628597664062500⟩),(57383423701743569042008943231625000000,⟨56409236044137233427888499980937500000,13175621326066111928593287931687500000⟩),(859763481048171014993654713380000000000,⟨846034595377798405868588620580712890625,192570675547355572300449908295058593750⟩),(12794968367890296970525773840861750000000,⟨12607493328578639748299665462207558593750,2763313156807275608860276903052250000000⟩),(187556348972184842248678744386322500000000,⟨185132445581285001729283492509869531250000,38271215175724922678771523482298515625000⟩),(2621861460484905915652002139869691500000000,⟨2593751662461302001205568303286257929687500,488582834514825281959471223467525500000000⟩),(30201991517634368590730580369302493000000000,⟨29956214563516746075108665196127027968750000,4880548640944128955715661116419926468750000⟩)],
 [(138359993452324208831405390625000,⟨136981591484684917795049091796875,24191547277961499733825751953125⟩),(2095820583582209971045879687500000,⟨2075446200734197826053996142578125,362696399523355840216280419921875⟩),(31635373977279804543350380312500000,⟨31336589349699285184527391347656250,5409114883334533410347450478515625⟩),(475564902223460803591066408125000000,⟨471226684404810951310366102851562500,80146134715980284343220182539062500⟩),(7113711906302381509006147134375000000,⟨7051532351753498938016632149023437500,1177658414216702652089332937988281250⟩),(105740416159001312070509088114375000000,⟨104864664159278815948086293070820312500,17110634976573046700603569974140625000⟩),(1557919259575495493496810888107812500000,⟨1545888396421338264619096071586816406250,244581951802562864409477930644970703125⟩),(22626922782133228929755880090971250000000,⟨22467771462195881529646082841937265625000,3406750699056660066319188672705820312500⟩),(319534461372219010156177011707996250000000,⟨317556525687783579920635119726970078125000,45318752631281924937780761383200351562500⟩),(4214997552345655923764071959789382500000000,⟨4193152501260825965743090647658364531250000,547937092692177061531929211901411015625000⟩),(44503385046808544974794229951501417500000000,⟨44323384638084732051077795255245466718750000,5095189439721438512551346295792401484375000⟩)],
 [(12036105886996225490899218750000,⟨11978428807219090799757128906250,1494036465303468464586914062500⟩),(181807496419021788028647656250000,⟨180957265513791440857062451171875,22333153604969298855199218750000⟩),(2735447892791527146962017968750000,⟨2723012852984220114583144189453125,331971044364276306833460937500000⟩),(40966426891106475379939589062500000,⟨40786306618146143452817333203125000,4901092843957632694887266601562500⟩),(610075304210200517319624553125000000,⟨607497690868469585876630659570312500,71746503238562382367393359375000000⟩),(9021189484595730115410932868750000000,⟨8984874124845949824549422792578125000,1038859442605880453375406914062500000⟩),(132148895679642551319787503234375000000,⟨131647809058284355204782620135742187500,14822166687807708597472128000000000000⟩),(1909965092364789759045652208737500000000,⟨1903248850785584239615545317327343750000,207084978988835050183239588937500000000⟩),(27023293129713035053734214317000000000000,⟨26937046863363031490506610418468750000000,2801719083851548951017700566000000000000⟩),(367881708946676145743340947737800000000000,⟨366847549719301070162738933464237500000000,35903197092327805747655822293875000000000⟩),(4607441777375590981657966456661100000000000,⟨4596501306475011023884959064095881250000000,413769967885485644659492493119500000000000⟩),(45253741095550096619384653637749200000000000,⟨45168103205353163882456905482164137500000000,3620392592338920669977855770644375000000000⟩)],
 [(712600166252528585846191406250,⟨711191719389967826137207031250,59859622712327862366210937500⟩),(10738902240413209703267578125000,⟨10718180232798616629758789062500,892707126666816735850341796875⟩),(161155296316879947662185546875000,⟨160852763691739024031961914062500,13236887040615448457269042968750⟩),(2406453497032247739233613281250000,⟨2402077370828858854565976562500000,194930067827879061933229980468750⟩),(35721249043012691945291138671875000,⟨35658660503338484127240186035156250,2846668644869036649285908935546875⟩),(526368700046113347778451859375000000,⟨525486073434603460387152082031250000,41139540766667365209043611328125000⟩),(7683987931641218728620797203125000000,⟨7671763245984726031108114324218750000,586613604213727963908887619140625000⟩),(110776658257823497968845042859375000000,⟨110611311332227130571376451449218750000,8216132761287713791007558033203125000⟩),(1568885931932847454045853808750000000000,⟨1566721026674050934173896821953125000000,112227919007741558702236964179687500000⟩),(21619723418131198622993578381500000000000,⟨21592679040354021276543528039187500000000,1476775183756407349284242767687500000000⟩),(284238803998343699382644549136000000000000,⟨283924896562149903989396665248937500000000,18284695551391691506328147104031250000000⟩),(3398236283832149397970830476461500000000000,⟨3395040317632037721704232782355750000000000,201921151922130946414476149649562500000000⟩),(31379560558105014927182904208283250000000000,⟨31355646699222830965263727998003187500000000,1675942249758821771282509398951656250000000⟩)],
 [(27466560644325709614257812500,⟨27451313172792007580566406250,1404722185143369411621093750⟩),(413132419415875703159179687500,⟨412908386461118610314941406250,20911544173435822492675781250⟩),(6186934018631619945087890625000,⟨6183666783977422068566894531250,309512278419159067031250000000⟩),(92181662108950898475878906250000,⟨92134432305673684233398437500000,4550087901357991860205078125000⟩),(1365157914198075346991308593750000,⟨1364482351234868444603393554687500,66348935619829697960156250000000⟩),(20069563883429339319806367187500000,⟨20060024026697010350686230468750000,957973689588414053442128906250000⟩),(292378589078553662716657968750000000,⟨292245997073940628911286523437500000,13662549165372333917411250000000000⟩),(4210219245110907257162462812500000000,⟨4208413092988832102083865625000000000,191817862580771635624595156250000000⟩),(59696144887867833280262357812500000000,⟨59672178279912391013733837890625000000,2637810666119141509274325000000000000⟩),(828274915041610908404494153125000000000,⟨827967966946852265983559039062500000000,35252934001119804540590985937500000000⟩),(11124016331452612879732292486250000000000,⟨11120278579705666613192298370312500000000,451893013255668130529589360000000000000⟩),(141551372812142559053087995702500000000000,⟨141509254981434383668878846225000000000000,5421098343316038564823474961250000000000⟩),(1623013923750093086996350468867500000000000,⟨1622599629397848150977761588209375000000000,57617976059203447095267637260000000000000⟩),(14203422852991590721377297045375000000000000,⟨14200444726708516813437212393437500000000000,456520307450211018668586832312500000000000⟩)],
 [(622046572185371429443359375,⟨622046572185371429443359375,14661030320867340087890625⟩),(9342008520456669104003906250,⟨9342008520456669104003906250,217960650770227789306640625⟩),(139677730299806130065917968750,⟨139677730299806130065917968750,3221935949085846405029296875⟩),(2077680790849844964990234375000,⟨2077680790849844964990234375000,47312401505180695092773437500⟩),(30719147920802382671630859375000,⟨30719147920802382671630859375000,689350475378366432006835937500⟩),(450939882276211027416503906250000,⟨450939882276211027416503906250000,9950695403298225418212890625000⟩),(6562121928902359823249121093750000,⟨6562121928902359823249121093750000,142019872619995908458349609375000⟩),(94466773791943811212394531250000000,⟨94466773791943811212394531250000000,1998748975969998921251953125000000⟩),(1341328790684534488432361718750000000,⟨1341328790684534488432361718750000000,27634449411777741722363671875000000⟩),(18702433267583522004381304687500000000,⟨18702433267583522004381304687500000000,373300308950493306739605468750000000⟩),(254300590438835090142921539062500000000,⟨254300590438835090142921539062500000000,4885952016789513285827378906250000000⟩),(3332161098479378914861600743750000000000,⟨3332161098479378914861600743750000000000,61112157280418922632068134375000000000⟩),(41131575440239371471903117093750000000000,⟨41131575440239371471903117093750000000000,712130289985641432815115609375000000000⟩),(454099896764083736938368096412500000000000,⟨454099896764083736938368096412500000000000,7311554721546895507347624881250000000000⟩),(3789924450592469746489877359687500000000000,⟨3789924450592469746489877359687500000000000,55582710430156648299837802968750000000000⟩)],
 [(6283298708943145751953125,⟨6283298708943145751953125,0⟩),(94249480634147186279296875,⟨94249480634147186279296875,0⟩),(1407458910803264648437500000,⟨1407458910803264648437500000,0⟩),(20910818103362789062500000000,⟨20910818103362789062500000000,0⟩),(308836698141973500000000000000,⟨308836698141973500000000000000,0⟩),(4529604906082278000000000000000,⟨4529604906082278000000000000000,0⟩),(65885162270287680000000000000000,⟨65885162270287680000000000000000,0⟩),(948746336692142592000000000000000,⟨948746336692142592000000000000000,0⟩),(13493281232954916864000000000000000,⟨13493281232954916864000000000000000,0⟩),(188905937261368836096000000000000000,⟨188905937261368836096000000000000000,0⟩),(2590709996727344037888000000000000000,⟨2590709996727344037888000000000000000,0⟩),(34542799956364587171840000000000000000,⟨34542799956364587171840000000000000000,0⟩),(442147839441466715799552000000000000000,⟨442147839441466715799552000000000000000,0⟩),(5305774073297600589594624000000000000000,⟨5305774073297600589594624000000000000000,0⟩),(56594923448507739622342656000000000000000,⟨56594923448507739622342656000000000000000,0⟩),(452759387588061916978741248000000000000000,⟨452759387588061916978741248000000000000000,0⟩)]]

def table16 : List (List Values) :=
 [[(-6372004888847903733601242041807468055,⟨-8521864559921855821959761595977009115,35248772611897392162791713049531974665⟩)],
 [(19630561846291332277205150689579926570,⟨38602405071544144618106623938274115760,9959512902371082687862059750195932790⟩),(1510362352245839973128944549176253442220,⟨2363618694442208201477253116363508517260,770239758673933631998810640789565871215⟩)],
 [(-24811205967536797998695127207031656750,⟨7381089039534394294166058804768009750,-100762093392803721801978192732099975750⟩),(192354757016557519340494038340184848950,⟨998761347022016351092271626809283115250,-990950167181886419781464148781804440225⟩),(29163417303800510829297570851979223298400,⟨43755114220435806239710775951773236055125,-41973409260357973111639663013629287395325⟩)],
 [(-133673260522318864572861394412138239500,⟨-130663635891256064928701982804157984500,-110837810394443304492764724048936874500⟩),(-1924318490760068156851780233201301161750,⟨-1803992938350293519231381231858445573000,-1656149535171530762173366473458803491750⟩),(-16819414413838622666954888824102793217750,⟨-13846040795839870897635156818046465957750,-34526929888965650709751392304958423493375⟩),(-588710223573747930876549532514124646642500,⟨-621331460881485369197575716389127367023750,-727037449203747749571269238962186421991875⟩)],
 [(-117862486661116062259946186907762360000,⟨-135852818979311799038337861857550931875,-28644524280568533960091331792213034375⟩),(-1832243846637757253441803018700946097500,⟨-2116896695336187377337282229370822450625,-451723055822369853212995131237523987500⟩),(-26953169918792742881480284316666006861250,⟨-31560269458358168397311266724325261451875,-8864014841636420928766716146017347665625⟩),(-487829340583546084588962701333884553366250,⟨-577994103029660465391486246158263343516250,-194450331767441679451915056245326203534375⟩),(-11076879465001632605565860589871684697827500,⟨-13116439687405045521328769758449193708083750,-1433094919499605272513444082168348817981250⟩)],
 [(-33718436990219556278314436752326281250,⟨-48180038894290679778687040544146218750,18967346348352839743607776039503375000⟩),(-525692054447168828606333417633926500000,⟨-760693862145943173026485106299382343750,312190991602906368024281364650963015625⟩),(-8179788526202311636273306973868625312500,⟨-12028991276870187725135802901663460531250,4939182897324262254799670602850686875000⟩),(-141795800342624274703377571447582436043750,⟨-206762365691126392970545796034659470443750,76630712956927104786245875609037805740625⟩),(-2949821489373804648273937564007894526468750,⟨-4091931220415881741402035167306272885218750,1471560745100450474232368418294920125265625⟩),(-37370102077047552184547329875606457020562500,⟨-55514980662111293879572615320629181641156250,40395744042126953649686535968813746419187500⟩)],
 [(7770445903132058186734475784005718750,⟨2027483805828244720174306840892109375,17695072363260893831677019218579171875⟩),(132679178487634229363351458260521156250,⟨39704045648517704996809507760351484375,288926320793682705345305513428238015625⟩),(2231075526051692408697618265464620062500,⟨724457321903045264932545769599329531250,4703484785526377574538876184574439031250⟩),(35711863050145399572686959187393772937500,⟨11188485503621220814898848101654036328125,76801791854983579339476261023489019937500⟩),(530947660197127182159200322453409389656250,⟨130008569119615406522418616050121753593750,1286770486417222480006602602037696817359375⟩),(9399368790809633331854241272491128733968750,⟨2998123853611723933082516662556596942968750,22878968962764661373360673983172747642468750⟩),(314322109653205493436305536831759790436750000,⟨229298366608441574384671358737937974805390625,392736588894399328776099262132235889769828125⟩)],
 [(9323540745660324894247521804680625000,⟨7900747245564804006407361458921250000,6827190231931997155749430700940000000⟩),(153049012163252884920132169812082968750,⟨130162938833832994456345401966378281250,110913033916576789786662774044915390625⟩),(2505393575031385842118299184610923593750,⟨2138271118952924080721674335249336093750,1799137755388866672521327173506653671875⟩),(40854596032653329682467103453704983125000,⟨34984217851732199881206791321235409687500,29190105044934122718083496509419982343750⟩),(665255794652838053938241511917300395312500,⟨571942064948126074470938757795893887500000,475635164205352681960966721168755762500000⟩),(11018158794140520855317897677009355860781250,⟨9560658044537554769881413489175731385781250,7820743403509250476436622859127022447890625⟩),(194632903835694369582133865086487175082031250,⟨173187056121826902951595508805422616539062500,127954015450579667976841241837499661094531250⟩),(3530224962079097980818859345705893978169687500,⟨3278518558868215769157759410430851230367343750,1814973137488589291548168234701502660727109375⟩)],
 [(3522405763263951312963716925077343750,⟨3284925196677327476956041958800000000,1607517952162760360526105459779296875⟩),(57423441719884087072723540265578125000,⟨53626051155305618509876462713410156250,25991602100897243307174611001123046875⟩),(934314565473330149186064153338920312500,⟨873878969606746315104331835878824609375,419220105565579103621403826723160156250⟩),(15174322462532235843802242605891144531250,⟨14218409652468471200996598831456251953125,6745618528141494261071743394538955078125⟩),(246276259560558427738317171481858535156250,⟨231295124741770848014198686281077578125000,108302494851868525926505240633697460937500⟩),(4008732974768859951593232135205925132812500,⟨3777734460690580177980676904171612765625000,1733522232126001581373431455062897710937500⟩),(65907997961016173512518671465201473490625000,⟨62464944505146835187529490281430656863671875,27474586489158738647933288375598855076171875⟩),(1092150074529563256351857850717640707049218750,⟨1044887539874915590208180734081999566986718750,417248293165491271814702497538413527744140625⟩),(16317274148546674802740032528945313792755468750,⟨15812896537497930850797768319957129771052343750,5211564979976863383413384851387303214367187500⟩)],
 [(792698166212938203023214252714843750,⟨765181501139055614677776368789062500,254494467161243199834838010507812500⟩),(12869306102497588859671898731523437500,⟨12431460978233246354814932709023437500,4097450856342014522667258005478515625⟩),(208457679543666593366193530808515625000,⟨201530833859962282380620347268613281250,65745708438665364927313604903701171875⟩),(3368648662698833769599678330709644531250,⟨3259875331161746623234179094824597656250,1050728756654813867215610427348820312500⟩),(54313132224286049618783492914933300781250,⟨52622374022403772976246160526578222656250,16709781753082544227654620993893701171875⟩),(874025779002970917878839998664235156250000,⟨848141220863280145190505574431806542968750,263907003849219148682239835655589453125000⟩),(14041941455624499636105015966103086164062500,⟨13655449745962307425421958834901930289062500,4119058872336092180228157179860680023437500⟩),(224504194814459101168759902109645263339843750,⟨218993108886070260010616032573765798125000000,62673408992199267486234893115386589814453125⟩),(3487539085843876082920250814342967185199218750,⟨3416278362524574429824983864579488619113281250,891588837056734004953188154333412317869140625⟩),(45896189009363528521614191836256778080976562500,⟨45192227884855558465231007300913665044394531250,10105828196523569170747170785822875486464843750⟩)],
 [(119662240290816519211733770605468750,⟨117438957091477682420597650634765625,28039507846799531576275503369140625⟩),(1936317977338639632361728258691406250,⟨1901079844421226260685537068261718750,449805629416361673702090903222656250⟩),(31246760221241582516268719007421875000,⟨30691765470186815359786489082373046875,7186207723936716708450797327490234375⟩),(502683246100898856040558652373515625000,⟨494011082839653393174749382015234375000,114244211679422446345291457395078125000⟩),(8058563175622539773333151536591425781250,⟨7924445565631246495001177033052392578125,1805027604915777241537617426757705078125⟩),(128651869068044978805087851980838964843750,⟨126606779994550280912934924504431250000000,28284328910547410300136241704383642578125⟩),(2042784710243221477126924054424480273437500,⟨2012233750814178250499251769272104638671875,437884226891559140920645963252445507812500⟩),(32155172640127869164098365390505769882812500,⟨31713209291240434825255501305685617480468750,6645560753476651666390143712729914375000000⟩),(496687349314234729630936919685412326621093750,⟨490637396090807352230110347939472635205078125,97127062562526615186704916525074811884765625⟩),(7268731681631848694240916313750669951113281250,⟨7194473001098779985741943596138180212792968750,1304648918810884729813654151230255049882812500⟩),(86810640849072539521721278855010012165625000000,⟨86123114312412408737233318302611938968896484375,13667368524977125330376981756348672546923828125⟩)],
 [(12598419844175323897086428320312500,⟨12475343979336901960247997656250000,2161923226539957742817350195312500⟩),(203297503021203888216557907714843750,⟨201352805382108796022775432128906250,34575665513302651810719434326171875⟩),(3270213983116707479623998660058593750,⟨3239686504328569746092377493554687500,550464233362968718419119596582031250⟩),(52412614676566625933786579109960937500,⟨51937224340897450048915255086035156250,8716075531379937365877768776220703125⟩),(836417681771766145010378073263671875000,⟨829088867890795108455258100558593750000,137084156228140788979632302824218750000⟩),(13277537038722655354845433004547363281250,⟨13166022003010330416167539724752441406250,2137431808649106454854065254231201171875⟩),(209331853947308068355878467591136816406250,⟨207664782031380914254512285389805761718750,32938496629135416246151735102513037109375⟩),(3268257414523148666809410287316922265625000,⟨3243953285560127599416110477108228906250000,499041087523019378901687634776418359375000⟩),(50222985901925059332305656202757352148437500,⟨49881835390136331398621114217345278906250000,7360736757543829196702760265909500585937500⟩),(748492185545884250773367400109754749511718750,⟨743993262686125828556773649244828338378906250,103559149887333362005227331175310821044921875⟩),(10377982476154369124443605895563507344824218750,⟨10325238014797116115064795272249046792578125000,1322247307894393304233246908899744792578125000⟩),(114516231022149487767280717479492478018945312500,⟨114054348838317035142856591458619739376855468750,12964009154592094136000693795044487982568359375⟩)],
 [(931198763904003885012785156250000,⟨926745233807600614020941894531250,114621513133918830927868652343750⟩),(14991139275442910329816766601562500,⟨14920936882456252328777228027343750,1828550425834626575988416748046875⟩),(240502164219078330910913424316406250,⟨239402799643987650723752173095703125,29031105785636237676806700439453125⟩),(3842827410215618926522196928222656250,⟨3825747020005169653992577504394531250,458292359543984128093791236572265625⟩),(61108913560953819795929504604492187500,⟨60846099595827335393919688850097656250,7184764006166507243173825242919921875⟩),(966106976108801642148539737529296875000,⟨962111854511841529907761824624023437500,111667865462006292313843533200683593750⟩),(15161386213788590969703709471032714843750,⟨15101596647255258771608985693497314453125,1716323402459633652457734943344726562500⟩),(235598022511024414770796591375097167968750,⟨234721668856430506606867979987941406250000,25986294344691597379542854483825683593750⟩),(3609592758660810768558853770693791015625000,⟨3597114365029784833029960443803920410156250,385129807265868627612665419952827148437500⟩),(54077882739161029590366861106256534179687500,⟨53907618749866338837531991427338592285156250,5524565244100543832114208577250928955078125⟩),(778236382457317062401963210904342836425781250,⟨776066181778797196263499176175124378173828125,75018155474686572756210272059395296630859375⟩),(10278018349098737160544245010449409117675781250,⟨10253593161371079216243765244756729103027343750,915540994674871341709971774522618753662109375⟩),(106082555409945418855361293831212239000976562500,⟨105878825447414126676491077701159088129394531250,8479033675319412983312069035932283238525390625⟩)],
 [(47484099260810539970559082031250,⟨47389166548237668326484375000000,3985857128617301046159667968750⟩),(762912352626375703231669921875000,⟨761418574539830594759816894531250,63457178491229751061545410156250⟩),(12212359150472968922862846679687500,⟨12189006807756029758585744628906250,1005310245021588130418778076171875⟩),(194655788795313120951086989746093750,⟨194293517937885956422703803710937500,15834484278896631449787718505859375⟩),(3087064540435072562963471667480468750,⟨3081496177215228603469462976074218750,247686258024646740084678167724609375⟩),(48661878920992942998430944096679687500,⟨48577247857398698451731015419921875000,3841822244148955522066320413818359375⟩),(761332714052758624598610421494140625000,⟨760064360323153162899668797661132812500,58966051602801824857225564606933593750⟩),(11797542791466942198627677920627441406250,⟨11778871393449786421832192424382324218750,892880233327630472222960491706542968750⟩),(180479312375522236133744732178361816406250,⟨180210849591388971451598051055336914062500,13278630275099241353727523058627929687500⟩),(2711019808770478544271131402969531250000000,⟨2707282232956834711692956562173181152343750,192560896775466935335777612191503906250000⟩),(39595366673291158666556344000942368164062500,⟨39545699100555470540027740706678532714843750,2689637852050423825359781599162110595703125⟩),(551164486412681576469019093073339069824218750,⟨550550814462078206197215288956747080078125000,35344112884200705320324595554842232666015625⟩),(6966450438838039702031027582735695173339843750,⟨6959792169463860038441831857854426145019531250,414225884402899232703317071554962032470703125⟩),(67868670966022906239502353347797190317382812500,⟨67815477396767047650045012823596800053710937500,3649457782918717463368491844545286182861328125⟩)],
 [(1593004721678355742492675781250,⟨1592100624808568923187255859375,81902798671073904876708984375⟩),(25551660016468712937634277343750,⟨25537452500685771093933105468750,1301837916165672156976318359375⟩),(408283004658786153349438476562500,⟨408061155763145971342803955078125,20590163777009035293969726562500⟩),(6495149499596837654153686523437500,⟨6491710979737543139501953125000000,323784251072834453496276855468750⟩),(102796807158393479233737341308593750,⟨102743977217616271453740325927734375,5057062841505770135408551025390625⟩),(1617010273064223154839883117675781250,⟨1616207046777880904669883728027343750,78344701985870085617453155517578125⟩),(25248006960109496459349168603515625000,⟨25235949135314795439438982452392578125,1201774185500982062467162829589843750⟩),(390612404154038857290623459619140625000,⟨390434222577573555887259769042968750000,18209246009332789530123471606445312500⟩),(5972427307793409635012427897033691406250,⟨5969846207574713623616088166351318359375,271606218393473950872821862030029296875⟩),(89897464315993669861183716998913574218750,⟨89861032308130085979447897715026855468750,3968158840819958949193280413201904296875⟩),(1323744221468017486414287935480346679687500,⟨1323247698545844069332708483393096923828125,56344261234990013161228763624267578125000⟩),(18860002205573432374241994886986254882812500,⟨18853564483071235221570518210204589843750000,767419505173071836500333604466467285156250⟩),(254445125290947478778850061290398913574218750,⟨254367820346965405288153628378337982177734375,9783612970356210809726815827586798095703125⟩),(3090651160297755160526087071580120178222656250,⟨3089839747507193489849784293385747985839843750,110543064610482413141182195787553131103515625⟩),(28620579176322936747018627832726193261718750000,⟨28614342072910021265374138507569805206298828125,931731596615174715866028302071727893066406250⟩)],
 [(31667825493073454589843750000,⟨31667825493073454589843750000,753995845073177490234375000⟩),(507250704772980156555175781250,⟨507250704772980156555175781250,11969684040536692657470703125⟩),(8093504500392248156799316406250,⟨8093504500392248156799316406250,189083308048226085113525390625⟩),(128562323551737347504882812500000,⟨128562323551737347504882812500000,2969989633743246134033203125000⟩),(2031643237141782386473754882812500,⟨2031643237141782386473754882812500,46342959725109469058898925781250⟩),(31911667183873236385302429199218750,⟨31911667183873236385302429199218750,717513096362947358339080810546875⟩),(497642296891028728868149108886718750,⟨497642296891028728868149108886718750,11006209394055540265159149169921875⟩),(7692787995818134952795008666992187500,⟨7692787995818134952795008666992187500,166934617555246147517817810058593750⟩),(117634939520803223280527625732421875000,⟨117634939520803223280527625732421875000,2496857084505689406226803588867187500⟩),(1774106027255627507810482422912597656250,⟨1774106027255627507810482422912597656250,36691002800842878778500851715087890625⟩),(26271700402417674865253638420715332031250,⟨26271700402417674865253638420715332031250,526854379339134545110784204864501953125⟩),(379338569975033045568995273778076171875000,⟨379338569975033045568995273778076171875000,7331249121981270531453972603149414062500⟩),(5277377179366182927966800294344116210937500,⟨5277377179366182927966800294344116210937500,97512902360690955001320979792419433593750⟩),(69147023398742022752196545151365661621093750,⟨69147023398742022752196545151365661621093750,1208836461361343186996104688677825927734375⟩),(810041853970770708711734181045873962402343750,⟨810041853970770708711734181045873962402343750,13211709732742856412125482718649993896484375⟩),(7170310971324353876720185598488379516601562500,⟨7170310971324353876720185598488379516601562500,107022584347336448898058361264109191894531250⟩)],
 [(282748441902441558837890625,⟨282748441902441558837890625,0⟩),(4523975070439064941406250000,⟨4523975070439064941406250000,0⟩),(72100852685122597503662109375,⟨72100852685122597503662109375,0⟩),(1144000195937278547058105468750,⟨1144000195937278547058105468750,0⟩),(18058860235867039921417236328125,⟨18058860235867039921417236328125,0⟩),(283385191393605857228393554687500,⟨283385191393605857228393554687500,0⟩),(4416085899217024608475799560546875,⟨4416085899217024608475799560546875,0⟩),(68248600260626743949171447753906250,⟨68248600260626743949171447753906250,0⟩),(1044203583987589182422323150634765625,⟨1044203583987589182422323150634765625,0⟩),(15779076380256903201048438720703125000,⟨15779076380256903201048438720703125000,0⟩),(234713761156321435115595525970458984375,⟨234713761156321435115595525970458984375,0⟩),(3420114805420683768827249092712402343750,⟨3420114805420683768827249092712402343750,0⟩),(48451626410126353391719362146759033203125,⟨48451626410126353391719362146759033203125,0⟩),(658942119177718406127383325195922851562500,⟨658942119177718406127383325195922851562500,0⟩),(8401512019515909678124137396248016357421875,⟨8401512019515909678124137396248016357421875,0⟩),(95217136221180309685406890490810852050781250,⟨95217136221180309685406890490810852050781250,0⟩),(809345657880032632325958569171892242431640625,⟨809345657880032632325958569171892242431640625,0⟩)]]

def table17 : List (List Values) :=
 [[(7605345962936517377435650735324293611520,⟨-524228962328144024049097856230419399555,6458196065707174829411496511095183539325⟩)],
 [(48438440234635318430778965383864186533120,⟨50373710516350414413778573228259026668870,-2195297828857470210777840896239570563600⟩),(338736957805060105040744461302633458526720,⟨640250579521328547163618811180138357396295,1030541616488019505210382227652930529041850⟩)],
 [(42489555431673780871444340411599733673600,⟨64971849153226021663125446831492730521550,-52108989396265876957566634334648986874550⟩),(171445808537657507831088061807337472710400,⟨663778940514176356220320389829750201593075,-105920580648396632316631436861412089719950⟩),(26644396054235731385747211769788896536051200,⟨40588976201629540624121204915857185970839600,-8958832881641985364908569405191405110192975⟩)],
 [(-36803575770732249653207841533253488448000,⟨-24252750919674045863413759403426532825000,-76377529962663440393127496114639556406000⟩),(-774876737928677526074264162826182678208000,⟨-522789144914336758225269686637835473438750,-1081312987688642137164402762927615869406000⟩),(-2465106379796248598696724326135101366080000,⟨4036096200811242064863693521971754315758125,-18910492047700890532971980402055698692740000⟩),(-35294395981769155187107622962337587895424000,⟨48548473318020570161603249844878539072758750,-560300514825578796379503190972643210744643000⟩)],
 [(-65215560599291107359865793536560104400000,⟨-69967261641351483257753281857641638790625,-38149995374519269650120061547847303571875⟩),(-1121482911507136961889434945807578386240000,⟨-1196157861822573934823418212769318809218125,-615541121619047630758563167625467269646250⟩),(-16724913843219737804690000404738325627520000,⟨-17672782342465119948849563985842939728048125,-10850846270412466052388193924482298177207500⟩),(-250818441631352608368403709136331636582080000,⟨-269838777821185477470769634702064384639348750,-247201473734817618611710573458052358731595625⟩),(-7270761638129787883285519812967048789877760000,⟨-8261070476976659925905193052201363187327985000,-4245219408866026142154730481109211670799322500⟩)],
 [(-31860908811202882529457968102630089200000,⟨-39814595995841714518591044211923212887500,-506838040893027253804564628475494343750⟩),(-539205938364208443904560825135783770400000,⟨-675953506744508850935534648589845576165625,-1611362355553657276182053899180554656250⟩),(-8832785744392430752083408225136120382400000,⟨-11176164000812226519712608552644191220446875,-86300991507309186626070248230227907875000⟩),(-147448190305750855113665290373861368526400000,⟨-188998860152232864990336902617978237471696875,-9462882912301741463838328908902522376375000⟩),(-3061850117132691985705506076265876656670400000,⟨-3880997763454023780600090636041584275341681250,-247001934596831629335278467534073971153687500⟩),(-60033783604883198277117385420745532788131200000,⟨-76341236035023409737794806506841890527945137500,10382372464713882591188733688291223102493375000⟩)],
 [(-3104189437616350656064691901829344000000,⟨-7173778245377533473135293576683171453125,7951877702294298387849011867183965828125⟩),(-49287975784749337408365764087666658000000,⟨-119377281239703827683439793425873797359375,138793454180700956708546711837654008453125⟩),(-765452561140558315324608650746179480000000,⟨-1973294866260317339308156156272630148359375,2400012116824960853449304600593377494296875⟩),(-12738281299509481829322784920530187912000000,⟨-33718205412599348092208124046511910489046875,41038229233811772582269349926384282051156250⟩),(-279059972446295892083825999088610021020000000,⟨-650786049905976916430137946042811933673828125,714536955829813743224988322111012771384218750⟩),(-6577545755226717856184323409408704839336000000,⟨-13243968009234633605404571208912997940150109375,14055555912966396741170764034788501640588625000⟩),(-858619378458425586524494071613995887760000000,⟨-105289820289306157044403972380672706822873593750,309990172569212543512955946972719424732939375000⟩)],
 [(3502663144882834825504616805088020000000,⟨2293257748794532941860490598993771875000,4250217836841750108963050008388883750000⟩),(61639538303008469395295834013281430000000,⟨40902373875785430814554017121551869921875,73528210259736580033411460418418958437500⟩),(1081668249324099246159542832802461990000000,⟨726561367819356607812075710219120314453125,1269323460297149706432404251114237000312500⟩),(18822355859587410469761085750468642740000000,⟨12741358125318121759558552248604594137890625,21893942171467255258627066811830294262812500⟩),(322347042219821479088874319989707278320000000,⟨218084552778819542683141836944423549743359375,379595926039313388639294839673507472697812500⟩),(5508492114002953095463468164688365297840000000,⟨3726735603833748471843750631995970383669140625,6714833556408092348214324326749512932275312500⟩),(105023408420275082572108222264884008857200000000,⟨75667468380465989432794553944430645721258984375,122384375403038907362203444011074584360560937500⟩),(2477636061788871299534689476937249169412960000000,⟨2080519500224712312057407955953237048946846093750,2048797337882248692954568786631879396077948125000⟩)],
 [(1959623306692982900225799681386925000000,⟨1721502355386620734768350478097128125000,1221646550658417467698540780672477734375⟩),(34018772870807800202381855159410200000000,⟨29956376530509340580286533033509030078125,21032531229545156060499902740463418750000⟩),(589491531270957676577257456513160962500000,⟨520396218613427309227369740257118671484375,361421926773186802051299917839528444921875⟩),(10192137542294233241591282853811842750000000,⟨9020996613068468938525590614343710015625000,6201702318702007804531353695255322123046875⟩),(175872422093742375443124187075677298350000000,⟨156114775532872971649954264380610747672265625,106404519464589903065145114612970993555078125⟩),(3040606977337119067492298731519632816600000000,⟨2710197803977769964325005263040587900258203125,1829747006523144693651688936952584394439843750⟩),(53418363215715594115240667005583180794350000000,⟨48014308041298934910527622040874079575674218750,31539923250090734448643320838824953753668359375⟩),(975172577766424206973128562826107890003600000000,⟨892423951700018451714720226757490022787551171875,533165583534336705022021396433026731047129296875⟩),(17129013048527660225919208136338882147195200000000,⟨16124134152313365792771531690223515828656500781250,7659019298439125097482545737702450408649223437500⟩)],
 [(544925256108860233695593003755218750000,⟨512259050590405358601980396770541015625,229597517079137003307416881549980468750⟩),(9412699075452115894748820008238187500000,⟨8857958692386127659798585722828167968750,3937083488979087823430072465190410156250⟩),(162288082505153399310952790320703250000000,⟨152906846840771509705534982306968025390625,67342375924199111553067634721544687500000⟩),(2792721116265593167723842333930715875000000,⟨2634896488408085067768776703901373208984375,1148778479834693078702100864129502558593750⟩),(47977678931671451634405888970461362625000000,⟨45340928431018356354113053402019978132812500,19540901958163043786532981944407707187500000⟩),(823708617684339421846537897334937477750000000,⟨780115356595880525789407573568101019654296875,331291300779441331386746810415414018574218750⟩),(14169343608557113376218207446951431548500000000,⟨13461595806175292452171299530078872667337890625,5585925434809980903832875044900278927617187500⟩),(244949512975285010796905369129729307769500000000,⟨233871303543971302550480623086461041858640625000,92814294888578626603196558050061610832089843750⟩),(4205783078871309682817725709080818899242500000000,⟨4046565954850006411418883432246681867254267578125,1466159206398086396891513972321400311323242187500⟩),(63414135137583694635670681893751019026293000000000,⟨61639455586863899928328210881522121552166847656250,18861292971532015388203522629537379131192421875000⟩)],
 [(98005894521932088712841219244140625000,⟨94824900088189622611782889539111328125,30031620540891834170473093289794921875⟩),(1687169591424315177421206976122656250000,⟨1633360465362157449573192938579443359375,513186260029794217323087463028759765625⟩),(28981378821436033266120567431534062500000,⟨28075606085803704723848919366799453125000,8741925484476205553567665904150595703125⟩),(496654481466937643795282592484751250000000,⟨481499716002055514204642719545950332031250,148374964519435388854527711255981210937500⟩),(8489871721022528068406607102353853750000000,⟨8238294417205988546874870238537308662109375,2507396781711148067001640840321679033203125⟩),(144752766383815340991761290623917821875000000,⟨140621275603496042741996080604211191748046875,42137066993151180712601951773322715527343750⟩),(2461476679740559075019498998893779962500000000,⟨2394707054377050129737573269208641625976562500,702453871801345498261194984687157206005859375⟩),(41708322310666139847918404963828891347500000000,⟨40657064135711639805986586047468593539960937500,11550544433761216598410057086999768147246093750⟩),(700202701901952203341725425885649571001250000000,⟨684417125596860860308998850857946723163613281250,184578823873188305356035148702740526644052734375⟩),(11321593585509426394050242976535026416707500000000,⟨11106927827125260512769410123859376837176210937500,2745571084606927931946231805357488583673496093750⟩),(152970207748672649439421414959970831655175000000000,⟨150741514175505531665886000049969031928071484375000,32368663107482028610719564802542875934169335937500⟩)],
 [(12264075447094382658971253890625000000,⟨12044545488557882132317747470703125000,2794184575074600357904154578125000000⟩),(210547140696732800639219278443750000000,⟨206845601035243439968735170500244140625,47604373889288974545201171804492187500⟩),(3605471076323705773407023496600000000000,⟨3543389205289339972594213145177490234375,808103961177850988552604515160937500000⟩),(61565179682210572793489279024587500000000,⟨60530664066336637138913678126942871093750,13659536235941589766855161819909375000000⟩),(1047842275908773900075495748406031250000000,⟨1030742879834920770585553729350370605468750,229698232249431486318848622849462890625000⟩),(17766778656434931313855709233301071875000000,⟨17487123309706991044119441644035799560546875,3837363832004540105739991546824950390625000⟩),(299846640382260679820565034736711146875000000,⟨295338725586078946717963543729161057861328125,63543667643860820564976781092554831835937500⟩),(5028404900351622180146801513790019931250000000,⟨4957247983442537324500390132203723886230468750,1038679141802770366423778795845188926953125000⟩),(83447401117091629080192102232541719875000000000,⟨82360276903154157683381380259126715673828125000,16621705183008975693856859522178263460937500000⟩),(1354541678376624962740728053412123463425000000000,⟨1338833656142965132788033009367783044978515625000,255672127394386233085731032102879715600000000000⟩),(20718196267484504791253754927135911596275000000000,⟨20514745359634610052487969136701735937080078125000,3605407534421035115304311501131900816635937500000⟩),(256570433788718740808348868816746139487950000000000,⟨254582144038037387031254089723619140557410156250000,39540264758350944893155029073018603425103125000000⟩)],
 [(1094157554422671041148515337890625000,⟨1083647386882753141322114661621093750,184786581790695350730944786132812500⟩),(18740388375883498726698065507812500000,⟨18563638817276489458616880882568359375,3140154453781317033248112487792968750⟩),(320067252110037432580345626029296875000,⟨317111197121582149882183797628417968750,53151703775550400004088477108398437500⟩),(5448675156364048947737288667187500000000,⟨5399562361452072947662646298724365234375,895497641099534797887861850045166015625⟩),(92405334633697487730547048155468750000000,⟨91595944741414242835765589998864746093750,15003064192296451276195739206369628906250⟩),(1560064188751603839611015432705718750000000,⟨1546860474416360487469814604701490234375000,249619719551714967442638384863428710937500⟩),(26191304185048686421094497829904632812500000,⟨25978738790391440816130548017850670410156250,4116119278966619106197819976851709228515625⟩),(436489401634675547681097132290973703125000000,⟨433127816363169687754886584661085875976562500,67053459636240098639949836312148637207031250⟩),(7197629951975090993420899470695129531250000000,⟨7145793701085343252762352358609187587890625000,1073293917883322779288123740016556176757812500⟩),(116657069802162625719871481578138948125000000000,⟨115887562615874027625698176377579538945312500000,16711464195690750366122002306948565800781250000⟩),(1829627305679596547291098311301302605812500000000,⟨1818895040752454963902950763062931881925781250000,247927502895623095539028654616144234572265625000⟩),(26605193894350291145785400861858695684125000000000,⟨26472084873394538615221946979145664157445312500000,3333653522540709244466040283933063692738281250000⟩),(306406897033664366433331119608003242344000000000000,⟨305172614942312546430233441567447684231812500000000,34373123981356139879622506566861706637750000000000⟩)],
 [(69586312694396330142444770507812500,⟨69254118797053282225391425781250000,8503329625385705881117163085937500⟩),(1189454550320414312423499638671875000,⟨1183879735792132172958770207519531250,144190162300404893363260400390625000⟩),(20268973861497218155166899277343750000,⟨20175939187029001017215073050537109375,2434878974289572953639217797851562500⟩),(344173500926497661669901656542968750000,⟨342631114639735675927573711120605468750,40917362388568579010316727551269531250⟩),(5820081598924843083245857319941406250000,⟨5794712875168380936510544562135009765625,683635305122473831370850196362304687500⟩),(97936408442974546314310368864726562500000,⟨97523180523367761165357315112932128906250,11341875468322367218751141212646484375000⟩),(1638107394619300247768887946165625000000000,⟨1631457661718376067761810874130273437500000,186521181212097662762691973575000000000000⟩),(27190068168076639985526352417461093750000000,⟨27084719280435759225674925200910263671875000,3032792908756096512274770852052734375000000⟩),(446696566208934494155303995311788125000000000,⟨445061924836809910305590807589232265625000000,48564648690729410436913374751054687500000000⟩),(7230843160715580952044416938080063750000000000,⟨7206201466583203876648677978844929375000000000,760972888673277373611671189609067187500000000⟩),(114344431285673737683163610808767662500000000000,⟨113988409557841028062093255426824644531250000000,11536123622978354573150341410231196875000000000⟩),(1734332136629744267950259709492130057500000000000,⟨1729525415230969735484441495016642546562500000000,165463569969247775490979553417146401562500000000⟩),(24089125522372273215486360091498867492500000000000,⟨24031781835115008372582459630234834102656250000000,2131781995791563175440364920756681896875000000000⟩),(260703749940682964037651179808518257785000000000000,⟨260196077500099553756893140313023145761562500000000,20832261455228391877557087418110738581250000000000⟩)],
 [(3088391335485530863632934570312500,⟨3082155582497918290664886474609375,259076178943918249629913330078125⟩),(52699366087336385687949389648437500,⟨52594890473963786700738702392578125,4385304203291636459967993164062500⟩),(896320961761966045450928173828125000,⟨894580255444543742288885778808593750,73912322662867568690354882812500000⟩),(15187985869056974431178843847656250000,⟨15159171013932203962762898364257812500,1239600061471002257914792492675781250⟩),(256243726999840991957199104150390625000,⟨255770385233774113645940780529785156250,20668781153803499014620599505615234375⟩),(4301119507407317826580779288574218750000,⟨4293415133699089262605890533569335937500,342233314442503788764082110778808593750⟩),(71750720107278560099049246145898437500000,⟨71626718603741387833062183652294921875000,5618777453645800466833047923510742187500⟩),(1187808897257225428910699429775000000000000,⟨1185840769661137040277510602746875000000000,91276527180539409638157289413281250000000⟩),(19471718393034379462674837430200000000000000,⟨19441031833893320740056858407310937500000000,1462727067540505502850803300136328125000000⟩),(315026331065061216678995333497846875000000000,⟨314558941081147500025368014357200781250000000,23019091450676002838454840486963281250000000⟩),(5002261075360174731909655569351187500000000000,⟨4995366447720648418063916673712781250000000000,353192140240221179055717725035675781250000000⟩),(77181731402637664378971316770805237500000000000,⟨77084618004273592637694619820761696875000000000,5218944514297467453516817430418248437500000000⟩),(1133935387763331184216552490514028481250000000000,⟨1132662810548590769093706752870989420312500000000,72542874356095698566850812035052411718750000000⟩),(15107350207515853520335734552892107037500000000000,⟨15092692362072143159230219222034501596875000000000,899242983124116248430331613367641535937500000000⟩),(154857124844862809316492796723564832025000000000000,⟨154732606436677195736613890407227440981250000000000,8380934104917521191537102725211898503125000000000⟩)],
 [(90999758541881791296386718750000,⟨90947104498700847734985351562500,4700410098186188474121093750000⟩),(1550507630860418776199340820312500,⟨1549626555298957223586273193359375,79446657205748029202270507812500⟩),(26329534231359097393124633789062500,⟨26314871544341803795027313232421875,1337026676056483828492309570312500⟩),(445390696190041751763551513671875000,⟨445148222348237712055150451660156250,22389622664612751013866943359375000⟩),(7500843815434670013198706054687500000,⟨7496863564110017653228590087890625000,372772388069579784704545898437500000⟩),(125667428909291893218215961914062500000,⟨125602658724660806208372791748046875000,6164308253063882908718305664062500000⟩),(2092440321450371128672371313476562500000,⟨2091397232608807452990819158935546875000,101109135883279274076836645507812500000⟩),(34580516465630630757535735939453125000000,⟨34563928865578041435089189216308593750000,1642083878955600268355956869140625000000⟩),(566200106636992184704314291468750000000000,⟨565940410123770619454343878789062500000000,26342308587597401822743791843750000000000⟩),(9160807981494085402493962518046875000000000,⟨9156821631660512388564454461972656250000000,415997459255889821736819151171875000000000⟩),(145883488629322106789130866046796875000000000,⟨145823849715432432640872590654941406250000000,6434771677375421515499357047734375000000000⟩),(2272077978822971072179999760172656250000000000,⟨2271216160321916340997829325274804687500000000,96738569513883390274433702163281250000000000⟩),(34226339750736259185893070932830875000000000000,⟨34214485867965123970826496648668906250000000000,1395142152303121215344025728412375000000000000⟩),(487963518368263741497742954170672375000000000000,⟨487812400486322077714911306769435781250000000000,18835757457819785353171994587950375000000000000⟩),(6258981016637998977425805020440704375000000000000,⟨6257295119277722282990377759833877031250000000000,225444301088597128602623645502991875000000000000⟩),(61144620314478857228771311298293653750000000000000,⟨61130821383856825762295171115417602812500000000000,2014058292473687973849338512947018750000000000000⟩)],
 [(1600638929609721664581298828125,⟨1600638929609721664581298828125,38453788098732052001953125000⟩),(27238853899113610012207031250000,⟨27238853899113610012207031250000,649190422608005819091796875000⟩),(461945921926951945582580566406250,⟨461945921926951945582580566406250,10912676115224731963348388671875⟩),(7803656810610520095302124023437500,⟨7803656810610520095302124023437500,182537304620262026437683105468750⟩),(131238813516823253642244873046875000,⟨131238813516823253642244873046875000,3036049848715564970073852539062500⟩),(2195712286664165525027680664062500000,⟨2195712286664165525027680664062500000,50164970695752166342316894531250000⟩),(36512968967752091469201276855468750000,⟨36512968967752091469201276855468750000,822468012076329998236292724609375000⟩),(602798373787363941093370092773437500000,⟨602798373787363941093370092773437500000,13360170673259765480279333496093750000⟩),(9864597649678979750393321425781250000000,⟨9864597649678979750393321425781250000000,214596542789702943286437685546875000000⟩),(159680304812765254239799583906250000000000,⟨159680304812765254239799583906250000000000,3399345750970403051221772578125000000000⟩),(2549092422675388823673509949960937500000000,⟨2549092422675388823673509949960937500000000,52907702580110957882730575449218750000000⟩),(39952790489807310963451688291953125000000000,⟨39952790489807310963451688291953125000000000,804735898591264345462068710507812500000000⟩),(610502419462227826198713714822656250000000000,⟨610502419462227826198713714822656250000000000,11863435476737147371802541945703125000000000⟩),(8986897232865066500022720699995625000000000000,⟨8986897232865066500022720699995625000000000000,167210093224107777658378026119062500000000000⟩),(124566121216174743254173351005666562500000000000,⟨124566121216174743254173351005666562500000000000,2197280544219967118686869620093906250000000000⟩),(1543247143253765181212080431127685625000000000000,⟨1543247143253765181212080431127685625000000000000,25470075999905007976797986940021562500000000000⟩),(14440524276408554065337931393482895000000000000000,⟨14440524276408554065337931393482895000000000000000,219021424978317897079529891472532500000000000000⟩)],
 [(12723679885609870147705078125,⟨12723679885609870147705078125,0⟩),(216302558055367792510986328125,⟨216302558055367792510986328125,0⟩),(3664419807055642602539062500000,⟨3664419807055642602539062500000,0⟩),(61837084244063968917846679687500,⟨61837084244063968917846679687500,0⟩),(1038863015300274677819824218750000,⟨1038863015300274677819824218750000,0⟩),(17363853255733162472131347656250000,⟨17363853255733162472131347656250000,0⟩),(288507100249104853383105468750000000,⟨288507100249104853383105468750000000,0⟩),(4760367154110230080821240234375000000,⟨4760367154110230080821240234375000000,0⟩),(77896917067258310413438476562500000000,⟨77896917067258310413438476562500000000,0⟩),(1261930056489584628697703320312500000000,⟨1261930056489584628697703320312500000000,0⟩),(20190880903833354059163253125000000000000,⟨20190880903833354059163253125000000000000,0⟩),(318006374235375326431821236718750000000000,⟨318006374235375326431821236718750000000000,0⟩),(4906384059631505036376670509375000000000000,⟨4906384059631505036376670509375000000000000,0⟩),(73595760894472575545650057640625000000000000,⟨73595760894472575545650057640625000000000000,0⟩),(1059778956880405087857360830025000000000000000,⟨1059778956880405087857360830025000000000000000,0⟩),(14307015917885468686074371205337500000000000000,⟨14307015917885468686074371205337500000000000000,0⟩),(171684191014625624232892454464050000000000000000,⟨171684191014625624232892454464050000000000000000,0⟩),(1545157719131630618096032090176450000000000000000,⟨1545157719131630618096032090176450000000000000000,0⟩)]]

def rowTable : ℕ→List (List Values)
  | 0 => table0
  | 1 => table1
  | 2 => table2
  | 3 => table3
  | 4 => table4
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | 10 => table10
  | 11 => table11
  | 12 => table12
  | 13 => table13
  | 14 => table14
  | 15 => table15
  | 16 => table16
  | 17 => table17
  | _ => []

def stored (s a b : ℕ) : Values := (((rowTable s)[b]?).getD [])[a]?.getD 0

def agrees (s a b : ℕ) : Prop :=
  stored (s+1) a b = layer denom numer s (stored s) a b

instance (s a b : ℕ) : Decidable (agrees s a b) := inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem level0 : ∀ b : Fin 2, ∀ a : Fin (b.val+1), agrees 0 a b := by decide

theorem level1 : ∀ b : Fin 3, ∀ a : Fin (b.val+1), agrees 1 a b := by decide

theorem level2 : ∀ b : Fin 4, ∀ a : Fin (b.val+1), agrees 2 a b := by decide

theorem level3 : ∀ b : Fin 5, ∀ a : Fin (b.val+1), agrees 3 a b := by decide

theorem level4 : ∀ b : Fin 6, ∀ a : Fin (b.val+1), agrees 4 a b := by decide

theorem level5 : ∀ b : Fin 7, ∀ a : Fin (b.val+1), agrees 5 a b := by decide

theorem level6 : ∀ b : Fin 8, ∀ a : Fin (b.val+1), agrees 6 a b := by decide

theorem level7 : ∀ b : Fin 9, ∀ a : Fin (b.val+1), agrees 7 a b := by decide

theorem level8 : ∀ b : Fin 10, ∀ a : Fin (b.val+1), agrees 8 a b := by decide

theorem level9 : ∀ b : Fin 11, ∀ a : Fin (b.val+1), agrees 9 a b := by decide

theorem level10 : ∀ b : Fin 12, ∀ a : Fin (b.val+1), agrees 10 a b := by decide

theorem level11 : ∀ b : Fin 13, ∀ a : Fin (b.val+1), agrees 11 a b := by decide

theorem level12 : ∀ b : Fin 14, ∀ a : Fin (b.val+1), agrees 12 a b := by decide

theorem level13 : ∀ b : Fin 15, ∀ a : Fin (b.val+1), agrees 13 a b := by decide

theorem level14 : ∀ b : Fin 16, ∀ a : Fin (b.val+1), agrees 14 a b := by decide

theorem level15 : ∀ b : Fin 17, ∀ a : Fin (b.val+1), agrees 15 a b := by decide

theorem level16 : ∀ b : Fin 18, ∀ a : Fin (b.val+1), agrees 16 a b := by decide


end Parking

end

section

namespace Parking
open Finset
theorem table_step {s a b : ℕ} (hs : s<17) (hab : a≤b) (hb : b≤s+1) : agrees s a b := by
  have h (k : ℕ) (e : s=k) (h : ∀ b : Fin (k+2), ∀ a : Fin (b.val+1), agrees k a b) : agrees s a b := by
    subst s; exact h ⟨b,by omega⟩ ⟨a,by change a<b+1; omega⟩

  by_cases eq : s=0
  · exact h 0 eq level0

  by_cases eq : s=1
  · exact h 1 eq level1

  by_cases eq : s=2
  · exact h 2 eq level2

  by_cases eq : s=3
  · exact h 3 eq level3

  by_cases eq : s=4
  · exact h 4 eq level4

  by_cases eq : s=5
  · exact h 5 eq level5

  by_cases eq : s=6
  · exact h 6 eq level6

  by_cases eq : s=7
  · exact h 7 eq level7

  by_cases eq : s=8
  · exact h 8 eq level8

  by_cases eq : s=9
  · exact h 9 eq level9

  by_cases eq : s=10
  · exact h 10 eq level10

  by_cases eq : s=11
  · exact h 11 eq level11

  by_cases eq : s=12
  · exact h 12 eq level12

  by_cases eq : s=13
  · exact h 13 eq level13

  by_cases eq : s=14
  · exact h 14 eq level14

  by_cases eq : s=15
  · exact h 15 eq level15

  by_cases eq : s=16
  · exact h 16 eq level16

  omega

theorem table_lengths : ∀ s : Fin 18, ∀ b : Fin (s.val+1),
   ((((rowTable s)[b.val]?).getD [])).length = b.val+1 := by decide

theorem stored_out {s a b : ℕ} (hs : s≤17) (hb : b≤s) (lt : b<a) : stored s a b=0 := by
  unfold stored
  have hen := table_lengths ⟨s,by omega⟩ ⟨b,by change b<s+1; omega⟩
  change (((rowTable s)[b]?).getD []).length=b+1 at hen
  have le : (((rowTable s)[b]?).getD []).length≤a := by omega
  rw [List.getElem?_eq_none le]
  rfl

theorem table_correct (s a b : ℕ) (hs : s≤17) (hb : b≤s) :
    count denom numer s a b=stored s a b := by
  induction s generalizing a b with
  | zero =>
    obtain rfl : b=0 := by omega
    cases a <;> rfl
  | succ s ih =>
    by_cases h : a≤b
    · rw [count,
        (show stored (s+1) a b = _ from table_step (by omega) h hb)]
      unfold layer
      simp only [if_pos h]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      have hz' : z≤s := by simpa using hz
      rw [ih _ _ (by omega) hz',ih _ _ (by omega) hz']
    · rw [count_out _ _ _ _ _ (by omega),stored_out hs hb (by omega)]

theorem evaluated : count denom numer 17 0 0 = (7605345962936517377435650735324293611520,⟨-524228962328144024049097856230419399555,6458196065707174829411496511095183539325⟩) := by
  rw [table_correct 17 0 0 (by decide) (by decide)]
  rfl

end Parking

end

section

namespace Parking
open Polynomial Complex
noncomputable section

/-- Off the real axis each real linear factor gains squared absolute
value. Multiplying over the real roots proves this test for splitting. -/
theorem vertical_test {P : ℝ[X]} (h : P.Splits) (x y : ℝ) :
    Complex.normSq (P.aeval (x:ℂ)) ≤ Complex.normSq (P.aeval (⟨x,y⟩:ℂ)) := by
  obtain ⟨m,hm⟩ := splits_iff_exists_multiset.mp h
  have root (r : ℝ) :
      Complex.normSq ((x:ℂ) - r) ≤ Complex.normSq ((⟨x,y⟩:ℂ) - r) := by
    simp [Complex.normSq_apply]
    exact mul_self_nonneg _
  have prod (t : Multiset ℝ) :
      Complex.normSq (aeval (x:ℂ) ((t.map (fun a => (X-C a : ℝ[X]))).prod)) ≤
      Complex.normSq (aeval (⟨x,y⟩:ℂ) ((t.map (fun a => (X-C a : ℝ[X]))).prod)) := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C,
        Complex.coe_algebraMap]
      exact mul_le_mul (root a) ih (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [hm]
  simp only [map_mul,aeval_C]
  exact mul_le_mul_of_nonneg_left (prod m) (Complex.normSq_nonneg _)

theorem complex_pair {P : ℝ[X]} (h : ¬P.Splits) :
    ∃ z : ℂ, z.im≠0 ∧ P.aeval z=0 ∧ P.aeval (star z)=0 := by
  classical
  have bad : ∃ z∈(P.map (algebraMap ℝ ℂ)).roots, z∉(algebraMap ℝ ℂ).range := by
    by_contra! hn
    exact h (.of_splits_map _ (IsAlgClosed.splits _) hn)
  obtain ⟨z,hz,hr⟩ := bad
  have ev : P.aeval z=0 := by
    rw [aeval_def,← eval_map]
    exact isRoot_of_mem_roots hz
  refine ⟨z,fun hz0 => hr ⟨z.re,by apply Complex.ext <;> simp [hz0]⟩,ev,?_⟩
  simpa [aeval_conj,ev]

end
end Parking

end

section

namespace Parking
open Polynomial Complex
noncomputable section

/-- The parking-function excedance polynomial, summed over all length n
words on n preferences that meet every parking bound. -/
def polynomial (n : ℕ) : ℝ[X] := wordSum X n

theorem aeval_poly (n : ℕ) (z : ℂ) : (polynomial n).aeval z = wordSum z n := by
  classical
  unfold polynomial wordSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : parking w <;> simp [hw]

def embedR : Values→+*ℂ := (Int.castRingHom ℂ).comp (RingHom.fst _ _)
def embedC : Values→+*ℂ := GaussianInt.toComplex.comp (RingHom.snd _ _)

theorem evaluated_at (F : Values→+*ℂ) (z : ℂ) (hd : F denom=45) (hz : F numer=45*z) :
    F (count denom numer 17 0 0) = 45^17*(polynomial 17).aeval z := by
  rw [map_count,hd,hz,scaled_count,aeval_poly,words_eq,total_count,Fintype.card_fin]

theorem obstruction (checked : count denom numer 17 0 0 = (7605345962936517377435650735324293611520,⟨-524228962328144024049097856230419399555,6458196065707174829411496511095183539325⟩)) : ¬(polynomial 17).Splits := by
  intro h
  let x : ℝ := -1/5
  let y : ℝ := 1/45
  have hd1 : embedR denom=45 := by norm_num [embedR,denom]
  have hz1 : embedR numer=45*(x:ℂ) := by norm_num [x,embedR,numer,Complex.ofReal_div]
  have hd2 : embedC denom=45 := by norm_num [embedC,denom,GaussianInt.toComplex_def]
  have hz2 : embedC numer=45*(⟨x,y⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [embedC,numer,x,y,GaussianInt.toComplex_def,Complex.mul_re,Complex.mul_im]
  have hr := (evaluated_at embedR (x:ℂ) hd1 hz1).symm
  have hc := (evaluated_at embedC (⟨x,y⟩ : ℂ) hd2 hz2).symm
  rw [checked] at hr hc
  have w := mul_le_mul_of_nonneg_left (vertical_test h x y) (Complex.normSq_nonneg (45^17))
  rw [← map_mul,← map_mul,hr,hc] at w
  norm_num [embedR,embedC,GaussianInt.toComplex_def,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im] at w

end
end Parking

end

section

namespace Parking
open Polynomial Complex
noncomputable section

theorem not_split : ¬(polynomial 17).Splits := obstruction evaluated

/-- The size-17 polynomial has a genuinely nonreal conjugate pair. -/
theorem conjugate_roots : ∃ z : ℂ, z.im≠0 ∧ (polynomial 17).aeval z=0 ∧ (polynomial 17).aeval (star z)=0 :=
  complex_pair not_split

end
end Parking

end
