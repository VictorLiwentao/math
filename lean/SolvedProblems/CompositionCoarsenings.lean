module

public import SolvedProblems.CompositionWindows
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section
namespace CompositionCuts

open Finset Polynomial

def mass (p : Poly) (deleted : Bool) := if deleted then p else 1-p

/-- Given a cut mask, the inclusive endpoints of this part must both be
retained. Its internal boundaries must all be absent. -/
def allows (a k i : ℕ) (del : Bool) : Bool :=
  if i=a ∨ i=a+1+k then !del else if a<i ∧ i<a+1+k then del else true

def intervalFactor (p : ℕ → Poly) (a k i : ℕ) : Poly :=
  if i=a ∨ i=a+1+k then 1-p i else if a<i ∧ i<a+1+k then p i else 1

theorem sum_allowed (p : ℕ → Poly) (a k i : ℕ) :
    ∑ del : Bool, (if allows a k i del then mass (p i) del else 0) = intervalFactor p a k i := by
  by_cases e : i=a ∨ i=a+1+k <;> by_cases h : a<i ∧ i<a+1+k <;>
    simp [Fintype.univ_bool,allows,intervalFactor,e,h,mass]

def occurrence (n a k : ℕ) (d : Fin (n+1) → Bool) : Prop :=
  a+k < n ∧ ∀ j, allows a k j.val (d j) = true

instance (n a k : ℕ) (d : Fin (n+1) → Bool) : Decidable (occurrence n a k d) :=
  inferInstanceAs (Decidable (_ ∧ ∀ j : Fin (n+1), allows a k j.val (d j) = true))

def law (n : ℕ) (cuts : Finset ℕ) (d : Fin (n+1) → Bool) : Poly :=
  ∏ i, mass (probability n cuts i.val) (d i)

def coarsening (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly :=
  ∑ d : Fin (n+1) → Bool, law n cuts d *
    ∑ a ∈ range n, (if occurrence n a k d then 1 else 0)

/-- All unrestricted boundaries integrate out independently; only the two
ends and the internal boundaries of the tested interval remain. -/
theorem marginal (n : ℕ) (cuts : Finset ℕ) (a k : ℕ) (h : a+k < n) :
    ∑ d : Fin (n+1) → Bool, (if occurrence n a k d then law n cuts d else 0) =
      ∏ i : Fin (n+1), intervalFactor (probability n cuts) a k i.val := by
  let p := probability n cuts
  calc _ = ∑ d : Fin (n+1) → Bool, ∏ i, (if allows a k i.val (d i) then mass (p i.val) (d i) else 0) := by
         apply sum_congr rfl
         intro d _
         by_cases all : ∀ i : Fin (n+1), allows a k i.val (d i) = true
         · simp [occurrence,h,all,law,p]
         · obtain ⟨i,hi⟩ := Classical.not_forall.mp all
           rw [if_neg (fun e => hi (e.2 i))]
           exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
       _ = ∏ i : Fin (n+1), ∑ b : Bool, (if allows a k i.val b then mass (p i.val) b else 0) :=
         (Fintype.prod_sum (κ := fun _ : Fin (n+1) => Bool)
           (fun (i : Fin (n+1)) (b : Bool) => if allows a k i.val b then mass (p i.val) b else 0)).symm
       _ = _ := by simp only [sum_allowed,p]

theorem product_interval (p : ℕ → Poly) (n a k : ℕ) (h : a+k < n) :
    ∏ i : Fin (n+1), intervalFactor p a k i.val = (1-p a)*window p a k*(1-p (a+1+k)) := by
  let F := intervalFactor p a k
  rw [Fin.prod_univ_eq_prod_range]
  change ∏ i ∈ range (n+1), F i = _
  have decomp : n+1 = ((a+1+k)+1)+(n-(a+1+k)) := by omega
  have init : ∏ i ∈ range a, F i = 1 := by
    apply prod_eq_one
    intro i hi
    have hi' := mem_range.mp hi
    simp [F,intervalFactor,show i≠a by omega,show i≠a+1+k by omega,show ¬a<i by omega]
  have mid : ∏ i ∈ range k, F (a+1+i) = window p a k := by
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp [F,intervalFactor,show a+1+i ≠ a by omega,ne_of_lt hi',
      show a < a+1+i by omega,show a+1+i < a+1+k by omega]
  have tail : ∏ i ∈ range (n-(a+1+k)), F ((a+1+k+1)+i) = 1 := by
    apply prod_eq_one
    intro i _
    simp [F,intervalFactor,show a+1+k+1+i ≠ a by omega,show a+1+k+1+i ≠ a+1+k by omega,
      show ¬a+1+k+1+i < a+1+k by omega]
  rw [decomp,prod_range_add,tail,mul_one,prod_range_succ,prod_range_add,mid,prod_range_succ,init,one_mul]
  simp [F,intervalFactor]

theorem coarsening_eq_zeta (n : ℕ) (cuts : Finset ℕ) (k : ℕ) :
    coarsening n cuts k = zeta n cuts k := by
  classical
  unfold coarsening
  simp_rw [Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases h : a+k<n
  · rw [marginal n cuts a k h,product_interval _ n a k h]
  · have w := window_monomial n cuts a k (mem_range.mp ha)
    rw [if_neg h] at w
    simp [occurrence,h,w]

/-- Equality for the actual coarsening sum of weighted part counts on every
part size precisely recovers the full substring-composition multiset. -/
theorem coarsening_characterization {n m : ℕ} {A B : Finset ℕ} :
    (∀ k, coarsening n A k = coarsening m B k) ↔
      ∀ k b, spectrum n A k b = spectrum m B k b := by
  simp only [coarsening_eq_zeta,← characterization,funext_iff]

end CompositionCuts
