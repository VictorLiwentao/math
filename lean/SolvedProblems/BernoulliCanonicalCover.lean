module

public import SolvedProblems.BernoulliJointType
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace BernoulliJointType
open Finset

/-- Explicit deterministic enumeration, independent of any choice of ordering
on a quotient presentation of finite sets. -/
def enumerateSubsets {α : Type} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a::xs => let rest := enumerateSubsets xs; rest ++ rest.map (insert a)

theorem enumerateSubsets_complete {α : Type} [DecidableEq α] (xs : List α) (B : Finset α)
    (sub : B⊆xs.toFinset) : B∈enumerateSubsets xs := by
  induction xs generalizing B with
  | nil =>
    have eq : B=∅ := by simpa using sub
    simp [eq,enumerateSubsets]
  | cons a xs ih =>
    rw [enumerateSubsets,List.mem_append]
    by_cases ha : a∈B
    · apply Or.inr
      apply List.mem_map.mpr
      refine ⟨B.erase a,ih _ (fun j hj => ?_),insert_erase ha⟩
      have j' := sub (mem_erase.mp hj).2
      simpa [(mem_erase.mp hj).1] using j'
    · exact Or.inl (ih _ fun j hj => by
        have ne : j≠a := by rintro rfl;exact ha hj
        simpa [ne] using sub hj)

def binaryWords (n : ℕ) := enumerateSubsets (List.finRange n)

theorem mem_binaryWords {n} (v : Word n) : v∈binaryWords n :=
  enumerateSubsets_complete _ v (fun j _ => List.mem_toFinset.mpr (List.mem_finRange j))

def coverTest (n c a b k L : ℕ) (B : Finset (Word n)) :=
  decide (B⊆typeClass n (a+b)) && decide (B.card=L) &&
  (binaryWords n).all (fun v => decide (v.card=c → k≤((candidates v a b) ∩ B).card))

theorem coverTest_iff {n c a b k L} (B : Finset (Word n)) :
    coverTest n c a b k L B=true ↔ B⊆typeClass n (a+b) ∧ B.card=L ∧
      ∀ v : Word n,v.card=c → k≤((candidates v a b) ∩ B).card := by
  simp only [coverTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_binaryWords,forall_const,and_assoc]

/-- For fixed integer counts the codebook is built by exhaustive search. -/
def canonicalCover (n c a b k L : ℕ) : Option (Finset (Word n)) :=
  (enumerateSubsets (binaryWords n)).find? (coverTest n c a b k L)

theorem canonicalCover_correct {n c a b k L} {B : Finset (Word n)}
    (h : canonicalCover n c a b k L=some B) :
    B⊆typeClass n (a+b) ∧ B.card=L ∧ ∀ v : Word n,v.card=c → k≤((candidates v a b) ∩ B).card :=
  (coverTest_iff B).mp (List.find?_some h)

theorem canonicalCover_exists (n c a b k r t L : ℕ) (deg : k+r≤c.choose a*(n-c).choose b)
    (budget : 2*n.choose (a+b)≤t*r) (small : t*(n+k+1)≤L) (large : L≤n.choose (a+b)) :
    ∃ B,canonicalCover n c a b k L=some B := by
  obtain ⟨B,sub,size,meets⟩ := binary_type_multicover n c a b k r t L deg budget small large
  have yes : (canonicalCover n c a b k L).isSome := List.find?_isSome.mpr
    ⟨B,enumerateSubsets_complete _ _ (fun x _ => List.mem_toFinset.mpr (mem_binaryWords x)),
      (coverTest_iff B).mpr ⟨sub,size,meets⟩⟩
  exact Option.isSome_iff_exists.mp yes

def bits {n} (v : Word n) : List Bool := List.ofFn fun j : Fin n => decide (j∈v)

@[simp] theorem bits_length {n} (v : Word n) : (bits v).length=n := by simp [bits]

theorem bits_injective (n : ℕ) : Function.Injective (@bits n) := by
  intro u v eq
  ext j
  have h := List.ofFn_inj.mp eq
  simpa only [decide_eq_decide] using congrFun h j

end BernoulliJointType
