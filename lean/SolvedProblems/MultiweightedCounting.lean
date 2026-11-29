module

public import SolvedProblems.MultiweightedFirstBlock
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Multiweighted
open Finset
noncomputable section
open scoped Classical

abbrev RootSet (n : ℕ) := {s : Finset (Fin (n+1)) // (0:Fin (n+1))∈s}

def rootIndex {n} (s : RootSet n) : Fin (n+1) :=
  ⟨s.1.card-1,by have a := card_le_univ s.1; simp only [Fintype.card_fin] at a; omega⟩

theorem root_size {n} (s : RootSet n) : s.1.card=(rootIndex s).val+1 := by
  have := card_pos.mpr ⟨0,s.2⟩
  dsimp [rootIndex]; omega

theorem root_index_count {n} (i : Fin (n+1)) : Fintype.card {s : RootSet n // rootIndex s=i}=n.choose i := by
  let f := (univ.powersetCard (i.val+1) : Finset (Finset (Fin (n+1)))).filter ({0} ⊆ ·)
  have eq : ∀ s : Finset (Fin (n+1)), s∈f ↔ (0∈s ∧ s.card=i.val+1) := by
    simp [f,and_comm]
  let e : {s : RootSet n // rootIndex s=i} ≃ ↥f :=
    { toFun := fun x => ⟨x.1.1,(eq _).mpr ⟨x.1.2,(root_size _).trans (congrArg (fun j : Fin (n+1) => j.val+1) x.2)⟩⟩
      invFun := fun y => ⟨⟨y.1,((eq _).mp y.2).1⟩,Fin.ext (by dsimp [rootIndex]; rw [((eq _).mp y.2).2]; omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  simpa [f] using card_filter_powersetCard_subset ({0}:Finset (Fin (n+1))) univ (i.val+1) (subset_univ _) (by simp)

def rootSet {n k r} (p : Part (n+1) (k+1) r) : RootSet n := ⟨firstBlock p,by simp [firstBlock,p.first_zero]⟩

theorem count_at_root {n k r} (s : RootSet n) :
    Fintype.card {p : Part (n+1) (k+1) r // rootSet p=s} =
      Nat.multichoose r (rootIndex s).val * Fintype.card (Part (n-(rootIndex s).val) k r) := by
  have e : {p : Part (n+1) (k+1) r // rootSet p=s} ≃ {p : Part (n+1) (k+1) r // firstBlock p=s.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  rw [Fintype.card_congr e,Fintype.card_congr (parts_over s.1 s.2),Fintype.card_prod,compositions_count]
  have sz := root_size s
  have cp : s.1ᶜ.card = n-(rootIndex s).val := by rw [card_compl,Fintype.card_fin,sz]; omega
  rw [cp,sz,Nat.add_sub_cancel]

theorem partition_count (n k r : ℕ) : Fintype.card (Part (n+1) (k+1) r) =
    ∑ j : Fin (n+1), n.choose j * Nat.multichoose r j * Fintype.card (Part (n-j.val) k r) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (@rootSet n k r)),Fintype.card_sigma]
  simp_rw [count_at_root]
  let e := Equiv.sigmaFiberEquiv (@rootIndex n)
  rw [←Fintype.sum_equiv e _ (fun s : RootSet n => Nat.multichoose r (rootIndex s).val *
      Fintype.card (Part (n-(rootIndex s).val) k r)) (fun _ => rfl),Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  have sub (x : {s : RootSet n // rootIndex s=j}) : rootIndex ((e ⟨j,x⟩))=j := x.2
  simp only [sub,sum_const,card_univ,root_index_count,nsmul_eq_mul]
  simp [mul_assoc]

end
end Multiweighted
