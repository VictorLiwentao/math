module

public import SolvedProblems.ProfiniteArithmeticGraph
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace ProfiniteGraph.Arithmetic
open Function
def opIndex : Bool×ℕ×ℕ ≃ ℕ :=
  ((Equiv.refl Bool).prodCongr Nat.pairEquiv).trans Equiv.boolProdNatEquivNat
def posIndex : Fin 3×Bool×ℕ×ℕ ≃ ℕ :=
  ((Equiv.refl (Fin 3)).prodCongr opIndex).trans ((Equiv.prodComm _ _).trans (Nat.divModEquiv 3).symm)
def sumIndex {A B : Type} (a : A≃ℕ) (b : B≃ℕ) : (A⊕B)≃ℕ := (a.sumCongr b).trans Equiv.natSumNatEquivNat
def coreIndex : Core≃ℕ := sumIndex (Equiv.refl ℕ) (sumIndex opIndex posIndex)
def index : Vertex≃ℕ := sumIndex coreIndex ((coreIndex.prodCongr (Equiv.refl ℕ)).trans Nat.pairEquiv)

theorem opIndex_decode : Primrec opIndex.symm := Primrec.nat_bodd.pair (Primrec.unpair.comp Primrec.nat_div2)

theorem posIndex_decode : Primrec posIndex.symm := by
  apply Primrec.pair
  · apply Primrec.fin_val_iff.mp
    exact Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  · exact opIndex_decode.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 3))

theorem sumIndex_decode {A B : Type} [Primcodable A] [Primcodable B] (a : A≃ℕ) (b : B≃ℕ)
    (ha : Primrec a.symm) (hb : Primrec b.symm) : Primrec (sumIndex a b).symm := by
  apply (Primrec.cond Primrec.nat_bodd (Primrec.sumInr.comp (hb.comp Primrec.nat_div2))
    (Primrec.sumInl.comp (ha.comp Primrec.nat_div2))).of_eq
  intro n
  simp [sumIndex,Equiv.natSumNatEquivNat,Equiv.boolProdNatEquivNat,Equiv.boolProdEquivSum]
  cases n.bodd <;> rfl

theorem coreIndex_decode : Primrec coreIndex.symm :=
  sumIndex_decode _ _ Primrec.id (sumIndex_decode _ _ opIndex_decode posIndex_decode)

theorem index_decode : Primrec index.symm := sumIndex_decode _ _ coreIndex_decode
  (((coreIndex_decode.comp Primrec.fst).pair Primrec.snd).comp Primrec.unpair)

def graph (i j : ℕ) := edge (index.symm i) (index.symm j)
theorem graph_is_simple (i j : ℕ) : Element.Linked graph i j ↔ graph i j := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,lt,h⟩,eq|eq⟩ <;> cases eq
    · exact h
    · exact symmetric h
  · intro h
    rcases lt_trichotomy i j with lt|eq|lt
    · exact ⟨⟨(i,j),lt,h⟩,Or.inl rfl⟩
    · exact (irreflexive _ (eq ▸ h)).elim
    · exact ⟨⟨(j,i),lt,symmetric h⟩,Or.inr rfl⟩

end ProfiniteGraph.Arithmetic
