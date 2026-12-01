module

public import SolvedProblems.ProfiniteEffectivePrograms
public import SolvedProblems.ProfiniteComputableGraph

@[expose] public section
namespace ProfiniteGraph

/-- Uniform total programs for the sizes, units, products, inverses, and bonding
maps of the given finite tables. Operation codes are specified on every valid input. -/
def Tower.HasPrimitiveRecursivePresentation (T : Tower) : Prop :=
  Primrec (fun n=>(T.table n).size) ∧ Primrec (fun n=>(T.table n).unit.val) ∧
  (∃m : ℕ×ℕ×ℕ→ℕ, Primrec m ∧ ∀n (a b : (T.table n).Carrier),
    m (n,a.val,b.val)=((T.table n).product a b).val) ∧
  (∃i : ℕ→ℕ→ℕ, Primrec₂ i ∧ ∀n (a : (T.table n).Carrier),
    i n a.val=((T.table n).inverse a).val) ∧
  (∃d : ℕ→ℕ→ℕ, Primrec₂ d ∧ ∀n (a : (T.table (n+1)).Carrier),
    d n a.val=(T.bond n a).val)

namespace Effective
theorem tower_primitive {R : ℕ→ℕ→Bool} (h : Primrec₂ R) :
    (tower R).HasPrimitiveRecursivePresentation := by
  refine ⟨prim_size h,(Primrec.const 0).of_eq (fun n=>(unitCode_encode R n).symm),
    ⟨_,prim_multiplyCode h,?_⟩,⟨_,prim_inverseCode h,?_⟩,
    ⟨fun n c=>c%size R n,(Primrec.nat_mod.comp Primrec.snd ((prim_size h).comp Primrec.fst)).to₂,?_⟩⟩
  · intro n a b
    obtain ⟨g,rfl⟩:=(number R n).surjective a
    obtain ⟨k,rfl⟩:=(number R n).surjective b
    change multiplyCode R n (encode R g) (encode R k)=((number R n g)*(number R n k)).val
    rw [←map_mul];exact multiplyCode_encode R _ _
  · intro n a
    obtain ⟨g,rfl⟩:=(number R n).surjective a
    change inverseCode R n (encode R g)=((number R n g)⁻¹).val
    rw [←map_inv];exact inverseCode_encode R _
  · intro n a
    obtain ⟨g,rfl⟩:=(number R (n+1)).surjective a
    change (encode R g).val%size R n=(number R n (GraphTower.restrict _ _ ((number R (n+1)).symm (number R (n+1) g)))).val
    rw [MulEquiv.symm_apply_apply];exact bondCode_encode R _

end Effective
namespace Arithmetic
def adjacency (i j : ℕ) := edgeBool (index.symm i) (index.symm j)
theorem prim_adjacency : Primrec₂ adjacency := prim_edgeBool.comp₂ (index_decode.comp₂ Primrec₂.left) (index_decode.comp₂ Primrec₂.right)
theorem adj_rel : Effective.Rel adjacency=graph :=
  funext fun i=>funext fun j=>propext (edgeBool_iff _ _)

/-- One fixed, explicitly numbered computable inverse system interprets all
sentences of full second-order arithmetic using pure first-order group sentences. -/
theorem computable_arithmetic_tower : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧
    ∀φ : Formula 0 0,T.satisfies φ.graph.sentence ↔ φ.eval Fin.elim0 Fin.elim0 := by
  refine ⟨Effective.tower adjacency,Effective.tower_primitive prim_adjacency,?_⟩
  intro φ
  let eqv : (Effective.tower adjacency).limit ≃* (Tower.graph graph).limit :=
    (Effective.equiv adjacency).symm.trans (adj_rel ▸ Tower.graph_equiv (Effective.Rel adjacency))
  have empty : (Fin.elim0 : Fin 0→(Tower.graph graph).limit)=eqv ∘ Fin.elim0 := funext (fun i=>i.elim0)
  refine Iff.trans ?_ (group_arithmetic_truth φ)
  change φ.graph.sentence.eval _ ↔ φ.graph.sentence.eval (Fin.elim0 : Fin 0→(Tower.graph graph).limit)
  rw [empty];exact (φ.graph.sentence.eval_equiv eqv Fin.elim0).symm

end Arithmetic
end ProfiniteGraph
