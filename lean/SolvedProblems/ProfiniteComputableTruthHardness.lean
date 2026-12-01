module

public import SolvedProblems.ProfiniteArithmeticReduction

@[expose] public section
namespace ProfiniteGraph.Coding
open Function
theorem term_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (v : ℕ→G) (p : C) :
    Pure.term (e ∘ v) p=e (Pure.term v p) := by
  induction p <;> simp [Pure.term, *]

theorem pure_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (v : ℕ→G) (p : C) :
    Pure.eval (e ∘ v) p ↔ Pure.eval v p := by
  induction p generalizing v with
  | zero | succ | left | right=>rfl
  | pair p q ih jh=>exact and_congr (ih v) (jh v)
  | comp t u _ _=>simp [Pure.eval,term_equiv]
  | rfind' p ih=>exact not_congr (ih v)
  | prec t p _ ih=>
    have eq (x : G) : update (e ∘ v) (val t) (e x)=e ∘ update v (val t) x := by
      funext i;by_cases h:i=val t <;> simp [h,Function.comp_def]
    constructor
    · intro g x;exact (ih _).mp (eq x ▸ g (e x))
    · intro g y;obtain ⟨x,rfl⟩:=e.surjective y;rw [eq];exact (ih _).mpr (g x)

theorem truth_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (p : C) : groupTruth G p ↔ groupTruth H p := by
  constructor
  · intro f v;have eq : e ∘ (e.symm ∘ v)=v := by funext i;simp
    exact eq ▸ (pure_equiv e (e.symm ∘ v) p).mpr (f _)
  · intro f v;exact (pure_equiv e v p).mp (f _)

noncomputable def fixedTower := Effective.tower Arithmetic.adjacency
noncomputable def fixedEquiv : Element Arithmetic.graph ≃* fixedTower.limit := by
  have h : Element (Effective.Rel Arithmetic.adjacency)=Element Arithmetic.graph := congrArg Element Arithmetic.adj_rel
  exact (MulEquiv.cast (by rw [Arithmetic.adj_rel])).trans (Effective.equiv Arithmetic.adjacency)

theorem fixed_primitive : fixedTower.HasPrimitiveRecursivePresentation := Effective.tower_primitive Arithmetic.prim_adjacency

/-- The reduction is a total primitive recursive compiler on Gödel codes.
Its target is the pure group theory of one uniformly computable tower. -/
theorem computable_tower_hardness : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧ arithmeticTruth ≤₀ groupTruth T.limit := by
  refine ⟨fixedTower,fixed_primitive,lowerClosed,(prim_imp.comp (prim_guards.comp prim_support) prim_lower).to_comp,?_⟩
  intro p;exact (lowerClosed_correct p).trans (truth_equiv fixedEquiv _)

end ProfiniteGraph.Coding
