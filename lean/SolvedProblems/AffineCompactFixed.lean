module

public import SolvedProblems.AffineCompactAverage

@[expose] public section
namespace AffineCompact
open TopologicalSpace
variable {X : Type u} [TopologicalSpace X]

/-- Preimage of a clopen by a continuous transformation. -/
def clopenPreimage (g : X → X) (hg : Continuous g) (C : Clopens X) : Clopens X :=
  ⟨g ⁻¹' (C : Set X),C.isClopen.preimage hg⟩

namespace SignedCharge

theorem integral_invariant (μ : SignedCharge X) {B : Type*} [AddCommGroup B] [Fintype B]
    (g : X → X) (hg : Continuous g) (hμ : ∀ C, μ.value (clopenPreimage g hg C) = μ.value C)
    (f f' : LocallyConstant X B) (h : ∀ x, f' x = f (g x)) : μ.integral f' = μ.integral f := by
  unfold integral
  apply Finset.sum_congr rfl
  intro b _
  have eq : fiber f' b = clopenPreimage g hg (fiber f b) := by
    apply SetLike.coe_injective
    ext x
    exact congrArg (· = b) (h x) |> Iff.of_eq
  rw [eq,hμ]

/-- Given a locally constant equivariant family of solutions over a normalized
invariant integer charge, averaging gives a single invariant solution of all
constraints. The set of constraints and the set of variables are arbitrary.
Each relation is any affine coset in a finite power of a finite abelian group. -/
theorem fixed_affine_solution (μ : SignedCharge X) {G V C B : Type*} [AddCommGroup B] [Fintype B]
    (onX : G → X → X) (continuous : ∀ g, Continuous (onX g))
    (invariant : ∀ g U, μ.value (clopenPreimage (onX g) (continuous g) U) = μ.value U)
    (onV : G → V → V) (arity : C → ℕ) (varAt : (c : C) → Fin (arity c) → V)
    (base : (c : C) → Fin (arity c) → B) (subgroup : (c : C) → AddSubgroup (Fin (arity c) → B))
    (family : V → LocallyConstant X B)
    (equivariant : ∀ g v x, family (onV g v) x = family v (onX g x))
    (solutions : ∀ c x, (fun i => family (varAt c i) x) - base c ∈ subgroup c) :
    ∃ t : V → B, (∀ g v, t (onV g v) = t v) ∧
      ∀ c, (fun i => t (varAt c i)) - base c ∈ subgroup c := by
  refine ⟨fun v => μ.integral (family v), ?_, ?_⟩
  · exact fun g v => μ.integral_invariant (onX g) (continuous g) (invariant g) _ _ (equivariant g v)
  · exact fun c => μ.integral_mem_coset (fun i => family (varAt c i)) (subgroup c) (base c) (solutions c)

end SignedCharge
end AffineCompact
