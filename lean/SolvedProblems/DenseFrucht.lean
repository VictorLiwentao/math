module

public import SolvedProblems.DenseFruchtHierarchy
public import SolvedProblems.DenseFruchtObstruction

@[expose] public section

noncomputable section
namespace DenseFrucht

attribute [local instance 2000] permSubmonoid

open Equiv Set

/-- Internal functions from the atoms to a pure finite group are fixed under
precomposition by some finite pointwise stabilizer of the presentation. -/
def InternalFunction {A : Type u} (D : Subgroup (Perm A)) (f : A → Palette) : Prop :=
  ∃ s : Finset A, ∀ g ∈ D, Fixes s g → ∀ a, f (g a) = f a

/-- The obstruction group is exactly the model's group of all functions to
the finite pure palette, including every internally existing element. -/
theorem internal_function_iff {A : Type u} [Infinite A] {D : Subgroup (Perm A)} (dense : Dense D)
    (f : A → Palette) : InternalFunction D f ↔ f ∈ codes A := by
  classical
  constructor
  · rintro ⟨s,fix⟩
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset s
    refine ⟨s,f a,fun i hi => ?_⟩
    obtain ⟨d,hd,ag⟩ := dense (insert a s) (Equiv.swap a i)
    have ds : Fixes s d := fun j hj => (ag _ (Finset.mem_insert_of_mem hj)).trans
      (Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hj)) (fun e => hi (e ▸ hj)))
    have da : d a=i := (ag a (Finset.mem_insert_self ..)).trans (Equiv.swap_apply_left ..)
    exact da ▸ fix d hd ds a
  · intro hf
    obtain ⟨s,h⟩ := supported_code (⟨f,hf⟩ : codes A)
    refine ⟨s,fun g _ hg i => ?_⟩
    have eq := congrArg (fun c : codes A => c.val (g i)) (h g hg)
    change f (g.symm (g i)) = f (g i) at eq
    simpa only [g.symm_apply_apply] using eq.symm

/-- Pinsky's proposed converse fails: this dense free presentation has no
nonidentity internal group elements, yet a specific internal group admits
no full graph representation for any permitted finite support. -/
theorem pinsky_counterexample :
    ∃ φ : FreeGroup ℕ →* Perm Atom, Function.Injective φ ∧ Dense φ.range ∧
      (∀ f ∈ φ.range, Internal φ.range f → f=1) ∧
      ∀ (E : Finset Atom) (V : Type v) (α : context φ.range E →* Perm V), Smooth α →
        ∀ G : SimpleGraph V, ¬ Nonempty (GraphRealization α G) := by
  refine ⟨action,action_faithful,action_dense,fun _ => internal_in_range,?_⟩
  exact fun _ _ α smooth G => frucht_obstruction α action_dense smooth G

/-- This presentation also gives precisely the basic Fraenkel hereditarily
symmetric objects in every ground hierarchy carrying the recursive atom action. -/
theorem dense_basic_model {X : Type v} [MulAction (Perm Atom) X] (M : Hierarchy Atom X) (x : X) :
    Hereditary M action.range x ↔ Hereditary M ⊤ x := same_model M action_dense x

end DenseFrucht
