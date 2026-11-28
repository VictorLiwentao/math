module

public import SolvedProblems.DenseFruchtFree

@[expose] public section

noncomputable section
namespace DenseFrucht

open Set Equiv

/-- A material hierarchy with atoms and the usual recursive action of every
atom permutation. Set extensionality applies away from atoms. -/
structure Hierarchy (A : Type u) (X : Type v) [MulAction (Perm A) X] where
  atom : A → X
  equivariant : ∀ (g : Perm A) a, g • atom a = atom (g a)
  mem : X → X → Prop
  mem_smul : ∀ (g : Perm A) a b, mem (g • a) (g • b) ↔ mem a b
  ext : ∀ {a b}, (¬∃ i, atom i = a) → (¬∃ i, atom i = b) → (∀ x, mem x a ↔ mem x b) → a=b

variable {A : Type u} {X : Type v} [MulAction (Perm A) X] (M : Hierarchy A X)

def Supported (D : Subgroup (Perm A)) (x : X) : Prop :=
  ∃ s : Finset A, ∀ g ∈ D, Fixes s g → g • x = x

/-- The hereditarily symmetric subuniverse, formed recursively over atoms. -/
inductive Hereditary (D : Subgroup (Perm A)) : X → Prop
  | intro (x : X) (support : Supported D x) (members : ∀ y, M.mem y x → Hereditary D y) : Hereditary D x

theorem own_support {D : Subgroup (Perm A)} {x : X} (h : Hereditary M D x) : Supported D x := by
  cases h with | intro _ h _ => exact h

private theorem transfer_support {D : Subgroup (Perm A)} (dense : Dense D) (x : X)
    (weak : Supported D x) (strong : ∀ y, M.mem y x → Supported (⊤ : Subgroup (Perm A)) y) :
    Supported (⊤ : Subgroup (Perm A)) x := by
  classical
  by_cases isAtom : ∃ a, M.atom a = x
  · obtain ⟨a,rfl⟩ := isAtom
    exact ⟨{a},fun g _ hg => (M.equivariant g a).trans (congrArg M.atom (hg a (by simp)))⟩
  obtain ⟨s,fixed⟩ := weak
  have forward (g : Perm A) (hg : Fixes s g) (y : X) (hy : M.mem y x) : M.mem (g • y) x := by
    obtain ⟨t,ft⟩ := strong y hy
    obtain ⟨d,hd,agree⟩ := dense (s∪t) g
    have fs : Fixes s d := fun z hz => (agree z (Finset.mem_union_left _ hz)).trans (hg z hz)
    have gt : Fixes t (d⁻¹*g) := by
      intro z hz
      change d.symm (g z) = z
      rw [← agree z (Finset.mem_union_right _ hz),d.symm_apply_apply]
    have ey : g • y = d • y := by
      have e := ft (d⁻¹*g) trivial gt
      rw [mul_smul] at e
      exact inv_smul_eq_iff.mp e
    have belongs := (M.mem_smul d y x).mpr hy
    rwa [fixed d hd fs,← ey] at belongs
  refine ⟨s,fun g _ hg => ?_⟩
  have set' : ¬∃ i, M.atom i = g • x := by
    rintro ⟨i,hi⟩
    apply isAtom
    refine ⟨g.symm i,?_⟩
    rw [← show g⁻¹ • M.atom i = M.atom (g.symm i) from M.equivariant _ _,hi,inv_smul_smul]
  apply M.ext set' isAtom
  intro y
  have invFix : Fixes s g⁻¹ := by
    intro z hz; exact g.symm_apply_eq.mpr (hg z hz).symm
  constructor
  · intro hy
    have m : M.mem (g⁻¹ • y) x := by
      simpa only [inv_smul_smul] using (M.mem_smul g⁻¹ y (g • x)).mpr hy
    simpa only [smul_inv_smul] using forward g hg (g⁻¹ • y) m
  · intro hy
    have m := forward g⁻¹ invFix y hy
    simpa only [smul_inv_smul] using (M.mem_smul g (g⁻¹ • y) x).mpr m

/-- Dense subgroups give exactly the same hereditarily symmetric sets for
finite supports. The proof chooses an approximating group element on the
union of the parent and member supports at each use. -/
theorem same_model {D : Subgroup (Perm A)} (dense : Dense D) (x : X) :
    Hereditary M D x ↔ Hereditary M ⊤ x := by
  constructor
  · intro h
    induction h with
    | intro x sup _ ih => exact .intro x (transfer_support M dense x sup (fun y hy => own_support M (ih y hy))) ih
  · intro h
    induction h with
    | intro x sup _ ih =>
      obtain ⟨s,fix⟩ := sup
      exact .intro x ⟨s,fun g _ => fix g trivial⟩ ih

end DenseFrucht
