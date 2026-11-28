module

public import SolvedProblems.OrientationBranches
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace OrientationDeck
open RootedEnumerator

structure Branch {V : Type*} (D : V → V → Prop) (u : V) where
  tree : Tree
  strict : ∀ (B : Tree → Prop), (∀ k s t, (∀ i, s i = true ∧ B (t i)) → B (.node k s t)) → B tree
  name : Pos tree → V
  starts : name (root tree) = u
  inj : Function.Injective name
  inside : ∀ p, Reach D u (name p)
  onto : ∀ v, Reach D u v → ∃ p, name p = v
  maps : ∀ p q, down tree p q ↔ D (name p) (name q)

def nameNode {V : Type*} {D : V → V → Prop} {k : ℕ} (u : V) (c : Fin k → V)
    (a : (i : Fin k) → Branch D (c i)) :
    Pos (.node k (fun _ => true) (fun j => (a j).tree)) → V
  | none => u
  | some ⟨i,p⟩ => (a i).name p

noncomputable def assemble {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) (u : V) {k : ℕ}
    (e : Fin k ≃ {v // D u v}) (a : (i : Fin k) → Branch D (e i).val) : Branch D u := by
  let c (i : Fin k) := (e i).val
  let f := nameNode u c a
  have above (i) (p : Pos (a i).tree) : h u < h ((a i).name p) :=
    (rise _ _ (e i).property).trans_le (reach_rank rise ((a i).inside p))
  have ci : Function.Injective c := Subtype.val_injective.comp e.injective
  refine ⟨.node k (fun _ => true) (fun i => (a i).tree),fun B step =>
    step _ _ _ (fun i => ⟨rfl,(a i).strict B step⟩),f,rfl,?_,?_,?_,?_⟩
  · rintro (_|⟨i,p⟩) (_|⟨j,q⟩) eq
    · rfl
    · exact False.elim ((above j q).ne (congrArg h eq))
    · exact False.elim ((above i p).ne (congrArg h eq.symm))
    · have ij := ci (first_unique h rise unique (e i).property (e j).property
          ((a i).inside p) (by rw [show (a i).name p = (a j).name q from eq]; exact (a j).inside q))
      subst j
      rw [(a i).inj eq]
  · rintro (_|⟨i,p⟩)
    · exact .refl
    · exact ((a i).inside p).head (e i).property
  · intro v uv
    rcases uv.cases_head with eq | ⟨w,uw,wv⟩
    · exact ⟨none,eq⟩
    · obtain ⟨i,ei⟩ := e.surjective ⟨w,uw⟩
      have ew : (e i).val = w := congrArg Subtype.val ei
      obtain ⟨p,hp⟩ := (a i).onto v (ew ▸ wv)
      exact ⟨some ⟨i,p⟩,hp⟩
  · rintro (_|⟨i,p⟩) (_|⟨j,q⟩)
    · exact ⟨False.elim,fun edge => (rise _ _ edge).false⟩
    · change q = root _ ↔ D u ((a j).name q)
      constructor
      · rintro rfl
        rw [(a j).starts]
        exact (e j).property
      · intro edge
        apply (a j).inj
        rw [(a j).starts]
        exact first_unique h rise unique edge (e j).property .refl ((a j).inside q)
    · exact ⟨False.elim,fun edge => (above i p).not_ge (rise _ _ edge).le⟩
    · change (∃ eq : i = j, down (a j).tree (eq ▸ p) q) ↔ D ((a i).name p) ((a j).name q)
      constructor
      · rintro ⟨rfl,edge⟩
        exact ((a i).maps _ _).mp edge
      · intro edge
        have ij := ci (first_unique h rise unique (e i).property (e j).property
          (((a i).inside p).tail edge) ((a j).inside q))
        subst j
        exact ⟨rfl,((a i).maps _ _).mpr edge⟩

noncomputable def build {V : Type*} [Fintype V] (D : V → V → Prop) (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) (u : V) : Branch D u := by
  classical
  let K := {v // D u v}
  let e := (Fintype.equivFin K).symm
  exact assemble h rise unique u e (fun j => build D h rise unique (e j).val)
termination_by Finset.univ.sup h - h u
decreasing_by
  have below := Finset.le_sup (f := h) (Finset.mem_univ (e j).val)
  have smaller := rise _ _ (e j).property
  change Finset.univ.sup h - h (e j).val < Finset.univ.sup h - h u
  omega

end OrientationDeck
