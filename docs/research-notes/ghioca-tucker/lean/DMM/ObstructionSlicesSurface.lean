import DMM.ObstructionComponents
import DMM.Obstruction

/-! On an irreducible Noetherian surface, a proper closed subset meets
only finitely many irreducible curves in an infinite set. The closed
family here is algebraic and is kept separate from the analytic topology. -/
namespace DMM
open Set
noncomputable section

variable {X : Type*} {F : Set (Set X)}

/-- Use all closed subsets. The dimension clause says that a proper
closed subset of an irreducible proper closed set is finite. -/
structure NoetherianSurface (F : Set (Set X)) : Prop extends ClosedFamily F where
  whole : Indivisible F univ
  drop : ∀ V ∈ F, Indivisible F V → V ≠ univ → ∀ U ∈ F, U ⊂ V → U.Finite

namespace NoetherianSurface
variable (D : NoetherianSurface F)

include D in
lemma contained {V R : Set X} (hV : V ∈ F) (irr : Indivisible F V) (ne : V ≠ univ)
    (hR : R ∈ F) (inf : (V ∩ R).Infinite) : V ⊆ R := by
  by_contra bad
  exact inf (D.drop V hV irr ne _ (D.inter _ hV _ hR)
    ⟨inter_subset_left,fun h => bad (h.trans inter_subset_right)⟩)

include D in
lemma meet_eq {V R : Set X} (hV : V ∈ F) (iv : Indivisible F V) (nv : V ≠ univ)
    (hR : R ∈ F) (ir : Indivisible F R) (nr : R ≠ univ)
    (inf : (V ∩ R).Infinite) : V = R :=
  Set.Subset.antisymm (D.contained hV iv nv hR inf)
    (D.contained hR ir nr hV (by rw [inter_comm]; exact inf))

def list : CurveList X where
  carrier := {V | V ∈ F ∧ Indivisible F V ∧ V ≠ univ ∧ V.Infinite}
  infinite := fun _ h => h.2.2.2
  meet := by
    intro V hV R hR ne
    by_contra bad
    exact ne (D.meet_eq hV.1 hV.2.1 hV.2.2.1 hR.1 hR.2.1 hR.2.2.1 bad)

theorem sparse {U : Set X} (hU : U ∈ F) (hne : U ≠ univ) :
    {p : D.list.carrier | (p.val ∩ U).Infinite}.Finite := by
  obtain ⟨C,fin,sub,irr,hu⟩ := finite_decomposition D.toClosedFamily hU
  apply Set.Finite.of_injOn (f := Subtype.val) _ Subtype.val_injective.injOn fin
  intro V hV
  obtain ⟨hv,iv,nv,inf⟩ := V.property
  have e : V.val ⊆ ⋃₀ C := by rw [hu]; exact D.contained hv iv nv hU hV
  obtain ⟨c,hc,h⟩ := into_component D.toClosedFamily fin sub iv inf.nonempty e
  have nc : c ≠ univ := by
    intro eq
    apply hne
    rw [← hu]
    exact eq_univ_of_univ_subset (eq ▸ subset_sUnion_of_mem hc)
  have he : V.val = c :=
    D.meet_eq hv iv nv (sub hc) (irr _ hc) nc (by rwa [inter_eq_self_of_subset_left h])
  rwa [he]

end NoetherianSurface
end
end DMM
