module

public import SolvedProblems.ProfiniteProjectiveCompleteness
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Sets.VietorisTopology

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Concrete
open Set TopologicalSpace
instance (A : Table) : TopologicalSpace A.Carrier := ⊥
instance (A : Table) : DiscreteTopology A.Carrier := ⟨rfl⟩
abbrev Product (D : ℕ→Table) := ∀n,(D n).Carrier
abbrev Initial (D : ℕ→Table) (n : ℕ) := ∀i : Fin n,(D i.val).Carrier

/-- The Vietoris topology inherited from compact subsets of the fixed product. -/
structure Code (D : ℕ→Table) where
  group : ClosedSubgroup (Product D)

def Code.bounded {D} (H : Code D) :=
  (∀g : H.group,g^30=1) ∧ ∀g h u v : H.group,Commute (g*h*g⁻¹*h⁻¹) (u*v*u⁻¹*v⁻¹)

def Code.compact {D} (H : Code D) : Compacts (Product D) := ⟨H.group,H.group.isClosed'.isCompact⟩
instance (D) : TopologicalSpace (Code D) := .induced Code.compact inferInstance

def restrict (D : ℕ→Table) (n : ℕ) : Product D →* Initial D n where
  toFun x i:=x i.val
  map_one':=rfl
  map_mul' _ _:=rfl

theorem continuous_restrict (D : ℕ→Table) (n : ℕ) : Continuous (restrict D n) :=
  continuous_pi (fun i=>continuous_apply i.val)

def Code.project {D} (H : Code D) (n : ℕ) := H.group.toSubgroup.map (restrict D n)

def drop (D : ℕ→Table) (n : ℕ) : Initial D (n+1) →* Initial D n where
  toFun x i:=x i.castSucc
  map_one':=rfl
  map_mul' _ _:=rfl

def Code.bond {D} (H : Code D) (n : ℕ) : H.project (n+1) →* H.project n where
  toFun x:=⟨drop D n x.val,by obtain ⟨g,hg,eq⟩:=x.property;exact ⟨g,hg,congrArg (drop D n) eq⟩⟩
  map_one':=rfl
  map_mul' _ _:=rfl

theorem Code.onto {D} (H : Code D) (n : ℕ) : Function.Surjective (H.bond n) := by
  rintro ⟨x,g,hg,rfl⟩
  exact ⟨⟨restrict D _ g,⟨g,hg,rfl⟩⟩,rfl⟩

def Code.tower {D} (H : Code D) : Tower where
  table n:=Table.ofFinite (H.project n)
  bond n:=(Table.number _).toMonoidHom.comp ((H.bond n).comp (Table.number _).symm.toMonoidHom)
  onto n:=(Table.number _).surjective.comp ((H.onto n).comp (Table.number _).symm.surjective)

theorem observed {D} (n : ℕ) : Continuous (fun H : Code D=>H.compact.map (restrict D n) (continuous_restrict D n)) :=
  (continuous_restrict D n).compacts_map.comp continuous_induced_dom

/-- Two equal projections through stage n+1 determine the entire link,
including the numbered source and target group tables. -/
theorem link_local {D} {H J : Code D} (n : ℕ) (h : H.project (n+1)=J.project (n+1)) :
    H.tower.link n=J.tower.link n := by
  have image (U : Code D) : (U.project (n+1)).map (drop D n)=U.project n := by
    rw [Code.project,Subgroup.map_map];rfl
  have e: H.project n=J.project n := (image H).symm.trans ((congrArg (Subgroup.map (drop D n)) h).trans (image J))
  let coded (A : Subgroup (Initial D (n+1))) (B : Subgroup (Initial D n)) (h : ∀a∈A,drop D n a∈B) : Tower.Link := by
    let f : A →* B := {toFun:=fun x=>⟨drop D n x.val,h _ x.property⟩,map_one':=rfl,map_mul':=fun _ _=>rfl}
    exact ⟨Table.ofFinite A,Table.ofFinite B, (Table.number _).toMonoidHom.comp (f.comp (Table.number _).symm.toMonoidHom)⟩
  have rep (U : Code D) : U.tower.link n=coded (U.project (n+1)) (U.project n) (fun a ha=>(U.bond n ⟨a,ha⟩).property) := rfl
  have canon {A A' : Subgroup (Initial D (n+1))} {B B' : Subgroup (Initial D n)} (a : A=A') (b : B=B')
      (h₁ : ∀u∈A,drop D n u∈B) (h₂ : ∀u∈A',drop D n u∈B') : coded A B h₁=coded A' B' h₂ := by
    subst A';subst B';rfl
  rw [rep H,rep J]
  exact canon h e (fun a ha=>(H.bond n ⟨a,ha⟩).property) (fun a ha=>(J.bond n ⟨a,ha⟩).property)

theorem continuous_tower {D} : Continuous (Code.tower (D:=D)) := by
  apply continuous_induced_rng.mpr;apply continuous_pi;intro n
  apply continuous_iff_continuousAt.mpr;intro H
  have near := (continuousAt_const (x:=H) (y:=H.tower.link n))
  have obs := (observed (D:=D) (n+1)).continuousAt (x:=H)
  have eq := obs.eventually (isOpen_discrete ({H.compact.map (restrict D (n+1)) (continuous_restrict D _)} : Set _)
    |>.mem_nhds (mem_singleton _))
  apply near.congr_of_eventuallyEq
  filter_upwards [eq] with J hJ
  apply link_local
  apply SetLike.coe_injective
  have eq' := mem_singleton_iff.mp hJ
  exact congrArg (fun c : Compacts (Initial D (n+1)) => c.carrier) eq' 

end ProfiniteGraph.Concrete
