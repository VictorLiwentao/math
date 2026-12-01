module

public import SolvedProblems.ProfiniteVietorisCoding

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set
theorem SigmaLevel.preimage {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Y→Prop} (h : SigmaLevel k A) {f : X→Y} (cf : Continuous f) : SigmaLevel k (fun x=>A (f x)) := by
  induction k generalizing X Y with
  | zero => exact BP.preimage h cf
  | succ k ih =>
    obtain ⟨B,hB,eq⟩:=h
    let q (z : X×Baire):=(f z.1,z.2)
    exact ⟨_,ih hB (show Continuous q from (cf.comp continuous_fst).prodMk continuous_snd),fun x=>eq (f x)⟩

namespace Concrete
theorem presented_bounded {T : Tower} (h : BoundedMetabelian T) : (presented T).bounded := by
  let e:=presented_equiv T
  constructor
  · intro a;obtain ⟨g,rfl⟩:=e.surjective a;rw [←map_pow,h.1,map_one]
  · intro a b u v
    obtain ⟨a,rfl⟩:=e.surjective a;obtain ⟨b,rfl⟩:=e.surjective b
    obtain ⟨u,rfl⟩:=e.surjective u;obtain ⟨v,rfl⟩:=e.surjective v
    simpa using (h.2 a b u v).map e.toMonoidHom

def CompleteOnClosedSubgroups (level : ∀{X : Type},[TopologicalSpace X]→(X→Prop)→Prop) (φ : GFormula 0) :=
  level (fun H : Code universalTable=>H.satisfies φ) ∧
    ∀A : Cantor→Prop,level A→∃f : Cantor→Code universalTable,Continuous f ∧
      (∀x,(f x).bounded) ∧ ∀x,A x↔(f x).satisfies φ

theorem transfer {L : ∀{X : Type},[TopologicalSpace X]→(X→Prop)→Prop} {φ : GFormula 0}
    (h : CompleteOnTowers (@L) φ)
    (pull : ∀{X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Y→Prop},L A→
      ∀{f : X→Y},Continuous f→L (fun x=>A (f x))) : CompleteOnClosedSubgroups (@L) φ := by
  refine ⟨?_,?_⟩
  · have eq : (fun H : Code universalTable=>H.satisfies φ)=(fun H=>H.tower.satisfies φ) :=
      funext (fun H=>propext (H.satisfaction_tower φ))
    rw [eq];exact pull h.1 continuous_tower
  · intro A hA
    obtain ⟨f,cf,images,eq⟩:=h.2 A hA
    exact ⟨presented ∘ f,continuous_presented.comp cf,fun x=>presented_bounded (images x),
      fun x=>(eq x).trans (presented_truth _ φ).symm⟩

/-- These are the two complete examples for the Vietoris space of closed
subgroups of one fixed countable product containing infinitely many copies
of every finite group. -/
theorem vietoris_projective_complete (k : ℕ) :
    (∃φ : GFormula 0,CompleteOnClosedSubgroups (fun {_} [_]=>SigmaLevel (k+1)) φ) ∧
    (∃φ : GFormula 0,CompleteOnClosedSubgroups (fun {_} [_]=>PiLevel (k+1)) φ) := by
  obtain ⟨φ,hφ⟩:=projective_complete_sigma k
  obtain ⟨ψ,hψ⟩:=projective_complete_pi k
  exact ⟨⟨φ,transfer hφ (fun h _ cf=>SigmaLevel.preimage h cf)⟩,
    ⟨ψ,transfer hψ (fun h _ cf=>SigmaLevel.preimage h cf)⟩⟩
end Concrete
end ProfiniteGraph
