module

public import SolvedProblems.ProfiniteFiniteTables
public import SolvedProblems.ProfiniteMonadicTranslation
public import Mathlib.Topology.Order

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set
variable {G H : Type*} [Group G] [Group H]
theorem GTerm.eval_equiv {n : ℕ} (e : G≃*H) (t : GTerm n) (v : Fin n→G) :
    t.eval (e ∘ v)=e (t.eval v) := by induction t <;> simp [GTerm.eval, *]

theorem GFormula.eval_equiv {n : ℕ} (e : G≃*H) (φ : GFormula n) (v : Fin n→G) :
    φ.eval (e ∘ v) ↔ φ.eval v := by
  induction φ with
  | eq x y => simp [GFormula.eval,GTerm.eval_equiv]
  | neg φ ih => exact not_congr (ih v)
  | conj φ ψ ih jh => exact and_congr (ih v) (jh v)
  | all φ ih =>
    simp only [GFormula.eval]
    have step (g : G) : φ.eval (Fin.cons (e g) (e ∘ v)) ↔ φ.eval (Fin.cons g v) := by
      have h : Fin.cons (e g) (e ∘ v)=e ∘ Fin.cons g v := by funext i;refine Fin.cases ?_ (fun _=>?_) i <;> rfl
      rw [h];exact ih _
    constructor
    · intro h g;exact (step g).mp (h _)
    · intro h y;obtain ⟨g,rfl⟩:=e.surjective y;exact (step g).mpr (h _)

namespace Tower
def finiteLink (n : ℕ) (Q : Fin (n+1)→Fin (n+1)→Prop) : Link := by
  let P (i j : Fin n):=Q i.castSucc j.castSucc
  let f : Element Q →* Element P := Element.pull Fin.castSucc
    (fun a => ⟨(a.val.1.castSucc,a.val.2.castSucc),a.property⟩) (fun _=>rfl)
  exact ⟨Table.ofFinite (Element Q),Table.ofFinite (Element P),
    (Table.number _).toMonoidHom.comp (f.comp (Table.number _).symm.toMonoidHom)⟩

theorem graph_link (R : ℕ→ℕ→Prop) (n : ℕ) : (graph R).link n=finiteLink n (GraphTower.At R (n+1)) := rfl

/-- The finite table and bonding map at stage n only read the graph on the first n+1 vertices. -/
theorem continuous_graph {X : Type*} [TopologicalSpace X] (Q : X→ℕ→ℕ→Bool) (cont : ∀ i j,Continuous (fun x=>Q x i j)) :
    Continuous (fun x=>graph (fun i j=>Q x i j=true)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  let read (x : X) (i j : Fin (n+1)):=Q x i.val j.val
  have readc : Continuous read := continuous_pi (fun i=>continuous_pi (fun j=>cont i.val j.val))
  let make (p : Fin (n+1)→Fin (n+1)→Bool) := finiteLink n (fun i j=>p i j=true)
  exact (continuous_of_discreteTopology : Continuous make).comp readc

theorem graph_truth (R : ℕ→ℕ→Prop) (φ : MFormula 0 0) :
    (graph R).satisfies φ.sentence ↔ φ.eval (Element.Linked R) Fin.elim0 Fin.elim0 := by
  let e:=graph_equiv R
  have emp : (Fin.elim0 : Fin 0→(graph R).limit)=e ∘ (Fin.elim0 : Fin 0→Element R) := funext (fun i=>i.elim0)
  rw [satisfies,emp]
  exact (φ.sentence.eval_equiv e _).trans (MFormula.sentence_correct R φ)

theorem graph_exponent (R : ℕ→ℕ→Prop) (g : (graph R).limit) : g^30=1 := by
  obtain ⟨x,rfl⟩:=(graph_equiv R).surjective g
  rw [←map_pow,Element.exponent_thirty,map_one]

theorem graph_metabelian (R : ℕ→ℕ→Prop) (g h k l : (graph R).limit) :
    Commute (g*h*g⁻¹*h⁻¹) (k*l*k⁻¹*l⁻¹) := by
  let e:=graph_equiv R
  obtain ⟨g,rfl⟩:=e.surjective g
  obtain ⟨h,rfl⟩:=e.surjective h
  obtain ⟨k,rfl⟩:=e.surjective k
  obtain ⟨l,rfl⟩:=e.surjective l
  simpa using (Element.commutators_commute g h k l).map e.toMonoidHom

end Tower
end ProfiniteGraph
