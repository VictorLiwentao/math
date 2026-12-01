module

public import SolvedProblems.ProfiniteGraphWitnesses

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set
variable {G : Type*} [Group G]

def SameVertex (x y : G) := ∀g : G,Commute g x ↔ Commute g y
def Incident (x y : G) := ¬SameVertex x y ∧ ∃w : G,Witness 3 w ∧
  ∀g : G,Commute g w ↔ (Commute g x ↔ Commute g y)

namespace Element
variable {V : Type*} [LinearOrder V] {R : V→V→Prop}

def RepresentsVertex (x : Element R) (v : V) :=
  x=base x.point 0 ∧ x.point v≠0 ∧ ∀i,i≠v→x.point i=0
def RepresentsEdge (x : Element R) (e : Edge R) :=
  x=base 0 x.edge ∧ x.edge e≠0 ∧ ∀i,i≠e→x.edge i=0

theorem vertices_iff (x : Element R) : Witness 5 x ↔ ∃v,RepresentsVertex x v := by
  rw [witness5_iff];unfold RepresentsVertex;grind
theorem edges_iff (x : Element R) : Witness 3 x ↔ ∃e,RepresentsEdge x e := by
  rw [witness3_iff];unfold RepresentsEdge;grind

def vertex (v : V) : Element R := base (fun i=>if i=v then 1 else 0) 0
def edgeElement (e : Edge R) : Element R := base 0 (fun j=>if j=e then 1 else 0)
theorem vertex_rep (v : V) : RepresentsVertex (vertex (R:=R) v) v := by
  refine ⟨rfl,by simp [vertex];decide,fun i h=>by simp [vertex,h]⟩
theorem edge_rep (e : Edge R) : RepresentsEdge (edgeElement e) e := by
  refine ⟨rfl,by simp [edgeElement],fun i h=>by simp [edgeElement,h]⟩

theorem vertex_commute {x : Element R} {v : V} (rep : RepresentsVertex x v) (g : Element R) :
    Commute g x ↔ g.bits v=false := by
  obtain ⟨form,ne,away⟩:=rep
  change g*x=x*g ↔ _
  rw [←mul_inv_eq_iff_eq_mul]
  conv_lhs => rw [form,conjugate_base]
  constructor
  · intro eq
    have h:=congrArg (fun t : Element R=>t.point v) eq
    change twist (g.bits v) (x.point v)=x.point v at h
    cases bit:g.bits v with
    | false => rfl
    | true => rw [bit,twist_true] at h;exact False.elim ((show ∀z : ZMod 5,z≠0→ -z≠z by decide) _ ne h)
  · intro b
    ext i
    · by_cases eq:i=v
      · subst i;simp [b,base]
      · simp [away i eq,base]
    · simp [base]
    · rfl

theorem edge_commute {x : Element R} {e : Edge R} (rep : RepresentsEdge x e) (g : Element R) :
    Commute g x ↔ edgeBit g.bits e=false := by
  obtain ⟨form,ne,away⟩:=rep
  change g*x=x*g ↔ _
  rw [←mul_inv_eq_iff_eq_mul]
  conv_lhs => rw [form,conjugate_base]
  constructor
  · intro eq
    have h:=congrArg (fun t : Element R=>t.edge e) eq
    change twist (edgeBit g.bits e) (x.edge e)=x.edge e at h
    cases bit:edgeBit g.bits e with
    | false => rfl
    | true => rw [bit,twist_true] at h;exact False.elim ((show ∀z : ZMod 3,z≠0→ -z≠z by decide) _ ne h)
  · intro b
    ext i
    · simp [base]
    · by_cases eq:i=e
      · subst i;simp [b,base]
      · simp [away i eq,base]
    · rfl

theorem vertex_equality {x y : Element R} {i j : V} (xi : RepresentsVertex x i) (yj : RepresentsVertex y j) :
    SameVertex x y ↔ i=j := by
  constructor
  · intro h
    by_contra ne
    have E:=h (sign (R:=R) (toggle i))
    simp [vertex_commute xi,vertex_commute yj,toggle] at E
    exact ne E.symm
  · rintro rfl g
    rw [vertex_commute xi,vertex_commute yj]

def Linked (R : V→V→Prop) (i j : V) := ∃e : Edge R,e.val=(i,j) ∨ e.val=(j,i)

theorem graph_recovery {x y : Element R} {i j : V} (xi : RepresentsVertex x i) (yj : RepresentsVertex y j) :
    Incident x y ↔ Linked R i j := by
  constructor
  · rintro ⟨distinct,w,pw,cf⟩
    have ij : i≠j := fun h=>distinct ((vertex_equality xi yj).mpr h)
    obtain ⟨e,ew⟩:=(edges_iff _).mp pw
    have endpoints (v u : V) (vu : v≠u)
        (expected : ∀g : Element R,Commute g w ↔ ((g.bits v=false) ↔ (g.bits u=false))) :
        v=e.val.1 ∨ v=e.val.2 := by
      apply (edgeBit_toggle v e).mp
      have h:=expected (sign (toggle v))
      rw [edge_commute ew] at h
      simp [toggle,vu.symm] at h
      exact h
    have fix (g : Element R) : Commute g w ↔ (g.bits i=false ↔ g.bits j=false) := by simpa only [vertex_commute xi,vertex_commute yj] using cf g
    have ei:=endpoints i j ij fix
    have ej:=endpoints j i ij.symm (fun g=>(fix g).trans (by tauto))
    exact ⟨e,by rcases ei with h|h <;> rcases ej with k|k <;> grind⟩
  · rintro ⟨e,ee⟩
    have ij : i≠j := by rcases ee with h|h <;> have := e.property.1 <;> rw [h] at this <;> exact fun k=>by subst j;exact (lt_irrefl i this)
    refine ⟨fun h=>ij ((vertex_equality xi yj).mp h),edgeElement e,(edges_iff _).mpr ⟨e,edge_rep e⟩,?_⟩
    intro g
    rw [edge_commute (edge_rep e),vertex_commute xi,vertex_commute yj]
    rcases ee with E|E <;> simp only [edgeBit,E] <;> cases g.bits i <;> cases g.bits j <;> decide

/-- Every subset, including a noncomputable or infinite subset, is represented
by a single group element through failure of commutation. -/
theorem powerset_recovery (S : Set V) :
    ∃g : Element R,∀ x i,RepresentsVertex x i→(¬Commute g x ↔ i∈S) := by
  classical
  refine ⟨sign (fun i=>decide (i∈S)),?_⟩
  intro x i hx
  simp [vertex_commute hx]

end Element
end ProfiniteGraph
