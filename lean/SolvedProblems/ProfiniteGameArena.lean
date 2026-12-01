module

public import SolvedProblems.ProfiniteContinuousInterpretation
public import SolvedProblems.ProfiniteClosedGames
public import SolvedProblems.ProfiniteTaggedGraphs
public import Mathlib.Basic.Denumerable

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Arena
open Set
abbrev Core (k : ℕ) := (Fin k × ℕ) ⊕ ((Fin k × ℕ × ℕ) ⊕ (Σ n,Fin k→Fin n→ℕ))
abbrev Vertex (k : ℕ) := Tagged.Node (Core k)
abbrev row {k} (j : Fin k) (n : ℕ) : Core k := .inl (j,n)
abbrev cell {k} (j : Fin k) (n v : ℕ) : Core k := .inr (.inl (j,n,v))
abbrev test {k} (n : ℕ) (a : Fin k→Fin n→ℕ) : Core k := .inr (.inr ⟨n,a⟩)

def links {k} : Core k→Core k→Prop
  | .inl (j,n),.inr (.inl (l,m,_)) | .inr (.inl (l,m,_)),.inl (j,n)=>j=l ∧ n=m
  | .inr (.inr ⟨n,a⟩),.inr (.inl (j,m,v)) | .inr (.inl (j,m,v)),.inr (.inr ⟨n,a⟩)=>
     ∃ i : Fin n,i.val=m ∧ a j i=v
  | _,_=>False

theorem links_symm {k} (a b : Core k) : links a b→links b a := by
  rcases a with ⟨j,n⟩|⟨l,m,v⟩|⟨n,a⟩ <;> rcases b with ⟨j',n'⟩|⟨l',m',v'⟩|⟨n',a'⟩ <;> exact id

theorem links_irrefl {k} (a : Core k) : ¬links a a := by rcases a with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> exact id

def tagSize {k} (C : Set (Cantor×Moves k)) (x : Cantor) : Core k→ℕ
  | .inl (j,_)=>4+3*j.val
  | .inr (.inl (j,_,v))=>if v=0 then 5+3*j.val else 6+3*j.val
  | .inr (.inr ⟨n,a⟩)=>by classical exact if permits C n (fun i=>x i) a then 3 else 2

theorem two {k} (C : Set (Cantor×Moves k)) (x : Cantor) (a : Core k) : 2≤tagSize C x a := by
  rcases a with ⟨j,n⟩|⟨j,n,v⟩|⟨n,a⟩ <;> simp only [tagSize] <;> first | omega | split <;> omega

abbrev edge {k} (C : Set (Cantor×Moves k)) (x : Cantor) := Tagged.edge links (tagSize C x)

theorem continuous_size {k} (C : Set (Cantor×Moves k)) (a : Core k) : Continuous (fun x=>tagSize C x a) := by
  classical
  rcases a with ⟨j,n⟩|⟨j,n,v⟩|⟨n,a⟩
  · exact continuous_const
  · exact continuous_const
  · let get (x : Cantor) (i : Fin n):=x i
    let size (b : Fin n→Bool):ℕ:= if permits C n b a then 3 else 2
    exact (continuous_of_discreteTopology : Continuous size).comp (continuous_pi (fun i=>continuous_apply i.val))

theorem continuous_edge {k} (C : Set (Cantor×Moves k)) (u v : Vertex k) :
    Continuous (fun x=> @decide (edge C x u v) (Classical.propDecidable _)) := by
  classical
  rcases u with a|⟨a,i⟩ <;> rcases v with b|⟨b,j⟩
  · convert (continuous_const (X:=Cantor) (y:=decide (links a b))) using 1
    funext x;exact decide_eq_decide.mpr Iff.rfl
  · let f (n : ℕ):=decide (a=b ∧ j<n)
    convert (continuous_of_discreteTopology : Continuous f).comp (continuous_size C b) using 1
    funext x;exact decide_eq_decide.mpr Iff.rfl
  · let f (n : ℕ):=decide (b=a ∧ i<n)
    convert (continuous_of_discreteTopology : Continuous f).comp (continuous_size C a) using 1
    funext x;exact decide_eq_decide.mpr Iff.rfl
  · convert (continuous_const (X:=Cantor) (y:=decide False)) using 1
    funext x;exact decide_eq_decide.mpr Iff.rfl

def number (k : ℕ) : Vertex k ≃ ℕ := by
  haveI : Infinite (Vertex k) := Infinite.of_injective (fun n : ℕ=> (Sum.inr (test 0 (fun _=>Fin.elim0),n) : Vertex k))
    (fun a b h=>congrArg Prod.snd (Sum.inr.inj h))
  letI:=Classical.choice (nonempty_denumerable (Vertex k))
  exact Denumerable.eqv _

def graph {k} (C : Set (Cantor×Moves k)) (x : Cantor) (i j : ℕ) := edge C x ((number k).symm i) ((number k).symm j)

theorem continuous_tower {k} (C : Set (Cantor×Moves k)) : Continuous (fun x=>Tower.graph (graph C x)) := by
  classical
  convert Tower.continuous_graph (fun x i j=>@decide (graph C x i j) (Classical.propDecidable _))
    (fun i j=>continuous_edge C _ _) using 1
  simp

theorem linked_graph {k} (C : Set (Cantor×Moves k)) (x : Cantor) (i j : ℕ) :
    Element.Linked (graph C x) i j ↔ graph C x i j := by
  have symm : Symmetric (graph C x) := fun {_ _} h=>Tagged.symmetric (@links k) (tagSize C x) (fun {_ _}=>links_symm _ _) h 
  have irr (a : ℕ) : ¬graph C x a a := Tagged.loopless _ _ links_irrefl _
  constructor
  · rintro ⟨⟨⟨a,b⟩,lt,h⟩,eq|eq⟩ <;> cases eq
    · exact h
    · exact symm h
  · intro h
    rcases lt_trichotomy i j with lt|eq|lt
    · exact ⟨⟨(i,j),lt,h⟩,Or.inl rfl⟩
    · exact (irr _ (eq ▸ h)).elim
    · exact ⟨⟨(j,i),lt,symm h⟩,Or.inr rfl⟩

end ProfiniteGraph.Arena
