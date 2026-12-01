module

public import SolvedProblems.ProfiniteTaggedGraphs
public import SolvedProblems.ProfiniteContinuousInterpretation
public import Mathlib.Computability.Primrec.Basic

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Arithmetic
open Set MFormula
/-- Relational presentation of full second-order arithmetic. The graph of each
operation relates two inputs and an output. Set variables range over all subsets of ℕ. -/
inductive Formula : ℕ→ℕ→Type
  | equal {i s} (a b : Fin i) : Formula i s
  | op {i s} (mul : Bool) (a b c : Fin i) : Formula i s
  | mem {i s} (a : Fin i) (b : Fin s) : Formula i s
  | neg {i s} (f : Formula i s) : Formula i s
  | conj {i s} (f g : Formula i s) : Formula i s
  | allN {i s} (f : Formula (i+1) s) : Formula i s
  | allS {i s} (f : Formula i (s+1)) : Formula i s

def operation (mul : Bool) (a b : ℕ) := if mul then a*b else a+b

def Formula.eval : {i s : ℕ}→Formula i s→(Fin i→ℕ)→(Fin s→Set ℕ)→Prop
  | _,_,.equal a b,v,_=>v a=v b
  | _,_,.op m a b c,v,_=>operation m (v a) (v b)=v c
  | _,_,.mem a b,v,S=>v a∈S b
  | _,_,.neg f,v,S=>¬f.eval v S
  | _,_,.conj f g,v,S=>f.eval v S ∧ g.eval v S
  | _,_,.allN f,v,S=>∀n,f.eval (Fin.cons n v) S
  | _,_,.allS f,v,S=>∀W,f.eval v (Fin.cons W S)

abbrev Core := ℕ ⊕ ((Bool×ℕ×ℕ) ⊕ (Fin 3×Bool×ℕ×ℕ))
abbrev Vertex := Tagged.Node Core
abbrev numberNode (a : ℕ) : Vertex := .inl (.inl a)
abbrev operationNode (m : Bool) (a b : ℕ) : Vertex := .inl (.inr (.inl (m,a,b)))
abbrev positionNode (r : Fin 3) (m : Bool) (a b : ℕ) : Vertex := .inl (.inr (.inr (r,m,a,b)))

def component (r : Fin 3) (m : Bool) (a b : ℕ) : ℕ := if r=0 then a else if r=1 then b else operation m a b

def links : Core→Core→Prop
  | .inl v,.inr (.inr (r,m,a,b)) | .inr (.inr (r,m,a,b)),.inl v=>component r m a b=v
  | .inr (.inl e),.inr (.inr (_,p)) | .inr (.inr (_,p)),.inr (.inl e)=>e=p
  | _,_=>False

def size : Core→ℕ
  | .inl _=>2
  | .inr (.inl (m,_,_))=>if m then 4 else 3
  | .inr (.inr (r,_,_,_))=>5+r.val
abbrev edge := Tagged.edge links size
theorem size_two (u : Core) : 2≤size u := by
  rcases u with a|⟨m,a,b⟩|⟨r,m,a,b⟩ <;> simp only [size] <;> first | omega | split <;> omega

theorem symmetric : Symmetric edge := by
  apply Tagged.symmetric
  rintro (a|p|⟨r,p⟩) (a'|p'|⟨r',p'⟩) h <;> exact h
theorem irreflexive (v : Vertex) : ¬edge v v := Tagged.loopless _ _ (by rintro (a|p|⟨r,p⟩) <;> exact id) v

def opTag (m : Bool) : ℕ := if m then 4 else 3

theorem number_size (w : Vertex) : 2=Tagged.size size w ↔ ∃n,w=numberNode n := by
  rcases w with (a|⟨m,a,b⟩|⟨r,m,a,b⟩)|p <;> simp [Tagged.size,size,numberNode] <;> first | omega | split <;> omega

theorem operation_size (m : Bool) (w : Vertex) :
    opTag m=Tagged.size size w ↔ ∃a b,w=operationNode m a b := by
  rcases w with (a|⟨m',a,b⟩|⟨r,m',a,b⟩)|p <;> cases m <;> simp [Tagged.size,size,opTag,operationNode] <;>
    first | omega | cases m' <;> decide

theorem position_size (r : Fin 3) (w : Vertex) :
    5+r.val=Tagged.size size w ↔ ∃m a b,w=positionNode r m a b := by
  rcases w with (a|⟨m,a,b⟩|⟨r',m',a,b⟩)|p
  · simp [Tagged.size,size,positionNode] <;> omega
  · cases m <;> simp [Tagged.size,size,positionNode] <;> omega
  · change 5+r.val=5+r'.val ↔ ∃m u v,positionNode r' m' a b=positionNode r m u v
    constructor
    · intro h;have eq : r=r' := Fin.ext (by omega);subst r';exact ⟨m',a,b,rfl⟩
    · rintro ⟨m,u,v,eq⟩;cases eq;rfl
  · simp [Tagged.size,positionNode] <;> omega

/-- The auxiliary position vertices distinguish repeated inputs and
identify the output of each ordered arithmetic operation. -/
def port {i s} (r : Fin 3) (o a : Fin i) : MFormula i s :=
  exV ((tag (5+r.val) 0).conj ((MFormula.edge o.succ 0).conj (.edge a.succ 0)))

theorem port_eval {i s} (r : Fin 3) (o a : Fin i) (v : Fin i→Vertex) (S : Fin s→Set Vertex) {m l n y}
    (ho : v o=operationNode m l n) (ha : v a=numberNode y) :
    (port r o a).eval edge v S ↔ component r m l n=y := by
  simp only [port,eval_exV,MFormula.eval,Fin.cons_zero,Fin.cons_succ,Tagged.tag_recognition _ _ size_two,ho,ha,position_size]
  constructor
  · rintro ⟨w,⟨m',a',b',rfl⟩,same,output⟩
    change (m,l,n)=(m',a',b') at same
    cases same;exact output
  · intro h;exact ⟨positionNode r m l n,⟨m,l,n,rfl⟩,rfl,h⟩

def relation {i s} (m : Bool) (a b c : Fin i) : MFormula i s :=
  exV ((tag (opTag m) 0).conj ((port 0 0 a.succ).conj ((port 1 0 b.succ).conj (port 2 0 c.succ))))

theorem relation_eval {i s} (m : Bool) (a b c : Fin i) (v : Fin i→ℕ) (S : Fin s→Set Vertex) :
    (relation m a b c).eval edge (numberNode ∘ v) S ↔ operation m (v a) (v b)=v c := by
  simp only [relation,eval_exV,MFormula.eval,Fin.cons_zero,Tagged.tag_recognition _ _ size_two,operation_size]
  constructor
  · rintro ⟨w,⟨l,n,rfl⟩,p,q,r⟩
    have h₁: l=v a := (port_eval 0 _ _ _ _ rfl rfl).mp p
    have h₂: n=v b := (port_eval 1 _ _ _ _ rfl rfl).mp q
    exact h₁ ▸ h₂ ▸ ((port_eval 2 _ _ _ _ rfl rfl).mp r)
  · intro h
    exact ⟨operationNode m (v a) (v b),⟨_,_,rfl⟩,(port_eval 0 _ _ _ _ rfl rfl).mpr rfl,
      (port_eval 1 _ _ _ _ rfl rfl).mpr rfl,(port_eval 2 _ _ _ _ rfl rfl).mpr h⟩

def Formula.graph : {i s : ℕ}→Formula i s→MFormula i s
  | _,_,.equal a b=>.equal a b
  | _,_,.op m a b c=>relation m a b c
  | _,_,.mem a b=>.mem a b
  | _,_,.neg f=>f.graph.neg
  | _,_,.conj f g=>f.graph.conj g.graph
  | _,_,.allN f=>.allV (imp (tag 2 0) f.graph)
  | _,_,.allS f=>.allS f.graph

theorem Formula.graph_correct {i s} (φ : Formula i s) (v : Fin i→ℕ) (S : Fin s→Set ℕ) (U : Fin s→Set Vertex)
    (sets : ∀b n,numberNode n∈U b ↔ n∈S b) : φ.graph.eval edge (numberNode ∘ v) U ↔ φ.eval v S := by
  induction φ with
  | equal a b => simp [graph,MFormula.eval,eval,numberNode]
  | op m a b c => exact relation_eval .. 
  | mem a b => exact sets b (v a)
  | neg f ih => exact not_congr (ih _ _ _ sets)
  | conj f g ih jh => exact and_congr (ih _ _ _ sets) (jh _ _ _ sets)
  | allN f ih =>
    simp only [graph,MFormula.eval,eval_imp,Tagged.tag_recognition _ _ size_two,Fin.cons_zero,number_size,eval]
    have eq (n : ℕ) : Fin.cons (numberNode n) (numberNode ∘ v)=numberNode ∘ Fin.cons n v := by
      funext j;exact Fin.cases rfl (fun _=>rfl) j
    exact ⟨fun h n=>(ih _ _ _ sets).mp (eq n ▸ h _ ⟨n,rfl⟩),by rintro h w ⟨n,rfl⟩;rw [eq];exact (ih _ _ _ sets).mpr (h n)⟩
  | allS f ih =>
    constructor
    · intro h A
      let W:=numberNode '' A
      refine (ih _ _ (Fin.cons W U) (fun j=>Fin.cases ?_ (fun b=>sets b) j)).mp (h W)
      intro n;simp [W,numberNode]
    · intro h W
      exact (ih _ (Fin.cons (numberNode ⁻¹' W) S) (Fin.cons W U) (fun j=>Fin.cases (fun _=>Iff.rfl) (fun b=>sets b) j)).mpr (h _)
end ProfiniteGraph.Arithmetic
