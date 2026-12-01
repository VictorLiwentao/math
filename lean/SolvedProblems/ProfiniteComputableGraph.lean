module

public import SolvedProblems.ProfiniteArithmeticNumbering
public import SolvedProblems.ProfiniteGameTerminal
public import Mathlib.Computability.Reduce

@[expose] public section
namespace ProfiniteGraph.Arithmetic
open Set Function
section
variable {A B C E : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable E]
theorem prim_sum {f : A→E} {g : B→E} (pf : Primrec f) (pg : Primrec g) : Primrec (Sum.elim f g) :=
  Primrec.sumCasesOn Primrec.id (Primrec₂.mk (pf.comp Primrec.snd)) (Primrec₂.mk (pg.comp Primrec.snd))

theorem cases_left {f : A→C→E} {g : B→C→E} (pf : Primrec₂ f) (pg : Primrec₂ g) :
    Primrec₂ (fun x y=>(Sum.elim (fun a=>f a y) (fun b=>g b y) x)) :=
  Primrec₂.mk (Primrec.sumCasesOn Primrec.fst
    (Primrec₂.mk (pf.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    (Primrec₂.mk (pg.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
theorem cases_right {f : C→A→E} {g : C→B→E} (pf : Primrec₂ f) (pg : Primrec₂ g) :
    Primrec₂ (fun y x=>(Sum.elim (f y) (g y) x)) :=
  Primrec₂.mk (Primrec.sumCasesOn Primrec.snd
    (Primrec₂.mk (pf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec₂.mk (pg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
end

abbrev Op := Bool×ℕ×ℕ
abbrev Pos := Fin 3×Op
def opVal (p : Op) := operation p.1 p.2.1 p.2.2
def portVal (p : Pos) := component p.1 p.2.1 p.2.2.1 p.2.2.2
theorem prim_opVal : Primrec opVal := by
  apply (Primrec.cond Primrec.fst
  (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
  rintro ⟨m,a,b⟩;cases m <;> rfl

theorem prim_portVal : Primrec portVal := by
  unfold portVal component
  apply Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (prim_opVal.comp Primrec.snd)

def incidence (x y : Core) : Bool :=
  Sum.elim (fun a=>Sum.elim (fun _=>false) (Sum.elim (fun _=>false) (fun p=>decide (portVal p=a))) y)
    (Sum.elim (fun q=>Sum.elim (fun _=>false) (Sum.elim (fun _=>false) (fun p : Pos=>decide (q=p.2))) y) (fun _=>false)) x

theorem prim_incidence : Primrec₂ incidence := by
  apply cases_left
  · apply cases_right (Primrec₂.mk (Primrec.const false))
    exact cases_right (Primrec₂.mk (Primrec.const false)) (Primrec.eq.decide.comp₂ (prim_portVal.comp₂ Primrec₂.right) Primrec₂.left)
  · apply cases_left _ (Primrec₂.mk (Primrec.const false))
    apply cases_right (Primrec₂.mk (Primrec.const false))
    exact cases_right (Primrec₂.mk (Primrec.const false)) (Primrec.eq.decide.comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))

theorem incidence_iff (a b : Core) : (incidence a b || incidence b a)=true ↔ links a b := by
  rcases a with x|⟨m,i,j⟩|⟨r,m,i,j⟩ <;> rcases b with y|⟨m',i',j'⟩|⟨r',m',i',j'⟩ <;>
    simp [incidence,links,portVal] <;> exact decide_eq_true_iff

theorem prim_size : Primrec size := by
  apply (prim_sum (Primrec.const 2) (prim_sum
  (Primrec.cond Primrec.fst (Primrec.const 4) (Primrec.const 3))
  (Primrec.nat_add.comp (Primrec.const 5) (Primrec.fin_val.comp Primrec.fst)))).of_eq
  rintro (a|⟨m,a,b⟩|⟨r,m,a,b⟩) <;> first | rfl | cases m <;> rfl

def leafLink (a : Core) (p : Core×ℕ) : Bool := decide (a=p.1 ∧ p.2<size p.1)
theorem prim_leaf : Primrec₂ leafLink := Primrec₂.mk ((Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).and
  (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (prim_size.comp (Primrec.fst.comp Primrec.snd)))).decide

def edgeBool (a b : Vertex) := Sum.elim
  (fun x=>Sum.elim (fun y=>incidence x y || incidence y x) (leafLink x) b)
  (fun x=>Sum.elim (fun y=>leafLink y x) (fun _=>false) b) a

theorem prim_edgeBool : Primrec₂ edgeBool := cases_left
  (cases_right (Primrec.or.comp₂ prim_incidence prim_incidence.swap) prim_leaf)
  (cases_right prim_leaf.swap (Primrec₂.mk (Primrec.const false)))

theorem edgeBool_iff (a b : Vertex) : edgeBool a b=true ↔ edge a b := by
  rcases a with x|⟨x,n⟩ <;> rcases b with y|⟨y,m⟩
  · exact incidence_iff _ _
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact ⟨Bool.noConfusion,False.elim⟩

/-- The fixed arithmetic graph on the natural numbers has primitive recursive adjacency. -/
theorem graph_primitive : PrimrecRel graph := by
  have h := prim_edgeBool.comp₂ (index_decode.comp₂ Primrec₂.left) (index_decode.comp₂ Primrec₂.right)
  exact ((Primrec.eq.comp h (Primrec.const true))).of_eq (fun p=>edgeBool_iff _ _)

theorem group_arithmetic_truth (φ : Formula 0 0) :
    (Tower.graph graph).satisfies φ.graph.sentence ↔ φ.eval Fin.elim0 Fin.elim0 := by
  rw [Tower.graph_truth]
  have vr : φ.graph.eval (Element.Linked graph) Fin.elim0 Fin.elim0 ↔ φ.graph.eval edge Fin.elim0 Fin.elim0 :=
    φ.graph.eval_relabel index edge _ (fun a b=>by simpa [graph] using graph_is_simple (index a) (index b))
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i=>i.elim0) (fun i=>i.elim0)
  apply vr.trans
  have eq : (Fin.elim0 : Fin 0→Vertex)=numberNode ∘ (Fin.elim0 : Fin 0→ℕ) := funext (fun i=>i.elim0)
  rw [eq];exact φ.graph_correct _ _ _ (fun i=>i.elim0)
end ProfiniteGraph.Arithmetic
