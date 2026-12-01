module

public import SolvedProblems.ProfiniteTruthCodes

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Coding
open Arithmetic Element Set Function
abbrev Good (g : Element graph) (a : ℕ) := RepresentsVertex g (Arithmetic.index (numberNode a))
abbrev Reads (g : Element graph) (a : ℕ) := g.bits (Arithmetic.index (numberNode a))=true

theorem vertex_template {i s k} (φ : MFormula i s) (v : Fin i→Fin k) (w : Fin s→Fin k)
    (u : Fin k→Element graph) (x : Fin i→Vertex)
    (rep : ∀j,RepresentsVertex (u (v j)) (Arithmetic.index (x j))) :
    (φ.translate v w).eval u ↔ φ.eval edge x (fun b=>{t | (u (w b)).bits (Arithmetic.index t)=true}) := by
  let X:=Arithmetic.index ∘ x
  let S (b : Fin s) := {a | (u (w b)).bits a=true}
  refine (φ.translate_correct v w u X S rep (fun _ _=>Iff.rfl)).trans ?_
  exact φ.eval_relabel Arithmetic.index edge _ (fun a b=>by simpa [Arithmetic.graph] using graph_is_simple (Arithmetic.index a) (Arithmetic.index b))
    x _ X S (fun j=>rfl) (fun _ _=>Iff.rfl)

theorem arithmetic_template {i s k} (φ : Formula i s) (v : Fin i→Fin k) (w : Fin s→Fin k)
    (u : Fin k→Element graph) (x : Fin i→ℕ) (rep : ∀j,Good (u (v j)) (x j)) :
    (φ.graph.translate v w).eval u ↔ φ.eval x (fun b=>{a | Reads (u (w b)) a}) :=
  (vertex_template φ.graph v w u (numberNode ∘ x) rep).trans (φ.graph_correct _ _ _ (fun _ _=>Iff.rfl))

def indicator : GFormula 1 :=
  .conj (.witness 5 (.var 0)) ((MFormula.tag (j:=0) 2 (0 : Fin 1)).translate id Fin.elim0)

theorem indicator_correct (v : Fin 1→Element graph) : indicator.eval v ↔ ∃a,Good (v 0) a := by
  let t:=MFormula.tag (j:=0) 2 (0 : Fin 1)
  have recTag (z : ℕ) (rep : RepresentsVertex (v 0) z) :
      (t.translate id Fin.elim0).eval v ↔ ∃a,Arithmetic.index.symm z=numberNode a := by
    let X : Fin 1→Vertex:=fun _=>Arithmetic.index.symm z
    have H:=vertex_template t id Fin.elim0 v X (fun j=>by
      have e:j=0:=Subsingleton.elim _ _;subst j;simpa [X] using rep)
    exact H.trans ((Tagged.tag_recognition links size size_two 2 X _ 0).trans (number_size _))
  change (GFormula.witness 5 (.var 0)).eval v ∧ (t.translate id Fin.elim0).eval v ↔ _
  rw [GFormula.eval_witness,show (GTerm.var 0).eval v=v 0 from rfl,vertices_iff]
  constructor
  · rintro ⟨⟨z,rep⟩,guard⟩
    obtain ⟨a,e⟩:=(recTag z rep).mp guard
    exact ⟨a,by simpa [Good,←e] using rep⟩
  · rintro ⟨a,rep⟩
    exact ⟨⟨_,rep⟩,(recTag _ rep).mpr ⟨a,Arithmetic.index.symm_apply_apply _⟩⟩

def guardCode (v : ℕ) := quoteGroup (fun _=>v) (v+1) indicator

theorem guard_correct (u : ℕ→Element graph) (v : ℕ) : Pure.eval u (guardCode v) ↔ ∃n,Good (u v) n :=
  (quoteGroup_correct _ _ (fun _=>Nat.lt_succ_self _) u indicator).trans (indicator_correct _)

def arithmeticAtom (k : ℕ) : Formula 3 1 :=
  if k=0 then .equal 0 1 else if k=1 then .op false 0 1 2 else if k=2 then .op true 0 1 2 else .mem 0 0

def numName (n : ℕ) := 2*n
def setName (n : ℕ) := 2*n+1
def argumentNames (a b c : ℕ) : Fin 4→ℕ := ![numName a,numName b,numName c,setName b]
def freshBase (a b c : ℕ) := 2*(a+b+c)+2
theorem args_fresh (a b c) (j : Fin 4) : argumentNames a b c j<freshBase a b c := by
  fin_cases j <;> simp [argumentNames,numName,setName,freshBase] <;> omega

def atomTemplate (k : ℕ) : GFormula 4 := (arithmeticAtom k).graph.translate Fin.castSucc (fun _=>3)
def atomCode (k a b c : ℕ) := quoteGroup (argumentNames a b c) (freshBase a b c) (atomTemplate k)

theorem atom_correct (u : ℕ→Element graph) (v : ℕ→ℕ) (S : ℕ→Set ℕ) (k a b c : ℕ)
    (ha : Good (u (numName a)) (v a)) (hb : Good (u (numName b)) (v b)) (hc : Good (u (numName c)) (v c))
    (mem : ∀n,Reads (u (setName b)) n ↔ n∈S b) :
    Pure.eval u (atomCode k a b c) ↔ Second.atomic v S k a b c := by
  let vars : Fin 3→ℕ:=![v a,v b,v c]
  let names:=argumentNames a b c
  have good (j : Fin 3) : Good ((u ∘ names) j.castSucc) (vars j) := by
    fin_cases j <;> first | exact ha | exact hb | exact hc
  apply (quoteGroup_correct _ _ (args_fresh a b c) u _).trans
  apply (arithmetic_template (arithmeticAtom k) Fin.castSucc (fun _=>3) (u ∘ names) vars good).trans
  unfold arithmeticAtom Second.atomic
  split <;> first | exact Iff.rfl | split <;> first | exact Iff.rfl | split <;> first | exact Iff.rfl | exact mem _

end ProfiniteGraph.Coding
