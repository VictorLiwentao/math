module

public import SolvedProblems.ProfiniteGraphInterpretation
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace ProfiniteGraph
namespace Element
variable {V W : Type*} [LinearOrder V] [LinearOrder W] {R : V→V→Prop} {S : W→W→Prop}

/-- Restriction along a vertex embedding that maps each edge to an edge. -/
def pull (f : V→W) (e : Edge R→Edge S) (ends : ∀a,(e a).val=(f a.val.1,f a.val.2)) :
    Element S →* Element R where
  toFun g:=⟨g.point ∘ f,g.edge ∘ e,g.bits ∘ f⟩
  map_one' := rfl
  map_mul' g h := by
    ext i
    · rfl
    · change _+twist (edgeBit g.bits (e i)) _=_+twist (edgeBit (g.bits ∘ f) i) _
      rw [edgeBit,ends];rfl
    · rfl

instance instFinite [Finite V] : Finite (Element R) :=
  Finite.of_injective (fun g : Element R=>(g.point,g.edge,g.bits)) (by
    intro x y h
    exact ext (fun i=>congrFun (congrArg Prod.fst h) i)
      (fun e=>congrFun (congrArg (Prod.fst ∘ Prod.snd) h) e) (fun i=>congrFun (congrArg (Prod.snd ∘ Prod.snd) h) i))

end Element

namespace GraphTower
variable (R : ℕ→ℕ→Prop)
abbrev At (n : ℕ) (i j : Fin n) := R i.val j.val
abbrev G (n : ℕ) := Element (At R n)

def upEdge {m n : ℕ} (h : m≤n) (e : Edge (At R m)) : Edge (At R n) :=
  ⟨(Fin.castLE h e.val.1,Fin.castLE h e.val.2),e.property⟩
def natEdge {m : ℕ} (e : Edge (At R m)) : Edge R := ⟨(e.val.1.val,e.val.2.val),e.property⟩
def restrict {m n : ℕ} (h : m≤n) : G R n →* G R m :=
  Element.pull (Fin.castLE h) (upEdge R h) (fun _=>rfl)
def project (n : ℕ) : Element R →* G R n :=
  Element.pull Fin.val (natEdge R) (fun _=>rfl)

theorem restrict_comp {l m n : ℕ} (h : l≤m) (k : m≤n) (g : G R n) :
    restrict R h (restrict R k g)=restrict R (h.trans k) g := rfl
theorem restrict_project {m n : ℕ} (h : m≤n) (g : Element R) :
    restrict R h (project R n g)=project R m g := rfl

theorem restrict_surjective {m n : ℕ} (h : m≤n) : Function.Surjective (restrict R h) := by
  classical
  have ie : Function.Injective (upEdge R h) := by
    intro e f E
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact congrArg (fun a : Edge (At R n)=>a.val.1.val) E
    · exact congrArg (fun a : Edge (At R n)=>a.val.2.val) E
  have iv : Function.Injective (Fin.castLE h) := Fin.castLE_injective _
  intro g
  refine ⟨⟨Function.extend (Fin.castLE h) g.point (fun _=>0),
    Function.extend (upEdge R h) g.edge (fun _=>0),Function.extend (Fin.castLE h) g.bits (fun _=>false)⟩,?_⟩
  apply Element.ext
  · intro i;exact iv.extend_apply g.point (fun _=>0) i
  · intro i;exact ie.extend_apply g.edge (fun _=>0) i
  · intro i;exact iv.extend_apply g.bits (fun _=>false) i

/-- The inverse-limit group contains all coherent sequences of finite group elements. -/
def paths : Subgroup (∀n,G R n) where
  carrier:={x|∀n,restrict R (Nat.le_succ n) (x (n+1))=x n}
  one_mem' _ := map_one _
  mul_mem' {x y} hx hy n := by simpa [map_mul,hx n,hy n]
  inv_mem' {x} hx n := by simpa [map_inv,hx n]

def sections : Element R →* paths R where
  toFun x:=⟨fun n=>project R n x,fun _=>rfl⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext (funext (fun n=>(project R n).map_mul x y))

theorem coherent_at (x : paths R) {m n : ℕ} (h : m≤n) : restrict R h (x.val n)=x.val m := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [←restrict_comp R h (Nat.le_succ n),x.property n,ih]

def read (x : paths R) : Element R :=
  ⟨fun i=>(x.val (i+1)).point ⟨i,Nat.lt_succ_self _⟩,
   fun e=>(x.val (e.val.2+1)).edge ⟨(⟨e.val.1,by omega⟩,⟨e.val.2,Nat.lt_succ_self _⟩),e.property⟩,
   fun i=>(x.val (i+1)).bits ⟨i,Nat.lt_succ_self _⟩⟩

def graph_is_limit : Element R ≃* paths R :=
  MulEquiv.ofBijective (sections R) ⟨fun x y h=>by
    have eq (z : Element R) : read R (sections R z)=z := rfl
    exact (eq x).symm.trans ((congrArg (read R) h).trans (eq y)),by
    intro x
    refine ⟨read R x,Subtype.ext (funext fun n=>?_)⟩
    apply Element.ext
    · intro i
      exact (congrArg (fun a : G R (i.val+1)=>a.point ⟨i.val,Nat.lt_succ_self _⟩) (coherent_at R x i.isLt)).symm
    · intro e
      have h:=coherent_at R x (show e.val.2.val+1≤n from e.val.2.isLt)
      exact (congrArg (fun a : G R (e.val.2.val+1)=>a.edge ⟨(⟨e.val.1.val,by have := e.property.1;exact Nat.lt_succ_of_lt this⟩,
        ⟨e.val.2.val,Nat.lt_succ_self _⟩),e.property⟩) h).symm
    · intro i
      exact (congrArg (fun a : G R (i.val+1)=>a.bits ⟨i.val,Nat.lt_succ_self _⟩) (coherent_at R x i.isLt)).symm⟩

end GraphTower
end ProfiniteGraph
