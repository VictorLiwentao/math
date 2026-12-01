module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

section
namespace ResistanceSwitch
open Finset SimpleGraph
/-- A standard tree decomposition of width at most three. The bags containing
a fixed vertex are nonempty and induce a connected subtree. -/
def WidthThree {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (B : T→Finset V),
    tree.IsTree ∧ (∀t,(B t).card≤4) ∧ (∀a b,G.Adj a b→∃t,a∈B t ∧ b∈B t) ∧
    ∀v,(tree.induce {t|v∈B t}).Connected

variable {I : Type} [Fintype I] [DecidableEq I]
def up (p : I→I) (i : I) : Option I := if p i=i then none else some (p i)
def branches (p : I→I) : SimpleGraph (Option I) where
  Adj x y := (∃i,x=some i ∧ y=up p i) ∨ (∃i,y=some i ∧ x=up p i)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    rintro x (⟨i,rfl,e⟩|⟨i,rfl,e⟩) <;> simp [up] at e <;> exact e.1 e.2.symm⟩

theorem branch_step (p : I→I) (i : I) : (branches p).Adj (some i) (up p i) := Or.inl ⟨i,rfl,rfl⟩

theorem branch_tree {p : I→I} (idem : ∀i,p (p i)=p i) : (branches p).IsTree := by
  have reach (x : Option I) : (branches p).Reachable x none := by
    cases x with
    | none=>exact .refl _
    | some i=>
      by_cases e:p i=i
      · simpa [up,e] using (branch_step p i).reachable
      · have f:=branch_step p (p i)
        rw [up,if_pos (idem i)] at f
        exact (show (branches p).Adj (some i) (some (p i)) by simpa [up,e] using branch_step p i).reachable.trans f.reachable
  have connected : (branches p).Connected:=⟨fun i j=>(reach i).trans (reach j).symm⟩
  let edge (i : I) : (branches p).edgeSet:=⟨s(some i,up p i),branch_step p i⟩
  have injective : Function.Injective edge := by
    intro i j h
    have same : s(some i,up p i)=s(some j,up p j):=congrArg Subtype.val h
    rw [Sym2.eq_iff] at same
    rcases same with ⟨eq,_⟩|⟨l,r⟩
    · exact Option.some.inj eq
    · by_cases ei:p i=i
      · simp [up,ei] at r
      · by_cases ej:p j=j
        · simp [up,ej] at l
        · simp [up,ei,ej] at l r
          have eq:p i=i := calc
            p i = p (p j) := congrArg p l
            _ = p j := idem j
            _ = i := l.symm
          exact (ei eq).elim
  have surj : Function.Surjective edge := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with | _ x y =>
      change (branches p).Adj x y at hz
      rcases hz with (⟨i,hx,hy⟩|⟨i,hy,hx⟩)
      · exact ⟨i,Subtype.ext (by simp [edge,hx,hy])⟩
      · exact ⟨i,Subtype.ext (by simp [edge,hx,hy,Sym2.eq_swap])⟩
  rw [isTree_iff_connected_and_card];refine ⟨connected,?_⟩
  rw [←Nat.card_congr (Equiv.ofBijective edge ⟨injective,surj⟩)]
  simp [Nat.card_eq_fintype_card]
end ResistanceSwitch
end

section
open scoped Matrix

namespace ResistanceLifts

/-- The two sheets over each vertex of the 39-vertex base graph. -/
abbrev Vertex := Fin 39 × Bool

/-- Literal signatures keep the old color and the multiset of labeled neighbors' colors.
Every vertex occurs in the multiset, including the vertex at distance zero. -/
def Color (D A : Type u) : ℕ → Type u
  | 0 => A
  | n + 1 => Color D A n × Multiset (D × Color D A n)

/-- The histogram of a vertex labeling, with one occurrence per vertex. -/
def histogram {V A : Type*} [Fintype V] (f : V → A) : Multiset A :=
  (Finset.univ : Finset V).val.map f

def refine {V : Type*} {D A : Type u} [Fintype V] (dist : V → V → D) (initial : V → A) :
    (n : ℕ) → V → Color D A n
  | 0, v => initial v
  | n + 1, v => (refine dist initial n v, histogram fun w => (dist v w, refine dist initial n w))

/-- Kirchhoff's equations for one unit of current injected at `a` and removed at `b`
with a unit conductance on each edge. -/
noncomputable def UnitPotential {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) (u : V → ℝ) : Prop := by
  classical
  exact G.lapMatrix ℝ *ᵥ u = fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)

/-- Effective resistance is the voltage drop under a unit current. The fallback is
only relevant if Kirchhoff's equations are insoluble, e.g. in disconnected graphs. -/
noncomputable def resistance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) : ℝ := by
  classical
  exact if h : ∃ u, UnitPotential G a b u then h.choose a - h.choose b else 0

/-- The characteristic polynomial records the full ordinary Laplacian spectrum
with multiplicities. -/
noncomputable def laplacianPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Polynomial ℝ := by
  classical
  exact (G.lapMatrix ℝ).charpoly

end ResistanceLifts
end

section
namespace ResistanceLifts

/-- Number the three terminals first. Each side then contains four length-four
paths, with three fresh interior vertices on each path. -/
def base (n : ℕ) : Fin 39 := ⟨n % 39, Nat.mod_lt _ (by decide)⟩

def interior (s path pos : ℕ) : Fin 39 := base (3 + s * 12 + path * 3 + pos)

/-- The direct edge changes sheet on side zero exactly in the twisted graph. -/
def direct (twist : Bool) (s : ℕ) : Bool := twist && (s == 0)

/-- An explicit neighborhood list for the unweighted two-sheet lift. All sheet
changes on a long path are concentrated at its final edge. -/
def neighbors (t : Bool) (x : Vertex) : List Vertex :=
  let b := x.1.val
  let e := x.2
  if b < 3 then
    let prev := (b + 2) % 3
    [(base ((b+1)%3), xor e (direct t b)), (base prev, xor e (direct t prev))] ++
      (List.range 4).map (fun p => (interior b p 0, e)) ++
      (List.range 4).map (fun p => (interior prev p 2, xor e (!(direct t prev))))
  else
    let s := (b - 3) / 12
    let p := ((b - 3) / 3) % 4
    let k := (b - 3) % 3
    [(if k = 0 then base s else interior s p (k-1), e),
      if k = 2 then (base ((s+1)%3), xor e (!(direct t s))) else (interior s p (k+1), e)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem neighbors_valid : ∀ t : Bool, ∀ x : Vertex,
    (neighbors t x).Nodup ∧ x ∉ neighbors t x ∧
    ∀ y ∈ neighbors t x, x ∈ neighbors t y := by decide +kernel

def graph (t : Bool) : SimpleGraph Vertex where
  Adj x y := y ∈ neighbors t x
  symm := ⟨fun x y h => (neighbors_valid t x).2.2 y h⟩
  loopless := ⟨fun x => (neighbors_valid t x).2.1⟩

instance (t : Bool) : DecidableRel (graph t).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem neighborFinset_eq (t : Bool) (v : Vertex) :
    (graph t).neighborFinset v = (neighbors t v).toFinset := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  rfl

end ResistanceLifts
end

section
namespace ResistanceLifts

/-- The terminals met at either end of the long path containing `x`, and the
distance from its left end. A terminal has zero distance and both ends equal. -/
structure Ends where
  left : Vertex
  right : Vertex
  pos : ℕ

def ends (t : Bool) (x : Vertex) : Ends :=
  let b := x.1.val
  if b < 3 then ⟨x, x, 0⟩ else
    let s := (b-3)/12
    ⟨(base s, x.2), (base ((s+1)%3), xor x.2 (!(direct t s))), (b-3)%3 + 1⟩

def commonPath (x y : Vertex) : Bool :=
  3 ≤ x.1.val && 3 ≤ y.1.val && (x.1.val-3)/3 == (y.1.val-3)/3 && x.2 == y.2

/-- The terminal Schur complement is the Laplacian of the complete tripartite
K₂,₂,₂. Its inverse on zero-mean terminal loads, multiplied by 72. -/
def terminalGreen (x y : Vertex) : ℤ :=
  if x.1 != y.1 then -2 else if x.2 == y.2 then 13 else -5

/-- Green kernel multiplied by 1152. Linearly interpolate from each pair of
endpoints, then add the length-four Dirichlet kernel for a common path interior. -/
def green (t : Bool) (x y : Vertex) : ℤ :=
  let a := ends t x
  let b := ends t y
  let p : ℤ := a.pos
  let q : ℤ := b.pos
  (4-p)*((4-q)*terminalGreen a.left b.left + q*terminalGreen a.left b.right) +
    p*((4-q)*terminalGreen a.right b.left + q*terminalGreen a.right b.right) +
    (if commonPath x y then 288 * min p q * (4-max p q) else 0)

/-- Kirchhoff's equation with a source at `z` and one sixth of the return current
at each terminal, in the same integer scaling as `green`. -/
def columnHolds (t : Bool) (z x : Vertex) : Prop :=
  (neighbors t x).length * green t x z - ((neighbors t x).map fun y => green t y z).sum =
    (if x = z then 1152 else 0) - (if x.1.val < 3 then 192 else 0)

instance (t : Bool) (z x : Vertex) : Decidable (columnHolds t z x) :=
  inferInstanceAs (Decidable ((_ : ℤ) = _))

/-- Raw resistance numerator as the voltage drop of the difference of columns. -/
def numerator (t : Bool) (x y : Vertex) : ℤ :=
  (green t x x - green t x y) - (green t y x - green t y y)

end ResistanceLifts
end

section
open scoped Matrix

namespace ResistanceLifts

/-- Any solution to the unit current equations gives the same terminal drop. -/
theorem resistance_of_potential {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (hab : G.Reachable a b) {u : V → ℝ}
    (hu : UnitPotential G a b u) : resistance G a b = u a - u b := by
  classical
  have ex : ∃ v, UnitPotential G a b v := ⟨u, hu⟩
  rw [resistance, dite_eq_left ex]
  have he : G.lapMatrix ℝ *ᵥ ex.choose = G.lapMatrix ℝ *ᵥ u := ex.choose_spec.trans hu.symm
  have hz : G.lapMatrix ℝ *ᵥ (ex.choose - u) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have hv := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hz) a b hab
  simp only [Pi.sub_apply] at hv
  linarith

theorem degree_eq_length (t : Bool) (v : Vertex) :
    (graph t).degree v = (neighbors t v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq,
    List.toFinset_card_of_nodup (neighbors_valid t v).1]

theorem column_real {t : Bool} {z : Vertex} (h : ∀ x, columnHolds t z x) (x : Vertex) :
    ((graph t).lapMatrix ℝ *ᵥ (fun v => (green t v z : ℝ))) x =
    (if x = z then (1152 : ℝ) else 0) - (if x.1.val < 3 then 192 else 0) := by
  have hz := h x
  unfold columnHolds at hz
  rw [← degree_eq_length, ← List.sum_toFinset _ (neighbors_valid t x).1, ← neighborFinset_eq] at hz
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  split_ifs at hz ⊢ <;> exact_mod_cast hz

/-- The explicit scaled integer kernel certifies the true real effective resistance. -/
theorem resistance_from_columns {t : Bool} (cols : ∀ z x, columnHolds t z x)
    (hc : (graph t).Connected) (a b : Vertex) :
    resistance (graph t) a b = (numerator t a b : ℝ) / 1152 := by
  let col (z : Vertex) := fun x => (green t x z : ℝ)
  let u : Vertex → ℝ := (1152 : ℝ)⁻¹ • (col a - col b)
  have hu : UnitPotential (graph t) a b u := by
    unfold UnitPotential
    rw [show (fun i j => Classical.propDecidable ((graph t).Adj i j)) =
      (inferInstance : DecidableRel (graph t).Adj) from Subsingleton.elim _ _]
    rw [show u = (1152 : ℝ)⁻¹ • (col a - col b) from rfl, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, col]
    rw [column_real (cols a), column_real (cols b)]
    split_ifs <;> norm_num
  rw [resistance_of_potential (hc a b) hu]
  simp only [u, col, numerator, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub]
  ring

end ResistanceLifts
end

section
namespace ResistanceSwitch
open Finset Matrix ResistanceLifts

/-- Two terminals have identical connections to the interior. The flag controls their wire. -/
structure Network (I : Type) where
  wire : Bool
  port : I→Bool
  link : I→I→Bool
  symmetric : ∀ i j,link i j=link j i
  noLoops : ∀ i,link i i=false
abbrev Vertex (I : Type) := Bool ⊕ I

variable {I : Type} [Fintype I] [DecidableEq I]
def joined (N : Network I) : Vertex I→Vertex I→Bool
  | .inl s,.inl t => (s != t) && N.wire
  | .inl _,.inr j => N.port j
  | .inr i,.inl _ => N.port i
  | .inr i,.inr j => N.link i j
def Network.graph (N : Network I) : SimpleGraph (Vertex I) where
  Adj x y := joined N x y=true
  symm := ⟨by rintro (s|i) (t|j) h <;> simp_all [joined,bne_comm,N.symmetric]⟩
  loopless := ⟨by rintro (s|i) <;> simp [joined,N.noLoops]⟩
instance (N : Network I) : DecidableRel (N.graph).Adj := fun _ _=>inferInstanceAs (Decidable (_=true))

def bit (p : Bool) : ℝ := if p then 1 else 0
def dirac {A : Type} [DecidableEq A] (x z : A) : ℝ := if x=z then 1 else 0
def d (N : Network I) := ∑i,bit (N.port i)
def row (N : Network I) (v : Vertex I→ℝ) (x : Vertex I) :=
  ∑y,bit (joined N x y)*(v x-v y)
def innerRow (N : Network I) (v : I→ℝ) (i : I) :=
  ∑j,bit (N.link i j)*(v i-v j)

theorem lap_row (N : Network I) (v : Vertex I→ℝ) (x : Vertex I) :
    (N.graph.lapMatrix ℝ *ᵥ v) x=row N v x := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have e : N.graph.neighborFinset x=univ.filter (fun y=>joined N x y=true) := by
    ext y;rw [SimpleGraph.mem_neighborFinset,mem_filter];simp only [mem_univ,true_and];rfl
  rw [e,sum_filter];unfold row;apply sum_congr rfl;intro y _
  cases h : joined N x y <;> simp [bit,h]

theorem row_terminal (N : Network I) (v : Vertex I→ℝ) (s : Bool) :
    row N v (.inl s)=bit N.wire*(v (.inl s)-v (.inl (!s)))+
      ∑i,bit (N.port i)*(v (.inl s)-v (.inr i)) := by
  unfold row
  rw [Fintype.sum_sum_type]
  apply congrArg₂ HAdd.hAdd _ rfl
  cases s <;> simp [joined,Fintype.sum_bool,bit]

theorem row_interior (N : Network I) (v : Vertex I→ℝ) (i : I) :
    row N v (.inr i)=bit (N.port i)*(2*v (.inr i)-v (.inl false)-v (.inl true))+
      innerRow N (fun j=>v (.inr j)) i := by
  unfold row innerRow
  rw [Fintype.sum_sum_type];simp only [Fintype.sum_bool,joined];ring

/-- A grounded Green matrix, with the false terminal fixed at zero. -/
def green (K : I→I→ℝ) (r : ℝ) : Vertex I→Vertex I→ℝ
  | .inl s,.inl t => bit s*bit t*r
  | .inl s,.inr _ => bit s*(r/2)
  | .inr _,.inl t => bit t*(r/2)
  | .inr i,.inr j => K i j+r/4

structure Grounded (N : Network I) (K : I→I→ℝ) (r : ℝ) : Prop where
  inverse : ∀ i z,2*bit (N.port i)*K i z+innerRow N (fun j=>K j z) i=dirac i z
  column : ∀z,∑i,bit (N.port i)*K i z=1/2
  schur : (bit N.wire+d N/2)*r=1

theorem green_row {N : Network I} {K : I→I→ℝ} {r : ℝ} (valid : Grounded N K r) (x z : Vertex I) :
    row N (fun y=>green K r y z) x=dirac x z-dirac x (.inl false) := by
  have base:=valid.schur
  rcases x with s|i
  · rw [row_terminal];rcases z with t|j
    · cases s <;> cases t <;> simp only [green,bit,Bool.not_true,Bool.not_false,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_self,mul_zero,sum_const_zero,add_zero,sub_zero]
      all_goals try simp only [Sum.inl.injEq,Bool.true_eq_false,Bool.false_eq_true,ite_false]
      all_goals first | rfl | (simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul];unfold d bit at base;linarith)
    · have col:=valid.column j
      cases s <;> simp only [green,bit,Bool.not_true,Bool.not_false,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_self,mul_zero,sum_const_zero,add_zero,sub_zero]
      all_goals try simp only [Sum.inl.injEq,Bool.true_eq_false,Bool.false_eq_true,ite_false]
      all_goals simp only [bit] at base col;unfold d bit at base
      all_goals simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul] <;> linarith
  · rw [row_interior];rcases z with t|j
    · cases t <;> simp [green,innerRow,bit,dirac] <;> first | (ring <;> simp) | tauto
    · have eq:=valid.inverse i j
      simp only [green,bit,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_zero]
      simp only [Sum.inr.injEq] 
      unfold dirac bit at eq
      unfold innerRow at eq ⊢
      simp_rw [add_sub_add_right_eq_sub]
      convert eq using 1 <;> ring

theorem true_reading {N : Network I} {K : I→I→ℝ} {r : ℝ} (valid : Grounded N K r)
    (connected : N.graph.Connected) (x y : Vertex I) :
    resistance N.graph x y=green K r x x-green K r x y-(green K r y x-green K r y y) := by
  let a:=fun p=>green K r p x
  let b:=fun p=>green K r p y
  apply resistance_of_potential (connected x y) (u:=a-b)
  unfold UnitPotential
  rw [show (fun i j=>Classical.propDecidable ((N.graph).Adj i j))=(inferInstance : DecidableRel (N.graph).Adj) from Subsingleton.elim _ _,Matrix.mulVec_sub]
  ext p
  simp only [Pi.sub_apply,lap_row]
  rw [show row N a p=_ from green_row valid p x,show row N b p=_ from green_row valid p y]
  unfold dirac;ring
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open Finset ResistanceLifts
abbrev Core := Fin 10
abbrev Interior (k : ℕ) := Core ⊕ (Fin k × Bool)

def center (i : Core) := i.val % 5  ==  0
def portC (h : Bool) (i : Core) := !h || !center i
def edgeC (h : Bool) (i j : Core) := i != j && (if h then i.val/5 == j.val/5 && (center i || center j) else i.val/2 == j.val/2)
def kernelC (h : Bool) (i j : Core) : ℤ :=
  if i=j then 9 else if edgeC h i j then 3 else if h && i.val/5 == j.val/5 then 1 else 0
def ind (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem ind_false : ind false=0 := rfl

theorem core_symm : ∀h i j,edgeC h i j=edgeC h j i := by decide +kernel
theorem core_noloops : ∀h i,edgeC h i i=false := by decide +kernel
theorem core_kernel : ∀ h i z,
    2*ind (portC h i)*kernelC h i z+
      ∑j,ind (edgeC h i j)*(kernelC h i z-kernelC h j z)=(if i=z then 24 else 0) := by decide +kernel
theorem core_columns : ∀h z,∑i,ind (portC h i)*kernelC h i z=12 := by decide +kernel
theorem core_ports : ∀h,∑i,ind (portC h i)=if h then 8 else 10 := by decide +kernel
theorem core_connection : ∀h i,portC h i=true ∨ ∃j,edgeC h i j=true ∧ portC h j=true := by decide +kernel

def port (h : Bool) : Interior k→Bool
  | .inl i => portC h i
  | .inr _ => true
def link (h : Bool) : Interior k→Interior k→Bool
  | .inl i,.inl j => edgeC h i j
  | .inr i,.inr j => (i.1 == j.1) && (i.2 != j.2)
  | _,_ => false
def network (h : Bool) (k : ℕ) : Network (Interior k) where
  wire := h
  port := port h
  link := link h
  symmetric := by rintro (i|i) (j|j) <;> simp [link,core_symm,Bool.beq_comm,bne_comm]
  noLoops := by rintro (i|i) <;> simp [link,core_noloops]

def kernelInt (h : Bool) : Interior k→Interior k→ℤ
  | .inl i,.inl j => kernelC h i j
  | .inr i,.inr j => if i.1=j.1 then if i.2=j.2 then 9 else 3 else 0
  | _,_ => 0

def kernel (h : Bool) (k : ℕ) (i j : Interior k) := (kernelInt h i j:ℝ)/24

theorem kernel_integer (h : Bool) {k : ℕ} (i z : Interior k) :
    2*ind (port h i)*kernelInt h i z+
      ∑j,ind (link h i j)*(kernelInt h i z-kernelInt h j z)=(if i=z then 24 else 0) := by
  rw [Fintype.sum_sum_type]
  rcases i with i|⟨i,b⟩ <;> rcases z with z|⟨z,c⟩
  · simpa only [port,link,kernelInt,ind_false,mul_zero,zero_mul,sum_const_zero,add_zero,Sum.inl.injEq] using core_kernel h i z
  · simp [port,link,kernelInt,ind]
  · simp [port,link,kernelInt,ind]
  · have eq (j : Fin k) :
        (∑ e : Bool,ind (link h (.inr (i,b)) (.inr (j,e)))*(kernelInt h (.inr (i,b)) (.inr (z,c))-kernelInt h (.inr (j,e)) (.inr (z,c))))=
        if j=i then kernelInt h (.inr (i,b)) (.inr (z,c))-kernelInt h (.inr (i,!b)) (.inr (z,c)) else 0 := by
      by_cases ji : j=i
      · subst j;cases b <;> simp [ind,link,Fintype.sum_bool]
      · simp [ind,link,ji,Ne.symm ji,Fintype.sum_bool]
    rw [Fintype.sum_prod_type];simp_rw [eq]
    by_cases e:i=z
    · subst z;cases b <;> cases c <;> norm_num [ind,port,link,kernelInt]
    · simp [ind,port,link,kernelInt,e]

theorem column_integer (h : Bool) {k : ℕ} (z : Interior k) : ∑i,ind (port h i)*kernelInt h i z=12 := by
  rw [Fintype.sum_sum_type];rcases z with z|⟨z,c⟩
  · simpa [port,kernelInt] using core_columns h z
  · have eq (j : Fin k) : (∑ b : Bool,ind (port h (.inr (j,b)))*kernelInt h (.inr (j,b)) (.inr (z,c)))=if j=z then 12 else 0 := by
      by_cases h:j=z <;> cases c <;> simp [ind,port,kernelInt,h,Fintype.sum_bool]
    rw [Fintype.sum_prod_type];simp_rw [eq];simp [kernelInt]

theorem bit_cast (b : Bool) : (ind b:ℝ)=bit b := by cases b <;> norm_num [bit,ind]

theorem port_count (h : Bool) (k : ℕ) : d (network h k)=(if h then 8 else 10)+2*(k:ℝ) := by
  have cast := congrArg (fun x:ℤ=>(x:ℝ)) (core_ports h)
  unfold d
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [network,port,Fintype.sum_bool]
  push_cast at cast
  simp_rw [bit_cast] at cast
  rw [cast];cases h <;> simp [bit] <;> ring

theorem grounded (h : Bool) (k : ℕ) : Grounded (network h k) (kernel h k) (1/(k+5:ℝ)) := by
  constructor
  · intro i z
    have eq:=congrArg (fun x:ℤ=>(x:ℝ)) (kernel_integer h i z)
    push_cast at eq
    simp_rw [bit_cast] at eq
    unfold innerRow kernel dirac
    change 2*bit (port h i)*((kernelInt h i z:ℝ)/24)+
      ∑j,bit (link h i j)*((kernelInt h i z:ℝ)/24-(kernelInt h j z:ℝ)/24)=_
    simp_rw [←sub_div,←mul_div_assoc,←sum_div]
    rw [←add_div,eq];split_ifs <;> norm_num
  · intro z
    have eq:=congrArg (fun x:ℤ=>(x:ℝ)) (column_integer h z)
    push_cast at eq;simp_rw [bit_cast] at eq
    unfold kernel;change (∑ i,bit (port h i)*((kernelInt h i z:ℝ)/24))=_
    simp only [←mul_div_assoc,←sum_div,eq];norm_num
  · rw [port_count];cases h <;> simp [network,bit] <;> field_simp <;> ring

theorem graph_connected (h : Bool) (k : ℕ) : (network h k).graph.Connected := by
  let G:=(network h k).graph
  let t : Vertex (Interior k):=.inl false
  have inT (j : Interior k) (hp : port h j=true) : G.Reachable (.inr j) t :=
    (show G.Adj (.inr j) t from hp).reachable
  have reach (x : Vertex (Interior k)) : G.Reachable x t := by
    rcases x with b|i
    · cases b
      · exact .refl _
      · have pp : portC h 1=true := by cases h <;> decide
        have q : G.Adj (.inl true) (.inr (.inl 1)):=pp
        exact q.reachable.trans (inT (.inl 1) pp)
    · rcases i with i|i
      · rcases core_connection h i with p|⟨j,hij,hp⟩
        · exact inT (.inl i) p
        · exact (show G.Adj (.inr (.inl i)) (.inr (.inl j)) from hij).reachable.trans (inT (.inl j) hp)
      · exact inT (.inr i) rfl
  exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

theorem exact (h : Bool) (k : ℕ) (x y : Vertex (Interior k)) :
    resistance (network h k).graph x y=green (kernel h k) (1/(k+5:ℝ)) x x-green (kernel h k) (1/(k+5:ℝ)) x y-
    (green (kernel h k) (1/(k+5:ℝ)) y x-green (kernel h k) (1/(k+5:ℝ)) y y) :=
  true_reading (grounded h k) (graph_connected h k) x y
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open ResistanceLifts Finset

def coreIndex (i : Core) : Fin 5 := ⟨i.val/2,by have:=i.isLt;omega⟩
def coreSide (i : Core) := i.val%2 == 1
def packCore (p : Fin 5 × Bool) : Core := ⟨2*p.1.val+(if p.2 then 1 else 0),by
  have:=p.1.isLt;split_ifs <;> omega⟩
def coreEquiv : Core ≃ Fin 5 × Bool where
  toFun := fun i=>(coreIndex i,coreSide i)
  invFun := packCore
  left_inv := by decide +kernel
  right_inv := by decide +kernel

abbrev Slot (k : ℕ) := Fin 5 ⊕ Fin k
def slot {k : ℕ} : Interior k→Slot k
  | .inl i=>.inl (coreIndex i)
  | .inr p=>.inr p.1
def side {k : ℕ} : Interior k→Bool
  | .inl i=>coreSide i
  | .inr p=>p.2
def pairEquiv (k : ℕ) : Interior k ≃ Slot k × Bool where
  toFun := fun i=>(slot i,side i)
  invFun := fun p=>match p.1 with | .inl i=>.inl (packCore (i,p.2)) | .inr i=>.inr (i,p.2)
  left_inv := by
    rintro (i|⟨i,b⟩)
    · exact congrArg Sum.inl (coreEquiv.left_inv i)
    · rfl
  right_inv := by
    rintro ⟨i|i,b⟩
    · have h:=coreEquiv.right_inv (i,b)
      exact congrArg (fun p : Fin 5 × Bool=>(Sum.inl p.1,p.2)) h
    · rfl

theorem diagK (h : Bool) {k : ℕ} (i : Interior k) : kernel h k i i=3/8 := by
  rcases i with i|i <;> norm_num [kernel,kernelInt,kernelC]
theorem matchEntry : ∀i j : Core,kernelC false i j=if i=j then 9 else if coreIndex i=coreIndex j then 3 else 0 := by decide +kernel

theorem baseK {k : ℕ} (i j : Interior k) :
    kernel false k i j=if i=j then 3/8 else if slot i=slot j then 1/8 else 0 := by
  rcases i with i|⟨i,b⟩ <;> rcases j with j|⟨j,c⟩ <;>
    simp [kernel,kernelInt,slot,matchEntry,Prod.mk.injEq] <;> split_ifs <;> norm_num <;> tauto

def special {k : ℕ} : Vertex (Interior k)→Prop
  | .inr (.inl _) => True
  | _=>False

theorem entry_agrees {k : ℕ} (i j : Interior k) (outside : ¬(special (.inr i) ∧ special (.inr j))) :
    kernel true k i j=kernel false k i j := by
  rcases i with i|i <;> rcases j with j|j <;> simp_all [kernel,kernelInt,special]

def reading {k : ℕ} (x y : Vertex (Interior k)) : ℝ :=
  if x=y then 0 else match x,y with
    | .inl _,.inl _=>1/(k+5:ℝ)
    | .inr i,.inr j=>if slot i=slot j then 1/2 else 3/4
    | _,_=>3/8+1/(4*(k+5:ℝ))

theorem base_reading {k : ℕ} (x y : Vertex (Interior k)) : resistance (network false k).graph x y=reading x y := by
  rw [exact]
  rcases x with b|i <;> rcases y with c|j
  · cases b <;> cases c <;> simp [green,bit,reading] <;> ring
  · cases b <;> simp [green,reading,bit,diagK] <;> ring
  · cases c <;> simp [green,reading,bit,diagK] <;> ring
  · by_cases eq:i=j
    · subst j;simp [green,reading]
    · by_cases s:slot i=slot j <;> simp [green,reading,baseK,eq,Ne.symm eq,s,eq_comm (a:=slot j) (b:=slot i)] <;> ring

theorem switch_agrees {k : ℕ} (x y : Vertex (Interior k))
    (safe : x=y ∨ ¬(special x ∧ special y)) :
    resistance (network true k).graph x y=resistance (network false k).graph x y := by
  rw [exact,exact]
  rcases safe with rfl|out
  · ring
  · rcases x with b|i <;> rcases y with c|j <;> simp only [green,diagK]
    rw [entry_agrees i j out,entry_agrees j i (fun bad=>out ⟨bad.2,bad.1⟩)]

theorem terminals (h : Bool) (k : ℕ) :
    (network h k).graph.Adj (.inl false) (.inl true) ↔ h=true := by
  change ((false != true) && h)=true ↔ _;simp
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open ResistanceLifts Finset Matrix
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem lap_all (G : SimpleGraph V) [DecidableRel G.Adj] (u : V→ℝ) (x : V) :
    (G.lapMatrix ℝ *ᵥ u) x=∑ y,if G.Adj x y then u x-u y else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply',←sum_filter]
  congr 1;ext y;rw [SimpleGraph.mem_neighborFinset,mem_filter];simp

theorem potential_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {a b : V} {u : V→ℝ}
    (hu : UnitPotential G a b u) : UnitPotential H (e a) (e b) (u ∘ e.symm) := by
  classical
  unfold UnitPotential at hu ⊢
  ext y
  obtain ⟨x,rfl⟩:=e.surjective y
  have h:=congrFun hu x
  rw [lap_all] at h ⊢
  rw [←e.toEquiv.sum_comp (fun y=>if H.Adj (e x) y then (u ∘ e.symm) (e x)-(u ∘ e.symm) y else 0)]
  simpa [Function.comp_def,e.map_rel_iff] using h

theorem resistance_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : G.Connected) (a b : V) :
    resistance H (e a) (e b)=resistance G a b := by
  classical
  by_cases ex : ∃u,UnitPotential G a b u
  · obtain ⟨u,hu⟩:=ex
    rw [resistance_of_potential ((e.connected_iff.mp h) _ _) (potential_iso e hu),
      resistance_of_potential (h _ _) hu];simp
  · have eh : ¬∃v,UnitPotential H (e a) (e b) v := by
      rintro ⟨v,hv⟩
      apply ex
      exact ⟨_,by simpa using potential_iso e.symm hv⟩
    simp [resistance,ex,eh]

def relabel (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W := G.comap e.symm

def labelIso (G : SimpleGraph V) (e : V ≃ W) : G ≃g relabel G e where
  toEquiv := e
  map_rel_iff' := by simp [relabel]
end ResistanceSwitch
end

section
namespace ResistanceQuery
/-- A deterministic adaptive exact-real oracle decision tree with the given query budget. -/
inductive Strategy (Q : Type) : ℕ→Type
  | done (answer : Bool) : Strategy Q 0
  | ask {q : ℕ} (query : Q) (next : ℝ→Strategy Q q) : Strategy Q (q+1)

def eval {Q : Type} {q : ℕ} (A : Strategy Q q) (oracle : Q→ℝ) : Bool :=
  match A with
  | .done b => b
  | .ask x next => eval (next (oracle x)) oracle

def batch {Q : Type} : (qs : List Q)→(List (Q×ℝ)→Bool)→Strategy Q qs.length
  | [], out => .done (out [])
  | x::xs,out => .ask x (fun r=>batch xs (fun l=>out ((x,r)::l)))

theorem eval_batch {Q : Type} (qs : List Q) (oracle : Q→ℝ) (out : List (Q×ℝ)→Bool) :
    eval (batch qs out) oracle=out (qs.map (fun x=>(x,oracle x))) := by
  induction qs generalizing out with
  | nil => rfl
  | cons x xs ih => exact ih (fun l=>out ((x,oracle x)::l))
end ResistanceQuery
end

section
namespace ResistanceQuery
abbrev Label (m : ℕ) := Bool ⊕ (Fin m × Bool)
abbrev Request (m : ℕ) := Label m × Label m

def ticket {m : ℕ} (x : Request m) : Option (Fin m × Fin m) :=
  match x with
  | (.inr (i,false),.inr (j,true)) => some (i,j)
  | (.inr (j,true),.inr (i,false)) => some (i,j)
  | _ => none

def miss {m : ℕ} (x : Request m) : ℝ :=
  if x.1=x.2 then 0 else match x with
    | (.inl _,.inl _) => 1/(m:ℝ)
    | (.inr _,.inr _) => 3/4
    | _ => 3/8+1/(4*(m:ℝ))

def base {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Request m) : ℝ :=
  match ticket x with
  | none => miss x
  | some (i,j) => if σ i=j then 1/2 else miss x

def edgeIndex {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Label m) : Option (Fin m) :=
  match x with
  | .inl _ => none
  | .inr (i,false) => some i
  | .inr (j,true) => some (σ.symm j)

def marked {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (x : Label m) : Prop :=
  ∃i∈S,edgeIndex σ x=some i

def Agreement {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (sw : Request m→ℝ) : Prop :=
  ∀x, x.1=x.2 ∨ ¬(marked σ S x.1 ∧ marked σ S x.2) → sw x=base σ x

def discoveries {m : ℕ} (σ : Equiv.Perm (Fin m)) {q : ℕ} (A : Strategy (Request m) q) (seen : Finset (Fin m)) : Finset (Fin m) :=
  match A with
  | .done _ => seen
  | .ask x next => match ticket x with
    | none => discoveries σ (next (miss x)) seen
    | some (i,j) => if σ i=j then discoveries σ (next (1/2)) (insert i seen) else discoveries σ (next (miss x)) seen

def history {Q : Type} {q : ℕ} (A : Strategy Q q) (oracle : Q→ℝ) : List Q :=
  match A with
  | .done _ => []
  | .ask x next => x::history (next (oracle x)) oracle

theorem history_length {Q : Type} {q : ℕ} (A : Strategy Q q) (f : Q→ℝ) : (history A f).length=q := by
  induction A with
  | done=>rfl
  | ask x next ih=>simp [history,ih]

theorem eval_eq_of_history {Q : Type} {q : ℕ} (A : Strategy Q q) (f g : Q→ℝ)
    (h : ∀x∈history A f,g x=f x) : eval A g=eval A f := by
  induction A with
  | done=>rfl
  | ask x next ih=>
    simp only [eval,h x (List.mem_cons_self ..)]
    apply ih;intro y hy;exact h _ (List.mem_cons_of_mem _ hy)

end ResistanceQuery
end

section
namespace ResistanceSwitch
open ResistanceQuery Finset
open ResistanceLifts (resistance)

def permSide {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m × Bool) where
  toFun := fun ⟨i,b⟩=>(if b then σ i else i,b)
  invFun := fun ⟨i,b⟩=>(if b then σ.symm i else i,b)
  left_inv := by rintro ⟨i,b⟩;cases b <;> simp
  right_inv := by rintro ⟨i,b⟩;cases b <;> simp

def labels {k m : ℕ} (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) : Vertex (Interior k)≃Label m :=
  Equiv.sumCongr (Equiv.refl _) (((pairEquiv k).trans (e.prodCongr (Equiv.refl _))).trans (permSide σ))

def attach {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (b : Bool) : Label m := .inr (if b then σ i else i,b)
theorem mapped_interior {k m : ℕ} (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) (i : Interior k) :
    labels e σ (.inr i)=attach σ (e (slot i)) (side i) := rfl

theorem attach_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) (b c : Bool) :
    attach σ i b=attach σ j c ↔ i=j ∧ b=c := by cases b <;> cases c <;> simp [attach]

theorem attach_read {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) (b c : Bool) :
    base σ (attach σ i b,attach σ j c)=if i=j ∧ b=c then 0 else if i=j then 1/2 else 3/4 := by
  cases b <;> cases c <;> by_cases e:i=j <;> simp [base,ticket,miss,attach,e,Ne.symm,eq_comm (a:=j) (b:=i)] <;> tauto

theorem base_transport {k m : ℕ} (hm : k+5=m) (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) (x y : Vertex (Interior k)) :
    base σ (labels e σ x,labels e σ y)=reading x y := by
  subst m
  rcases x with b|i <;> rcases y with c|j
  · change base σ (.inl b,.inl c)=_;cases b <;> cases c <;> simp [base,ticket,miss,reading]
  · rw [mapped_interior];change base σ (.inl b,attach σ _ _)=_
    cases hb:side j <;> simp [base,ticket,miss,attach,reading]
  · rw [mapped_interior];change base σ (attach σ _ _,.inl c)=_
    cases hb:side i <;> simp [base,ticket,miss,attach,reading]
  · rw [mapped_interior,mapped_interior,attach_read]
    have id : slot i=slot j ∧ side i=side j ↔ i=j := by
      constructor
      · rintro ⟨h,s⟩;exact (pairEquiv k).injective (Prod.ext h s)
      · rintro rfl;exact ⟨rfl,rfl⟩
    simp [reading,e.injective.eq_iff,id]

theorem mark_attach {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (i : Fin m) (b : Bool) :
    marked σ S (attach σ i b) ↔ i∈S := by cases b <;> simp [marked,edgeIndex,attach]

def markLabels {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) : Slot (m-5)≃Fin m :=
  let l:=Finset.equivFinOfCardEq hs
  let r:=Finset.equivFinOfCardEq (s:=Sᶜ) (show (Sᶜ).card=m-5 by simp [card_compl,hs])
  let c : (Sᶜ:Finset (Fin m))≃{i : Fin m // i∉S} := Equiv.subtypeEquivRight (fun i=>by simp)
  ((l.symm).sumCongr (r.symm.trans c)).trans (Equiv.sumCompl (fun i=>i∈S))

theorem markLabels_left {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) (i : Fin 5) :
    markLabels S hs (.inl i)∈S := ((Finset.equivFinOfCardEq hs).symm i).property

theorem markLabels_right {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) (i : Fin (m-5)) :
    markLabels S hs (.inr i)∉S := by
  have hc : Sᶜ.card=m-5 := by simp [card_compl,hs]
  exact Finset.mem_compl.mp ((Finset.equivFinOfCardEq hc).symm i).property

theorem corresponds {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5)
    (x : Vertex (Interior (m-5))) : marked σ S (labels (markLabels S hs) σ x) ↔ special x := by
  rcases x with b|i
  · change marked σ S (.inl b) ↔ False;simp [marked,edgeIndex]
  · rw [mapped_interior,mark_attach];rcases i with i|i
    · exact iff_true_intro (markLabels_left S hs _)
    · exact iff_false_intro (markLabels_right S hs _)

def witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) : SimpleGraph (Label m) :=
  relabel (network h (m-5)).graph (labels (markLabels S hs) σ)

theorem witness_connected {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    (witness σ S hs h).Connected := (labelIso _ _).connected_iff.mp (graph_connected h _)

theorem witness_adj {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    (witness σ S hs h).Adj (.inl false) (.inl true) ↔ h=true := terminals h _

def readingOracle {m : ℕ} (G : SimpleGraph (Label m)) (x : Request m) := resistance G x.1 x.2

theorem base_witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) :
    readingOracle (witness σ S hs false)=base σ := by
  let e:=labels (markLabels S hs) σ
  have hm : m-5+5=m := Nat.sub_add_cancel (by have := S.card_le_univ;simpa [hs] using this)
  funext ⟨x,y⟩
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  exact (resistance_iso (labelIso (network false (m-5)).graph e) (graph_connected false _) x y).trans
    ((base_reading x y).trans (base_transport hm _ _ x y).symm)

theorem switch_witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) :
    Agreement σ S (readingOracle (witness σ S hs true)) := by
  let e:=labels (markLabels S hs) σ
  intro ⟨x,y⟩ safe
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  rw [←base_witness σ S hs]
  change resistance _ (e x) (e y)=resistance _ (e x) (e y)
  rw [show resistance (witness σ S hs true) (e x) (e y)=_ from resistance_iso (labelIso _ e) (graph_connected true _) x y,
      show resistance (witness σ S hs false) (e x) (e y)=_ from resistance_iso (labelIso _ e) (graph_connected false _) x y]
  apply switch_agrees
  rcases safe with same|black
  · exact Or.inl (e.injective same)
  · exact Or.inr (fun q=>black ⟨(corresponds σ S hs x).mpr q.1,(corresponds σ S hs y).mpr q.2⟩)
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open Finset
def count (b : Bool) : ℕ := if b then 1 else 0
theorem count_core_port : ∀h,∑i,count (portC h i)=if h then 8 else 10 := by decide +kernel
theorem count_core_edges : ∀h,∑i,∑j,count (edgeC h i j)=if h then 16 else 10 := by decide +kernel

theorem count_ports (h : Bool) (k : ℕ) : (∑i : Interior k,count (port h i))=(if h then 8 else 10)+2*k := by
  rw [Fintype.sum_sum_type];change (∑ i,count (portC h i))+(∑ _ : Fin k×Bool,count true)=_
  rw [count_core_port];simp [count,Nat.mul_comm]

theorem count_links (h : Bool) (k : ℕ) : (∑i : Interior k,∑j,count (link h i j))=(if h then 16 else 10)+2*k := by
  have core (i : Core) : (∑ j : Interior k,count (link h (.inl i) j))=∑j,count (edgeC h i j) := by
    rw [Fintype.sum_sum_type]
    change (∑ j,count (edgeC h i j))+(∑ _ : Fin k×Bool,(0:ℕ))=_
    simp
  have outer (i : Fin k) (b : Bool) : (∑j : Interior k,count (link h (.inr (i,b)) j))=1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    change (∑ _ : Core,(0:ℕ))+(∑j: Fin k,∑c : Bool,count ((i == j) && (b != c)))=1
    have eq (j : Fin k) : (∑c : Bool,count ((i == j) && (b != c)))=if j=i then 1 else 0 := by
      cases b <;> by_cases e:j=i <;> simp [Fintype.sum_bool,count,e,Ne.symm]
    simp_rw [eq];simp

  rw [Fintype.sum_sum_type];simp_rw [core];rw [count_core_edges,Fintype.sum_prod_type];simp [outer,Nat.mul_comm]

theorem edge_count (h : Bool) (k : ℕ) : (network h k).graph.edgeFinset.card=5*(k+5) := by
  let N:=network h k
  let G:=N.graph
  have row (x : Vertex (Interior k)) : G.degree x=∑ y,count (joined N x y) := by
    calc
      G.degree x=∑y,if G.Adj x y then 1 else 0 := by simpa only [Nat.cast_id] using G.degree_eq_sum_if_adj (R:=ℕ) x
      _=_ := by
        apply sum_congr rfl;intro y _
        by_cases e:joined N x y=true
        · have a:G.Adj x y:=e;simp [a,count,e]
        · have a:¬G.Adj x y:=e;simp [a,count,e]
  have term (b : Bool) : G.degree (.inl b)=count h+∑i : Interior k,count (port h i) := by
    rw [row,Fintype.sum_sum_type];apply congrArg₂ HAdd.hAdd _ rfl;rw [Fintype.sum_bool];cases b <;> cases h <;> rfl
  have inn (i : Interior k) : G.degree (.inr i)=2*count (port h i)+∑j,count (link h i j) := by
    rw [row,Fintype.sum_sum_type];simp [joined,N,network,Fintype.sum_bool,two_mul]
  have deg:=G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at deg;simp_rw [term,inn] at deg
  rw [Fintype.sum_bool,sum_add_distrib,←mul_sum,count_ports,count_links] at deg
  change G.edgeFinset.card=_
  cases h <;> simp [count] at deg <;> omega
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open Finset SimpleGraph
variable {I : Type} [Fintype I] [DecidableEq I]

def bags (p : I→I) : Option I→Finset (Vertex I)
  | none => {.inl false,.inl true}
  | some i => {.inl false,.inl true,.inr i,.inr (p i)}

theorem terminal_bag (p : I→I) (b : Bool) (t : Option I) : Sum.inl b∈bags p t := by
  cases b <;> cases t <;> simp [bags]

theorem parent_width (N : Network I) {p : I→I} (idem : ∀i,p (p i)=p i)
    (edges : ∀i j,N.link i j=true→p i=j ∨ p j=i) : WidthThree N.graph := by
  classical
  refine ⟨Option I,inferInstance,branches p,bags p,branch_tree idem,?_,?_,?_⟩
  · rintro (_|i)
    · simp [bags]
    · change (insert _ (insert _ (insert _ ({_}:Finset (Vertex I))))).card≤4
      grind [card_insert_le,card_singleton]
  · rintro (b|i) (c|j) a
    · exact ⟨none,terminal_bag ..,terminal_bag ..⟩
    · exact ⟨some j,terminal_bag ..,by simp [bags]⟩
    · exact ⟨some i,by simp [bags],terminal_bag ..⟩
    · rcases edges i j a with h|h
      · exact ⟨some i,by simp [bags],by simp [bags,h]⟩
      · exact ⟨some j,by simp [bags,h],by simp [bags]⟩
  · rintro (b|i)
    · have eq : {t|Sum.inl b∈bags p t}=Set.univ := Set.eq_univ_of_forall (terminal_bag _ _)
      rw [eq]
      exact (branches p).induceUnivIso.connected_iff.mpr (branch_tree idem).connected
    · let B:= {t|Sum.inr i∈bags p t}
      let root : B:=⟨some i,by simp [B,bags]⟩
      letI : Nonempty B:=⟨root⟩
      have path (z : B) : ((branches p).induce B).Reachable z root := by
        rcases z with ⟨_ | j,h⟩
        · simp [B,bags] at h
        · have m : i=j ∨ i=p j := by simpa [B,bags] using h
          rcases m with e|f
          · subst j;exact .refl _
          · by_cases e:i=j
            · subst j;exact .refl _
            · apply SimpleGraph.Adj.reachable
              change (branches p).Adj (some j) (some i)
              have ne : p j≠j := f ▸ e
              simpa [up,ne,←f,e] using branch_step p j
      exact ⟨fun z w=>(path z).trans (path w).symm⟩

def coreParent (h : Bool) (i : Core) : Core :=
  if h then ⟨(i.val/5)*5,by have:=i.isLt;omega⟩ else ⟨(i.val/2)*2,by have:=i.isLt;omega⟩
def parent (h : Bool) : Interior k→Interior k
  | .inl i=>.inl (coreParent h i)
  | .inr (i,_)=>.inr (i,false)
theorem center_idem : ∀h i,coreParent h (coreParent h i)=coreParent h i := by decide +kernel
theorem local_parent : ∀h i j,edgeC h i j=true→coreParent h i=j ∨ coreParent h j=i := by decide +kernel

theorem width_canonical (h : Bool) (k : ℕ) : WidthThree (network h k).graph := by
  apply parent_width _ (p:=parent h)
  · rintro (i|⟨i,b⟩) <;> simp [parent,center_idem]
  · rintro (i|⟨i,b⟩) (j|⟨j,c⟩) adj
    · simpa [parent] using local_parent h i j adj
    · cases adj
    · cases adj
    · change ((i == j) && (b != c))=true at adj
      cases b <;> cases c <;> simp_all [parent]

theorem width_iso {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : WidthThree G) : WidthThree H := by
  classical
  obtain ⟨T,ft,tree,B,ht,card,cover,vertex⟩:=h
  refine ⟨T,ft,tree,fun t=>(B t).map e.toEquiv.toEmbedding,ht,by simpa using card,?_,?_⟩
  · intro a b adj
    obtain ⟨a,rfl⟩:=e.surjective a;obtain ⟨b,rfl⟩:=e.surjective b
    obtain ⟨t,x,y⟩:=cover a b (e.map_rel_iff.mp adj)
    exact ⟨t,mem_map.mpr ⟨a,x,rfl⟩,mem_map.mpr ⟨b,y,rfl⟩⟩
  · intro x;obtain ⟨v,rfl⟩:=e.surjective x
    have same : {t | e v∈(B t).map e.toEquiv.toEmbedding}={t|v∈B t} := by
      ext t;change e v∈(B t).map e.toEquiv.toEmbedding ↔ _
      constructor
      · intro z;obtain ⟨u,hu,vu⟩:=mem_map.mp z;exact e.injective vu ▸ hu
      · intro h;exact mem_map.mpr ⟨v,h,rfl⟩
    rw [same];exact vertex v

theorem witness_width {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    WidthThree (witness σ S hs h) := width_iso (labelIso _ _) (width_canonical h _)

theorem witness_edge_count {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    Nat.card (witness σ S hs h).edgeSet=5*m := by
  let e:=labelIso (network h (m-5)).graph (labels (markLabels S hs) σ)
  change Nat.card (relabel _ _).edgeSet=_
  rw [←Nat.card_congr e.mapEdgeSet,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  rw [edge_count,Nat.sub_add_cancel (by have := S.card_le_univ;simpa [hs] using this)]
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open Finset SimpleGraph ResistanceLifts ResistanceQuery Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
def leafGraph (G : SimpleGraph V) (s : V) : SimpleGraph (Option V) where
  Adj
    | none,none => False
    | some i,none => i=s
    | none,some i => i=s
    | some i,some j => G.Adj i j
  symm := ⟨by rintro (_|i) (_|j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|i);exact id;exact G.loopless.irrefl i⟩

def oldEmbedding (G : SimpleGraph V) (s : V) : G ↪g leafGraph G s where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := Iff.rfl

theorem leaf_connected {G : SimpleGraph V} (h : G.Connected) (s : V) : (leafGraph G s).Connected := by
  have r (x : Option V) : (leafGraph G s).Reachable x (some s) := by
    cases x with
    | none=>exact (show (leafGraph G s).Adj none (some s) from rfl).reachable
    | some i=>exact (h i s).map (oldEmbedding G s).toHom
  exact ⟨fun i j=>(r i).trans (r j).symm⟩

def extend (u : V→ℝ) (s : V) (c : ℝ) : Option V→ℝ
  | none=>u s+c
  | some i=>u i

theorem extended_old (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (u : V→ℝ) (c : ℝ) (i : V) :
    letI : DecidableRel (leafGraph G s).Adj:=Classical.decRel _
    ((leafGraph G s).lapMatrix ℝ *ᵥ extend u s c) (some i)= (G.lapMatrix ℝ *ᵥ u) i - if i=s then c else 0 := by
  classical
  rw [lap_all,lap_all,Fintype.sum_option]
  by_cases e:i=s
  · subst i;simp [leafGraph,extend];ring_nf;congr 1
    apply sum_congr rfl;intro j _;by_cases a:G.Adj s j <;> simp [a]
  · simp [leafGraph,extend,e];apply sum_congr rfl;intro j _;by_cases a:G.Adj i j <;> simp [a]

theorem extended_leaf (G : SimpleGraph V) (s : V) (u : V→ℝ) (c : ℝ) :
    letI : DecidableRel (leafGraph G s).Adj:=Classical.decRel _
    ((leafGraph G s).lapMatrix ℝ *ᵥ extend u s c) none=c := by
  classical
  rw [lap_all,Fintype.sum_option]
  simp [leafGraph,extend]
  rw [sum_eq_single s]
  · simp
  · intro j _ ne;simp [ne]
  · simp

theorem potential_old {G : SimpleGraph V} {i j : V} {u : V→ℝ} (h : UnitPotential G i j u) (s : V) :
    UnitPotential (leafGraph G s) (some i) (some j) (extend u s 0) := by
  classical
  unfold UnitPotential at h ⊢
  ext x;cases x with
  | none=>rw [extended_leaf];simp
  | some x=>rw [extended_old];simpa using congrFun h x

theorem potential_leaf {G : SimpleGraph V} {s j : V} {u : V→ℝ} (h : UnitPotential G s j u) :
    UnitPotential (leafGraph G s) none (some j) (extend u s 1) := by
  classical
  unfold UnitPotential at h ⊢
  ext x;cases x with
  | none=>rw [extended_leaf];simp
  | some x=>rw [extended_old,congrFun h x];simp

theorem potential_swap {G : SimpleGraph V} {s j : V} {u : V→ℝ} (h : UnitPotential G s j u) : UnitPotential G j s (-u) := by
  classical
  unfold UnitPotential at h ⊢;rw [mulVec_neg,h];ext x;simp

theorem constant_potential (G : SimpleGraph V) (x : V) : UnitPotential G x x (fun _=>0) := by
  classical
  unfold UnitPotential;ext i;rw [lap_all];simp

theorem zero_read (G : SimpleGraph V) (i : V) : resistance G i i=0 := by
  simpa using resistance_of_potential (.refl i) (constant_potential G i)

def requestOld (s : V) : Option V × Option V→V×V
  | (some i,some j)=>(i,j)
  | (none,some i) | (some i,none)=>(s,i)
  | (none,none)=>(s,s)
def adaptedAnswer : Option V × Option V→ℝ→ℝ
  | (some _,some _),r=>r
  | (none,none),_=>0
  | _,r=>1+r

theorem pendant_reading {G : SimpleGraph V} (conn : G.Connected) (sol : ∀i j,∃u,UnitPotential G i j u)
    (s : V) (q : Option V×Option V) :
    resistance (leafGraph G s) q.1 q.2=adaptedAnswer q (resistance G (requestOld s q).1 (requestOld s q).2) := by
  have hc:=leaf_connected conn s
  rcases q with ⟨_|i,_|j⟩ <;> simp only [requestOld,adaptedAnswer]
  · exact zero_read _ _
  · obtain ⟨u,hu⟩:=sol s j
    rw [resistance_of_potential (hc _ _) (potential_leaf hu),resistance_of_potential (conn _ _) hu]
    simp [extend,adaptedAnswer,requestOld];ring
  · obtain ⟨u,hu⟩:=sol s i
    rw [resistance_of_potential (hc _ _) (potential_swap (potential_leaf hu)),resistance_of_potential (conn _ _) hu]
    simp [extend,adaptedAnswer,requestOld];ring
  · obtain ⟨u,hu⟩:=sol i j
    rw [resistance_of_potential (hc _ _) (potential_old hu s),resistance_of_potential (conn _ _) hu];rfl

/-- An adaptive algorithm on the odd-order graph makes at most one old query per round. -/
def removeLeaf (s : V) {q : ℕ} : Strategy (Option V×Option V) q→Strategy (V×V) q
  | .done b=>.done b
  | .ask x next=>.ask (requestOld s x) (fun z=>removeLeaf s (next (adaptedAnswer x z)))

theorem eval_removeLeaf (s : V) {q : ℕ} (A : Strategy (Option V×Option V) q) {G : SimpleGraph V} (conn : G.Connected)
    (sol : ∀i j,∃u,UnitPotential G i j u) :
    eval (removeLeaf s A) (fun ij=>resistance G ij.1 ij.2)=eval A (fun ij=>resistance (leafGraph G s) ij.1 ij.2) := by
  induction A with
  | done=>rfl
  | ask x next ih=>simp only [removeLeaf,eval];rw [pendant_reading conn sol s x];exact ih _
end ResistanceSwitch
end

section
namespace ResistanceSwitch
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem leaf_card (G : SimpleGraph V) (s : V) :
    Nat.card (leafGraph G s).edgeSet=Nat.card G.edgeSet+1 := by
  classical
  let H:=leafGraph G s
  have atOld (i : V) : H.degree (some i)=(if i=s then 1 else 0)+G.degree i := by
    have hd:=H.degree_eq_sum_if_adj (R:=ℕ) (some i)
    have ho:=G.degree_eq_sum_if_adj (R:=ℕ) i
    rw [Fintype.sum_option] at hd
    simpa only [H,leafGraph,Nat.cast_id,←ho] using hd
  have atNew : H.degree none=1 := by
    have hd:=H.degree_eq_sum_if_adj (R:=ℕ) none
    rw [Fintype.sum_option] at hd
    simpa [H,leafGraph] using hd
  have old:=G.sum_degrees_eq_twice_card_edges
  have all:=H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,atNew] at all
  simp_rw [atOld] at all
  rw [sum_add_distrib] at all
  simp only [sum_ite_eq',mem_univ,ite_true] at all
  change Nat.card H.edgeSet=_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←H.edgeFinset_card,←G.edgeFinset_card]
  omega

theorem leaf_tree {G : SimpleGraph V} (hg : G.IsTree) (s : V) : (leafGraph G s).IsTree := by
  rw [isTree_iff_connected_and_card] at hg ⊢
  refine ⟨leaf_connected hg.1 s,?_⟩
  rw [leaf_card,hg.2];simp [Nat.card_eq_fintype_card]

def padBags {T : Type} (B : T→Finset V) (s : V) : Option T→Finset (Option V)
  | none=>{none,some s}
  | some t=>(B t).map ⟨some,Option.some_injective _⟩

theorem leaf_width {G : SimpleGraph V} (h : WidthThree G) (s : V) : WidthThree (leafGraph G s) := by
  classical
  obtain ⟨T,ft,tree,B,ht,card,cover,vertex⟩:=h
  obtain ⟨root,hr⟩:∃t,s∈B t:= (vertex s).nonempty.elim (fun x=>⟨x.1,x.2⟩)
  let D:=padBags B s
  refine ⟨Option T,inferInstance,leafGraph tree root,D,leaf_tree ht _,?_,?_,?_⟩
  · rintro (_|t)
    · simp [D,padBags]
    · simpa [D,padBags] using card t
  · rintro (_|i) (_|j) a
    · exact a.elim
    · change j=s at a;subst j;exact ⟨none,by simp [D,padBags],by simp [D,padBags]⟩
    · change i=s at a;subst i;exact ⟨none,by simp [D,padBags],by simp [D,padBags]⟩
    · obtain ⟨t,f,g⟩:=cover i j a
      exact ⟨some t,mem_map.mpr ⟨i,f,rfl⟩,mem_map.mpr ⟨j,g,rfl⟩⟩
  · rintro (_|v)
    · let P:={t | none∈D t}
      let r : P:=⟨none,by simp [P,D,padBags]⟩
      letI : Nonempty P:=⟨r⟩
      have eq (a : P) : a=r := by
        rcases a with ⟨_ | j,hj⟩
        · rfl
        · simp [P,D,padBags] at hj
      exact ⟨fun x y=>by rw [eq x,eq y]⟩
    · let O:={t | v∈B t}
      let P:={t | some v∈D t}
      let emb : tree.induce O →g (leafGraph tree root).induce P := {
        toFun:=fun i=>⟨some i.1,mem_map.mpr ⟨v,i.2,rfl⟩⟩
        map_rel':=fun e=>e }
      obtain ⟨z⟩:= (vertex v).nonempty
      letI : Nonempty P:=⟨emb z⟩
      have path (a : P) : ((leafGraph tree root).induce P).Reachable a (emb z) := by
        rcases a with ⟨_ | j,hj⟩
        · have vs : v=s := by simpa [P,D,padBags] using hj
          have rt : root∈O := by change v∈B root;simpa [vs] using hr
          have edge : ((leafGraph tree root).induce P).Adj ⟨none,hj⟩ (emb ⟨root,rt⟩) := rfl
          exact edge.reachable.trans (((vertex v) ⟨root,rt⟩ z).map emb)
        · have bj : j∈O := by simpa [P,D,padBags,O] using hj
          exact ((vertex v) ⟨j,bj⟩ z).map emb
      exact ⟨fun x y=>(path x).trans (path y).symm⟩
end ResistanceSwitch
end

section
namespace ResistanceQuery
open Finset
variable {m : ℕ}
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def Coherent (U : Finset (Perm m)) (D : Finset (Fin m)) : Prop :=
  ∀σ∈U,∀τ∈U,∀i∈D,σ i=τ i

theorem coherent_card {U : Finset (Perm m)} {D : Finset (Fin m)} (H : Coherent U D) :
    U.card≤(m-D.card).factorial := by
  classical
  rcases U.eq_empty_or_nonempty with rfl|⟨τ,hτ⟩
  · simp
  let f (σ : Perm m):=σ.trans τ.symm
  have inj : Function.Injective f:=by intro σ ρ eq;apply Equiv.ext;intro i;apply τ.symm.injective;exact congrArg (fun a : Perm m=>a i) eq
  have inc : U.image f⊆permsOfFinset (univ\D) := by
    intro v hv;obtain ⟨σ,hσ,rfl⟩:=mem_image.mp hv
    apply mem_perms_of_finset_iff.mpr
    intro i ne;simp only [mem_sdiff,mem_univ,true_and];intro hi
    apply ne;change τ.symm (σ i)=i;rw [H σ hσ τ hτ i hi,τ.symm_apply_apply]
  have b:=card_le_card inc
  simpa [Finset.card_image_of_injective _ inj,card_perms_of_finset,card_sdiff_of_subset (subset_univ D)] using b

def tails {q : ℕ} (A : Strategy (Request m) q) (U : Finset (Perm m)) (D : Finset (Fin m)) (k : ℕ) :=
  U.filter fun σ=>D.card+k≤(discoveries σ A D).card

theorem tails_bound {q : ℕ} (A : Strategy (Request m) q) (U : Finset (Perm m)) (D : Finset (Fin m))
    (h : Coherent U D) (k : ℕ) (fit : D.card+k≤m) :
    (tails A U D k).card ≤ q.choose k*(m-D.card-k).factorial := by
  classical
  induction A generalizing U D k with
  | done b=>
    cases k with
    | zero=>simpa [tails,discoveries] using coherent_card h
    | succ k=>simp [tails,discoveries]
  | @ask q x next ih=>
    cases k with
    | zero=>
      exact (card_le_card (filter_subset ..)).trans (by simpa using coherent_card h)
    | succ k=>
      have old : q.choose (k+1)≤(q+1).choose (k+1):=by rw [Nat.choose_succ_succ];exact Nat.le_add_left ..
      have pass (v : ℝ) (eq : ∀σ∈U,discoveries σ (.ask x next) D=discoveries σ (next v) D) :
          (tails (.ask x next) U D (k+1)).card≤(q+1).choose (k+1)*(m-D.card-(k+1)).factorial := by
        have same : tails (.ask x next) U D (k+1)=tails (next v) U D (k+1):=filter_congr fun σ hσ=>by rw [eq σ hσ]
        rw [same];exact (ih v U D h (k+1) fit).trans (Nat.mul_le_mul_right _ old)
      cases e:ticket x with
      | none=>exact pass (miss x) (fun _ _=>by simp [discoveries,e])
      | some pair=>
        obtain ⟨i,j⟩:=pair
        by_cases known:i∈D
        · rcases U.eq_empty_or_nonempty with rfl|⟨τ,hτ⟩
          · simp [tails]
          by_cases yes:τ i=j
          · exact pass (1/2) (fun σ hσ=>by simp [discoveries,e,(h σ hσ τ hτ i known).trans yes,insert_eq_of_mem known])
          · exact pass (miss x) (fun σ hσ=>by simp [discoveries,e,show σ i≠j from fun z=>yes ((h σ hσ τ hτ i known).symm.trans z)])
        · let Y:=U.filter fun σ=>σ i=j
          let N:=U.filter fun σ=>σ i≠j
          have hc : (insert i D).card=D.card+1:=card_insert_of_notMem known
          have yes : Coherent Y (insert i D) := by
            intro σ hσ τ hτ a ha
            obtain ⟨hσ,eσ⟩:=mem_filter.mp hσ;obtain ⟨hτ,eτ⟩:=mem_filter.mp hτ
            rcases mem_insert.mp ha with rfl|mem
            · exact eσ.trans eτ.symm
            · exact h _ hσ _ hτ _ mem
          have no : Coherent N D:=fun σ hσ τ hτ=>h σ (mem_filter.mp hσ).1 τ (mem_filter.mp hτ).1
          have inc : tails (.ask x next) U D (k+1)⊆tails (next (1/2)) Y (insert i D) k ∪ tails (next (miss x)) N D (k+1) := by
            intro σ hσ;obtain ⟨mem,bd⟩:=mem_filter.mp hσ
            change D.card+(k+1)≤(discoveries σ (.ask x next) D).card at bd
            by_cases hit:σ i=j
            · simp only [discoveries,e,hit,if_true] at bd
              exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hit⟩,by rw [hc];omega⟩)
            · simp only [discoveries,e,hit,if_false] at bd
              exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hit⟩,bd⟩)
          have left:=ih (1/2) Y (insert i D) yes k (by rw [hc];omega)
          have right:=ih (miss x) N D no (k+1) fit
          rw [hc,show m-(D.card+1)-k=m-D.card-(k+1) by omega] at left
          rw [Nat.choose_succ_succ,Nat.add_mul]
          exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add left right))

/-- Number of hidden bipartite matchings for which a deterministic adaptive
resistance transcript discovers at least k distinct matched edges. -/
theorem adaptive_matching_tail {q : ℕ} (A : Strategy (Request m) q) {k : ℕ} (hk : k≤m) :
    (univ.filter (fun σ : Perm m=>k≤(discoveries σ A ∅).card)).card≤q.choose k*(m-k).factorial := by
  have coh : Coherent (univ : Finset (Perm m)) (∅ : Finset (Fin m)):=by simp [Coherent]
  simpa [tails] using tails_bound A univ ∅ coh k (by simpa using hk)

end ResistanceQuery
end

section
namespace ResistanceQuery
open Finset

private theorem factorial_lower (k : ℕ) : k^k≤4^k*k.factorial := by
  have a:=Nat.pow_sub_le_descFactorial (2*k) k
  have b:=Nat.choose_le_two_pow (2*k) k
  rw [show 2*k+1-k=k+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at a
  rw [pow_mul] at b
  exact (Nat.pow_le_pow_left (Nat.le_succ k) k).trans
    (a.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k.factorial b))

theorem matching_ratio_bound {m q k c : ℕ} (kp : 0<k) (km : k≤m) (cp : 0<c)
    (small : c*4*q≤k*(m+1-k)) :
    c*(q.choose k*(m-k).factorial)≤m.factorial := by
  have mass : k^k*q.choose k≤(4*q)^k := calc
    _≤(4^k*k.factorial)*q.choose k:=Nat.mul_le_mul_right _ (factorial_lower k)
    _=4^k*q.descFactorial k:=by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
    _≤_:=by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow q k)
  have cc : c≤c^k := by obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne';rw [pow_succ];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos cp)
  have scaled:=Nat.mul_le_mul cc mass
  have expb:=Nat.pow_le_pow_left small k
  rw [Nat.mul_assoc, mul_pow, mul_pow k (m+1-k)] at expb
  have final : k^k*(c*q.choose k)≤k^k*m.descFactorial k := calc
    _=c*(k^k*q.choose k):=by ring
    _≤c^k*(4*q)^k:=scaled
    _≤k^k*(m+1-k)^k:=expb
    _≤_:=Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m k)
  have simple:=Nat.le_of_mul_le_mul_left final (Nat.pow_pos kp)
  rw [←Nat.factorial_mul_descFactorial km]
  calc _=(m-k).factorial*(c*q.choose k):=by ring
       _≤_:=Nat.mul_le_mul_left _ simple

/-- Uniformly over adaptive trees with a small quadratic query budget, the
mean number of distinct positive discoveries is at most one fiftieth of m. -/
theorem discoveries_average {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) :
    50*(∑σ : Perm m,(discoveries σ A ∅).card) ≤ m*m.factorial := by
  classical
  let k:=m/100
  have kp : 0<k:=by dsimp [k];omega
  have km : k≤m:=by dsimp [k];omega
  have ratio : 100*4*q≤k*(m+1-k) := by
    have a : m≤200*k:=by dsimp [k];omega
    have b : m≤2*(m+1-k):=by dsimp [k];omega
    have h:=Nat.mul_le_mul a b
    nlinarith
  let T:=univ.filter (fun σ : Perm m=>k≤(discoveries σ A ∅).card)
  have mass : 100*T.card≤m.factorial:=(Nat.mul_le_mul_left _ (adaptive_matching_tail A km)).trans
    (matching_ratio_bound kp km (by decide) ratio)
  have bd (σ : Perm m) : (discoveries σ A ∅).card≤k+(if σ∈T then m else 0) := by
    by_cases mem:σ∈T
    · rw [if_pos mem];exact (show (discoveries σ A ∅).card≤m by simpa using (card_le_univ (discoveries σ A ∅))).trans (Nat.le_add_left ..)
    · have less : (discoveries σ A ∅).card<k:=by simpa [T,not_le] using mem
      simpa [mem] using less.le
  have sum:=sum_le_sum (s:=univ) (fun σ _=>bd σ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at sum
  have markedSum : (∑σ : Perm m,if σ∈T then m else 0)=T.card*m := by simp [←sum_filter]
  rw [markedSum] at sum
  have kk : 100*k≤m:=by dsimp [k];omega
  nlinarith [Nat.mul_le_mul_right m.factorial kk,Nat.mul_le_mul_left m mass]

end ResistanceQuery
end

section
namespace ResistanceQuery
open Finset
variable {m q : ℕ}
abbrev fiveMarks (m : ℕ) := (univ : Finset (Fin m)).powersetCard 5

def containing (T : Finset (Fin m)) := (fiveMarks m).filter (T ⊆ ·)

theorem count_containing (T : Finset (Fin m)) (small : T.card≤5) :
    (containing T).card=(m-T.card).choose (5-T.card) := by
  simpa [containing] using card_filter_powersetCard_subset T univ 5 (subset_univ T) small

theorem matched_ticket {σ : Equiv.Perm (Fin m)} {x : Request m} {i : Fin m}
    (ne : x.1≠x.2) (l : edgeIndex σ x.1=some i) (r : edgeIndex σ x.2=some i) :
    ticket x=some (i,σ i) := by
  rcases x with ⟨a,b⟩
  rcases a with a|⟨a,ba⟩ <;> rcases b with b|⟨b,bb⟩ <;> simp [edgeIndex] at *
  cases ba <;> cases bb <;> simp_all [edgeIndex,ticket,Equiv.symm_apply_eq]

theorem seen_subset (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (D : Finset (Fin m)) : D⊆discoveries σ A D := by
  induction A generalizing D with
  | done=>exact Subset.rfl
  | ask x next ih=>
    cases h:ticket x with
    | none=>simpa [discoveries,h] using ih (miss x) D
    | some ij=>
      obtain ⟨i,j⟩:=ij
      by_cases pos:σ i=j
      · simpa [discoveries,h,pos] using (subset_insert i D).trans (ih (1/2) (insert i D))
      · simpa [discoveries,h,pos] using ih (miss x) D

theorem found_in_history (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (D : Finset (Fin m)) {x : Request m} {i : Fin m} (mem : x∈history A (base σ))
    (hit : ticket x=some (i,σ i)) : i∈discoveries σ A D := by
  induction A generalizing D with
  | done=>simp [history] at mem
  | ask y next ih=>
    rcases List.mem_cons.mp mem with rfl|tail
    · simp only [discoveries,hit,ite_true]
      exact seen_subset σ _ _ (mem_insert_self ..)
    · cases e:ticket y with
      | none=>simpa [discoveries,base,e] using ih (base σ y) D tail
      | some pair=>
        obtain ⟨a,b⟩:=pair
        by_cases yes:σ a=b
        · simpa [discoveries,base,e,yes] using ih (base σ y) (insert a D) tail
        · simpa [discoveries,base,e,yes] using ih (base σ y) D tail

def pairCovers (σ : Equiv.Perm (Fin m)) (x : Request m) : Finset (Finset (Fin m)) :=
  match edgeIndex σ x.1,edgeIndex σ x.2 with
  | some i,some j => if i=j then ∅ else containing {i,j}
  | _,_ => ∅

theorem pairCovers_card (σ : Equiv.Perm (Fin m)) (x : Request m) :
    (pairCovers σ x).card≤(m-2).choose 3 := by
  unfold pairCovers
  split
  next i j _ _ =>
    by_cases same:i=j
    · simp [same]
    · simp [same,count_containing,card_insert_of_notMem]
  next => simp

/-- Each disagreement is witnessed by a discovered matching edge or by a query
joining two distinct marked matching edges. The bound counts five-edge switches. -/
theorem count_changed (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (sw : Finset (Fin m)→Request m→ℝ) (agree : ∀S∈fiveMarks m, Agreement σ S (sw S)) :
    ((fiveMarks m).filter (fun S=>eval A (sw S)≠eval A (base σ))).card ≤
      (discoveries σ A ∅).card*(m-1).choose 4 + q*(m-2).choose 3 := by
  classical
  let D:=discoveries σ A ∅
  let L:=(history A (base σ)).toFinset
  have cover : (fiveMarks m).filter (fun S=>eval A (sw S)≠eval A (base σ)) ⊆
      (D.biUnion (fun i=>containing {i})) ∪ (L.biUnion (pairCovers σ)) := by
    intro S hS
    obtain ⟨valid,change⟩:=mem_filter.mp hS
    have diff : ∃x∈history A (base σ),sw S x≠base σ x := by
      by_contra! all
      exact change (eval_eq_of_history A _ _ all)
    obtain ⟨x,hx,dx⟩:=diff
    have bad:=mt (agree S valid x) dx
    obtain ⟨ne,marks⟩:=not_or.mp bad
    obtain ⟨⟨i,hi,ei⟩,j,hj,ej⟩:=Classical.not_not.mp marks
    by_cases eq:i=j
    · subst j
      apply mem_union_left
      exact mem_biUnion.mpr ⟨i,found_in_history σ A ∅ hx (matched_ticket ne ei ej),
        mem_filter.mpr ⟨valid,by simpa using hi⟩⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨x,List.mem_toFinset.mpr hx,by
        simp only [pairCovers,ei,ej,if_neg eq,containing,mem_filter]
        exact ⟨valid,by simpa [Finset.insert_subset_iff] using And.intro hi hj⟩⟩
  have one (i : Fin m) : (containing {i}).card=(m-1).choose 4:=by simp [count_containing]
  have left : (D.biUnion (fun i=>containing {i})).card≤D.card*(m-1).choose 4 :=
    card_biUnion_le.trans (by simp [one])
  have right : (L.biUnion (pairCovers σ)).card≤q*(m-2).choose 3 := calc
    _≤_:=card_biUnion_le
    _≤∑_x∈L,(m-2).choose 3:=sum_le_sum fun x _=>pairCovers_card σ x
    _=L.card*(m-2).choose 3:=by simp
    _≤_:=Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (history_length A _).le)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add left right))

end ResistanceQuery
end

section
namespace ResistanceQuery
open Finset

/-- At most one quarter of the hidden matching and five-edge mark pairs can
change the decision of a fixed adaptive strategy with subthreshold budget. -/
theorem few_changed {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S)) :
    4*(∑σ : Perm m,((fiveMarks m).filter (fun S=>eval A (sw σ S)≠eval A (base σ))).card) ≤
      m.factorial*m.choose 5 := by
  classical
  let M:=m.choose 5
  let C:=(m-1).choose 4
  let F:=(m-2).choose 3
  let P:=m.factorial
  let D:=∑σ : Perm m,(discoveries σ A ∅).card
  have h1 : m*C=5*M:=by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    simpa [C,M,Nat.mul_comm] using Nat.add_one_mul_choose_eq n 4
  have h2 : (m-1)*F=4*C:=by
    have h:=Nat.add_one_mul_choose_eq (m-2) 3
    rw [show m-2+1=m-1 by omega] at h
    simpa [C,F,Nat.mul_comm] using h
  have h3 : m*(m-1)*F=20*M:=by
    calc _=m*((m-1)*F):=by ring
         _=4*(m*C):=by rw [h2];ring
         _=20*M:=by rw [h1];ring
  have avg : 50*D≤m*P:=discoveries_average hm budget A
  have first : 8*(D*C)≤P*M := by
    apply Nat.le_of_mul_le_mul_left (c:=m) _ (by omega)
    calc m*(8*(D*C))=40*D*M:=by calc
          _=8*D*(m*C):=by ring
          _=40*D*M:=by rw [h1];ring
         _≤(m*P)*M:=Nat.mul_le_mul_right _ (by omega)
         _=m*(P*M):=by ring
  have qsmall : 160*q≤m*(m-1) := by
    have z:=Nat.mul_le_mul_left m (show m≤2*(m-1) by omega)
    nlinarith
  have second : 8*(P*(q*F))≤P*M := by
    apply Nat.le_of_mul_le_mul_left (c:=m*(m-1)) _ (Nat.mul_pos (by omega) (by omega))
    calc _=8*P*q*(m*(m-1)*F):=by ring
         _=P*M*(160*q):=by rw [h3];ring
         _≤P*M*(m*(m-1)):=Nat.mul_le_mul_left _ qsmall
         _=_:=by ring
  have b:=sum_le_sum (s:=univ) (fun σ _=>count_changed σ A (sw σ) (agree σ))
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin] at b
  change _≤D*C+P*(q*F) at b
  have fin : 4*(D*C+P*(q*F))≤P*M := by omega
  exact (Nat.mul_le_mul_left 4 b).trans fin

end ResistanceQuery
end

section
namespace ResistanceQuery
open Finset MeasureTheory

def credit (b expected : Bool) : ℕ := if b=expected then 1 else 0

theorem paired_credit {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S)) :
    4*(∑σ : Perm m,∑S∈fiveMarks m,
      (credit (eval A (base σ)) false + credit (eval A (sw σ S)) true)) ≤
      5*(m.factorial*m.choose 5) := by
  classical
  have point (b c : Bool) : credit b false + credit c true≤1+(if c≠b then 1 else 0) := by
    cases b <;> cases c <;> decide
  have inner (σ : Perm m) :
      (∑S∈fiveMarks m,(credit (eval A (base σ)) false+credit (eval A (sw σ S)) true)) ≤
      m.choose 5+ ((fiveMarks m).filter (fun S=>eval A (sw σ S)≠eval A (base σ))).card := by
    exact (sum_le_sum (s:=fiveMarks m) (fun S _=>point (eval A (base σ)) (eval A (sw σ S)))).trans
      (by rw [sum_add_distrib,Finset.sum_boole];simp)
  have b:=sum_le_sum (s:=univ) (fun σ _=>inner σ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin] at b
  have f:=few_changed hm budget A sw agree
  have z : (Finset.univ : Finset (Perm m)).card=m.factorial := by simp [Fintype.card_perm]
  change _ ≤ m.factorial*m.choose 5 + _ at b
  exact (Nat.mul_le_mul_left 4 b).trans (by omega)

private theorem credit_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→Bool) (b : Bool) (hs : MeasurableSet {w | f w=b}) :
    Integrable (fun w=>(credit (f w) b : ℝ)) μ ∧
      (∫w,(credit (f w) b : ℝ) ∂μ)=μ.real {w | f w=b} := by
  have eq : (fun w=>(credit (f w) b : ℝ))=({w | f w=b} : Set Ω).indicator (fun _=>(1:ℝ)) := by
    funext w; by_cases h:f w=b <;> simp [credit,Set.indicator_apply,h]
  rw [eq]
  exact ⟨(integrable_const _).indicator hs,integral_indicator_one hs⟩

/-- A randomized strategy with per-input success at least two thirds must make
quadratically many queries. The switch hypothesis only specifies which exact
real-valued oracle entries are permitted to change. -/
theorem randomized_switch_budget {m q : ℕ} (hm : 100≤m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S))
    (baseMeas : ∀σ, MeasurableSet {w | eval (A w) (base σ)=false})
    (swMeas : ∀σ S, S∈fiveMarks m → MeasurableSet {w | eval (A w) (sw σ S)=true})
    (baseCorrect : ∀σ, (2:ℝ)/3 ≤ μ.real {w | eval (A w) (base σ)=false})
    (swCorrect : ∀σ S, S∈fiveMarks m → (2:ℝ)/3 ≤ μ.real {w | eval (A w) (sw σ S)=true}) :
    m*m < 1000000*q := by
  classical
  by_contra! budget
  let total:=m.factorial*m.choose 5
  let X (σ : Perm m) (S : Finset (Fin m)) (w : Ω) : ℝ :=
    (credit (eval (A w) (base σ)) false : ℝ) + (credit (eval (A w) (sw σ S)) true : ℝ)
  have hb (σ : Perm m):=credit_integral μ _ false (baseMeas σ)
  have hs (σ : Perm m) {S : Finset (Fin m)} (mem : S∈fiveMarks m):=credit_integral μ _ true (swMeas σ S mem)
  have xi (σ : Perm m) (S : Finset (Fin m)) (mem : S∈fiveMarks m) : Integrable (X σ S) μ :=
    (hb σ).1.add (hs σ mem).1
  have expX (σ : Perm m) (S : Finset (Fin m)) (mem : S∈fiveMarks m) :
      (4:ℝ)/3≤∫w,X σ S w ∂μ := by
    dsimp [X]
    rw [integral_add (hb σ).1 (hs σ mem).1,(hb σ).2,(hs σ mem).2]
    linarith [baseCorrect σ,swCorrect σ S mem]
  have row (σ : Perm m) := integrable_finsetSum (fiveMarks m) (xi σ)
  have all := integrable_finsetSum univ (fun (σ : Perm m) _ => row σ)
  have bd (w : Ω) : (∑σ : Perm m,∑S∈fiveMarks m,X σ S w)≤5/4*(total:ℝ) := by
    have point:=paired_credit hm budget (A w) sw agree
    have realPoint : (4:ℝ)*(∑σ : Perm m,∑S∈fiveMarks m,X σ S w)≤5*(total:ℝ) := by
      dsimp [X,total];exact_mod_cast point
    linarith
  have ub:=integral_mono all (integrable_const (5/4*(total:ℝ))) bd
  simp only [integral_const,probReal_univ,one_smul] at ub
  rw [integral_finsetSum _ (fun (σ : Perm m) _=>row σ)] at ub
  simp_rw [integral_finsetSum _ (xi _)] at ub
  have lb:=sum_le_sum (s:=univ) (fun (σ : Perm m) _=>sum_le_sum (s:=fiveMarks m) (expX σ))
  have totalCount : (∑_σ : Perm m,∑_S∈fiveMarks m,(4:ℝ)/3)=(total:ℝ)*(4/3) := by
    simp [total,Finset.sum_const,Fintype.card_perm,nsmul_eq_mul,mul_assoc]
  rw [totalCount] at lb
  have tp : 0 < (total:ℝ) := by
    have p : 0<total:=Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))
    exact_mod_cast p
  linarith

end ResistanceQuery
end

section
namespace ResistanceQuery
open ResistanceSwitch ResistanceLifts MeasureTheory Finset
open scoped BigOperators

/-- The edge count is fixed before the unknown graph is presented. -/
def Promised {V : Type} [DecidableEq V] (E : ℕ) (G : SimpleGraph V) := G.Connected ∧ WidthThree G ∧ Nat.card G.edgeSet=E

def Success {V Ω : Type} [Fintype V] [DecidableEq V] {q : ℕ} (A : Ω→Strategy (V×V) q) (G : SimpleGraph V) (s t : V) :=
  {w | eval (A w) (fun ij=>resistance G ij.1 ij.2)=true ↔ G.Adj s t}

/-- Bounded-error correctness and output measurability on the promised inputs. -/
def Reliable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (μ : Measure Ω)
    {q : ℕ} (A : Ω→Strategy (V×V) q) (s t : V) (E : ℕ) :=
  ∀ G : SimpleGraph V,Promised E G→MeasurableSet (Success A G s t) ∧ ((2:ℕ):ℝ)/((3:ℕ):ℝ)≤μ.real (Success A G s t)

theorem witness_promise {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hc : S.card=5) (h : Bool) :
    Promised (5*m) (witness σ S hc h) :=
  ⟨witness_connected ..,witness_width ..,witness_edge_count ..⟩

theorem hard_budget {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q)
    (ok : ∀σ S (hc : S.card=5) (h : Bool),
      MeasurableSet {w|eval (A w) (readingOracle (witness σ S hc h))=h} ∧
      (2:ℝ)/3≤μ.real {w|eval (A w) (readingOracle (witness σ S hc h))=h}) :
    m*m<1000000*q := by
  classical
  let sw (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) := if hc:S.card=5 then readingOracle (witness σ S hc true) else base σ
  have card {S : Finset (Fin m)} (h : S∈fiveMarks m) := (mem_powersetCard.mp h).2
  have someMark : (fiveMarks m).Nonempty := card_pos.mp (by simpa [fiveMarks] using Nat.choose_pos (show 5≤m by omega))
  obtain ⟨S0,hs⟩:=someMark
  have old (σ : Equiv.Perm (Fin m)) := ok σ S0 (card hs) false
  simp_rw [base_witness] at old
  apply randomized_switch_budget hm μ A sw
  · intro σ S hs;simpa [sw,card hs] using switch_witness σ S (card hs)
  · intro σ;exact (old σ).1
  · intro σ S hs;simpa [sw,card hs] using (ok σ S (card hs) true).1
  · intro σ;exact (old σ).2
  · intro σ S hs;simpa [sw,card hs] using (ok σ S (card hs) true).2

theorem success_witness {m q : ℕ} {Ω : Type} (A : Ω→Strategy (Request m) q) (σ : Equiv.Perm (Fin m))
    (S : Finset (Fin m)) (hc : S.card=5) (h : Bool) :
    Success A (witness σ S hc h) (.inl false) (.inl true)={w|eval (A w) (readingOracle (witness σ S hc h))=h} := by
  ext w;change (eval (A w) (readingOracle _) =true ↔ _) ↔ eval (A w) (readingOracle _) = h
  rw [witness_adj];cases h <;> simp

theorem even_lower {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q) (h : Reliable μ A (.inl false) (.inl true) (5*m)) : m*m<1000000*q := by
  apply hard_budget hm μ A;intro σ S hc b
  rw [←success_witness]
  exact h _ (witness_promise σ S hc b)

theorem canonical_solvable (b : Bool) (k : ℕ) (x y : Vertex (Interior k)) :
    ∃u,UnitPotential (network b k).graph x y u := by
  classical
  let a:=fun v=>green (kernel b k) (1/(k+5:ℝ)) v x
  let c:=fun v=>green (kernel b k) (1/(k+5:ℝ)) v y
  refine ⟨a-c,?_⟩
  unfold UnitPotential
  rw [show (fun i j=>Classical.propDecidable ((network b k).graph.Adj i j))=(inferInstance : DecidableRel (network b k).graph.Adj) from Subsingleton.elim _ _,Matrix.mulVec_sub]
  ext z;simp only [Pi.sub_apply,lap_row]
  rw [show row (network b k) a z=_ from green_row (grounded b k) z x,show row (network b k) c z=_ from green_row (grounded b k) z y]
  unfold dirac;ring

theorem witness_solvable {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (b : Bool)
    (x y : Label m) : ∃u,UnitPotential (witness σ S hs b) x y u := by
  let e:=labelIso (network b (m-5)).graph (labels (markLabels S hs) σ)
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  obtain ⟨u,hu⟩:=canonical_solvable b _ x y
  exact ⟨_,potential_iso e hu⟩

theorem odd_lower {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Option (Label m) × Option (Label m)) q)
    (h : Reliable μ A (some (.inl false)) (some (.inl true)) (5*m+1)) : m*m<1000000*q := by
  let s : Label m:=.inl false
  let t : Label m:=.inl true
  let M:=fun w=>removeLeaf s (A w)
  apply hard_budget hm μ M;intro σ S hc b
  let G:=witness σ S hc b
  have p:=witness_promise σ S hc b
  have z:=h (leafGraph G s) ⟨leaf_connected p.1 _,leaf_width p.2.1 _,(leaf_card _ _).trans (congrArg (·+1) p.2.2)⟩
  have same : Success A (leafGraph G s) (some s) (some t)={w|eval (M w) (readingOracle G)=b} := by
    ext w;change (eval (A w) _=true ↔ G.Adj s t) ↔ eval (M w) (readingOracle G)=b
    have e:=eval_removeLeaf s (A w) p.1 (witness_solvable σ S hc b)
    change eval (M w) (readingOracle G)=_ at e
    rw [e,witness_adj];cases b <;> simp [G]
  rw [←same];exact z
end ResistanceQuery
end

section
namespace ResistanceQuery
open MeasureTheory ResistanceSwitch ResistanceLifts
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def observe (G : SimpleGraph V) (q : V×V) := resistance G q.1 q.2

def move (e : V≃W) {q : ℕ} : Strategy (W×W) q→Strategy (V×V) q
  | .done b=>.done b
  | .ask ij next=>.ask (e.symm ij.1,e.symm ij.2) (fun z=>move e (next z))

theorem move_eval (e : V≃W) (G : SimpleGraph V) (hc : G.Connected) {q : ℕ} (A : Strategy (W×W) q) :
    eval (move e A) (observe G)=eval A (observe (relabel G e)) := by
  have matchQ (ij : W×W) : observe G (e.symm ij.1,e.symm ij.2)=observe (relabel G e) ij := by
    have h:=resistance_iso (labelIso G e) hc (e.symm ij.1) (e.symm ij.2)
    change resistance (relabel G e) (e (e.symm ij.1)) (e (e.symm ij.2))=_ at h
    simpa [observe] using h.symm
  induction A with | done=>rfl | ask x next ih=>simp only [move,eval,matchQ];exact ih _

theorem move_reliable (e : V≃W) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℕ} (A : Ω→Strategy (W×W) q)
    (a b : V) (E : ℕ) (ok : Reliable μ A (e a) (e b) E) : Reliable μ (fun w=>move e (A w)) a b E := by
  intro G h
  let iso:=labelIso G e
  have ph : Promised E (relabel G e) := ⟨iso.connected_iff.mp h.1,width_iso iso h.2.1,(Nat.card_congr iso.mapEdgeSet).symm.trans h.2.2⟩
  have eq : Success (fun w=>move e (A w)) G a b=Success A (relabel G e) (e a) (e b) := by
    ext w
    change (eval (move e (A w)) (observe G)=true ↔ G.Adj a b) ↔ (eval (A w) (observe (relabel G e))=true ↔ (relabel G e).Adj (e a) (e b))
    rw [move_eval e G h.1]
    exact iff_congr Iff.rfl iso.map_rel_iff.symm
  rw [eq];exact ok _ ph

theorem pair_equiv (hc : Fintype.card V=Fintype.card W) {a b : V} (ab : a≠b) {s t : W} (st : s≠t) :
    ∃ e : V≃W,e a=s ∧ e b=t := by
  let f:=Fintype.equivOfCardEq hc
  let g:=f.trans (Equiv.swap (f a) s)
  have ga : g a=s := by simp [g]
  have gb : g b≠s := by rw [←ga];exact fun e=>ab ((g.injective e).symm)
  refine ⟨g.trans (Equiv.swap (g b) t),?_,?_⟩
  · simp [ga,Equiv.swap_apply_of_ne_of_ne gb.symm st]
  · simp

/-- On every sufficiently large order, even if the exact linear edge count and a
treewidth-three promise are revealed, success probability two thirds on every input
forces a quadratic worst-case query budget. Arbitrary distinct terminal labels are allowed. -/
theorem quadratic_lower {n : ℕ} (hn : 202≤n) (s t : Fin n) (st : s≠t) :
    ∃ E≤3*n,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
       (q : ℕ) (A : Ω→Strategy (Fin n×Fin n) q),Reliable μ A s t E→n^2<9000000*q := by
  let m:=(n-2)/2
  have hm : 100≤m := by dsimp [m];omega
  have n_le : n≤3*m := by dsimp [m];omega
  have finish {q : ℕ} (bd : m*m<1000000*q) : n^2<9000000*q := by
    have a:=Nat.pow_le_pow_left n_le 2
    nlinarith only [a,bd]
  have parity:n=2*m+2 ∨ n=2*m+3 := by dsimp [m];omega
  rcases parity with even|odd
  · have count : Fintype.card (Label m)=Fintype.card (Fin n) := by simp [Label,even];omega
    obtain ⟨e,es,et⟩:=pair_equiv count (a:=Sum.inl false) (b:=Sum.inl true) (by simp) st
    refine ⟨5*m,by omega,?_⟩
    intro Ω _ μ _ q A ok
    apply finish
    apply even_lower hm μ (fun w=>move e (A w))
    apply move_reliable;simpa [es,et] using ok
  · have count : Fintype.card (Option (Label m))=Fintype.card (Fin n) := by simp [Label,odd];omega
    obtain ⟨e,es,et⟩:=pair_equiv count (a:=some (Sum.inl false)) (b:=some (Sum.inl true)) (by simp) st
    refine ⟨5*m+1,by omega,?_⟩
    intro Ω _ μ _ q A ok
    apply finish
    apply odd_lower hm μ (fun w=>move e (A w))
    apply move_reliable;simpa [es,et] using ok

end ResistanceQuery
end
