module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Constructions
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Sets.VietorisTopology

@[expose] public section
noncomputable section

section
namespace ProfiniteGraph
/-- An undirected edge is stored once in increasing order. -/
abbrev Edge {V : Type*} [LT V] (R : V→V→Prop) := {e : V×V // e.1<e.2 ∧ R e.1 e.2}

def edgeBit {V : Type*} [LT V] {R : V→V→Prop} (b : V→Bool) (e : Edge R) :=
  (b e.val.1).xor (b e.val.2)

def twist {A : Type*} [Neg A] (b : Bool) (a : A) := if b then -a else a
@[simp] theorem twist_false {A : Type*} [Neg A] (a : A) : twist false a=a := rfl
@[simp] theorem twist_true {A : Type*} [Neg A] (a : A) : twist true a= -a := rfl
@[simp] theorem twist_zero {A : Type*} [AddGroup A] (b : Bool) : twist b (0:A)=0 := by cases b <;> simp
@[simp] theorem twist_neg {A : Type*} [AddGroup A] (b : Bool) (a : A) :
    twist b (-a)= -twist b a := by cases b <;> simp
@[simp] theorem twist_add {A : Type*} [AddCommGroup A] (b : Bool) (x y : A) :
    twist b (x+y)=twist b x+twist b y := by cases b <;> simp [add_comm]
@[simp] theorem twist_comp {A : Type*} [AddCommGroup A] (a b : Bool) (x : A) :
    twist a (twist b x)=twist (a.xor b) x := by cases a <;> cases b <;> simp
@[simp] theorem edgeBit_add {V : Type*} [LT V] {R : V→V→Prop} (b c : V→Bool) (e : Edge R) :
    edgeBit (fun i=>(b i).xor (c i)) e=(edgeBit b e).xor (edgeBit c e) := by
  dsimp [edgeBit]
  cases b e.val.1 <;> cases b e.val.2 <;> cases c e.val.1 <;> cases c e.val.2 <;> decide

structure Element {V : Type*} [LT V] (R : V→V→Prop) where
  point : V→ZMod 5
  edge : Edge R→ZMod 3
  bits : V→Bool

namespace Element
variable {V : Type*} [LT V] {R : V→V→Prop}
@[ext] theorem ext {g h : Element R} (hp : ∀i,g.point i=h.point i) (he : ∀e,g.edge e=h.edge e)
    (hb : ∀i,g.bits i=h.bits i) : g=h := by
  cases g;cases h;congr <;> funext i <;> first | exact hp i | exact he i | exact hb i

def unit : Element R := ⟨fun _=>0,fun _=>0,fun _=>false⟩
def compose (g h : Element R) : Element R :=
  ⟨fun i=>g.point i+twist (g.bits i) (h.point i),
   fun e=>g.edge e+twist (edgeBit g.bits e) (h.edge e),fun i=>(g.bits i).xor (h.bits i)⟩
def inverse (g : Element R) : Element R :=
  ⟨fun i=> -twist (g.bits i) (g.point i),fun e=> -twist (edgeBit g.bits e) (g.edge e),g.bits⟩

instance : Group (Element R) where
  one := unit
  mul := compose
  inv := inverse
  mul_assoc g h k := by
    change compose (compose g h) k=compose g (compose h k)
    ext i <;> simp [compose,add_assoc,Bool.xor_assoc]
  one_mul g := by
    change compose unit g=g
    ext i <;> simp [compose,unit,edgeBit]
  mul_one g := by
    change compose g unit=g
    ext i <;> simp [compose,unit]
  inv_mul_cancel g := by
    change compose (inverse g) g=unit
    ext i <;> simp [inverse,compose,unit]

def base (a : V→ZMod 5) (c : Edge R→ZMod 3) : Element R := ⟨a,c,fun _=>false⟩
def sign (b : V→Bool) : Element R := ⟨fun _=>0,fun _=>0,b⟩

@[simp] theorem base_zero : base (R:=R) 0 0=1 := rfl
@[simp] theorem base_mul (a b : V→ZMod 5) (c d : Edge R→ZMod 3) :
    base a c*base b d=base (a+b) (c+d) := by
  ext i <;> simp [HMul.hMul,Mul.mul,compose,base,edgeBit]
@[simp] theorem base_pow (a : V→ZMod 5) (c : Edge R→ZMod 3) (m : ℕ) :
    base a c^m=base (m • a) (m • c) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,base_mul,succ_nsmul,succ_nsmul]

theorem conjugate_base (g : Element R) (a : V→ZMod 5) (c : Edge R→ZMod 3) :
    g*base a c*g⁻¹=base (fun i=>twist (g.bits i) (a i)) (fun e=>twist (edgeBit g.bits e) (c e)) := by
  ext i <;> simp [HMul.hMul,Mul.mul,Inv.inv,compose,base,inverse,edgeBit] <;> abel

theorem square_base (g : Element R) :
    g^2=base (fun i=>g.point i+twist (g.bits i) (g.point i)) (fun e=>g.edge e+twist (edgeBit g.bits e) (g.edge e)) := by
  ext i <;> simp [pow_two,HMul.hMul,Mul.mul,compose,base]

theorem exponent_thirty (g : Element R) : g^30=1 := by
  rw [show (30:ℕ)=2*15 by decide,pow_mul,square_base,base_pow]
  ext i
  · change (15:ℕ) • (_ : ZMod 5)=0
    rw [nsmul_eq_mul,show ((15 : ℕ) : ZMod 5)=0 by decide,zero_mul]
  · change (15:ℕ) • (_ : ZMod 3)=0
    rw [nsmul_eq_mul,show ((15 : ℕ) : ZMod 3)=0 by decide,zero_mul]
  · rfl

theorem commutators_commute (g h k l : Element R) :
    Commute (g*h*g⁻¹*h⁻¹) (k*l*k⁻¹*l⁻¹) := by
  have base_form (x y : Element R) : ∃ a c,x*y*x⁻¹*y⁻¹=base a c := by
    refine ⟨(x*y*x⁻¹*y⁻¹).point,(x*y*x⁻¹*y⁻¹).edge,?_⟩
    apply ext
    · intro i;rfl
    · intro i;rfl
    intro i
    change (((x.bits i).xor (y.bits i)).xor (x.bits i)).xor (y.bits i)=false
    cases x.bits i <;> cases y.bits i <;> decide
  obtain ⟨a,c,E⟩:=base_form g h
  obtain ⟨b,d,F⟩:=base_form k l
  rw [E,F,Commute,SemiconjBy,base_mul,base_mul,add_comm a b,add_comm c d]

end Element
end ProfiniteGraph
end

section
namespace ProfiniteGraph
variable {V I A : Type*} [AddCommGroup A]
def acted (χ : (V→Bool)→I→Bool) (b : V→Bool) (a : I→A) (i : I) := twist (χ b i) (a i)

def TwoImages (χ : (V→Bool)→I→Bool) (a : I→A) :=
  ∃ b,acted χ b a ≠ a ∧ ∀c,acted χ c a=a ∨ acted χ c a=acted χ b a

/-- Index two forces singleton support, even in the unrestricted direct product. -/
theorem twoImages_iff {χ : (V→Bool)→I→Bool} (flip : ∀i,∃ b,χ b i=true)
    (separate : ∀i j,i≠j→∃ b,χ b i=true ∧ χ b j=false)
    (odd : ∀ x : A,x≠0→ -x≠x) (a : I→A) :
    TwoImages χ a ↔ ∃ i,a i≠0 ∧ ∀j,j≠i→a j=0 := by
  classical
  constructor
  · rintro ⟨b,move,all⟩
    have ne : ∃ i,a i≠0 := by
      by_contra! zero
      exact move (funext fun i=>by simp [acted,zero i])
    obtain ⟨i,pi⟩:=ne
    refine ⟨i,pi,?_⟩
    intro j ji
    by_contra pj
    obtain ⟨c,ci,cj⟩:=separate i j ji.symm
    obtain ⟨d,dj,di⟩:=separate j i ji
    have cm : acted χ c a ≠ a := fun h=>(odd _ pi) (by simpa [acted,ci] using congrFun h i)
    have dm : acted χ d a ≠ a := fun h=>(odd _ pj) (by simpa [acted,dj] using congrFun h j)
    have eq:=((all c).resolve_left cm).trans ((all d).resolve_left dm).symm
    exact odd _ pi (by simpa [acted,ci,di] using congrFun eq i)
  · rintro ⟨i,pi,zero⟩
    obtain ⟨b,bi⟩:=flip i
    refine ⟨b,fun h=>odd _ pi (by simpa [acted,bi] using congrFun h i),?_⟩
    intro c
    cases ci : χ c i with
    | false =>
      left;funext j
      by_cases ji:j=i
      · subst j;simp [acted,ci]
      · simp [acted,zero j ji]
    | true =>
      right;funext j
      by_cases ji:j=i
      · subst j;simp [acted,ci,bi]
      · simp [acted,zero j ji]

section Bits
variable [LinearOrder V] {R : V→V→Prop}
def toggle (v : V) (w : V) : Bool := decide (w=v)
@[simp] theorem toggle_self (i : V) : toggle i i=true := by simp [toggle]

theorem edgeBit_toggle (v : V) (e : Edge R) : edgeBit (toggle v) e=true ↔ v=e.val.1 ∨ v=e.val.2 := by
  have ne:=e.property.1.ne
  by_cases h:v=e.val.1
  · subst v;simp [edgeBit,toggle,ne.symm]
  by_cases h':v=e.val.2
  · subst v;simp [edgeBit,toggle,ne]
  simp [edgeBit,toggle,h,h',Ne.symm h,Ne.symm h']

theorem edge_diff {e f : Edge R} (ne : e≠f) :
    ∃v,(v=e.val.1 ∨ v=e.val.2) ∧ ¬(v=f.val.1 ∨ v=f.val.2) := by
  by_contra! h
  have h1:=h e.val.1 (Or.inl rfl)
  have h2:=h e.val.2 (Or.inr rfl)
  have a:=e.property.1
  have b:=f.property.1
  apply ne
  apply Subtype.ext
  apply Prod.ext <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> order

theorem edge_separates (e f : Edge R) (ne : e≠f) :
    ∃ b,edgeBit b e=true ∧ edgeBit b f=false := by
  obtain ⟨v,ve,vf⟩:=edge_diff ne
  exact ⟨toggle v,(edgeBit_toggle ..).mpr ve,Bool.eq_false_iff.mpr (fun hf=>vf ((edgeBit_toggle ..).mp hf))⟩

theorem vertex_images (a : V→ZMod 5) :
    TwoImages (fun b i=>b i) a ↔ ∃i,a i≠0 ∧ ∀j,j≠i→a j=0 :=
  twoImages_iff (fun i=>⟨toggle i,toggle_self i⟩) (fun i j h=>⟨toggle i,toggle_self i,by simp [toggle,h.symm]⟩) (by decide) a

theorem edge_images (a : Edge R→ZMod 3) :
    TwoImages (fun b e=>edgeBit b e) a ↔ ∃i,a i≠0 ∧ ∀j,j≠i→a j=0 :=
  twoImages_iff (fun e=>⟨toggle e.val.1,(edgeBit_toggle ..).mpr (Or.inl rfl)⟩) edge_separates (by decide) a

end Bits
end ProfiniteGraph
end

section
namespace ProfiniteGraph
/-- The formula “p-th power one and precisely two conjugates” in a pure group. -/
def Witness {G : Type*} [Group G] (p : ℕ) (x : G) :=
  x^p=1 ∧ ∃ h : G,h*x*h⁻¹≠x ∧ ∀g : G,g*x*g⁻¹=x ∨ g*x*g⁻¹=h*x*h⁻¹

namespace Element
variable {V : Type*} [LinearOrder V] {R : V→V→Prop}

@[simp] theorem bits_mul (g h : Element R) (i : V) : (g*h).bits i=(g.bits i).xor (h.bits i) := rfl
@[simp] theorem bits_one (i : V) : (1 : Element R).bits i=false := rfl
@[simp] theorem base_point (a : V→ZMod 5) (c : Edge R→ZMod 3) (i : V) : (base a c).point i=a i := rfl
@[simp] theorem base_edge (a : V→ZMod 5) (c : Edge R→ZMod 3) (i : Edge R) : (base a c).edge i=c i := rfl
@[simp] theorem sign_bits (b : V→Bool) : (sign (R:=R) b).bits=b := rfl

theorem basis_of_odd_power {p : ℕ} (odd : Odd p) (g : Element R) (pow : g^p=1) : g=base g.point g.edge := by
  apply ext
  · intro i;rfl
  · intro i;rfl
  intro i
  obtain ⟨m,rfl⟩:=odd
  have h:=congrArg (fun g : Element R=>g.bits i) pow
  rw [show 2*m+1=m*2+1 by ring,pow_succ,pow_mul',square_base,base_pow,bits_mul,bits_one] at h
  simpa [base] using h

theorem five_form (g : Element R) (h : g^5=1) : g=base g.point 0 := by
  have eq := basis_of_odd_power (by decide : Odd 5) g h
  have zero (e : Edge R) : g.edge e=0 := by
    have H:=congrArg (fun z : Element R=>z.edge e) ((congrArg (fun z : Element R=>z^5) eq).symm.trans h)
    rw [base_pow] at H
    change (5:ℕ) • g.edge e=0 at H
    exact (show ∀a : ZMod 3,(5:ℕ) • a=0→a=0 by decide) _ H
  exact eq.trans (by congr 1;exact funext zero)

theorem three_form (g : Element R) (h : g^3=1) : g=base 0 g.edge := by
  have eq := basis_of_odd_power (by decide : Odd 3) g h
  have zero (v : V) : g.point v=0 := by
    have H:=congrArg (fun z : Element R=>z.point v) ((congrArg (fun z : Element R=>z^3) eq).symm.trans h)
    rw [base_pow] at H
    change (3:ℕ) • g.point v=0 at H
    exact (show ∀a : ZMod 5,(3:ℕ) • a=0→a=0 by decide) _ H
  exact eq.trans (by congr 1;exact funext zero)

theorem witness5_base (a : V→ZMod 5) :
    Witness 5 (base (R:=R) a 0) ↔ TwoImages (fun b i=>b i) a := by
  have act (g : Element R) :
      g*base a (0 : Edge R→ZMod 3)*g⁻¹=base (acted (fun b i=>b i) g.bits a) (0 : Edge R→ZMod 3) := by
    rw [conjugate_base];congr 1;funext e;simp
  have inj (x y : V→ZMod 5) : base (R:=R) x 0=base y 0 ↔ x=y := ⟨fun h=>congrArg Element.point h,fun h=>h ▸ rfl⟩
  constructor
  · rintro ⟨_,g,diff,all⟩
    simp only [ne_eq,act,inj] at diff
    refine ⟨g.bits,diff,fun c=>?_⟩
    simpa only [act,inj,sign_bits] using all (sign c)
  · rintro ⟨b,diff,all⟩
    constructor
    · rw [base_pow];ext i
      · change (5:ℕ) • a i=0
        exact (show ∀ x : ZMod 5,(5:ℕ) • x=0 by decide) _
      · change _=(0:_)
        simp [base]
      · rfl
    · refine ⟨sign b,?_,fun c=>?_⟩
      · simpa only [ne_eq,act,inj,sign_bits] using diff
      · simpa only [act,inj,sign_bits] using all c.bits

theorem witness3_base (a : Edge R→ZMod 3) :
    Witness 3 (base (R:=R) 0 a) ↔ TwoImages (fun b e=>edgeBit b e) a := by
  have act (g : Element R) :
      g*base (0 : V→ZMod 5) a*g⁻¹=base (0 : V→ZMod 5) (acted (fun b e=>edgeBit b e) g.bits a) := by
    rw [conjugate_base];congr 1;funext e;simp
  have inj (x y : Edge R→ZMod 3) : base (R:=R) 0 x=base 0 y ↔ x=y := ⟨fun h=>congrArg Element.edge h,fun h=>h ▸ rfl⟩
  constructor
  · rintro ⟨_,g,diff,all⟩
    simp only [ne_eq,act,inj] at diff
    refine ⟨g.bits,diff,fun c=>?_⟩
    simpa only [act,inj,sign_bits] using all (sign c)
  · rintro ⟨b,diff,all⟩
    constructor
    · rw [base_pow];ext i
      · change _=(0:_)
        simp [base]
      · change (3:ℕ) • a i=0
        exact (show ∀ x : ZMod 3,(3:ℕ) • x=0 by decide) _
      · rfl
    · refine ⟨sign b,?_,fun c=>?_⟩
      · simpa only [ne_eq,act,inj,sign_bits] using diff
      · simpa only [act,inj,sign_bits] using all c.bits

theorem witness5_iff (g : Element R) :
    Witness 5 g ↔ g=base g.point 0 ∧ ∃v,g.point v≠0 ∧ ∀i,i≠v→g.point i=0 := by
  constructor
  · intro h
    have eq:=five_form g h.1
    exact ⟨eq,(vertex_images _).mp ((witness5_base (R:=R) _).mp (eq ▸ h))⟩
  · rintro ⟨eq,one⟩
    exact eq.symm ▸ (witness5_base (R:=R) _).mpr ((vertex_images _).mpr one)

theorem witness3_iff (g : Element R) :
    Witness 3 g ↔ g=base 0 g.edge ∧ ∃e,g.edge e≠0 ∧ ∀i,i≠e→g.edge i=0 := by
  constructor
  · intro h
    have eq:=three_form g h.1
    exact ⟨eq,(edge_images _).mp ((witness3_base _).mp (eq ▸ h))⟩
  · rintro ⟨eq,one⟩
    exact eq.symm ▸ (witness3_base _).mpr ((edge_images _).mpr one)

end Element
end ProfiniteGraph
end

section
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
end

section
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
end

section
namespace ProfiniteGraph
/-- Terms and formulas of the pure language of groups with de Bruijn variables. -/
inductive GTerm (n : ℕ)
  | var (j : Fin n)
  | one
  | mul (t u : GTerm n)
  | inv (t : GTerm n)
deriving DecidableEq, Repr

namespace GTerm
variable {n : ℕ} {G : Type*} [Group G]
def eval (v : Fin n→G) : GTerm n→G
  | .var i=>v i
  | .one=>1
  | .mul x y=>x.eval v*y.eval v
  | .inv x=>(x.eval v)⁻¹

def lift : GTerm n→GTerm (n+1)
  | .var i=>.var i.succ
  | .one=>.one
  | .mul x y=>.mul x.lift y.lift
  | .inv x=>.inv x.lift

@[simp] theorem eval_lift (v : Fin n→G) (g : G) (x : GTerm n) :
    x.lift.eval (Fin.cons g v)=x.eval v := by induction x <;> simp [eval,lift, *]

def pow (x : GTerm n) : ℕ→GTerm n
  | 0=>.one
  | k+1=>.mul (x.pow k) x

@[simp] theorem eval_pow (v : Fin n→G) (x : GTerm n) (k : ℕ) : (x.pow k).eval v=(x.eval v)^k := by
  induction k <;> simp [pow,eval,pow_succ, *]

def conjugate (g x : GTerm n) := (g.mul x).mul g.inv
@[simp] theorem eval_conjugate (v : Fin n→G) (g x : GTerm n) :
    (conjugate g x).eval v=g.eval v*x.eval v*(g.eval v)⁻¹ := rfl

end GTerm

inductive GFormula : ℕ→Type
  | eq {n} (t u : GTerm n) : GFormula n
  | neg {n} (φ : GFormula n) : GFormula n
  | conj {n} (φ ψ : GFormula n) : GFormula n
  | all {n} (φ : GFormula (n+1)) : GFormula n
deriving Repr

namespace GFormula
variable {n : ℕ} {G : Type*} [Group G]

def eval : {n : ℕ}→GFormula n→(Fin n→G)→Prop
  | _,.eq t u,v=>t.eval v=u.eval v
  | _,.neg φ,v=>¬φ.eval v
  | _,.conj φ ψ,v=>φ.eval v ∧ ψ.eval v
  | _,.all φ,v=>∀g : G,φ.eval (Fin.cons g v)

def disj (φ ψ : GFormula n) := neg (conj φ.neg ψ.neg)
def imp (φ ψ : GFormula n) := disj φ.neg ψ
def iff' (φ ψ : GFormula n) := conj (imp φ ψ) (imp ψ φ)
def ex (φ : GFormula (n+1)) := neg (all φ.neg)

@[simp] theorem eval_disj (φ ψ : GFormula n) (v : Fin n→G) : (disj φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  classical
  simp [disj,eval] <;> tauto
@[simp] theorem eval_imp (φ ψ : GFormula n) (v : Fin n→G) : (imp φ ψ).eval v ↔ (φ.eval v→ψ.eval v) := by
  classical
  simp [imp,eval] <;> tauto
@[simp] theorem eval_iff (φ ψ : GFormula n) (v : Fin n→G) : (iff' φ ψ).eval v ↔ (φ.eval v↔ψ.eval v) := by
  simp only [iff',eval,eval_imp,iff_def]
@[simp] theorem eval_ex (φ : GFormula (n+1)) (v : Fin n→G) : (ex φ).eval v ↔ ∃g : G,φ.eval (Fin.cons g v) := by
  classical
  simp [ex,eval]

def comm (g x : GTerm n) := eq (g.mul x) (x.mul g)
@[simp] theorem eval_comm (g x : GTerm n) (v : Fin n→G) : (comm g x).eval v ↔ Commute (g.eval v) (x.eval v) := Iff.rfl

def witness (p : ℕ) (x : GTerm n) : GFormula n :=
  conj (eq (x.pow p) .one) (ex (conj (neg (eq (.conjugate (.var 0) x.lift) x.lift))
    (all (disj (eq (.conjugate (.var 0) x.lift.lift) x.lift.lift)
      (eq (.conjugate (.var 0) x.lift.lift) (.conjugate (.var (Fin.succ 0)) x.lift.lift))))))

@[simp] theorem eval_witness (v : Fin n→G) (p : ℕ) (x : GTerm n) :
    (witness p x).eval v ↔ Witness p (x.eval v) := by
  simp only [witness,eval,GTerm.eval_pow,GTerm.eval,GTerm.eval_lift,eval_ex,eval_disj,GTerm.eval_conjugate,
    Fin.cons_zero,Fin.cons_succ,Witness]

end GFormula
end ProfiniteGraph
end

section
namespace ProfiniteGraph
/-- A finite multiplication table on an initial segment of the naturals. -/
structure Table where
  size : ℕ
  unit : Fin size
  product : Fin size→Fin size→Fin size
  inverse : Fin size→Fin size
  assoc : ∀x y z,product (product x y) z=product x (product y z)
  left_unit : ∀x,product unit x=x
  right_unit : ∀x,product x unit=x
  cancel : ∀x,product (inverse x) x=unit

namespace Table
def Carrier (T : Table) := Fin T.size
instance (T : Table) : Group T.Carrier where
  one:=T.unit
  mul:=T.product
  inv:=T.inverse
  mul_assoc:=T.assoc
  one_mul:=T.left_unit
  mul_one:=T.right_unit
  inv_mul_cancel:=T.cancel
instance (T : Table) : Fintype T.Carrier := inferInstanceAs (Fintype (Fin T.size))
instance (T : Table) : DecidableEq T.Carrier := inferInstanceAs (DecidableEq (Fin T.size))

def ofFinite (G : Type) [Group G] [Finite G] : Table := by
  letI := Fintype.ofFinite G
  let e:=Fintype.equivFin G
  exact ⟨Fintype.card G,e 1,fun x y=>e (e.symm x*e.symm y),fun x=>e (e.symm x)⁻¹,
    by intros;simp [mul_assoc],by intros;simp,by intros;simp,by intros;simp⟩

def number (G : Type) [Group G] [Finite G] : G ≃* (ofFinite G).Carrier := by
  letI := Fintype.ofFinite G
  let e:=Fintype.equivFin G
  exact {toEquiv:=e,map_mul':=fun x y=>by change e (x*y)=e (e.symm (e x)*e.symm (e y));simp}

end Table
/-- Each finite stage in the presentation carries a specified surjective bonding map. -/
structure Tower where
  table : ℕ→Table
  bond : ∀n,(table (n+1)).Carrier →* (table n).Carrier
  onto : ∀n,Function.Surjective (bond n)

namespace Tower
def Link := (A : Table) × (B : Table) × (A.Carrier→B.Carrier)
instance : TopologicalSpace Link := ⊥
instance : DiscreteTopology Link := ⟨rfl⟩
def link (T : Tower) (n : ℕ) : Link := ⟨T.table (n+1),T.table n,T.bond n⟩
/-- Basic observations are the exact finite tables and bonding maps at finitely many levels. -/
instance : TopologicalSpace Tower := TopologicalSpace.induced link inferInstance

def limit (T : Tower) : Subgroup (∀n,(T.table n).Carrier) where
  carrier:={x|∀n,T.bond n (x (n+1))=x n}
  one_mem' n:=map_one _
  mul_mem' {x y} hx hy n:=by simpa [map_mul,hx n,hy n]
  inv_mem' {x} hx n:=by simpa [map_inv,hx n]

def satisfies (T : Tower) (φ : GFormula 0) := φ.eval (Fin.elim0 : Fin 0→T.limit)

def graph (R : ℕ→ℕ→Prop) : Tower where
  table n:=Table.ofFinite (GraphTower.G R n)
  bond n:=(Table.number _).toMonoidHom.comp ((GraphTower.restrict R (Nat.le_succ n)).comp (Table.number _).symm.toMonoidHom)
  onto n:=(Table.number _).surjective.comp ((GraphTower.restrict_surjective R _).comp (Table.number _).symm.surjective)

def transport (R : ℕ→ℕ→Prop) : GraphTower.paths R ≃* (graph R).limit where
  toFun x:=⟨fun n=>Table.number _ (x.val n),fun n=>by
    change Table.number _ (GraphTower.restrict R _ ((Table.number _).symm (Table.number _ (x.val (n+1)))))=Table.number _ (x.val n)
    rw [MulEquiv.symm_apply_apply,x.property n]⟩
  invFun x:=⟨fun n=>(Table.number _).symm (x.val n),fun n=>by
    apply (Table.number _).injective
    exact (x.property n).trans (MulEquiv.apply_symm_apply _ _).symm⟩
  left_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.symm_apply_apply .. 
  right_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.apply_symm_apply .. 
  map_mul' x y:=by apply Subtype.ext;funext n;exact map_mul (Table.number _) _ _

def graph_equiv (R : ℕ→ℕ→Prop) : Element R ≃* (graph R).limit :=
  (GraphTower.graph_is_limit R).trans (transport R)

end Tower
end ProfiniteGraph
end

section
namespace ProfiniteGraph
namespace GFormula
variable {n : ℕ} {G : Type*} [Group G]
def first {n : ℕ} : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
@[simp] theorem first_zero {n : ℕ} : first (n:=n)=(0 : Fin (n+1)) := rfl
def same (x y : GTerm n) : GFormula n :=
  all (iff' (comm (.var first) x.lift) (comm (.var first) y.lift))
def edge (x y : GTerm n) : GFormula n :=
  conj (neg (same x y)) (ex (conj (witness 3 (.var first))
    (all (iff' (comm (.var first) (.var (Fin.succ first))) (iff' (comm (.var first) x.lift.lift) (comm (.var first) y.lift.lift))))))

@[simp] theorem eval_same (v : Fin n→G) (x y : GTerm n) :
    (same x y).eval v ↔ SameVertex (x.eval v) (y.eval v) := by
  simp only [same,eval,eval_iff,eval_comm,GTerm.eval,GTerm.eval_lift,first_zero,Fin.cons_zero,SameVertex]
@[simp] theorem eval_edge (v : Fin n→G) (x y : GTerm n) :
    (edge x y).eval v ↔ Incident (x.eval v) (y.eval v) := by
  simp only [edge,eval,eval_same,eval_ex,eval_witness,eval_iff,eval_comm,GTerm.eval,GTerm.eval_lift,first_zero,Fin.cons_zero,Fin.cons_succ,Incident]
end GFormula

/-- Full monadic second-order graph formulas, indexed by the numbers of free
individual and set variables. The two quantifiers range over vertices and every subset. -/
inductive MFormula : ℕ→ℕ→Type
  | equal {i j} (a b : Fin i) : MFormula i j
  | edge {i j} (a b : Fin i) : MFormula i j
  | mem {i j} (a : Fin i) (b : Fin j) : MFormula i j
  | neg {i j} (φ : MFormula i j) : MFormula i j
  | conj {i j} (φ ψ : MFormula i j) : MFormula i j
  | allV {i j} (φ : MFormula (i+1) j) : MFormula i j
  | allS {i j} (φ : MFormula i (j+1)) : MFormula i j
deriving Repr

namespace MFormula
open Element
def eval {V : Type*} (R : V→V→Prop) : {i j : ℕ}→MFormula i j→(Fin i→V)→(Fin j→Set V)→Prop
  | _,_,.equal a b,v,_=>v a=v b
  | _,_,.edge a b,v,_=>R (v a) (v b)
  | _,_,.mem a b,v,s=>v a∈s b
  | _,_,.neg φ,v,s=>¬φ.eval R v s
  | _,_,.conj φ ψ,v,s=>φ.eval R v s ∧ ψ.eval R v s
  | _,_,.allV φ,v,s=>∀a,φ.eval R (Fin.cons a v) s
  | _,_,.allS φ,v,s=>∀S : Set V,φ.eval R v (Fin.cons S s)

def translate : {i j n : ℕ}→MFormula i j→(Fin i→Fin n)→(Fin j→Fin n)→GFormula n
  | _,_,_,.equal a b,v,_=>.same (.var (v a)) (.var (v b))
  | _,_,_,.edge a b,v,_=>.edge (.var (v a)) (.var (v b))
  | _,_,_,.mem a b,v,s=>.neg (.comm (.var (s b)) (.var (v a)))
  | _,_,_,.neg φ,v,s=>.neg (φ.translate v s)
  | _,_,_,.conj φ ψ,v,s=>.conj (φ.translate v s) (ψ.translate v s)
  | _,_,_,.allV φ,v,s=>.all (.imp (.witness 5 (.var 0))
      (φ.translate (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s)))
  | _,_,_,.allS φ,v,s=>.all (φ.translate (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)))

theorem translate_correct {V : Type*} [LinearOrder V] {R : V→V→Prop} {i j n : ℕ}
    (φ : MFormula i j) (v : Fin i→Fin n) (s : Fin j→Fin n) (g : Fin n→Element R)
    (X : Fin i→V) (S : Fin j→Set V) (hX : ∀a,RepresentsVertex (g (v a)) (X a))
    (hS : ∀b z,S b z ↔ (g (s b)).bits z=true) :
    (φ.translate v s).eval g ↔ φ.eval (Linked R) X S := by
  induction φ generalizing n with
  | equal a b => exact (GFormula.eval_same ..).trans (vertex_equality (hX a) (hX b))
  | edge a b => exact (GFormula.eval_edge ..).trans (graph_recovery (hX a) (hX b))
  | mem a b =>
    change (¬Commute (g (s b)) (g (v a))) ↔ _
    rw [vertex_commute (hX a)]
    change (¬(g (s b)).bits (X a)=false) ↔ S b (X a)
    rw [Bool.not_eq_false];exact (hS b (X a)).symm
  | neg φ ih => exact not_congr (ih v s g X S hX hS)
  | conj φ ψ ih jh => exact and_congr (ih v s g X S hX hS) (jh v s g X S hX hS)
  | allV φ ih =>
    simp only [translate,GFormula.eval,GFormula.eval_imp,GFormula.eval_witness,GTerm.eval,Fin.cons_zero,eval]
    have step (z : V) (u : Element R) (uz : RepresentsVertex u z) :=
      ih (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s) (Fin.cons u g) (Fin.cons z X) S
        (by intro a;refine Fin.cases ?_ (fun i=>?_) a <;> simp [uz,hX])
        (by intro b t;simpa using hS b t)
    constructor
    · intro h z
      exact (step z (vertex z) (vertex_rep z)).mp (h (vertex z) ((vertices_iff _).mpr ⟨z,vertex_rep _⟩))
    · intro h u hu
      obtain ⟨z,uz⟩:=(vertices_iff _).mp hu
      exact (step z u uz).mpr (h z)
  | allS φ ih =>
    simp only [translate,GFormula.eval,eval]
    have step (T : Set V) (u : Element R) (uT : ∀z,T z↔u.bits z=true) :=
      ih (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)) (Fin.cons u g) X (Fin.cons T S)
        (by intro a;simpa using hX a)
        (by intro b z;refine Fin.cases ?_ (fun i=>?_) b <;> simp [uT,hS])
    constructor
    · classical
      intro h T
      exact (step T (sign fun z=>decide (z∈T)) (fun z=>by change z∈T ↔ decide (z∈T)=true;simp)).mp (h _)
    · intro h u
      exact (step {z|u.bits z=true} u (fun _=>Iff.rfl)).mpr (h _)

def sentence (φ : MFormula 0 0) : GFormula 0 := φ.translate Fin.elim0 Fin.elim0

theorem sentence_correct {V : Type*} [LinearOrder V] (R : V→V→Prop) (φ : MFormula 0 0) :
    φ.sentence.eval (Fin.elim0 : Fin 0→Element R) ↔ φ.eval (Linked R) Fin.elim0 Fin.elim0 :=
  translate_correct φ _ _ _ _ _ (fun a=>a.elim0) (fun a=>a.elim0)
end MFormula
end ProfiniteGraph
end

section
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
end

section
namespace ProfiniteGraph
/-- Both identities are evaluated in the group of all coherent paths. -/
def BoundedMetabelian (T : Tower) :=
  (∀g : T.limit,g^30=1) ∧ ∀g h u v : T.limit,Commute (g*h*g⁻¹*h⁻¹) (u*v*u⁻¹*v⁻¹)

end ProfiniteGraph
end

section
namespace ProfiniteGraph.Tower
variable (T : Tower)
abbrev Stage (n : ℕ) := (T.table n).Carrier

def down {m n : ℕ} (h : m≤n) : T.Stage n →* T.Stage m :=
  Nat.leRecOn (C:=fun k=>T.Stage k →* T.Stage m) h (fun {k} f=>f.comp (T.bond k)) (MonoidHom.id _)

@[simp] theorem down_refl (n : ℕ) : T.down (le_refl n)=MonoidHom.id _ := by simp [down,Nat.leRecOn_self]
@[simp] theorem down_succ {m n : ℕ} (h : m≤n) :
    T.down (Nat.le_succ_of_le h)=(T.down h).comp (T.bond n) := by exact Nat.leRecOn_succ h _

theorem down_trans {l m n : ℕ} (h : l≤m) (k : m≤n) (x : T.Stage n) :
    T.down h (T.down k x)=T.down (h.trans k) x := by
  induction n,k using Nat.le_induction with
  | base => simp
  | succ n k ih => rw [down_succ T k,down_succ T (h.trans k)];exact ih _

theorem down_onto {m n : ℕ} (h : m≤n) : Function.Surjective (T.down h) := by
  induction n,h using Nat.le_induction with
  | base => simpa using (Function.surjective_id : Function.Surjective (@id (T.Stage m)))
  | succ n h ih => rw [down_succ T h];exact ih.comp (T.onto n)

theorem eval_down (x : T.limit) {m n : ℕ} (h : m≤n) : T.down h (x.val n)=x.val m := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [down_succ T h,MonoidHom.comp_apply,x.property n,ih]

/-- Arbitrarily high finite solutions to a closed, projection-stable condition
give an actual path, without assuming the maps between solution sets are onto. -/
theorem compact_condition (P : ∀n,T.Stage n→Prop) (exists_at : ∀n,∃x,P n x)
    (stable : ∀{m n} (h : m≤n) x,P n x→P m (T.down h x)) :
    ∃x : T.limit,∀n,P n (x.val n) := by
  let A (n : ℕ):={x : T.Stage n // P n x}
  haveI (n : ℕ) : Finite (A n) := inferInstanceAs (Finite {x : T.Stage n // P n x})
  haveI (n : ℕ) : Nonempty (A n) := by obtain ⟨x,hx⟩:=exists_at n;exact ⟨⟨x,hx⟩⟩
  let π {m n : ℕ} (h : m≤n) (x : A n) : A m := ⟨_,stable h x.val x.property⟩
  obtain ⟨s,hs⟩:=exists_seq_forall_proj_of_forall_finite (α:=A) (fun h=>π h)
    (by intro i x;apply Subtype.ext;change T.down (le_refl i) x.val=x.val;simp)
    (by intro i j l h k x;exact Subtype.ext (T.down_trans h k x.val))
    (fun _ _=>Set.toFinite _)
  have coh (n : ℕ) : T.bond n (s (n+1)).val=(s n).val := by
    have H:=congrArg Subtype.val (hs (Nat.le_succ n))
    change T.down (Nat.le_succ n) (s (n+1)).val=(s n).val at H
    simpa only [down_succ T (le_refl n),down_refl,MonoidHom.comp_apply,MonoidHom.id_apply] using H
  exact ⟨⟨fun n=>(s n).val,coh⟩,fun n=>(s n).property⟩

def evalAt (n : ℕ) : T.limit →* T.Stage n where
  toFun x:=x.val n
  map_one':=rfl
  map_mul' _ _:=rfl

theorem eval_onto (m : ℕ) : Function.Surjective (T.evalAt m) := by
  intro v
  let P (n : ℕ) (x : T.Stage n):=∀h:m≤n,T.down h x=v
  have ex (n : ℕ) : ∃x,P n x := by
    by_cases h:m≤n
    · obtain ⟨x,hx⟩:=T.down_onto h v
      exact ⟨x,fun _=>hx⟩
    · exact ⟨1,fun h'=>False.elim (h h')⟩
  obtain ⟨x,hx⟩:=T.compact_condition P ex (fun h x px k=>by rw [T.down_trans k h];exact px _)
  exact ⟨x,by simpa [evalAt] using hx m (le_refl m)⟩

theorem differ_at {x y : T.limit} (ne : x≠y) : ∃ n,x.val n≠y.val n := by
  contrapose! ne;exact Subtype.ext (funext ne)

theorem differ_above {x y : T.limit} {m n : ℕ} (h : m≤n) (ne : x.val m≠y.val m) :
    x.val n≠y.val n := fun eq=>ne ((T.eval_down x h).symm.trans ((congrArg (T.down h) eq).trans (T.eval_down y h)))

end ProfiniteGraph.Tower
end

section
namespace ProfiniteGraph
variable {G H : Type*} [Group G] [Group H]
def conjug (g x : G) := g*x*g⁻¹
def SmallOrbit (x : G) := ∀g h : G,conjug g x=x ∨ conjug h x=x ∨ conjug g x=conjug h x

theorem witness_orbit (p : ℕ) (x : G) : Witness p x ↔ x^p=1 ∧ SmallOrbit x ∧ ∃g,conjug g x≠x := by
  constructor
  · rintro ⟨pw,g,diff,all⟩
    refine ⟨pw,fun a b=>?_,g,diff⟩
    rcases all a with ha|ha
    · exact Or.inl ha
    rcases all b with hb|hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (ha.trans hb.symm))
  · rintro ⟨pw,sm,g,diff⟩
    exact ⟨pw,g,diff,fun h=>(sm h g).imp_right (fun k=>k.resolve_left diff)⟩

@[simp] theorem map_conjug (f : G→*H) (g x : G) : f (conjug g x)=conjug (f g) (f x) := by simp [conjug]
theorem SmallOrbit.map {x : G} (sx : SmallOrbit x) (f : G→*H) (sur : Function.Surjective f) :
    SmallOrbit (f x) := by
  intro a b
  obtain ⟨g,rfl⟩:=sur a
  obtain ⟨h,rfl⟩:=sur b
  rcases sx g h with d|d|d
  · exact Or.inl (by simpa only [map_conjug] using congrArg f d)
  · exact Or.inr (Or.inl (by simpa only [map_conjug] using congrArg f d))
  · exact Or.inr (Or.inr (by simpa only [map_conjug] using congrArg f d))

theorem conjug_fixed (g x : G) : conjug g x=x ↔ Commute g x := mul_inv_eq_iff_eq_mul

theorem centralizer_visible (f : G→*H) (sur : Function.Surjective f) {x : G} (sm : SmallOrbit x)
    (moves : ∃u : H,conjug u (f x)≠f x) (g : G) : Commute g x ↔ Commute (f g) (f x) := by
  rw [←conjug_fixed,←conjug_fixed,←map_conjug]
  constructor
  · exact congrArg f
  · intro h
    obtain ⟨u,du⟩:=moves
    obtain ⟨y,rfl⟩:=sur u
    rw [←map_conjug] at du
    rcases sm g y with yes|eq|eq
    · exact yes
    · exact False.elim (du (congrArg f eq))
    · exact False.elim (du ((congrArg f eq).symm.trans h))

namespace Tower
variable (T : Tower)
/-- A name for a centralizer uses just one element of one finite table.
Availability quantifies only over levels and elements of finite groups. -/
def Available (p m : ℕ) (v : T.Stage m) := Witness p v ∧
  ∀n (h : m≤n),∃u : T.Stage n,T.down h u=v ∧ u^p=1 ∧ SmallOrbit u

theorem small_limit (x : T.limit) (small : ∀n,SmallOrbit (T.evalAt n x)) : SmallOrbit x := by
  intro g h
  by_contra! failure
  obtain ⟨i,di⟩:=T.differ_at failure.1
  obtain ⟨j,dj⟩:=T.differ_at failure.2.1
  obtain ⟨k,dk⟩:=T.differ_at failure.2.2
  let n:=max i (max j k)
  have f:=small n (T.evalAt n g) (T.evalAt n h)
  simp only [←map_conjug] at f
  rcases f with E|E|E
  · exact T.differ_above (le_max_left ..) di E
  · exact T.differ_above ((le_max_left ..).trans (le_max_right i _)) dj E
  · exact T.differ_above ((le_max_right ..).trans (le_max_right i _)) dk E

theorem available_iff (p m : ℕ) (v : T.Stage m) : T.Available p m v ↔
    Witness p v ∧ ∃x : T.limit,Witness p x ∧ T.evalAt m x=v ∧ ∀g,Commute g x ↔ Commute (T.evalAt m g) v := by
  constructor
  · rintro ⟨vw,lev⟩
    obtain ⟨vp,vs,moving⟩:=(witness_orbit p v).mp vw
    let P (n : ℕ) (u : T.Stage n):=u^p=1 ∧ SmallOrbit u ∧ ∀h:m≤n,T.down h u=v
    have ex (n : ℕ) : ∃u,P n u := by
      rcases le_total m n with h|h
      · obtain ⟨u,uv,up,us⟩:=lev n h
        exact ⟨u,up,us,fun _=>uv⟩
      · refine ⟨T.down h v,by rw [←map_pow,vp,map_one],vs.map _ (T.down_onto h),?_⟩
        intro rev;have eq:=Nat.le_antisymm h rev;subst n;simp
    have stable {i j : ℕ} (h : i≤j) (u : T.Stage j) (pu : P j u) : P i (T.down h u) := by
      exact ⟨by rw [←map_pow,pu.1,map_one],pu.2.1.map _ (T.down_onto h),fun k=>(T.down_trans k h u).trans (pu.2.2 _)⟩
    obtain ⟨x,proof⟩:=T.compact_condition P ex stable
    have at_m : T.evalAt m x=v := by simpa [evalAt] using (proof m).2.2 (le_refl m)
    have sm:=T.small_limit x (fun n=>(proof n).2.1)
    have mov : ∃u,conjug u (T.evalAt m x)≠T.evalAt m x := at_m ▸ moving
    refine ⟨vw,x,(witness_orbit ..).mpr ⟨?_,sm,?_⟩,at_m,fun g=>by simpa only [at_m] using centralizer_visible _ (T.eval_onto m) sm mov g⟩
    · apply Subtype.ext;funext n;exact (proof n).1
    · obtain ⟨u,hu⟩:=mov
      obtain ⟨g,rfl⟩:=T.eval_onto m u
      exact ⟨g,fun eq=>hu (by simpa only [map_conjug] using congrArg (T.evalAt m) eq)⟩
  · rintro ⟨w,x,wx,vx,_⟩
    obtain ⟨xp,xs,_⟩:=(witness_orbit ..).mp wx
    refine ⟨w,fun n h=>⟨T.evalAt n x,(T.eval_down x h).trans vx,?_,xs.map _ (T.eval_onto n)⟩⟩
    rw [←map_pow,xp,map_one]

theorem name_for_witness {p : ℕ} {x : T.limit} (w : Witness p x) :
    ∃m,T.Available p m (T.evalAt m x) ∧ ∀g : T.limit,Commute g x ↔ Commute (T.evalAt m g) (T.evalAt m x) := by
  obtain ⟨pw,sm,g,moved⟩:=(witness_orbit ..).mp w
  obtain ⟨m,visible⟩:=T.differ_at moved
  have mv : ∃u,conjug u (T.evalAt m x)≠T.evalAt m x :=
    ⟨T.evalAt m g,by rw [←map_conjug];exact visible⟩
  have finiteW : Witness p (T.evalAt m x) := (witness_orbit ..).mpr ⟨by rw [←map_pow,pw,map_one],sm.map _ (T.eval_onto m),mv⟩
  have full:=centralizer_visible _ (T.eval_onto m) sm mv
  exact ⟨m,(T.available_iff ..).mpr ⟨finiteW,x,w,rfl,full⟩,full⟩
end Tower
end ProfiniteGraph
end

section
namespace ProfiniteGraph
open Set MeasureTheory
/-- Borel predicates for the topology of the given parameter space. -/
def BP {X : Type*} [TopologicalSpace X] (P : X→Prop) := MeasurableSet[borel X] {x|P x}
namespace BP
variable {X D : Type*} [TopologicalSpace X] {P Q : X→Prop}

theorem observed [TopologicalSpace D] [DiscreteTopology D] (f : X→D) (hf : Continuous f) (p : D→Prop) :
    BP (fun x=>p (f x)) := by
  borelize X
  exact ((isOpen_discrete {d|p d}).preimage hf).measurableSet

theorem neg (h : BP P) : BP (fun x=>¬P x) := by
  borelize X
  exact (show MeasurableSet {x|P x} from h).compl
theorem both (h : BP P) (k : BP Q) : BP (fun x=>P x ∧ Q x) := @MeasurableSet.inter _ (borel X) _ _ h k
theorem some' {I : Type*} [Countable I] {P : I→X→Prop} (h : ∀i,BP (P i)) : BP (fun x=>∃i,P i x) := by
  borelize X
  unfold BP
  rw [show {x | ∃i,P i x}=⋃i,{x|P i x} by ext;simp]
  exact MeasurableSet.iUnion h
theorem every {I : Type*} [Countable I] {P : I→X→Prop} (h : ∀i,BP (P i)) : BP (fun x=>∀i,P i x) := by
  classical
  simpa only [not_exists_not] using (some' (fun i=>(h i).neg)).neg
theorem either (h : BP P) (k : BP Q) : BP (fun x=>P x ∨ Q x) := by
  borelize X
  exact (show MeasurableSet {x|P x} from h).union k
theorem iff' (h : BP P) (k : BP Q) : BP (fun x=>P x ↔ Q x) := by
  have eq : (fun x=>P x↔Q x)=(fun x=>(¬P x∨Q x) ∧ (¬Q x∨P x)) := by funext x;apply propext;tauto
  rw [eq];exact (h.neg.either k).both (k.neg.either h)

end BP

namespace Table
def val {A : Table} (x : A.Carrier) : ℕ := (x : Fin A.size).val
def get (A : Table) (x : ℕ) : A.Carrier := if h:x<A.size then (⟨x,h⟩ : Fin A.size) else A.unit
@[simp] theorem get_val (A : Table) (x : A.Carrier) : A.get (val x)=x := by
  cases x with | mk x h => unfold get val;simp [h];rfl
theorem val_get {A : Table} {x : ℕ} (hx : x<A.size) : val (A.get x)=x := by simp [val,get,hx]
theorem val_inj {A : Table} {x y : A.Carrier} : val x=val y ↔ x=y := ⟨Fin.ext,fun h=>h ▸ rfl⟩

instance : TopologicalSpace Table := ⊥
instance : DiscreteTopology Table := ⟨rfl⟩
end Table

namespace Tower
theorem cont_link (n : ℕ) : Continuous (fun T : Tower=>T.link n) :=
  (continuous_apply n).comp (continuous_induced_dom : Continuous Tower.link)
theorem cont_table (n : ℕ) : Continuous (fun T : Tower=>T.table n) :=
  (continuous_of_discreteTopology : Continuous (fun l : Link=>l.2.1)).comp (cont_link n)

def linkVal (l : Link) (x : ℕ) := Table.val (l.2.2 (l.1.get x))
def bondVal (T : Tower) (n x : ℕ) := linkVal (T.link n) x

theorem cont_bondVal {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (n : ℕ) {u : X→ℕ} (cu : Continuous u) : Continuous (fun x=>(T x).bondVal n (u x)) :=
  (continuous_of_discreteTopology : Continuous (fun z : Link×ℕ=>linkVal z.1 z.2)).comp (((cont_link n).comp cT).prodMk cu)

def descend (T : Tower) (m : ℕ) : ℕ→ℕ→ℕ
  | 0,x=>Table.val ((T.table m).get x)
  | k+1,x=>T.descend m k (T.bondVal (m+k) x)

theorem descend_eq (T : Tower) (m k x : ℕ) : T.descend m k x =
    Table.val (T.down (Nat.le_add_right m k) ((T.table (m+k)).get x)) := by
  induction k generalizing x with
  | zero => simp [descend]
  | succ k ih => rw [descend,ih,down_succ T (Nat.le_add_right m k)];simp [bondVal,linkVal,link];rfl

theorem cont_descend {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (m k : ℕ) {u : X→ℕ} (cu : Continuous u) : Continuous (fun x=>(T x).descend m k (u x)) := by
  induction k generalizing u with
  | zero =>
    exact (continuous_of_discreteTopology : Continuous (fun z : Table×ℕ=>Table.val (z.1.get z.2))).comp (((cont_table m).comp cT).prodMk cu)
  | succ k ih => exact ih (cont_bondVal cT _ cu)

abbrev Name := ℕ×ℕ
def named (T : Tower) (p : ℕ) (a : Name) := T.Available p a.1 ((T.table a.1).get a.2)
theorem borel_named {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (p : ℕ) (a : Name) : BP (fun x=>(T x).named p a) := by
  let m:=a.1
  let v:=a.2
  let pred (x : X) := Witness p (((T x).table m).get v) ∧ ∀ k : ℕ,∃ u : ℕ,
    (T x).descend m k u=Table.val (((T x).table m).get v) ∧
    (((T x).table (m+k)).get u)^p=1 ∧ SmallOrbit (((T x).table (m+k)).get u)
  have equiv : (fun x=>(T x).named p a)=pred := by
    funext x;apply propext
    constructor
    · rintro ⟨w,h⟩;refine ⟨w,fun k=>?_⟩
      obtain ⟨z,hz,pz,sz⟩:=h (m+k) (Nat.le_add_right m k)
      exact ⟨Table.val z,by simpa [descend_eq] using congrArg Table.val hz,by simpa using pz,by simpa using sz⟩
    · rintro ⟨w,h⟩
      refine ⟨w,fun n le=>?_⟩
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
      obtain ⟨u,hu,pu,su⟩:=h k
      exact ⟨_,Table.val_inj.mp (by simpa [descend_eq] using hu),pu,su⟩
  rw [equiv]
  apply BP.both (BP.observed (fun x=>(T x).table m) ((cont_table m).comp cT) (fun A=>Witness p (A.get v)))
  apply BP.every;intro k;apply BP.some';intro u
  have d:=cont_descend cT m k (continuous_const (y:=u))
  refine BP.both (BP.observed _ (d.prodMk ((cont_table m).comp cT)) (fun q : ℕ×Table=>q.1=Table.val (q.2.get v))) ?_
  exact BP.observed _ ((cont_table (m+k)).comp cT) (fun A=>(A.get u)^p=1 ∧ SmallOrbit (A.get u))

end Tower
end ProfiniteGraph
end

section
namespace ProfiniteGraph.Tower
variable (T : Tower)

def Represents (p : ℕ) (a : Name) (x : T.limit) := Witness p x ∧ ∀g : T.limit,
  Commute g x ↔ Commute (T.evalAt a.1 g) ((T.table a.1).get a.2)

theorem has_name {p : ℕ} {x : T.limit} (w : Witness p x) : ∃a : Name,T.named p a ∧ T.Represents p a x := by
  obtain ⟨m,name,vis⟩:=T.name_for_witness w
  refine ⟨(m,Table.val (T.evalAt m x)),?_,w,?_⟩
  · simpa [named] using name
  · simpa using vis

theorem has_element {p : ℕ} {a : Name} (good : T.named p a) : ∃x : T.limit,T.Represents p a x := by
  obtain ⟨_,x,w,_,vis⟩:=(T.available_iff ..).mp good
  exact ⟨x,w,vis⟩

def bitFrom (a : Name) (N u : ℕ) := Commute ((T.table a.1).get (T.descend a.1 (N-a.1) u)) ((T.table a.1).get a.2)

theorem borel_bitFrom {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a : Name) (N u : ℕ) :
    BP (fun x=>(F x).bitFrom a N u) :=
  BP.observed _ (((cont_table a.1).comp cf).prodMk (cont_descend cf a.1 (N-a.1) (continuous_const (y:=u))))
    (fun z : Table×ℕ=>Commute (z.1.get z.2) (z.1.get a.2))

theorem bitFrom_path (a : Name) {p N u : ℕ} (h : a.1≤N) {v : T.limit} (av : T.Represents p a v)
    (g : T.limit) (read : T.evalAt N g=(T.table N).get u) : T.bitFrom a N u ↔ Commute g v := by
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le h;subst N
  rw [bitFrom,Nat.add_sub_cancel_left,descend_eq,Table.get_val,←read]
  have H : T.down (Nat.le_add_right a.1 k) (T.evalAt (a.1+k) g)=T.evalAt a.1 g := T.eval_down g _
  rw [H];exact (av.2 g).symm

def agree (a b : Name) := ∀u : ℕ,T.bitFrom a (max a.1 b.1) u ↔ T.bitFrom b (max a.1 b.1) u
def parity (a b e : Name) :=
  ∀u : ℕ,T.bitFrom e (max e.1 (max a.1 b.1)) u ↔ (T.bitFrom a (max e.1 (max a.1 b.1)) u ↔ T.bitFrom b (max e.1 (max a.1 b.1)) u)
def adjacent (a b : Name) := ¬T.agree a b ∧ ∃e : Name,T.named 3 e ∧ T.parity a b e

theorem agree_correct {a b : Name} {x y : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y) :
    T.agree a b ↔ SameVertex x y := by
  let L:=max a.1 b.1
  have e (u : ℕ) (g : T.limit) (r : T.evalAt L g=(T.table L).get u) :=
    iff_congr (T.bitFrom_path a (le_max_left ..) ax g r) (T.bitFrom_path b (le_max_right ..) by' g r)
  constructor
  · intro h g
    exact (e (Table.val (T.evalAt L g)) g (Table.get_val ..).symm).mp (h _)
  · intro h u
    obtain ⟨g,hg⟩:=T.eval_onto L ((T.table L).get u)
    exact (e u g hg).mpr (h g)

theorem parity_correct {a b e : Name} {x y z : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y)
    (ez : T.Represents 3 e z) : T.parity a b e ↔ ∀g : T.limit,Commute g z ↔ (Commute g x ↔ Commute g y) := by
  let L:=max e.1 (max a.1 b.1)
  have ha : a.1≤L := (le_max_left ..).trans (le_max_right ..)
  have hb : b.1≤L := (le_max_right ..).trans (le_max_right ..)
  have eq (u : ℕ) (g : T.limit) (r : T.evalAt L g=(T.table L).get u) :=
    iff_congr (T.bitFrom_path e (le_max_left ..) ez g r) (iff_congr (T.bitFrom_path a ha ax g r) (T.bitFrom_path b hb by' g r))
  constructor
  · intro h g
    exact (eq (Table.val (T.evalAt L g)) g (Table.get_val ..).symm).mp (h _)
  · intro h u
    obtain ⟨g,hg⟩:=T.eval_onto L ((T.table L).get u)
    exact (eq u g hg).mpr (h g)

theorem adjacency_correct {a b : Name} {x y : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y) :
    T.adjacent a b ↔ Incident x y := by
  rw [adjacent,Incident,T.agree_correct ax by']
  apply and_congr_right;intro _
  constructor
  · rintro ⟨e,good,test⟩
    obtain ⟨z,ez⟩:=T.has_element good
    exact ⟨z,ez.1,(T.parity_correct ax by' ez).mp test⟩
  · rintro ⟨z,w,test⟩
    obtain ⟨e,good,ez⟩:=T.has_name w
    exact ⟨e,good,(T.parity_correct ax by' ez).mpr test⟩

theorem borel_agree {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a b : Name) :
    BP (fun x=>(F x).agree a b) := BP.every (fun u=>(borel_bitFrom cf a _ u).iff' (borel_bitFrom cf b _ u))
theorem borel_adjacent {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a b : Name) :
    BP (fun x=>(F x).adjacent a b) :=
  (borel_agree cf a b).neg.both (BP.some' (fun e=>(borel_named cf 3 e).both (BP.every (fun u=>
    (borel_bitFrom cf e _ u).iff' ((borel_bitFrom cf a _ u).iff' (borel_bitFrom cf b _ u))))))

end ProfiniteGraph.Tower
end

section
namespace ProfiniteGraph
abbrev Baire := ℕ→ℕ
namespace Tower
variable (T : Tower)
def encodePath (g : T.limit) (n : ℕ) := Table.val (T.evalAt n g)
def valid (u : Baire) := ∀n,u n<(T.table n).size ∧ T.bondVal n (u (n+1))=u n
theorem encode_valid (g : T.limit) : T.valid (T.encodePath g) := by
  intro n;refine ⟨((T.evalAt n g) : Fin _).isLt,?_⟩
  simp [encodePath,bondVal,linkVal,link,evalAt,g.property n]
def decode (u : Baire) (h : T.valid u) : T.limit :=
  ⟨fun n=>(T.table n).get (u n),fun n=>Table.val_inj.mp (by
    rw [Table.val_get (h n).1];exact (h n).2)⟩
theorem encode_decode (u : Baire) (h : T.valid u) : T.encodePath (T.decode u h)=u :=
  funext fun n=>Table.val_get (h n).1

def belongs (u : Baire) (a : Name) := ¬Commute ((T.table a.1).get (u a.1)) ((T.table a.1).get a.2)
theorem belongs_correct {a : Name} {v : T.limit} (ax : T.Represents 5 a v) (g : T.limit) :
    T.belongs (T.encodePath g) a ↔ ¬Commute g v := by
  rw [belongs,encodePath,Table.get_val,ax.2 g]

theorem borel_valid {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) {u : X→Baire} (cu : Continuous u) :
    BP (fun x=>(F x).valid (u x)) := by
  apply BP.every;intro n
  have read (n : ℕ) : Continuous (fun x=>u x n) := (continuous_apply n).comp cu
  apply BP.both
  · exact BP.observed _ ((read n).prodMk ((cont_table n).comp cf)) (fun z : ℕ×Table=>z.1<z.2.size)
  · exact BP.observed _ ((cont_bondVal cf n (read (n+1))).prodMk (read n)) (fun z : ℕ×ℕ=>z.1=z.2)

theorem borel_belongs {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) {u : X→Baire} (cu : Continuous u) (a : Name) :
    BP (fun x=>(F x).belongs (u x) a) :=
  BP.observed _ ((((cont_table a.1).comp cf)).prodMk ((continuous_apply a.1).comp cu))
    (fun z : Table×ℕ=>¬Commute (z.1.get z.2) (z.1.get a.2))

def interpret : {i j : ℕ}→MFormula i j→(Fin i→Name)→(Fin j→Baire)→Prop
  | _,_,.equal a b,v,_=>T.agree (v a) (v b)
  | _,_,.edge a b,v,_=>T.adjacent (v a) (v b)
  | _,_,.mem a b,v,s=>T.belongs (s b) (v a)
  | _,_,.neg φ,v,s=>¬interpret φ v s
  | _,_,.conj φ ψ,v,s=>interpret φ v s ∧ interpret ψ v s
  | _,_,.allV φ,v,s=>∀a : Name,T.named 5 a→interpret φ (Fin.cons a v) s
  | _,_,.allS φ,v,s=>∀y : Baire,T.valid y→interpret φ v (Fin.cons y s)

theorem interpret_correct {i j n : ℕ} (φ : MFormula i j) (v : Fin i→Fin n) (s : Fin j→Fin n)
    (g : Fin n→T.limit) (A : Fin i→Name) (Y : Fin j→Baire) (hA : ∀a,T.Represents 5 (A a) (g (v a)))
    (hY : ∀b,Y b=T.encodePath (g (s b))) : T.interpret φ A Y ↔ (φ.translate v s).eval g := by
  induction φ generalizing n with
  | equal a b => exact (T.agree_correct (hA a) (hA b)).trans (GFormula.eval_same g (.var (v a)) (.var (v b))).symm
  | edge a b => exact (T.adjacency_correct (hA a) (hA b)).trans (GFormula.eval_edge g (.var (v a)) (.var (v b))).symm
  | mem a b =>
    change T.belongs (Y b) (A a) ↔ ¬Commute (g (s b)) (g (v a))
    rw [hY];exact T.belongs_correct (hA a) _
  | neg φ ih => exact not_congr (ih v s g A Y hA hY)
  | conj φ ψ ih jh => exact and_congr (ih v s g A Y hA hY) (jh v s g A Y hA hY)
  | allV φ ih =>
    simp only [interpret,MFormula.translate,GFormula.eval,GFormula.eval_imp,GFormula.eval_witness,GTerm.eval,Fin.cons_zero]
    have step (a : Name) (u : T.limit) (ok : T.Represents 5 a u) :=
      ih (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s) (Fin.cons u g) (Fin.cons a A) Y
        (by intro k;refine Fin.cases ?_ (fun i=>?_) k <;> simp [ok,hA]) (by intro b;simpa using hY b)
    constructor
    · intro h u wu
      obtain ⟨a,wa,au⟩:=T.has_name wu
      exact (step a u au).mp (h a wa)
    · intro h a wa
      obtain ⟨u,au⟩:=T.has_element wa
      exact (step a u au).mpr (h u au.1)
  | allS φ ih =>
    simp only [interpret,MFormula.translate,GFormula.eval]
    have step (u : T.limit) :=
      ih (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)) (Fin.cons u g) A (Fin.cons (T.encodePath u) Y)
        (by intro k;simpa using hA k) (by intro b;refine Fin.cases ?_ (fun i=>?_) b <;> simp [hY])
    constructor
    · intro h u;exact (step u).mp (h _ (T.encode_valid u))
    · intro h y valid
      simpa only [T.encode_decode] using (step (T.decode y valid)).mpr (h _)

theorem interpret_sentence (φ : MFormula 0 0) : T.interpret φ Fin.elim0 Fin.elim0 ↔ T.satisfies φ.sentence :=
  T.interpret_correct φ _ _ _ _ _ (fun a=>a.elim0) (fun a=>a.elim0)
end Tower

namespace MFormula
inductive Matrix : {i j : ℕ}→MFormula i j→Prop
  | equal {i j} (a b : Fin i) : Matrix (equal (j:=j) a b)
  | edge {i j} (a b : Fin i) : Matrix (edge (j:=j) a b)
  | mem {i j} (a : Fin i) (b : Fin j) : Matrix (mem a b)
  | neg {i j} {φ : MFormula i j} : Matrix φ→Matrix φ.neg
  | conj {i j} {φ ψ : MFormula i j} : Matrix φ→Matrix ψ→Matrix (φ.conj ψ)
  | allV {i j} {φ : MFormula (i+1) j} : Matrix φ→Matrix φ.allV

theorem Matrix.borel {X : Type*} [TopologicalSpace X] {T : X→Tower} (cf : Continuous T)
    {i j : ℕ} {φ : MFormula i j} (hm : Matrix φ) (A : Fin i→Tower.Name) (Y : Fin j→X→Baire)
    (cy : ∀b,Continuous (Y b)) : BP (fun x=>(T x).interpret φ A (fun b=>Y b x)) := by
  induction hm with
  | equal a b => exact Tower.borel_agree cf _ _
  | edge a b => exact Tower.borel_adjacent cf _ _
  | mem a b => exact Tower.borel_belongs cf (cy b) _
  | neg _ ih => exact (ih A Y cy).neg
  | conj _ _ ih jh => exact (ih A Y cy).both (jh A Y cy)
  | allV _ ih =>
    apply BP.every;intro a
    have lhs:=Tower.borel_named cf 5 a
    have rhs:=ih (Fin.cons a A) Y cy
    convert lhs.neg.either rhs using 1
    funext x;apply propext;tauto

end MFormula
end ProfiniteGraph
end

section
namespace ProfiniteGraph
open MeasureTheory Set

theorem BP.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : Y→Prop}
    (h : BP P) {f : X→Y} (cf : Continuous f) : BP (fun x=>P (f x)) := by
  borelize X Y
  exact cf.measurable h

/-- The boldface projective hierarchy in projection/complement normal form.
Level zero is the Borel sets. Each positive level projects a complement
along Baire space, allowing arbitrary Borel parameters. -/
def SigmaLevel {X : Type} [TopologicalSpace X] : ℕ→(X→Prop)→Prop
  | 0,A=>BP A
  | k+1,A=>∃B : X×Baire→Prop,SigmaLevel k B ∧ ∀x,A x ↔ ∃y,¬B (x,y)

def PiLevel {X : Type} [TopologicalSpace X] (k : ℕ) (A : X→Prop) := SigmaLevel k (fun x=>¬A x)

theorem SigmaLevel.guards {X : Type} [TopologicalSpace X] {k : ℕ} {A E : X→Prop}
    (σ : SigmaLevel k A) (b : BP E) : SigmaLevel k (fun x=>E x ∧ A x) ∧ SigmaLevel k (fun x=>E x ∨ A x) := by
  induction k generalizing X with
  | zero => exact ⟨b.both σ,b.either σ⟩
  | succ k ih =>
    classical
    obtain ⟨B,hB,defn⟩:=σ
    obtain ⟨i,u⟩:=ih hB (b.neg.preimage (continuous_fst (Y:=Baire)))
    constructor
    · refine ⟨_,u,fun x=>?_⟩
      change (E x ∧ A x) ↔ ∃y,¬(¬E x ∨ B (x,y))
      rw [defn];simp only [not_or,not_not,exists_and_left]
    · refine ⟨_,i,fun x=>?_⟩
      change (E x ∨ A x) ↔ ∃y,¬(¬E x ∧ B (x,y))
      rw [defn];by_cases h:E x <;> simp [h]

def ContinuousHard {X : Type} [TopologicalSpace X] (k : ℕ) (A : X→Prop) :=
  ∀P : (ℕ→Bool)→Prop,SigmaLevel k P→∃f : (ℕ→Bool)→X,Continuous f ∧ ∀x,P x↔A (f x)

namespace MFormula
inductive Prefix : ℕ→{i j : ℕ}→MFormula i j→Prop
  | zero {i j} {φ : MFormula i j} (h : Matrix φ) : Prefix 0 φ
  | step {k i j} {φ : MFormula i (j+1)} (h : Prefix k φ) : Prefix (k+1) φ.allS.neg

theorem Prefix.upper {k i j : ℕ} {φ : MFormula i j} (h : Prefix k φ)
    {X : Type} [TopologicalSpace X] {T : X→Tower} (cf : Continuous T) (A : Fin i→Tower.Name)
    (Y : Fin j→X→Baire) (cy : ∀b,Continuous (Y b)) :
    SigmaLevel k (fun x=>(T x).interpret φ A (fun b=>Y b x)) := by
  induction h generalizing X with
  | zero mat => exact mat.borel cf A Y cy
  | @step k i j φ pre ih =>
    let F (z : X×Baire):=T z.1
    let W : Fin (j+1)→X×Baire→Baire:=Fin.cons Prod.snd (fun b z=>Y b z.1)
    have cW (b : Fin (j+1)) : Continuous (W b) := by
      refine Fin.cases continuous_snd (fun l=>(cy l).comp continuous_fst) b
    have s:=ih (cf.comp continuous_fst) A W cW
    have v:=Tower.borel_valid (cf.comp (continuous_fst (Y:=Baire))) continuous_snd
    refine ⟨_,(s.guards v.neg).2,fun x=>?_⟩
    change (¬∀y,(T x).valid y→(T x).interpret φ A (Fin.cons y (fun b=>Y b x))) ↔
      ∃y,¬(¬(T x).valid y∨(T x).interpret φ A (fun b=>W b (x,y)))
    have eq (y : Baire) : (fun b=>W b (x,y))=Fin.cons y (fun b=>Y b x) := by
      funext b;refine Fin.cases ?_ (fun _=>?_) b <;> rfl
    simp only [eq,not_forall,Classical.not_imp,not_or,not_not,exists_prop]

theorem Prefix.satisfaction {k : ℕ} {φ : MFormula 0 0} (h : Prefix k φ) :
    SigmaLevel k (fun T : Tower=>T.satisfies φ.sentence) := by
  have eq : (fun T : Tower=>T.satisfies φ.sentence)=(fun T=>T.interpret φ Fin.elim0 Fin.elim0) := by
    funext T;exact propext (T.interpret_sentence φ).symm
  rw [eq]
  have base := h.upper (X:=Tower) continuous_id Fin.elim0 (fun b=>b.elim0) (fun b=>b.elim0)
  convert base using 1
  funext T
  congr 1
  funext b;exact b.elim0

end MFormula
end ProfiniteGraph
end

section
namespace ProfiniteGraph
open Set MeasureTheory Filter
open scoped Topology
abbrev Cantor := ℕ→Bool
abbrev Moves (k : ℕ) := Fin k→Baire

def play : (k : ℕ)→(Moves k→Prop)→Prop
  | 0,F=>F Fin.elim0
  | k+1,F=>∃y : Baire,¬play k (fun v=>F (Fin.cons y v))

theorem play_congr (k : ℕ) {A B : Moves k→Prop} (same : ∀v,A v↔B v) : play k A ↔ play k B := by
  have h:=funext (fun v=>propext (same v));rw [h]

/-- Every positive boldface projective level has an alternating Baire-space
normal form with a closed terminal condition. -/
theorem closed_normal_form {X : Type} [TopologicalSpace X] [PolishSpace X] [T2Space X]
    {k : ℕ} {A : X→Prop} (h : SigmaLevel (k+1) A) :
    ∃C : Set (X×Moves (k+1)),IsClosed C ∧ ∀x,A x ↔ play (k+1) (fun v=>(x,v)∉C) := by
  induction k generalizing X with
  | zero =>
    obtain ⟨B,b,mat⟩:=h
    have bs : MeasurableSet[borel (X×Baire)] {z|¬B z} := BP.neg b
    borelize X
    have bs' : MeasurableSet {z : X×Baire|¬B z} := by rwa [BorelSpace.measurable_eq (α:=X×Baire)]
    have an:=bs'.analyticSet.image_of_continuous continuous_fst
    rw [AnalyticSet] at an
    rcases an with empty|⟨f,cf,eq⟩
    · refine ⟨∅,isClosed_empty,fun x=>?_⟩
      have nx:¬A x := by
        intro ax;obtain ⟨u,bu⟩:=(mat x).mp ax
        exact Set.notMem_empty x (empty ▸ (show x∈Prod.fst '' {z : X×Baire|¬B z} from ⟨(x,u),bu,rfl⟩))
      simp [play,nx]
    · let C : Set (X×Moves 1):={z|f (z.2 0)=z.1}
      refine ⟨C,isClosed_eq (cf.comp ((continuous_apply _).comp continuous_snd)) continuous_fst,fun x=>?_⟩
      have img : x∈Prod.fst '' {z : X×Baire|¬B z} ↔ A x := by
        rw [mat];constructor
        · rintro ⟨⟨a,w⟩,bw,rfl⟩;exact ⟨w,bw⟩
        · rintro ⟨w,bw⟩;exact ⟨(x,w),bw,rfl⟩
      rw [←img,←eq]
      simp [play,C,Set.mem_range]
  | succ k ih =>
    obtain ⟨B,b,mat⟩:=h
    obtain ⟨D,closed,game⟩:=ih b
    let peel (z : X×Moves (k+2)) : (X×Baire)×Moves (k+1):=((z.1,z.2 0),fun i=>z.2 i.succ)
    have cp : Continuous peel := (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)).prodMk
      (continuous_pi (fun i=>(continuous_apply _).comp continuous_snd))
    refine ⟨peel ⁻¹' D,closed.preimage cp,fun x=>?_⟩
    rw [mat];change (∃y,¬B (x,y)) ↔ ∃y,¬play (k+1) _
    apply exists_congr;intro y
    apply not_congr;rw [game];apply play_congr
    intro v
    simp [peel]

/-- A closed subset of the joint product is exactly characterized by its finite
coordinate restrictions. This holds even though the Baire coordinates are not compact. -/
def permits {k : ℕ} (C : Set (Cantor×Moves k)) (n : ℕ) (bits : Fin n→Bool) (moves : Fin k→Fin n→ℕ) :=
  ∃z∈C,(∀i : Fin n,z.1 i=bits i) ∧ ∀j (i : Fin n),z.2 j i=moves j i

theorem closed_prefix_test {k : ℕ} {C : Set (Cantor×Moves k)} (closed : IsClosed C) (x : Cantor) (v : Moves k) :
    (x,v)∈C ↔ ∀n,permits C n (fun i=>x i) (fun j i=>v j i) := by
  constructor
  · intro h n;exact ⟨(x,v),h,fun _=>rfl,fun _ _=>rfl⟩
  · intro h
    choose z cz first rest using h
    have t1 : Tendsto (fun n=>(z n).1) atTop (𝓝 x) := tendsto_pi_nhds.mpr (fun i=>
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop i] with n hn;exact (first n ⟨i,hn⟩).symm))
    have t2 : Tendsto (fun n=>(z n).2) atTop (𝓝 v) := tendsto_pi_nhds.mpr (fun j=>tendsto_pi_nhds.mpr (fun i=>
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop i] with n hn;exact (rest n j ⟨i,hn⟩).symm)))
    exact closed.mem_of_tendsto (t1.prodMk_nhds t2) (Eventually.of_forall cz)

end ProfiniteGraph
end

section
namespace ProfiniteGraph.MFormula
open Set
variable {i j : ℕ}
def truth : MFormula i j := allV (equal 0 0)
def exV (φ : MFormula (i+1) j) := neg (allV φ.neg)
def imp (φ ψ : MFormula i j) := (φ.conj ψ.neg).neg

@[simp] theorem eval_truth {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) :
    truth.eval R v s := by simp [truth,eval]
@[simp] theorem eval_exV {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (φ : MFormula (i+1) j) :
    (exV φ).eval R v s ↔ ∃x,φ.eval R (Fin.cons x v) s := by classical simp [exV,eval]
@[simp] theorem eval_imp {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (φ ψ : MFormula i j) :
    (imp φ ψ).eval R v s ↔ (φ.eval R v s→ψ.eval R v s) := by classical simp [imp,eval]

theorem matrix_truth : Matrix (truth : MFormula i j) := .allV (.equal ..)
theorem matrix_exV {φ : MFormula (i+1) j} (h : Matrix φ) : Matrix (exV φ) := .neg (.allV (.neg h))
theorem matrix_imp {φ ψ : MFormula i j} (h : Matrix φ) (k : Matrix ψ) : Matrix (imp φ ψ) := .neg (.conj h (.neg k))

def leaf (v : Fin i) : MFormula i j := exV ((edge v.succ 0).conj (allV (imp (edge v.succ.succ 0) (equal 0 (Fin.succ 0)))))
def Leaf {V} (R : V→V→Prop) (x : V) := ∃y,R x y ∧ ∀z,R x z→z=y
theorem eval_leaf {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (a : Fin i) :
    (leaf a).eval R v s ↔ Leaf R (v a) := by simp [leaf,eval_exV,eval,eval_imp,Leaf]
theorem matrix_leaf (a : Fin i) : Matrix (leaf (j:=j) a) :=
  matrix_exV (.conj (.edge ..) (.allV (matrix_imp (.edge ..) (.equal ..))))

def avoids (a : Fin i) : List (Fin i)→MFormula i j
  | []=>truth
  | b::bs=>(neg (equal a b)).conj (avoids a bs)
theorem eval_avoids {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (a : Fin i) (l : List (Fin i)) :
    (avoids a l).eval R v s ↔ v a∉l.map v := by induction l <;> simp [avoids,eval, *]
theorem matrix_avoids (a : Fin i) (l : List (Fin i)) : Matrix (avoids (j:=j) a l) := by
  induction l with | nil => exact matrix_truth | cons b bs ih => exact .conj (.neg (.equal ..)) ih

def countLeaves : (d : ℕ)→{i : ℕ}→Fin i→List (Fin i)→MFormula i j
  | 0,_,_,_=>truth
  | d+1,_,v,l=>exV ((edge v.succ 0).conj ((leaf 0).conj ((avoids 0 (l.map Fin.succ)).conj
      (countLeaves d v.succ (0::l.map Fin.succ)))))

def Picks {V} (P : V→Prop) : ℕ→List V→Prop
  | 0,_=>True
  | n+1,l=>∃x,P x ∧ x∉l ∧ Picks P n (x::l)

theorem eval_countLeaves {V} (R : V→V→Prop) (s : Fin j→Set V) (d : ℕ) {i : ℕ} (v : Fin i→V) (x : Fin i) (l : List (Fin i)) :
    (countLeaves d x l).eval R v s ↔ Picks (fun y=>R (v x) y ∧ Leaf R y) d (l.map v) := by
  induction d generalizing i with
  | zero => simp [countLeaves,Picks]
  | succ d ih =>
    simp only [countLeaves,eval_exV,eval,eval_leaf,eval_avoids,Fin.cons_succ,Fin.cons_zero,ih,Picks,List.map_cons,List.map_map]
    apply exists_congr;intro y
    have list : List.map ((Fin.cons y v) ∘ Fin.succ) l=l.map v := rfl
    simp only [list,and_assoc]

theorem matrix_countLeaves (d : ℕ) {i : ℕ} (x : Fin i) (l : List (Fin i)) : Matrix (countLeaves (j:=j) d x l) := by
  induction d generalizing i with
  | zero => exact matrix_truth
  | succ d ih => exact matrix_exV (.conj (.edge ..) (.conj (matrix_leaf _) (.conj (matrix_avoids ..) (ih ..))))

def tag (d : ℕ) (a : Fin i) : MFormula i j := (countLeaves d a []).conj (neg (countLeaves (d+1) a []))
theorem matrix_tag (d : ℕ) (a : Fin i) : Matrix (tag (j:=j) d a) := .conj (matrix_countLeaves ..) (.neg (matrix_countLeaves ..))

theorem picks_embeddings {V : Type*} {P : V→Prop} (n : ℕ) (l : List V) : Picks P n l ↔
    ∃ f : Fin n→V,Function.Injective f ∧ ∀i,P (f i) ∧ f i∉l := by
  induction n generalizing l with
  | zero => exact ⟨fun _=>⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩,fun _=>trivial⟩
  | succ n ih =>
    constructor
    · rintro ⟨x,px,nx,rest⟩
      obtain ⟨f,inj,ok⟩:=(ih _).mp rest
      have diff : x∉range f := by rintro ⟨i,rfl⟩;exact (ok i).2 (.head _)
      refine ⟨Fin.cons x f,Fin.cons_injective_of_injective diff inj,?_⟩
      intro i
      exact Fin.cases ⟨px,nx⟩ (fun i=>⟨(ok i).1,fun hin=>(ok i).2 (.tail _ hin)⟩) i
    · rintro ⟨f,inj,ok⟩
      refine ⟨f 0,(ok 0).1,(ok 0).2,(ih _).mpr ⟨fun i=>f i.succ,inj.comp (Fin.succ_injective n),?_⟩⟩
      intro i;refine ⟨(ok _).1,?_⟩
      simp only [List.mem_cons,not_or]
      exact ⟨fun h=>Fin.succ_ne_zero _ (inj h),(ok _).2⟩
end ProfiniteGraph.MFormula
end

section
namespace ProfiniteGraph.Tagged
open Set MFormula
abbrev Node (C : Type*) := C ⊕ (C×ℕ)
variable {C : Type*} (R : C→C→Prop) (tagSize : C→ℕ)

def edge : Node C→Node C→Prop
  | .inl a,.inl b=>R a b
  | .inl a,.inr (b,k)=>a=b ∧ k<tagSize b
  | .inr (b,k),.inl a=>a=b ∧ k<tagSize b
  | .inr _,.inr _=>False

theorem symmetric (r : Symmetric R) : Symmetric (edge R tagSize) := by
  rintro (a|⟨a,i⟩) (b|⟨b,j⟩) h <;> first | exact r h | exact h
theorem loopless (r : ∀c,¬R c c) : ∀x,¬edge R tagSize x x := by
  rintro (a|⟨a,i⟩) <;> first | exact r a | exact id

variable (two : ∀c,2≤tagSize c)
include two
theorem core_not_leaf (c : C) : ¬Leaf (edge R tagSize) (.inl c) := by
  rintro ⟨w,_,only⟩
  have z:=only (.inr (c,0)) (show edge R tagSize _ _ from ⟨rfl,by have := two c;omega⟩)
  have o:=only (.inr (c,1)) (show edge R tagSize _ _ from ⟨rfl,two c⟩)
  exact (by simpa using z.trans o.symm : False)

omit two in
theorem peripheral_leaf (c : C) (k : ℕ) : Leaf (edge R tagSize) (.inr (c,k)) ↔ k<tagSize c := by
  constructor
  · rintro ⟨(d|⟨d,j⟩),h,rest⟩
    · exact h.2
    · exact h.elim
  · intro h
    refine ⟨.inl c,⟨rfl,h⟩,?_⟩
    rintro (d|e) he
    · exact congrArg Sum.inl he.1
    · exact he.elim

def size : Node C→ℕ
  | .inl c=>tagSize c
  | .inr _=>0

def leafIndex (x : Node C) : {y : Node C // edge R tagSize x y ∧ Leaf (edge R tagSize) y} ≃ Fin (size tagSize x) := by
  cases x with
  | inl c =>
    have surj : Function.Surjective (fun i : Fin (tagSize c) =>
        (⟨.inr (c,i.val),⟨rfl,i.isLt⟩,(peripheral_leaf R tagSize c i.val).mpr i.isLt⟩ :
          {y : Node C // edge R tagSize (.inl c) y ∧ Leaf (edge R tagSize) y})) := by
      rintro ⟨(v|⟨v,k⟩),h,l⟩
      · exact (core_not_leaf R tagSize two v l).elim
      · obtain ⟨rfl,lt⟩:=h
        exact ⟨⟨k,lt⟩,rfl⟩
    exact (Equiv.ofBijective _ ⟨fun i j eq=>Fin.ext (congrArg (fun y=>match Subtype.val y with | Sum.inl _=>0 | .inr (_,k)=>k) eq),surj⟩).symm
  | inr q =>
    let A:={y : Node C // edge R tagSize (.inr q) y ∧ Leaf (edge R tagSize) y}
    have emp : IsEmpty A := ⟨by rintro ⟨(v|w),h,l⟩;exact (core_not_leaf R tagSize two v l).elim;exact h.elim⟩
    exact ⟨fun y=>emp.false y |>.elim,Fin.elim0,fun y=>(emp.false y).elim,fun i=>i.elim0⟩

theorem tag_recognition {i j : ℕ} (d : ℕ) (v : Fin i→Node C) (s : Fin j→Set (Node C)) (a : Fin i) :
    (MFormula.tag d a).eval (edge R tagSize) v s ↔ d=size tagSize (v a) := by
  let e:=leafIndex R tagSize two (v a)
  have each (k : ℕ) : (countLeaves k a []).eval (edge R tagSize) v s ↔ k≤size tagSize (v a) := by
    rw [eval_countLeaves,picks_embeddings]
    constructor
    · rintro ⟨f,inj,p⟩
      let q (r : Fin k):=e ⟨f r,(p r).1⟩
      have qi : Function.Injective q := fun l r h=>inj (congrArg Subtype.val (e.injective h))
      simpa using Fintype.card_le_of_injective q qi
    · intro hk
      let f (l : Fin k):=(e.symm (Fin.castLE hk l)).val
      exact ⟨f,(Subtype.val_injective.comp e.symm.injective).comp (Fin.castLE_injective hk),
        fun l=>⟨(e.symm (Fin.castLE hk l)).property,by simp⟩⟩
  change (_ ∧ ¬_) ↔ _
  rw [each,each];omega

end ProfiniteGraph.Tagged
end

section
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
end

section
namespace ProfiniteGraph.Arena
open MFormula Set
variable {k i s : ℕ}
abbrev Rv (j : Fin k) (n : ℕ) : Vertex k := .inl (row j n)
abbrev Cv (j : Fin k) (n a : ℕ) : Vertex k := .inl (cell j n a)
abbrev Tv (n : ℕ) (a : Fin k→Fin n→ℕ) : Vertex k := .inl (test n a)

def rowLabel (j : Fin k) (u : Fin i) : MFormula i s := tag (4+3*j.val) u
def zeroLabel (j : Fin k) (u : Fin i) : MFormula i s := tag (5+3*j.val) u
def cellLabel (j : Fin k) (u : Fin i) : MFormula i s :=
  ((zeroLabel j u).neg.conj (tag (6+3*j.val) u).neg).neg

variable (C : Set (Cantor×Moves k)) (x : Cantor)
private theorem row_size (j : Fin k) (w : Vertex k) : 4+3*j.val=Tagged.size (tagSize C x) w ↔ ∃n,w=Rv j n := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Rv,row,Fin.ext_iff];omega
  · simp [Tagged.size,tagSize,Rv,Cv,row,cell];split <;> omega
  · simp [Tagged.size,tagSize,Rv,row];split <;> omega
  · simp [Tagged.size,Rv] <;> omega
private theorem zero_size (j : Fin k) (w : Vertex k) : 5+3*j.val=Tagged.size (tagSize C x) w ↔ ∃n,w=Cv j n 0 := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Cv,cell];omega
  · simp [Tagged.size,tagSize,Cv,cell,Fin.ext_iff];split <;> rename_i h <;> simp [h] <;> omega
  · simp [Tagged.size,tagSize,Cv,cell];split <;> omega
  · simp [Tagged.size,Cv] <;> omega
private theorem full_size (j : Fin k) (w : Vertex k) :
    (5+3*j.val=Tagged.size (tagSize C x) w ∨ 6+3*j.val=Tagged.size (tagSize C x) w) ↔ ∃n v,w=Cv j n v := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Cv,cell];omega
  · simp [Tagged.size,tagSize,Cv,cell,Fin.ext_iff];split <;> omega
  · simp [Tagged.size,tagSize,Cv,cell];split <;> omega
  · simp [Tagged.size,Cv] <;> omega
private theorem test_size (w : Vertex k) :
    2=Tagged.size (tagSize C x) w ↔ ∃n a,w=Tv n a ∧ ¬permits C n (fun l=>x l) a := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Tv,test];omega
  · simp [Tagged.size,tagSize,Tv,test];split <;> omega
  · constructor
    · intro h
      refine ⟨n,a,rfl,?_⟩
      intro perm
      simp [Tagged.size,tagSize,perm] at h
    · rintro ⟨m,b,h,nb⟩
      have e : (Sigma.mk (β:=fun n=>Fin k→Fin n→ℕ) n a)=⟨m,b⟩ := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))
      cases e
      simp [Tagged.size,tagSize,nb]
  · simp [Tagged.size,Tv]

variable (v : Fin i→Vertex k) (W : Fin s→Set (Vertex k)) (j : Fin k) (a : Fin i)
theorem eval_row : (rowLabel j a).eval (edge C x) v W ↔ ∃n,v a=Rv j n :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (row_size C x j _)
theorem eval_zero : (zeroLabel j a).eval (edge C x) v W ↔ ∃n,v a=Cv j n 0 :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (zero_size C x j _)
theorem eval_cell : (cellLabel j a).eval (edge C x) v W ↔ ∃n b,v a=Cv j n b := by
  classical
  change (¬(¬_ ∧ ¬_)) ↔ _
  rw [←full_size C x j (v a)]
  simp only [zeroLabel,Tagged.tag_recognition _ _ (two C x),not_and_or,not_not]
theorem eval_test : (tag 2 a).eval (edge C x) v W ↔ ∃n z,v a=Tv n z ∧ ¬permits C n (fun l=>x l) z :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (test_size C x _)

@[simp] theorem row_cell_edge (j l : Fin k) (n m b : ℕ) : edge C x (Rv j n) (Cv l m b) ↔ j=l ∧ n=m := Iff.rfl
@[simp] theorem test_cell_edge (n) (a : Fin k→Fin n→ℕ) (j : Fin k) (m b : ℕ) :
    edge C x (Tv n a) (Cv j m b) ↔ ∃i : Fin n,i.val=m ∧ a j i=b := Iff.rfl
end ProfiniteGraph.Arena
end

section
namespace ProfiniteGraph.Arena
open MFormula Set
variable {k i s : ℕ}

def candidate (j : Fin k) (r u : Fin i) (b : Fin s) : MFormula i s :=
  (MFormula.edge r u).conj ((cellLabel j u).conj (.mem u b))

def uniqueCell (j : Fin k) (r : Fin i) (b : Fin s) : MFormula i s :=
  exV ((candidate j r.succ 0 b).conj (.allV (imp (candidate j r.succ.succ 0 b) (.equal 0 (Fin.succ 0)))))

def good (j : Fin k) (b : Fin s) : MFormula i s :=
  .allV (imp (rowLabel j 0) (uniqueCell j 0 b))

def readCell (j : Fin k) (u : Fin i) (b : Fin s) : MFormula i s :=
  (imp (good j b) (.mem u b)).conj (imp (good j b).neg (zeroLabel j u))

def Good (j : Fin k) (W : Set (Vertex k)) := ∀n,∃!a,Cv j n a∈W
def decode (j : Fin k) (W : Set (Vertex k)) (n : ℕ) : ℕ := by
  classical exact if h : Good j W then Classical.choose (h n).exists else 0

theorem decode_onto (j : Fin k) : Function.Surjective (decode j) := by
  classical
  intro f
  let W : Set (Vertex k):={u|∃n,u=Cv j n (f n)}
  have picked (n a : ℕ) : Cv j n a∈W ↔ a=f n := by simp [W,Cv,cell]
  have h : Good j W := fun n=>⟨f n,(picked ..).2 rfl,fun _ hv=>(picked ..).1 hv⟩
  refine ⟨W,funext (fun n=>?_)⟩
  simp only [decode,dif_pos h]
  exact (picked ..).mp (Classical.choose_spec (h n).exists)

theorem candidate_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (r u : Fin i) (b : Fin s) {n} (hr : v r=Rv j n) :
    (candidate j r u b).eval (edge C x) v S ↔ ∃a,v u=Cv j n a ∧ Cv j n a∈S b := by
  change (edge C x (v r) (v u) ∧ (cellLabel j u).eval _ v S ∧ v u∈S b) ↔ _
  rw [hr,eval_cell];constructor
  · rintro ⟨e,⟨m,a,hm⟩,hs⟩;rw [hm,row_cell_edge] at e;rw [hm] at hs;exact e.2 ▸ ⟨a,hm,hs⟩
  · rintro ⟨a,h,hs⟩;rw [h];exact ⟨⟨rfl,rfl⟩,⟨n,a,rfl⟩,hs⟩

theorem unique_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (r : Fin i) (b : Fin s) {n} (hr : v r=Rv j n) :
    (uniqueCell j r b).eval (edge C x) v S ↔ ∃!a,Cv j n a∈S b := by
  have one (w : Vertex k) : (candidate j r.succ 0 b).eval (edge C x) (Fin.cons w v) S ↔
      ∃a,w=Cv j n a ∧ Cv j n a∈S b := candidate_eval C x _ S j r.succ 0 b hr
  have two' (w y : Vertex k) : (candidate j r.succ.succ 0 b).eval (edge C x) (Fin.cons y (Fin.cons w v)) S ↔
      ∃a,y=Cv j n a ∧ Cv j n a∈S b := candidate_eval C x _ S j r.succ.succ 0 b hr
  simp only [uniqueCell,eval_exV,MFormula.eval,eval_imp,one,two',Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨u,⟨a,hu,ha⟩,uniq⟩
    refine ⟨a,ha,fun l hl=>?_⟩
    have eq: Cv j n l=Cv j n a := (uniq _ ⟨l,rfl,hl⟩).trans hu
    simpa [Cv,cell] using eq
  · rintro ⟨a,ha,uniq⟩
    refine ⟨Cv j n a,⟨a,rfl,ha⟩,?_⟩
    rintro u ⟨v,rfl,hv⟩;rw [uniq v hv]

theorem good_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (b : Fin s) :
    (good j b).eval (edge C x) v S ↔ Good j (S b) := by
  simp only [good,MFormula.eval,eval_imp,eval_row,Fin.cons_zero]
  constructor
  · intro h n
    exact (unique_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (h (Rv j n) ⟨n,rfl⟩)
  · rintro h u ⟨n,rfl⟩
    exact (unique_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mpr (h n)

theorem read_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (u : Fin i) (b : Fin s) {n a}
    (hu : v u=Cv j n a) : (readCell j u b).eval (edge C x) v S ↔ a=decode j (S b) n := by
  classical
  simp only [readCell,MFormula.eval,eval_imp,eval_zero,good_eval,hu]
  by_cases h : Good j (S b)
  · simp only [h,not_true_eq_false,false_implies,true_implies,and_true,decode,dif_pos]
    constructor
    · intro ha;exact (h n).unique ha (Classical.choose_spec (h n).exists)
    · rintro rfl;exact Classical.choose_spec (h n).exists
  · simp [h,decode,Cv,cell]

theorem matrix_cell (j : Fin k) (u : Fin i) : Matrix (cellLabel (s:=s) j u) := .neg (.conj (.neg (matrix_tag ..)) (.neg (matrix_tag ..)))
theorem matrix_candidate (j : Fin k) (r u : Fin i) (b : Fin s) : Matrix (candidate j r u b) :=
  .conj (.edge ..) (.conj (matrix_cell ..) (.mem ..))
theorem matrix_good (j : Fin k) (b : Fin s) : Matrix (good (i:=i) j b) :=
  .allV (matrix_imp (matrix_tag ..) (matrix_exV (.conj (matrix_candidate ..)
    (.allV (matrix_imp (matrix_candidate ..) (.equal ..))))))
theorem matrix_read (j : Fin k) (u : Fin i) (b : Fin s) : Matrix (readCell j u b) :=
  .conj (matrix_imp (matrix_good ..) (.mem ..)) (matrix_imp (.neg (matrix_good ..)) (matrix_tag ..))
end ProfiniteGraph.Arena
end

section
namespace ProfiniteGraph
open Set

def playWith (W : Type) : (k : ℕ)→((Fin k→W)→Prop)→Prop
  | 0,F=>F Fin.elim0
  | k+1,F=>∃y : W,¬playWith W k (fun v=>F (Fin.cons y v))

theorem playWith_decode {W : Type} (k : ℕ) (d : Fin k→W→Baire) (onto : ∀i,Function.Surjective (d i))
    (F : Moves k→Prop) : playWith W k (fun w=>F (fun i=>d i (w i))) ↔ play k F := by
  induction k with
  | zero =>
    change F _ ↔ F _
    have eq : (fun i : Fin 0=>d i (Fin.elim0 i))=Fin.elim0 := funext (fun i=>i.elim0)
    rw [eq]
  | succ k ih =>
    change (∃w,¬playWith W k _) ↔ ∃b,¬play k _
    have single (w : W) : playWith W k (fun v=>F (fun i=>d i ((Fin.cons w v : Fin (k+1)→W) i))) ↔
        play k (fun v=>F (Fin.cons (d 0 w) v)) := by
      have eq (v : Fin k→W) : (fun i=>d i ((Fin.cons w v : Fin (k+1)→W) i))=Fin.cons (d 0 w) (fun i=>d i.succ (v i)) := by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      simp only [eq];exact ih _ (fun i=>onto i.succ) (fun v=>F (Fin.cons (d 0 w) v))
    constructor
    · rintro ⟨w,h⟩;exact ⟨d 0 w,mt (single w).mpr h⟩
    · rintro ⟨b,h⟩;obtain ⟨w,rfl⟩:=onto 0 b;exact ⟨w,mt (single w).mp h⟩

namespace MFormula
abbrev Terminal (s k : ℕ) := ∀{m : ℕ},(Fin s→Fin m)→(Fin k→Fin m)→MFormula 0 m

def bindGame : (k : ℕ)→{s : ℕ}→Terminal s k→MFormula 0 s
  | 0,_,mat=>mat id Fin.elim0
  | k+1,s,mat=>(bindGame k (s:=s+1) (fun old rest=>mat (old ∘ Fin.succ) (Fin.cons (old 0) rest))).allS.neg

theorem prefix_bindGame (k : ℕ) {s : ℕ} (mat : Terminal s k)
    (ok : ∀{m : ℕ} (a : Fin s→Fin m) (b : Fin k→Fin m),Matrix (mat a b)) : Prefix k (bindGame k mat) := by
  induction k generalizing s with
  | zero => exact .zero (ok ..)
  | succ k ih => exact .step (ih _ (fun a b=>ok ..))

theorem eval_bindGame {V : Type} (R : V→V→Prop) (k : ℕ) {s : ℕ} (mat : Terminal s k)
    (P : (Fin s→Set V)→(Fin k→Set V)→Prop)
    (sem : ∀{m : ℕ} (a : Fin s→Fin m) (b : Fin k→Fin m) (Z : Fin m→Set V),
       (mat a b).eval R Fin.elim0 Z ↔ P (Z ∘ a) (Z ∘ b)) (S : Fin s→Set V) :
    (bindGame k mat).eval R Fin.elim0 S ↔ playWith (Set V) k (P S) := by
  induction k generalizing s with
  | zero =>
    have eq : S ∘ (Fin.elim0 : Fin 0→Fin s)=Fin.elim0 := funext (fun i=>i.elim0)
    simpa only [bindGame,playWith,Function.comp_id,eq] using sem id Fin.elim0 S
  | succ k ih =>
    classical
    let N : Terminal (s+1) k:=fun a b=>mat (a ∘ Fin.succ) (Fin.cons (a 0) b)
    change (¬∀W,(bindGame k N).eval R Fin.elim0 (Fin.cons W S)) ↔ ∃W,¬playWith (Set V) k _
    rw [not_forall];apply exists_congr;intro W;apply not_congr
    let Q (old : Fin (s+1)→Set V) (new : Fin k→Set V):=P (old ∘ Fin.succ) (Fin.cons (old 0) new)
    have sem' {m} (a : Fin (s+1)→Fin m) (b : Fin k→Fin m) (Z : Fin m→Set V) :
        (N a b).eval R Fin.elim0 Z ↔ Q (Z ∘ a) (Z ∘ b) := by
      have eq : Z ∘ Fin.cons (a 0) b=Fin.cons (Z (a 0)) (Z ∘ b) := by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      simpa only [N,Q,Function.comp_apply,eq,Function.comp_assoc] using sem (a ∘ Fin.succ) (Fin.cons (a 0) b) Z
    exact ih N Q (@sem') (Fin.cons W S)
end MFormula
end ProfiniteGraph
end

section
namespace ProfiniteGraph
open Set
namespace MFormula

def every {i s : ℕ} : (k : ℕ)→(Fin k→MFormula i s)→MFormula i s
  | 0,_=>truth
  | k+1,f=>(f 0).conj (every k (fun a=>f a.succ))

theorem eval_every {V : Type} {i s : ℕ} (R : V→V→Prop) (v : Fin i→V) (S : Fin s→Set V)
    (k : ℕ) (f : Fin k→MFormula i s) : (every k f).eval R v S ↔ ∀j,(f j).eval R v S := by
  induction k with
  | zero => exact ⟨fun _ j=>j.elim0,fun _=>eval_truth ..⟩
  | succ k ih => simp [every,eval,ih,Fin.forall_fin_succ]

theorem matrix_every {i s : ℕ} (k : ℕ) (f : Fin k→MFormula i s) (h : ∀j,Matrix (f j)) : Matrix (every k f) := by
  induction k with
  | zero => exact matrix_truth
  | succ k ih => exact .conj (h 0) (ih _ (fun l=>h l.succ))

theorem eval_relabel {V U : Type} (e : V ≃ U) (R : V→V→Prop) (Q : U→U→Prop)
    (matchEdges : ∀x y,Q (e x) (e y) ↔ R x y) {i s : ℕ} (φ : MFormula i s)
    (v : Fin i→V) (S : Fin s→Set V) (w : Fin i→U) (T : Fin s→Set U)
    (vert : ∀a,w a=e (v a)) (sets : ∀b u,e u∈T b ↔ u∈S b) :
    φ.eval Q w T ↔ φ.eval R v S := by
  induction φ with
  | equal a b => simp [eval,vert]
  | edge a b => simp [eval,vert,matchEdges]
  | mem a b => simpa only [eval,vert] using sets b (v a)
  | neg f ih => exact not_congr (ih _ _ _ _ vert sets)
  | conj f g ih jh => exact and_congr (ih _ _ _ _ vert sets) (jh _ _ _ _ vert sets)
  | allV f ih =>
    have each (x : V) : f.eval Q (Fin.cons (e x) w) T ↔ f.eval R (Fin.cons x v) S :=
      ih _ _ _ _ (fun a=>Fin.cases rfl (fun b=>vert b) a) sets
    exact ⟨fun h x=>(each x).mp (h _), fun h u=>by obtain ⟨x,rfl⟩:=e.surjective u;exact (each x).mpr (h _)⟩
  | allS f ih =>
    have each (A : Set V) (B : Set U) (eq : ∀x,e x∈B↔x∈A) :
        f.eval Q w (Fin.cons B T) ↔ f.eval R v (Fin.cons A S) :=
      ih _ _ _ _ vert (fun b=>Fin.cases eq (fun l=>sets l) b)
    constructor
    · intro h A;exact (each A (e '' A) (by simp)).mp (h _)
    · intro h B;exact (each (e ⁻¹' B) B (fun _=>Iff.rfl)).mpr (h _)
end MFormula

namespace Arena
open MFormula
variable {i s k : ℕ}
def agrees (j : Fin k) (u : Fin i) (b : Fin s) : MFormula i s :=
  .allV (imp ((MFormula.edge u.succ 0).conj (cellLabel j 0)) (readCell j 0 b))

def terminal (idx : Fin k→Fin s) : MFormula 0 s :=
  exV ((tag 2 0).conj (every k (fun j=>agrees j 0 (idx j))))
def sentence (k : ℕ) : MFormula 0 0 := bindGame k (fun _ b=>terminal b)

theorem terminal_prefix (k : ℕ) : Prefix k (sentence k) := by
  apply prefix_bindGame;intro m a b
  exact matrix_exV (.conj (matrix_tag ..) (matrix_every _ _ (fun j=>
    .allV (matrix_imp (.conj (.edge ..) (matrix_cell ..)) (matrix_read ..)))))

variable (C : Set (Cantor×Moves k)) (x : Cantor)
theorem agrees_eval (v : Fin i→Vertex k) (S : Fin s→Set (Vertex k)) (j : Fin k) (u : Fin i) (b : Fin s)
    {n} {a : Fin k→Fin n→ℕ} (hu : v u=Tv n a) : (agrees j u b).eval (edge C x) v S ↔
    ∀l : Fin n,a j l=decode j (S b) l := by
  simp only [agrees,MFormula.eval,eval_imp,eval_cell,Fin.cons_succ,Fin.cons_zero,hu]
  constructor
  · intro h l
    have e : edge C x (Tv n a) (Cv j l (a j l)) := ⟨l,rfl,rfl⟩
    exact (read_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (h _ ⟨e,⟨l.val,a j l,rfl⟩⟩)
  · rintro h w ⟨e,m,b',rfl⟩
    obtain ⟨l,rfl,rfl⟩:=e
    exact (read_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mpr (h l)

theorem eval_terminal (closed : IsClosed C) (idx : Fin k→Fin s) (S : Fin s→Set (Vertex k)) :
    (terminal idx).eval (edge C x) Fin.elim0 S ↔ (x,fun j=>decode j (S (idx j)))∉C := by
  classical
  rw [closed_prefix_test closed]
  simp only [terminal,eval_exV,MFormula.eval,eval_test,Fin.cons_zero,eval_every,not_forall]
  constructor
  · rintro ⟨u,⟨n,a,rfl,h⟩,all⟩
    have ea : a=(fun j (l : Fin n)=>decode j (S (idx j)) l.val) := by
      funext j l;exact (agrees_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (all j) l
    exact ⟨n,ea ▸ h⟩
  · rintro ⟨n,h⟩
    let a (j : Fin k) (l : Fin n) :=decode j (S (idx j)) l
    exact ⟨Tv n a,⟨n,a,rfl,h⟩,fun j=>(agrees_eval C x _ _ j _ _ (Fin.cons_zero ..)).mpr (fun _=>rfl)⟩

theorem game_truth (closed : IsClosed C) : (sentence k).eval (edge C x) Fin.elim0 Fin.elim0 ↔
    play k (fun v=>(x,v)∉C) := by
  let P (_ : Fin 0→Set (Vertex k)) (W : Fin k→Set (Vertex k)) := (x,fun j=>decode j (W j))∉C
  exact (eval_bindGame (edge C x) k (fun _ b=>terminal b) P (fun _ b S=>eval_terminal C x closed b S) Fin.elim0).trans
    (playWith_decode k decode decode_onto (fun v=>(x,v)∉C))

theorem tower_truth (closed : IsClosed C) : (Tower.graph (graph C x)).satisfies (sentence k).sentence ↔
    play k (fun v=>(x,v)∉C) := by
  rw [Tower.graph_truth]
  apply Iff.trans _ (game_truth C x closed)
  apply MFormula.eval_relabel (number k)
  · intro a b;simpa [graph] using linked_graph C x (number k a) (number k b)
  · exact fun a=>a.elim0
  · exact fun a=>a.elim0
end Arena
end ProfiniteGraph
end

section
namespace ProfiniteGraph
open Set

/-- Continuous reductions from every predicate at the given level in Cantor space.
All groups in the range are metabelian of exponent dividing 30. -/
def CompleteOnTowers (level : ∀{X : Type},[TopologicalSpace X]→(X→Prop)→Prop) (φ : GFormula 0) :=
  level (fun T : Tower=>T.satisfies φ) ∧
    ∀A : Cantor→Prop,level A→∃f : Cantor→Tower,Continuous f ∧
      (∀x,BoundedMetabelian (f x)) ∧ ∀x,A x↔(f x).satisfies φ

/-- At each positive boldface projective level, a single parameter-free
first-order sentence of groups has complete satisfaction set on the full
space of surjective towers of finite groups. -/
theorem projective_complete_sigma (k : ℕ) :
    ∃φ : GFormula 0,CompleteOnTowers (fun {_} [_]=>SigmaLevel (k+1)) φ := by
  refine ⟨(Arena.sentence (k+1)).sentence,(Arena.terminal_prefix _).satisfaction,?_⟩
  intro A h
  letI : TopologicalSpace.IsCompletelyMetrizableSpace Cantor :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable (X:=fun _ : ℕ=>Bool)
  obtain ⟨C,closed,mat⟩:=closed_normal_form h
  refine ⟨fun x=>Tower.graph (Arena.graph C x),Arena.continuous_tower C,fun x=>⟨Tower.graph_exponent _,Tower.graph_metabelian _⟩,?_⟩
  intro x;exact (mat x).trans (Arena.tower_truth C x closed).symm

/-- Negating the same sentence gives completeness for the dual level, on
exactly the same hard family of inverse limits. -/
theorem projective_complete_pi (k : ℕ) :
    ∃φ : GFormula 0,CompleteOnTowers (fun {_} [_]=>PiLevel (k+1)) φ := by
  obtain ⟨φ,inLevel,hard⟩:=projective_complete_sigma k
  refine ⟨φ.neg,?_,?_⟩
  · change SigmaLevel (k+1) (fun T : Tower=>¬¬T.satisfies φ)
    simpa only [not_not] using inLevel
  · intro A h
    obtain ⟨f,cf,group,red⟩:=hard (fun x=>¬A x) h
    refine ⟨f,cf,group,fun x=>?_⟩
    change A x↔¬(f x).satisfies φ
    simpa only [not_not] using not_congr (red x)

end ProfiniteGraph
end

section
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
end

section
namespace ProfiniteGraph.Concrete
open Set Filter
open scoped Topology
variable {D : ℕ→Table} (H : Code D)

def Code.projectElem (x : H.group) (n : ℕ) : H.project n :=
  ⟨restrict D n x.val,x.val,x.property,rfl⟩

def Code.toLimit : H.group →* H.tower.limit where
  toFun x:=⟨fun n=>Table.number _ (H.projectElem x n),fun n=>by
    change Table.number _ (H.bond n ((Table.number _).symm (Table.number _ _)))=_
    rw [MulEquiv.symm_apply_apply];rfl⟩
  map_one':=by apply Subtype.ext;funext n;exact (Table.number (H.project n)).map_one
  map_mul' x y:=by apply Subtype.ext;funext n;exact (Table.number (H.project n)).map_mul (H.projectElem x n) (H.projectElem y n)

theorem Code.toLimit_inj : Function.Injective H.toLimit := by
  intro x y he
  apply Subtype.ext;funext n
  have h:=congrArg (fun u : H.tower.limit=>(Table.number (H.project (n+1))).symm (u.val (n+1))) he
  change (Table.number _).symm (Table.number _ _)= (Table.number _).symm (Table.number _ _) at h
  simp only [MulEquiv.symm_apply_apply] at h
  exact congrArg (fun a : H.project (n+1)=>a.val (Fin.last n)) h

def Code.stage (s : H.tower.limit) (n : ℕ) : H.project n := (Table.number _).symm (s.val n)
theorem Code.stage_prev (s : H.tower.limit) (n : ℕ) : H.bond n (H.stage s (n+1))=H.stage s n := by
  apply (Table.number _).injective
  exact (s.property n).trans (MulEquiv.apply_symm_apply _ _).symm

theorem Code.stage_coord (s : H.tower.limit) (n : ℕ) (i : Fin n) :
    (H.stage s n).val i=(H.stage s (i.val+1)).val (Fin.last i.val) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · have h:=congrArg (fun a : H.project n=>a.val j) (H.stage_prev s n)
      exact h.trans (ih j)

theorem Code.toLimit_onto : Function.Surjective H.toLimit := by
  intro s
  let x : Product D:=fun i=>(H.stage s (i+1)).val (Fin.last i)
  have hex (n : ℕ) : ∃g : Product D,g∈H.group ∧ restrict D n g=(H.stage s n).val := (H.stage s n).property
  choose g hg co using hex
  have cv : Tendsto g atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    have p:=congrFun (co n) ⟨i,hn⟩
    exact (p.trans (H.stage_coord s n ⟨i,hn⟩)).symm
  have hx := H.group.isClosed'.mem_of_tendsto cv (Eventually.of_forall hg)
  refine ⟨⟨x,hx⟩,?_⟩
  apply Subtype.ext;funext n
  apply (Table.number (H.project n)).symm.injective
  change (Table.number _).symm (Table.number _ _)=H.stage s n
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext;funext i
  exact (H.stage_coord s n i).symm

def Code.equiv : H.group ≃* H.tower.limit := MulEquiv.ofBijective H.toLimit ⟨H.toLimit_inj,H.toLimit_onto⟩

def Code.satisfies (φ : GFormula 0) := φ.eval (Fin.elim0 : Fin 0→H.group)
theorem Code.satisfaction_tower (φ : GFormula 0) : H.satisfies φ ↔ H.tower.satisfies φ := by
  have e : (Fin.elim0 : Fin 0→H.tower.limit)=H.equiv ∘ (Fin.elim0 : Fin 0→H.group) := funext (fun i=>i.elim0)
  change _ ↔ φ.eval Fin.elim0
  rw [e];exact (φ.eval_equiv H.equiv _).symm
end ProfiniteGraph.Concrete
end

section
namespace ProfiniteGraph.Concrete
open Set Filter TopologicalSpace
open scoped Topology Classical

/-- The group tables on initial segments form a countable family. The algebraic
identities in a table are properties of its encoded operations. -/
abbrev TableData := Σ n,(Fin n) × (Fin n→Fin n→Fin n) × (Fin n→Fin n)
instance : Countable Table := by
  let encode (T : Table) : TableData:=⟨T.size,T.unit,T.product,T.inverse⟩
  have inj : Function.Injective encode := by rintro ⟨n,e,m,i,_,_,_,_⟩ ⟨n',e',m',i',_,_,_,_⟩ eq;cases eq;rfl
  exact inj.countable
def coordinates : ℕ≃ℕ×Table := by
  haveI : Inhabited Table := ⟨Table.ofFinite (Multiplicative (ZMod 2))⟩
  exact Classical.choice inferInstance

def universalTable (i : ℕ) : Table := (coordinates i).2
abbrev Ambient := Product universalTable

/-- Every finite group occurs at infinitely many distinct coordinates of the
fixed countable product. -/
theorem contains_groups (G : Type) [Group G] [Finite G] :
    ∃f : ℕ→ℕ,Function.Injective f ∧ ∀n,Nonempty (G≃*(universalTable (f n)).Carrier) := by
  let f n:=coordinates.symm (n,Table.ofFinite G)
  refine ⟨f,fun n m h=>congrArg Prod.fst (coordinates.symm.injective h),fun n=>?_⟩
  have e : universalTable (f n)=Table.ofFinite G := by simp [universalTable,f]
  rw [e];exact ⟨Table.number G⟩

def readValue (z : Ambient) (n : ℕ) (A : Table) : ℕ := Table.val (z (coordinates.symm (n,A)))
def writeValue (T : Tower) (v : ℕ→ℕ) (i : ℕ) : (universalTable i).Carrier :=
  if (T.table (coordinates i).1)=universalTable i then (universalTable i).get (v (coordinates i).1) else 1

theorem read_write (T : Tower) (v : ℕ→ℕ) (n : ℕ) :
    readValue (writeValue T v) n (T.table n)=Table.val ((T.table n).get (v n)) := by
  classical
  have eq:=coordinates.apply_symm_apply (n,T.table n)
  simp [readValue,writeValue,universalTable]
  exact congrArg (fun A : Table=>Table.val (A.get (v n))) (congrArg Prod.snd eq)

def embed (T : Tower) : T.limit →* Ambient where
  toFun s:=writeValue T (fun n=>Table.val (s.val n))
  map_one':=by
    funext i;classical
    let n:=(coordinates i).1
    have same (B : Table) (h:T.table n=B) :
        B.get (Table.val (1 : (T.table n).Carrier))=1 := by subst B;exact Table.get_val .. 
    dsimp only [writeValue]
    split <;> first | exact same _ ‹_› | rfl
  map_mul' a b:=by
    funext i;classical
    let n:=(coordinates i).1
    have same (B : Table) (h:T.table n=B) :
        B.get (Table.val (a.val n*b.val n))=B.get (Table.val (a.val n))*B.get (Table.val (b.val n)) := by
      subst B;simp
    dsimp only [writeValue,Pi.mul_apply]
    by_cases h : T.table (coordinates i).1=universalTable i
    · simp only [h,ite_true];exact same _ h
    · simp only [h,ite_false,one_mul]

theorem embed_inj (T : Tower) : Function.Injective (embed T) := by
  intro u v eq
  apply Subtype.ext;funext n;apply Table.val_inj.mp
  simpa only [embed,MonoidHom.coe_mk,OneHom.coe_mk,read_write,Table.get_val] using
    congrArg (fun w=>readValue w n (T.table n)) eq

def preimageOrUnit {A B : Table} (f : A.Carrier→B.Carrier) (x : B.Carrier) : A.Carrier :=
  if h : ∃v,f v=x then Classical.choose h else 1

theorem preimage_spec {A B : Table} (f : A.Carrier→B.Carrier) (surj : Function.Surjective f) (x : B.Carrier) :
    f (preimageOrUnit f x)=x := by
  unfold preimageOrUnit
  rw [dif_pos (surj x)]
  exact Classical.choose_spec (surj x)

def picked {A B : Table} (f : A.Carrier→B.Carrier) (x : B.Carrier) (y : A.Carrier) : A.Carrier :=
  if f y=x then y else preimageOrUnit f x

theorem picked_spec {A B : Table} (f : A.Carrier→B.Carrier) (surj : Function.Surjective f)
    (x : B.Carrier) (y : A.Carrier) : f (picked f x y)=x := by
  unfold picked
  split
  · assumption
  · exact preimage_spec f surj x

def chooseLift (l : Tower.Link) (u proposed : ℕ) : ℕ :=
  Table.val (picked l.2.2 (l.2.1.get u) (l.1.get proposed))

def generate (T : Tower) (z : Ambient) : ℕ→ℕ
  | 0=>readValue z 0 (T.table 0)
  | n+1=>chooseLift (T.link n) (generate T z n) (readValue z (n+1) (T.table (n+1)))

theorem valid_lift (T : Tower) (n u p : ℕ) :
    T.bond n ((T.table (n+1)).get (chooseLift (T.link n) u p))=(T.table n).get u := by
  simpa only [chooseLift,Tower.link,Table.get_val] using picked_spec (T.bond n) (T.onto n) ((T.table n).get u) ((T.table (n+1)).get p)

def generatePath (T : Tower) (z : Ambient) : T.limit := ⟨fun n=>(T.table n).get (generate T z n),fun n=>valid_lift ..⟩

theorem generate_all (T : Tower) (x : T.limit) : generatePath T (embed T x)=x := by
  have state (n : ℕ) : generate T (embed T x) n=Table.val (x.val n) := by
    induction n with
    | zero => simpa only [generate,embed,MonoidHom.coe_mk,OneHom.coe_mk,read_write,Table.get_val]
    | succ n ih =>
      rw [generate,ih]
      change chooseLift (T.link n) _ (readValue (writeValue T _) _ _)=_
      rw [read_write,Table.get_val]
      simp only [chooseLift,Tower.link,Table.get_val,picked]
      rw [if_pos (x.property n)]
  apply Subtype.ext;funext n
  change (T.table n).get (generate T (embed T x) n)=_
  rw [state,Table.get_val]

end ProfiniteGraph.Concrete
end

section
namespace ProfiniteGraph.Concrete
open Set TopologicalSpace Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

theorem read_continuous {A : X→Table} (ca : Continuous A) {z : X→Ambient} (cz : Continuous z) (n : ℕ) :
    Continuous (fun x=>readValue (z x) n (A x)) := by
  apply continuous_iff_continuousAt.mpr;intro x
  let i:=coordinates.symm (n,A x)
  have cp : Continuous (fun y=>Table.val (z y i)) := (continuous_of_discreteTopology : Continuous (@Table.val (universalTable i))).comp ((continuous_apply i).comp cz)
  apply cp.continuousAt.congr_of_eventuallyEq
  have ev:=ca.continuousAt (x:=x) |>.eventually ((isOpen_discrete ({A x} : Set Table)).mem_nhds (mem_singleton _))
  filter_upwards [ev] with y h
  rw [readValue,mem_singleton_iff.mp h]

theorem generate_cont (n : ℕ) : Continuous (fun x : Tower×Ambient=>generate x.1 x.2 n) := by
  induction n with
  | zero => exact read_continuous ((Tower.cont_table 0).comp continuous_fst) continuous_snd 0
  | succ n ih =>
    let step (z : Tower.Link×ℕ×ℕ):=chooseLift z.1 z.2.1 z.2.2
    exact (continuous_of_discreteTopology : Continuous step).comp (((Tower.cont_link n).comp continuous_fst).prodMk
      (ih.prodMk (read_continuous ((Tower.cont_table _).comp continuous_fst) continuous_snd _)))

def presentation (T : Tower) (z : Ambient) : Ambient := embed T (generatePath T z)

theorem presentation_continuous : Continuous (Function.uncurry presentation) := by
  classical
  apply continuous_pi;intro i
  let n:=(coordinates i).1
  let step (q : Table×ℕ) : (universalTable i).Carrier :=
    if q.1=universalTable i then (universalTable i).get (Table.val (q.1.get q.2)) else 1
  exact (continuous_of_discreteTopology : Continuous step).comp (((Tower.cont_table n).comp continuous_fst).prodMk (generate_cont n))

theorem range_presentation (T : Tower) : range (presentation T)=(embed T).range := by
  ext g;constructor
  · rintro ⟨z,rfl⟩;exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩;exact ⟨embed T z,congrArg (embed T) (generate_all T z)⟩

def presented (T : Tower) : Code universalTable := by
  have cont : Continuous (presentation T) := presentation_continuous.comp (continuous_const.prodMk (continuous_id (X:=Ambient)))
  have closed := (isCompact_range cont).isClosed
  refine ⟨⟨(embed T).range,?_⟩⟩
  change IsClosed ((embed T).range : Set Ambient)
  rw [←range_presentation];exact closed

theorem continuous_presented : Continuous presented := by
  apply continuous_induced_rng.mpr
  let K : Compacts Ambient:=⟨univ,isCompact_univ⟩
  have cs : Continuous (fun _ : Tower=>K) := continuous_const
  convert cs.compacts_map' presentation_continuous using 1
  funext T;apply SetLike.ext';change ((embed T).range : Set Ambient)=presentation T '' univ
  rw [image_univ,range_presentation]

def presented_equiv (T : Tower) : T.limit ≃* (presented T).group :=
  MulEquiv.ofBijective (embed T).rangeRestrict ⟨fun _ _ h=>embed_inj T (congrArg Subtype.val h),MonoidHom.rangeRestrict_surjective _⟩

theorem presented_truth (T : Tower) (φ : GFormula 0) : (presented T).satisfies φ ↔ T.satisfies φ := by
  let e:=presented_equiv T
  have h : (Fin.elim0 : Fin 0→(presented T).group)=e ∘ (Fin.elim0 : Fin 0→T.limit) := funext fun i=>i.elim0
  change φ.eval Fin.elim0 ↔ _;rw [h];exact φ.eval_equiv e _

end ProfiniteGraph.Concrete
end

section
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
end
