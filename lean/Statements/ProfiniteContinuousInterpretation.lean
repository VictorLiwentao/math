module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Constructions
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Order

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
