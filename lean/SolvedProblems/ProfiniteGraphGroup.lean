module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic

@[expose] public section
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
