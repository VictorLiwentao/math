module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Constructions
public import Mathlib.Order.KonigLemma
public import Mathlib.Computability.Partrec
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.PartrecCode

@[expose] public section

section
namespace ProfiniteGraph.Radix
open Function
def span (b : ℕ→ℕ) : ℕ→ℕ
  | 0=>1
  | n+1=>span b n*b n

def pack (b v : ℕ→ℕ) : ℕ→ℕ
  | 0=>0
  | n+1=>pack b v n+span b n*v n

def digit (b : ℕ→ℕ) (c i : ℕ) := c/span b i%b i

theorem span_pos {b} (pos : ∀i,0<b i) (n : ℕ) : 0<span b n := by
  induction n with | zero => exact Nat.zero_lt_one | succ n ih=>exact Nat.mul_pos ih (pos n)

theorem span_dvd (b : ℕ→ℕ) {i n} (h : i≤n) : span b i∣span b n := by
  induction n,h using Nat.le_induction with | base=>exact dvd_refl _ | succ n _ ih=>exact dvd_mul_of_dvd_left ih _

theorem digit_add {b} (pos : ∀i,0<b i) {i n : ℕ} (h : i<n) (u v : ℕ) :
    digit b (u+span b n*v) i=digit b u i := by
  obtain ⟨q,hq⟩:=span_dvd b (show i+1≤n from h)
  rw [digit,digit,hq,span,show span b i*b i*q*v=span b i*(b i*(q*v)) by ring,
    Nat.add_mul_div_left _ _ (span_pos pos _),Nat.add_mul_mod_self_left]

theorem pack_lt {b v : ℕ→ℕ} (pos : ∀j,0<b j) (n : ℕ) (digit_lt : ∀i<n,v i<b i) :
    pack b v n<span b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have prev:=ih (fun i hi=>digit_lt i (Nat.lt_succ_of_lt hi))
    have bounds := Nat.mul_le_mul_left (span b n) (Nat.succ_le_of_lt (digit_lt n (Nat.lt_succ_self n)))
    change pack b v n+span b n*v n < span b n*b n
    nlinarith only [prev,bounds]

theorem digit_pack {b v : ℕ→ℕ} (pos : ∀j,0<b j) (n : ℕ) (bound : ∀i<n,v i<b i) {i : ℕ} (hi : i<n) :
    digit b (pack b v n) i=v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev (j : ℕ) (hj : j<n):=bound j (Nat.lt_succ_of_lt hj)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [pack,digit_add pos lt];exact ih prev lt
    · rw [pack,digit,Nat.add_mul_div_left _ _ (span_pos pos _),Nat.div_eq_of_lt (pack_lt pos _ prev),Nat.zero_add,
        Nat.mod_eq_of_lt (bound _ (Nat.lt_succ_self _))]

theorem pack_digit (b : ℕ→ℕ) (c n : ℕ) : pack b (digit b c) n=c%span b n := by
  induction n with
  | zero => exact (Nat.mod_one c).symm
  | succ n ih => rw [pack,ih,span,Nat.mod_mul];rfl

theorem pack_congr {b v w : ℕ→ℕ} (n) (h : ∀i<n,v i=w i) : pack b v n=pack b w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,ih (fun i hi=>h _ (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

theorem pair_lt_square {a b n : ℕ} (ha : a<n) (hb : b<n) : Nat.pair a b<n*n := by
  have m : max a b+1≤n := by omega
  have h:=Nat.pair_lt_max_add_one_sq a b
  exact h.trans_le (by simpa [pow_two] using Nat.mul_self_le_mul_self m)

theorem unpair_lt_square {i n : ℕ} (h : i<n*n) : (Nat.unpair i).1<n ∧ (Nat.unpair i).2<n := by
  have small {a b : ℕ} (z : Nat.pair a b<n*n) : a<n ∧ b<n := by
    unfold Nat.pair at z
    split at z
    · rename_i ab
      have bn : b<n := by by_contra! bad;nlinarith [Nat.mul_self_le_mul_self bad]
      exact ⟨ab.trans bn,bn⟩
    · rename_i ab
      have an : a<n := by by_contra! bad;nlinarith [Nat.mul_self_le_mul_self bad]
      exact ⟨an,(Nat.le_of_not_gt ab).trans_lt an⟩
  apply small
  simpa only [Nat.pair_unpair] using h
end ProfiniteGraph.Radix
end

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
end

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
end

section
namespace ProfiniteGraph.Effective
open Radix
variable (R : ℕ→ℕ→Bool)
abbrev Rel (i j : ℕ) := R i j=true
abbrev Stage (n : ℕ) := GraphTower.G (Rel R) n
def baseAt (i j : ℕ) : ℕ := if i=j then 10 else if i<j ∧ R i j=true then 3 else 1
def radix (q : ℕ) := baseAt R (Nat.unpair q).1 (Nat.unpair q).2
theorem positive (q : ℕ) : 0<radix R q := by unfold radix baseAt;split <;> first | decide | split <;> decide

def size (n : ℕ) := span (radix R) (n*n)
@[simp] theorem radix_pair (i j : ℕ) : radix R (Nat.pair i j)=baseAt R i j := by simp [radix]

def vertexCode (p : ZMod 5) (b : Bool) := p.val+(if b then 5 else 0)
theorem vertex_lt (p : ZMod 5) (b : Bool) : vertexCode p b<10 := by have h:=ZMod.val_lt p;cases b <;> simp [vertexCode] <;> omega

def which {n} (g : Stage R n) (i j : Fin n) : ℕ :=
  if i=j then vertexCode (g.point i) (g.bits i)
  else if h : i<j ∧ R i.val j.val=true then (g.edge ⟨(i,j),h⟩).val else 0

theorem which_lt {n} (g : Stage R n) (i j : Fin n) : which R g i j<baseAt R i j := by
  by_cases eq:i=j
  · subst j;simp [which,baseAt,vertex_lt]
  · have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
    by_cases h:i<j ∧ R i j=true
    · simp only [which,if_neg eq,dif_pos h,baseAt,if_neg ne,
        if_pos (show i.val<j.val ∧ R i j=true from h)]
      exact ZMod.val_lt _
    · simp [which,eq,h,baseAt,ne,show ¬(i.val<j.val ∧ R i j=true) from h]

def slot {n} (g : Stage R n) (q : ℕ) : ℕ :=
  if h:q<n*n then which R g ⟨_,(unpair_lt_square h).1⟩ ⟨_,(unpair_lt_square h).2⟩ else 0

theorem slot_bound {n} (g : Stage R n) {q : ℕ} (h : q<n*n) : slot R g q<radix R q := by
  unfold slot;rw [dif_pos h];exact which_lt .. 
theorem slot_pair {n} (g : Stage R n) (i j : Fin n) : slot R g (Nat.pair i j)=which R g i j := by
  have h:=pair_lt_square i.isLt j.isLt
  simp [slot,h]

def encode {n} (g : Stage R n) : Fin (size R n) :=
  ⟨pack (radix R) (slot R g) _,pack_lt (positive R) _ (fun _ h=>slot_bound R g h)⟩

def lookup (c a b : ℕ) : ℕ := digit (radix R) c (Nat.pair a b)

theorem lookup_encode {n} (g : Stage R n) (i j : Fin n) : lookup R (encode R g).val i j=which R g i j :=
  (digit_pack (positive R) _ (fun q h=>slot_bound R g (q:=q) h) (pair_lt_square i.isLt j.isLt)).trans (slot_pair ..)

def restore (n : ℕ) (c : ℕ) : Stage R n where
  point i:=(lookup R c i i : ZMod 5)
  edge e:=(lookup R c e.val.1 e.val.2 : ZMod 3)
  bits i:=decide (5≤lookup R c i i)

theorem unpack_vertex (p : ZMod 5) (b : Bool) :
    ((vertexCode p b : ℕ) : ZMod 5)=p ∧ decide (5≤vertexCode p b)=b := by
  have h:=ZMod.val_lt p
  cases b <;> simp [vertexCode,Nat.not_le.mpr h] <;> decide

theorem restore_encode {n} (g : Stage R n) : restore R n (encode R g)=g := by
  apply Element.ext
  · intro i;change ((lookup R _ i i : ℕ) : ZMod 5)=_
    rw [lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).1
  · rintro ⟨⟨i,j⟩,h⟩
    change ((lookup R _ i j : ℕ) : ZMod 3)=_
    rw [lookup_encode];simp [which,ne_of_lt h.1,h.1,h.2]
  · intro i;change decide (5≤lookup R _ i i)=_
    rw [lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).2

theorem quote_vertex {v : ℕ} (h : v<10) : vertexCode (v : ZMod 5) (decide (5≤v))=v := by
  by_cases lo:5≤v <;> simp [vertexCode,lo,ZMod.val_natCast] <;> omega

theorem which_restore (n c : ℕ) (i j : Fin n) : which R (restore R n c) i j=lookup R c i j := by
  have bound: lookup R c i j<baseAt R i j := by simpa only [lookup,digit,radix_pair] using Nat.mod_lt (c/span (radix R) (Nat.pair i j)) (positive R (Nat.pair i j))
  by_cases eq:i=j
  · subst j;simp only [which,ite_true];apply quote_vertex (by simpa [baseAt] using bound)
  · have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
    by_cases h:i<j ∧ R i j=true
    · rw [which,if_neg eq,dif_pos h]
      change ((lookup R c i j : ℕ) : ZMod 3).val=_
      exact (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (by simpa [baseAt,ne,show i.val<j.val ∧ R i j=true from h] using bound))
    · simp only [which,if_neg eq,dif_neg h]
      rw [baseAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from h)] at bound
      omega

theorem encode_restore (n) (c : Fin (size R n)) : encode R (restore R n c)=c := by
  apply Fin.ext
  change pack _ _ _=c.val
  calc
    _=pack (radix R) (digit (radix R) c.val) (n*n) := by
      apply pack_congr;intro q h
      unfold slot;rw [dif_pos h,which_restore]
      simp [lookup,Nat.pair_unpair]
    _=c.val := (pack_digit ..).trans (Nat.mod_eq_of_lt c.isLt)

def numbering (n) : Stage R n ≃ Fin (size R n) :=
  ⟨encode R,fun c=>restore R n c,restore_encode R,encode_restore R n⟩

end ProfiniteGraph.Effective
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

noncomputable section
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
namespace ProfiniteGraph.Effective
variable (R : ℕ→ℕ→Bool)

/-- Finite table with explicit mixed-radix numbering of every group element. -/
def table (n : ℕ) : Table := by
  let e:=numbering R n
  exact ⟨size R n,e 1,fun x y=>e (e.symm x*e.symm y),fun x=>e (e.symm x)⁻¹,
    by intros;simp [mul_assoc],by intros;simp,by intros;simp,by intros;simp⟩

def number (n : ℕ) : Stage R n ≃* (table R n).Carrier := by
  let e:=numbering R n
  exact {toEquiv:=e,map_mul':=fun x y=>by change e (x*y)=e (e.symm (e x)*e.symm (e y));simp}

def tower : Tower where
  table:=table R
  bond n:=(number R n).toMonoidHom.comp ((GraphTower.restrict (Rel R) (Nat.le_succ n)).comp (number R (n+1)).symm.toMonoidHom)
  onto n:=(number R n).surjective.comp ((GraphTower.restrict_surjective _ _).comp (number R (n+1)).symm.surjective)

def transport : GraphTower.paths (Rel R) ≃* (tower R).limit where
  toFun x:=⟨fun n=>number R n (x.val n),fun n=>by
    change number R n (GraphTower.restrict _ _ ((number R _).symm (number R _ (x.val (n+1)))))=number R n (x.val n)
    rw [MulEquiv.symm_apply_apply,x.property n]⟩
  invFun x:=⟨fun n=>(number R n).symm (x.val n),fun n=>by
    apply (number R n).injective
    exact (x.property n).trans (MulEquiv.apply_symm_apply _ _).symm⟩
  left_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.symm_apply_apply ..
  right_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.apply_symm_apply ..
  map_mul' x y:=by apply Subtype.ext;funext n;exact map_mul (number R n) _ _

noncomputable def equiv : Element (Rel R) ≃* (tower R).limit :=
  (GraphTower.graph_is_limit _).trans (transport R)

end ProfiniteGraph.Effective
end

section
namespace ProfiniteGraph.Effective
open Radix
variable (R : ℕ→ℕ→Bool)

def flag (v : ℕ) := decide (5≤v)
def signedAdd (m a b : ℕ) (s : Bool) := (a+(if s then m-b else b))%m
def signedInv (m a : ℕ) (s : Bool) := (if s then a else m-a)%m
def vertexMul (u v : ℕ) := signedAdd 5 (u%5) (v%5) (flag u) + (if (flag u).xor (flag v) then 5 else 0)
def vertexInv (u : ℕ) := signedInv 5 (u%5) (flag u) + (if flag u then 5 else 0)

theorem vertex_mul (p q : ZMod 5) (s t : Bool) :
    vertexMul (vertexCode p s) (vertexCode q t) = vertexCode (p+twist s q) (s.xor t) := by
  revert p q s t;decide
theorem vertex_inv (p : ZMod 5) (s : Bool) :
    vertexInv (vertexCode p s) = vertexCode (-twist s p) s := by
  revert p s;decide
theorem edge_mul (p q : ZMod 3) (s : Bool) :
    signedAdd 3 p.val q.val s=(p+twist s q).val := by revert p q s;decide
theorem edge_inv (p : ZMod 3) (s : Bool) :
    signedInv 3 p.val s=(-twist s p).val := by revert p s;decide

def bit (u i : ℕ) := flag (lookup R u i i)
def productAt (u v i j : ℕ) :=
  if i=j then vertexMul (lookup R u i i) (lookup R v i i)
  else if i<j ∧ R i j=true then signedAdd 3 (lookup R u i j) (lookup R v i j) ((bit R u i).xor (bit R u j))
  else 0
def inverseAt (u i j : ℕ) :=
  if i=j then vertexInv (lookup R u i i)
  else if i<j ∧ R i j=true then signedInv 3 (lookup R u i j) ((bit R u i).xor (bit R u j))
  else 0

theorem bit_encode {n} (g : Stage R n) (i : Fin n) : bit R (encode R g) i=g.bits i := by
  rw [bit,lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).2

theorem productAt_encode {n} (g h : Stage R n) (i j : Fin n) :
    productAt R (encode R g) (encode R h) i j=which R (g*h) i j := by
  by_cases eq:i=j
  · subst j;simp only [productAt,ite_true,lookup_encode,which];exact vertex_mul ..
  · have ne : i.val≠j.val := fun e=>eq (Fin.ext e)
    by_cases e:i<j ∧ R i j=true
    · simp only [productAt,if_neg ne,if_pos (show i.val<j.val ∧ R i j=true from e),lookup_encode,which,if_neg eq,dif_pos e,bit_encode]
      exact edge_mul ..
    · simp only [productAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from e),which,if_neg eq,dif_neg e]

theorem inverseAt_encode {n} (g : Stage R n) (i j : Fin n) :
    inverseAt R (encode R g) i j=which R g⁻¹ i j := by
  by_cases eq:i=j
  · subst j;simp only [inverseAt,ite_true,lookup_encode,which];exact vertex_inv ..
  · have ne : i.val≠j.val := fun e=>eq (Fin.ext e)
    by_cases e:i<j ∧ R i j=true
    · simp only [inverseAt,if_neg ne,if_pos (show i.val<j.val ∧ R i j=true from e),lookup_encode,which,if_neg eq,dif_pos e,bit_encode]
      exact edge_inv ..
    · simp only [inverseAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from e),which,if_neg eq,dif_neg e]

def multiplyCode (n u v : ℕ) := pack (radix R) (fun q=>productAt R u v (Nat.unpair q).1 (Nat.unpair q).2) (n*n)
def inverseCode (n u : ℕ) := pack (radix R) (fun q=>inverseAt R u (Nat.unpair q).1 (Nat.unpair q).2) (n*n)

theorem multiplyCode_encode {n} (g h : Stage R n) :
    multiplyCode R n (encode R g) (encode R h)=(encode R (g*h)).val := by
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq]
  exact productAt_encode R g h ⟨_,(unpair_lt_square hq).1⟩ ⟨_,(unpair_lt_square hq).2⟩

theorem inverseCode_encode {n} (g : Stage R n) :
    inverseCode R n (encode R g)=(encode R g⁻¹).val := by
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq]
  exact inverseAt_encode R g ⟨_,(unpair_lt_square hq).1⟩ ⟨_,(unpair_lt_square hq).2⟩

theorem unitCode_encode (n : ℕ) : (encode R (1 : Stage R n)).val=0 := by
  have Z : ∀i,pack (radix R) (fun _=>0) i=0 := by intro i;induction i <;> simp_all [pack]
  refine Eq.trans ?_ (Z (n*n))
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq];unfold which
  split <;> first | rfl | split <;> rfl

theorem restricted_digit {n} (g : Stage R (n+1)) {q : ℕ} (hq : q<n*n) :
    slot R (GraphTower.restrict (Rel R) (Nat.le_succ n) g) q=slot R g q := by
  have hs : q<(n+1)*(n+1) := by nlinarith
  simp only [slot,dif_pos hq,dif_pos hs,which,Fin.mk.injEq,Fin.mk_lt_mk]
  split <;> first | rfl | split <;> rfl

theorem bondCode_encode {n} (g : Stage R (n+1)) :
    (encode R g).val%size R n=(encode R (GraphTower.restrict _ (Nat.le_succ n) g)).val := by
  change (encode R g).val % span (radix R) (n*n)=_
  rw [←pack_digit]
  apply pack_congr;intro q hq
  have hs : q<(n+1)*(n+1) := by nlinarith
  exact (digit_pack (positive R) _ (fun _ h=>slot_bound R g h) hs).trans (restricted_digit R g hq).symm

end ProfiniteGraph.Effective
end

section
namespace ProfiniteGraph.Effective
open Radix
variable {R : ℕ→ℕ→Bool} {A : Type*} [Primcodable A]

theorem prim_radix (adj : Primrec₂ R) : Primrec (radix R) := by
  let a := Primrec.fst.comp Primrec.unpair
  let b := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp a b) (Primrec.const 10) (Primrec.ite
    ((Primrec.nat_lt.comp a b).and (Primrec.eq.comp (adj.comp a b) (Primrec.const true))) (Primrec.const 3) (Primrec.const 1))

theorem prim_span {b : ℕ→ℕ} (hb : Primrec b) : Primrec (span b) := by
  apply (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ Primrec₂.right (hb.comp₂ Primrec₂.left))).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change _ * b n=span b n*b n;rw [ih]

theorem prim_pack {b : ℕ→ℕ} (hb : Primrec b) {v : A→ℕ→ℕ} (hv : Primrec₂ v) :
    Primrec₂ (fun a n=>pack b (v a) n) := by
  apply (Primrec.nat_rec (Primrec.const 0) (Primrec.nat_add.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
    (Primrec.nat_mul.comp₂ ((prim_span hb).comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (hv.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))))).of_eq
  intro a n;induction n with | zero=>rfl | succ n ih=>change _ + span b n*v a n=pack b (v a) n+span b n*v a n;rw [ih]

theorem prim_size (adj : Primrec₂ R) : Primrec (size R) :=
  (prim_span (prim_radix adj)).comp (Primrec.nat_mul.comp Primrec.id Primrec.id)

theorem prim_lookup (adj : Primrec₂ R) {u i j : A→ℕ} (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>lookup R (u a) (i a) (j a)) :=
  let p:=Primrec₂.natPair.comp hi hj
  Primrec.nat_mod.comp (Primrec.nat_div.comp hu ((prim_span (prim_radix adj)).comp p)) ((prim_radix adj).comp p)

theorem prim_flag : Primrec flag := (Primrec.nat_le.comp (Primrec.const 5) Primrec.id).decide

theorem prim_xor : Primrec₂ Bool.xor := by
  exact Primrec₂.mk ((Primrec.eq.comp Primrec.fst Primrec.snd).not.decide.of_eq (fun ⟨a,b⟩=>by cases a <;> cases b <;> rfl))

theorem prim_signedAdd (m : ℕ) {u v : A→ℕ} {b : A→Bool} (hu : Primrec u) (hv : Primrec v) (hb : Primrec b) :
    Primrec (fun a=>signedAdd m (u a) (v a) (b a)) :=
  Primrec.nat_mod.comp (Primrec.nat_add.comp hu (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.nat_sub.comp (Primrec.const m) hv) hv)) (Primrec.const m)

theorem prim_signedInv (m : ℕ) {u : A→ℕ} {b : A→Bool} (hu : Primrec u) (hb : Primrec b) :
    Primrec (fun a=>signedInv m (u a) (b a)) :=
  Primrec.nat_mod.comp (Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) hu
    (Primrec.nat_sub.comp (Primrec.const m) hu)) (Primrec.const m)

theorem prim_vertexMul : Primrec₂ vertexMul := by
  let x : Primrec (fun p : ℕ×ℕ=>flag p.1) :=prim_flag.comp Primrec.fst
  let y : Primrec (fun p : ℕ×ℕ=>flag p.2) :=prim_flag.comp Primrec.snd
  exact Primrec₂.mk (Primrec.nat_add.comp (prim_signedAdd 5 (Primrec.nat_mod.comp Primrec.fst (Primrec.const 5))
    (Primrec.nat_mod.comp Primrec.snd (Primrec.const 5)) x) (Primrec.ite
    (Primrec.eq.comp (prim_xor.comp x y) (Primrec.const true)) (Primrec.const 5) (Primrec.const 0)))

theorem prim_vertexInv : Primrec vertexInv :=
  Primrec.nat_add.comp (prim_signedInv 5 (Primrec.nat_mod.comp Primrec.id (Primrec.const 5)) prim_flag)
    (Primrec.ite (Primrec.eq.comp prim_flag (Primrec.const true)) (Primrec.const 5) (Primrec.const 0))

theorem prim_productAt (adj : Primrec₂ R) {u v i j : A→ℕ} (hu : Primrec u) (hv : Primrec v) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>productAt R (u a) (v a) (i a) (j a)) :=
  let ui:=prim_lookup adj hu hi hi
  Primrec.ite (Primrec.eq.comp hi hj) (prim_vertexMul.comp ui (prim_lookup adj hv hi hi))
    (Primrec.ite ((Primrec.nat_lt.comp hi hj).and (Primrec.eq.comp (adj.comp hi hj) (Primrec.const true)))
      (prim_signedAdd 3 (prim_lookup adj hu hi hj) (prim_lookup adj hv hi hj)
        (prim_xor.comp (prim_flag.comp ui) (prim_flag.comp (prim_lookup adj hu hj hj)))) (Primrec.const 0))

theorem prim_inverseAt (adj : Primrec₂ R) {u i j : A→ℕ} (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>inverseAt R (u a) (i a) (j a)) :=
  let ui:=prim_lookup adj hu hi hi
  Primrec.ite (Primrec.eq.comp hi hj) (prim_vertexInv.comp ui)
    (Primrec.ite ((Primrec.nat_lt.comp hi hj).and (Primrec.eq.comp (adj.comp hi hj) (Primrec.const true)))
      (prim_signedInv 3 (prim_lookup adj hu hi hj)
        (prim_xor.comp (prim_flag.comp ui) (prim_flag.comp (prim_lookup adj hu hj hj)))) (Primrec.const 0))

theorem prim_multiplyCode (adj : Primrec₂ R) :
    Primrec (fun p : ℕ×ℕ×ℕ=>multiplyCode R p.1 p.2.1 p.2.2) := by
  apply (prim_pack (prim_radix adj) (v:=fun (p : ℕ×ℕ) q=>productAt R p.1 p.2 (Nat.unpair q).1 (Nat.unpair q).2) ?_).comp Primrec.snd
    (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  exact Primrec₂.mk (prim_productAt adj (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

theorem prim_inverseCode (adj : Primrec₂ R) : Primrec₂ (inverseCode R) := by
  apply Primrec₂.mk
  apply (prim_pack (prim_radix adj) (v:=fun u q=>inverseAt R u (Nat.unpair q).1 (Nat.unpair q).2) ?_).comp Primrec.snd
    (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  exact Primrec₂.mk (prim_inverseAt adj Primrec.fst
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

end ProfiniteGraph.Effective
end

noncomputable section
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

noncomputable section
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

noncomputable section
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

noncomputable section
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

noncomputable section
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

noncomputable section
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
end

section
namespace ProfiniteGraph.Arithmetic
open Function
def opIndex : Bool×ℕ×ℕ ≃ ℕ :=
  ((Equiv.refl Bool).prodCongr Nat.pairEquiv).trans Equiv.boolProdNatEquivNat
def posIndex : Fin 3×Bool×ℕ×ℕ ≃ ℕ :=
  ((Equiv.refl (Fin 3)).prodCongr opIndex).trans ((Equiv.prodComm _ _).trans (Nat.divModEquiv 3).symm)
def sumIndex {A B : Type} (a : A≃ℕ) (b : B≃ℕ) : (A⊕B)≃ℕ := (a.sumCongr b).trans Equiv.natSumNatEquivNat
def coreIndex : Core≃ℕ := sumIndex (Equiv.refl ℕ) (sumIndex opIndex posIndex)
def index : Vertex≃ℕ := sumIndex coreIndex ((coreIndex.prodCongr (Equiv.refl ℕ)).trans Nat.pairEquiv)

theorem opIndex_decode : Primrec opIndex.symm := Primrec.nat_bodd.pair (Primrec.unpair.comp Primrec.nat_div2)

theorem posIndex_decode : Primrec posIndex.symm := by
  apply Primrec.pair
  · apply Primrec.fin_val_iff.mp
    exact Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  · exact opIndex_decode.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 3))

theorem sumIndex_decode {A B : Type} [Primcodable A] [Primcodable B] (a : A≃ℕ) (b : B≃ℕ)
    (ha : Primrec a.symm) (hb : Primrec b.symm) : Primrec (sumIndex a b).symm := by
  apply (Primrec.cond Primrec.nat_bodd (Primrec.sumInr.comp (hb.comp Primrec.nat_div2))
    (Primrec.sumInl.comp (ha.comp Primrec.nat_div2))).of_eq
  intro n
  simp [sumIndex,Equiv.natSumNatEquivNat,Equiv.boolProdNatEquivNat,Equiv.boolProdEquivSum]
  cases n.bodd <;> rfl

theorem coreIndex_decode : Primrec coreIndex.symm :=
  sumIndex_decode _ _ Primrec.id (sumIndex_decode _ _ opIndex_decode posIndex_decode)

theorem index_decode : Primrec index.symm := sumIndex_decode _ _ coreIndex_decode
  (((coreIndex_decode.comp Primrec.fst).pair Primrec.snd).comp Primrec.unpair)

def graph (i j : ℕ) := edge (index.symm i) (index.symm j)
theorem graph_is_simple (i j : ℕ) : Element.Linked graph i j ↔ graph i j := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,lt,h⟩,eq|eq⟩ <;> cases eq
    · exact h
    · exact symmetric h
  · intro h
    rcases lt_trichotomy i j with lt|eq|lt
    · exact ⟨⟨(i,j),lt,h⟩,Or.inl rfl⟩
    · exact (irreflexive _ (eq ▸ h)).elim
    · exact ⟨⟨(j,i),lt,symmetric h⟩,Or.inr rfl⟩

end ProfiniteGraph.Arithmetic
end

noncomputable section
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

noncomputable section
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
end

noncomputable section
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

noncomputable section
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

noncomputable section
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

noncomputable section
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
end

section
namespace ProfiniteGraph

/-- Uniform total programs for the sizes, units, products, inverses, and bonding
maps of the given finite tables. Operation codes are specified on every valid input. -/
def Tower.HasPrimitiveRecursivePresentation (T : Tower) : Prop :=
  Primrec (fun n=>(T.table n).size) ∧ Primrec (fun n=>(T.table n).unit.val) ∧
  (∃m : ℕ×ℕ×ℕ→ℕ, Primrec m ∧ ∀n (a b : (T.table n).Carrier),
    m (n,a.val,b.val)=((T.table n).product a b).val) ∧
  (∃i : ℕ→ℕ→ℕ, Primrec₂ i ∧ ∀n (a : (T.table n).Carrier),
    i n a.val=((T.table n).inverse a).val) ∧
  (∃d : ℕ→ℕ→ℕ, Primrec₂ d ∧ ∀n (a : (T.table (n+1)).Carrier),
    d n a.val=(T.bond n a).val)

namespace Effective
theorem tower_primitive {R : ℕ→ℕ→Bool} (h : Primrec₂ R) :
    (tower R).HasPrimitiveRecursivePresentation := by
  refine ⟨prim_size h,(Primrec.const 0).of_eq (fun n=>(unitCode_encode R n).symm),
    ⟨_,prim_multiplyCode h,?_⟩,⟨_,prim_inverseCode h,?_⟩,
    ⟨fun n c=>c%size R n,(Primrec.nat_mod.comp Primrec.snd ((prim_size h).comp Primrec.fst)).to₂,?_⟩⟩
  · intro n a b
    obtain ⟨g,rfl⟩:=(number R n).surjective a
    obtain ⟨k,rfl⟩:=(number R n).surjective b
    change multiplyCode R n (encode R g) (encode R k)=((number R n g)*(number R n k)).val
    rw [←map_mul];exact multiplyCode_encode R _ _
  · intro n a
    obtain ⟨g,rfl⟩:=(number R n).surjective a
    change inverseCode R n (encode R g)=((number R n g)⁻¹).val
    rw [←map_inv];exact inverseCode_encode R _
  · intro n a
    obtain ⟨g,rfl⟩:=(number R (n+1)).surjective a
    change (encode R g).val%size R n=(number R n (GraphTower.restrict _ _ ((number R (n+1)).symm (number R (n+1) g)))).val
    rw [MulEquiv.symm_apply_apply];exact bondCode_encode R _

end Effective
namespace Arithmetic
def adjacency (i j : ℕ) := edgeBool (index.symm i) (index.symm j)
theorem prim_adjacency : Primrec₂ adjacency := prim_edgeBool.comp₂ (index_decode.comp₂ Primrec₂.left) (index_decode.comp₂ Primrec₂.right)
theorem adj_rel : Effective.Rel adjacency=graph :=
  funext fun i=>funext fun j=>propext (edgeBool_iff _ _)

/-- One fixed, explicitly numbered computable inverse system interprets all
sentences of full second-order arithmetic using pure first-order group sentences. -/
theorem computable_arithmetic_tower : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧
    ∀φ : Formula 0 0,T.satisfies φ.graph.sentence ↔ φ.eval Fin.elim0 Fin.elim0 := by
  refine ⟨Effective.tower adjacency,Effective.tower_primitive prim_adjacency,?_⟩
  intro φ
  let eqv : (Effective.tower adjacency).limit ≃* (Tower.graph graph).limit :=
    (Effective.equiv adjacency).symm.trans (adj_rel ▸ Tower.graph_equiv (Effective.Rel adjacency))
  have empty : (Fin.elim0 : Fin 0→(Tower.graph graph).limit)=eqv ∘ Fin.elim0 := funext (fun i=>i.elim0)
  refine Iff.trans ?_ (group_arithmetic_truth φ)
  change φ.graph.sentence.eval _ ↔ φ.graph.sentence.eval (Fin.elim0 : Fin 0→(Tower.graph graph).limit)
  rw [empty];exact (φ.graph.sentence.eval_equiv eqv Fin.elim0).symm

end Arithmetic
end ProfiniteGraph
end

section
namespace ProfiniteGraph.Coding
open Function Encodable Denumerable
/-- Mathlib's denumerable tree type supplies one fixed effective numbering. We
use its constructors as syntax tags only. -/
abbrev C := Nat.Partrec.Code
abbrev label (n : ℕ) : C := ofNat C n
abbrev val (c : C) := encode c
@[simp] theorem val_label (n : ℕ) : val (label n)=n := encode_ofNat ..

def bottom : C := .zero
def top : C := .succ
def neg (p : C) := Nat.Partrec.Code.rfind' p
def conj (p q : C) := Nat.Partrec.Code.pair p q
def imp (p q : C) := neg (conj p (neg q))

namespace Pure
/-- Terms of the pure group language with variable names in ℕ. -/
def term {G : Type*} [Group G] (v : ℕ→G) : C→G
  | .comp n _=>v (val n)
  | .pair a b=>term v a*term v b
  | .rfind' a=>(term v a)⁻¹
  | _=>1

def eval {G : Type*} [Group G] (v : ℕ→G) : C→Prop
  | .succ=>True
  | .comp a b=>term v a=term v b
  | .rfind' p=>¬eval v p
  | .pair p q=>eval v p ∧ eval v q
  | .prec n p=>∀g,eval (update v (val n) g) p
  | _=>False

def var (i : ℕ) := Nat.Partrec.Code.comp (label i) .zero
def all (i : ℕ) := Nat.Partrec.Code.prec (label i)
@[simp] theorem term_var {G : Type*} [Group G] (v : ℕ→G) (i : ℕ) : term v (var i)=v i := by simp [var,term]
@[simp] theorem eval_all {G : Type*} [Group G] (v : ℕ→G) (i : ℕ) (p : C) :
    eval v (all i p) ↔ ∀g,eval (update v i g) p := by simp [all,eval]
@[simp] theorem eval_imp {G : Type*} [Group G] (v : ℕ→G) (p q : C) :
    eval v (imp p q) ↔ (eval v p→eval v q) := by
  classical
  simp [imp,neg,conj,eval]
end Pure

namespace Second
/-- The four atomic relations are equality, addition, multiplication, membership,
with spare tags also denoting membership. -/
def atom (k a b c : ℕ) := Nat.Partrec.Code.comp (label k) (label (Nat.pair a (Nat.pair b c)))
def allN (n : ℕ) := Nat.Partrec.Code.prec (label (2*n))
def allS (n : ℕ) := Nat.Partrec.Code.prec (label (2*n+1))

def atomic (v : ℕ→ℕ) (S : ℕ→Set ℕ) (k a b c : ℕ) : Prop :=
  if k=0 then v a=v b else if k=1 then v a+v b=v c else if k=2 then v a*v b=v c else v a∈S b

def eval (v : ℕ→ℕ) (S : ℕ→Set ℕ) : C→Prop
  | .succ=>True
  | .comp k p=>atomic v S (val k) (val p).unpair.1 (val p).unpair.2.unpair.1 (val p).unpair.2.unpair.2
  | .rfind' p=>¬eval v S p
  | .pair p q=>eval v S p ∧ eval v S q
  | .prec tag p=>if val tag%2=0 then ∀a,eval (update v (val tag/2) a) S p
      else ∀A,eval v (update S (val tag/2) A) p
  | _=>False
@[simp] theorem eval_atom (v S k a b c) : eval v S (atom k a b c) ↔ atomic v S k a b c := by simp [atom,eval]
@[simp] theorem eval_allN (v S n p) : eval v S (allN n p) ↔ ∀a,eval (update v n a) S p := by simp [allN,eval]
@[simp] theorem eval_allS (v S n p) : eval v S (allS n p) ↔ ∀A,eval v (update S n A) p := by simp [allS,eval,show (2*n+1)/2=n by omega]
@[simp] theorem eval_imp (v S p q) : eval v S (imp p q) ↔ (eval v S p→eval v S q) := by
  classical
  simp [imp,neg,conj,eval]
end Second

/-- Quote a fixed typed group formula using the given names for free variables
and consecutive fresh names for its local binders. -/
def quoteTerm {n} (x : Fin n→ℕ) : GTerm n→C
  | .one=>.zero
  | .var a=>Pure.var (x a)
  | .mul t u=>.pair (quoteTerm x t) (quoteTerm x u)
  | .inv t=>.rfind' (quoteTerm x t)

def quoteGroup {n} (x : Fin n→ℕ) (base : ℕ) : GFormula n→C
  | .eq t u=>.comp (quoteTerm x t) (quoteTerm x u)
  | .neg p=>neg (quoteGroup x base p)
  | .conj p q=>conj (quoteGroup x base p) (quoteGroup x base q)
  | .all p=>Pure.all base (quoteGroup (Fin.cons base x) (base+1) p)

theorem quoteTerm_correct {n G} [Group G] (x : Fin n→ℕ) (v : ℕ→G) (t : GTerm n) :
    Pure.term v (quoteTerm x t)=t.eval (v ∘ x) := by
  induction t <;> simp [quoteTerm,Pure.term,GTerm.eval, *]

theorem update_names {n} {A : Type*} (x : Fin n→ℕ) (base : ℕ) (bound : ∀i,x i<base) (v : ℕ→A) (a : A) :
    update v base a ∘ Fin.cons base x=Fin.cons a (v ∘ x) := by
  funext j;refine Fin.cases ?_ (fun i=>?_) j <;> simp [Function.comp_def,ne_of_lt (bound _)]

theorem next_bound {n} (x : Fin n→ℕ) (b : ℕ) (h : ∀i,x i<b) (j : Fin (n+1)) : (Fin.cons b x : Fin (n+1)→ℕ) j<b+1 :=
  Fin.cases (Nat.lt_succ_self _) (fun i=>Nat.lt_succ_of_lt (h i)) j

theorem quoteGroup_correct {n G} [Group G] (x : Fin n→ℕ) (b : ℕ) (h : ∀i,x i<b) (v : ℕ→G) (p : GFormula n) :
    Pure.eval v (quoteGroup x b p) ↔ p.eval (v ∘ x) := by
  induction p generalizing b v with
  | eq t u=>simp [quoteGroup,Pure.eval,quoteTerm_correct,GFormula.eval]
  | neg p ih=>exact not_congr (ih x b h v)
  | conj p q ih jh=>exact and_congr (ih x b h v) (jh x b h v)
  | all p ih=>
    simp only [quoteGroup,Pure.eval_all,GFormula.eval]
    apply forall_congr';intro g
    exact (ih _ _ (next_bound x b h) _).trans (by rw [update_names x b h v g])

end ProfiniteGraph.Coding
end

section
namespace ProfiniteGraph.Coding.Second
open Function
def exN (n : ℕ) (p : C) := neg (allN n (neg p))
def exS (n : ℕ) (p : C) := neg (allS n (neg p))
def disj (p q : C) := neg (conj (neg p) (neg q))
@[simp] theorem eval_exN (v S n p) : eval v S (exN n p) ↔ ∃a,eval (update v n a) S p := by
  classical
  simp only [exN,neg,eval,eval_allN,not_forall,not_not]
@[simp] theorem eval_exS (v S n p) : eval v S (exS n p) ↔ ∃A,eval v (update S n A) p := by
  classical
  simp only [exS,neg,eval,eval_allS,not_forall,not_not]
@[simp] theorem eval_disj (v S p q) : eval v S (disj p q) ↔ eval v S p ∨ eval v S q := by
  classical
  simp [disj,neg,conj,eval] <;> tauto
@[simp] theorem eval_conj (v S p q) : eval v S (conj p q) ↔ eval v S p ∧ eval v S q := Iff.rfl
@[simp] theorem eval_neg (v S p) : eval v S (neg p) ↔ ¬eval v S p := Iff.rfl

def eqc (a b : ℕ) := atom 0 a b 0
def addc (a b c : ℕ) := atom 1 a b c
def mulc (a b c : ℕ) := atom 2 a b c
def memc (a b : ℕ) := atom 3 a b 0
def zeroc (a : ℕ) := addc a a a
def onec (a : ℕ) := conj (neg (zeroc a)) (mulc a a a)
@[simp] theorem eval_eqc (v S a b) : eval v S (eqc a b) ↔ v a=v b := by simp [eqc,atomic]
@[simp] theorem eval_addc (v S a b c) : eval v S (addc a b c) ↔ v a+v b=v c := by simp [addc,atomic]
@[simp] theorem eval_mulc (v S a b c) : eval v S (mulc a b c) ↔ v a*v b=v c := by simp [mulc,atomic]
@[simp] theorem eval_memc (v S a b) : eval v S (memc a b) ↔ v a∈S b := by simp [memc,atomic]
@[simp] theorem eval_zeroc (v S a) : eval v S (zeroc a) ↔ v a=0 := by simp [zeroc]
@[simp] theorem eval_onec (v S a) : eval v S (onec a) ↔ v a=1 := by
  simp only [onec,eval_conj,eval_neg,eval_zeroc,eval_mulc]
  constructor
  · rintro ⟨ne,h⟩
    exact (mul_eq_right₀ ne).mp h
  · rintro e;simp [e]

def ltc (a b k : ℕ) := exN k (conj (neg (zeroc k)) (addc a k b))
theorem eval_ltc (v S a b k) (ha : a<k) (hb : b<k) : eval v S (ltc a b k) ↔ v a<v b := by
  simp only [ltc,eval_exN,eval_conj,eval_neg,eval_zeroc,eval_addc,update_self,
    update_of_ne (ne_of_lt ha),update_of_ne (ne_of_lt hb)]
  constructor
  · rintro ⟨x,ne,h⟩;omega
  · intro h;exact ⟨v b-v a,by omega,by omega⟩

def pairc (a b c k : ℕ) :=
  let low:=ltc a b k
  let f:=exN k (conj (mulc b b k) (addc k a c))
  let g:=exN k (exN (k+1) (conj (mulc a a k) (conj (addc k a (k+1)) (addc (k+1) b c))))
  disj (conj low f) (conj (neg low) g)

theorem eval_pairc (v S a b c k) (ha : a<k) (hb : b<k) (hc : c<k) :
    eval v S (pairc a b c k) ↔ Nat.pair (v a) (v b)=v c := by
  simp only [pairc,eval_disj,eval_conj,eval_neg,eval_exN,eval_ltc v S a b k ha hb,eval_mulc,eval_addc,
    update_self,update_of_ne (ne_of_lt ha),update_of_ne (ne_of_lt hb),update_of_ne (ne_of_lt hc),
    update_of_ne (ne_of_lt (Nat.lt_succ_of_lt ha)),update_of_ne (ne_of_lt (Nat.lt_succ_of_lt hb)),
    update_of_ne (ne_of_lt (Nat.lt_succ_of_lt hc)),update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k))]
  simp only [exists_eq_left',exists_and_left]
  by_cases h:v a<v b <;> simp [Nat.pair,h]

inductive Op | add | mul | pair
def Op.eval : Op→ℕ→ℕ→ℕ | .add=>Nat.add | .mul=>Nat.mul | .pair=>Nat.pair
def Op.code : Op→ℕ→ℕ→ℕ→ℕ→C | .add,a,b,c,_=>addc a b c | .mul,a,b,c,_=>mulc a b c | .pair,a,b,c,k=>pairc a b c k
theorem Op.correct (op : Op) (v S a b c k) (ha:a<k) (hb:b<k) (hc:c<k) :
    Second.eval v S (op.code a b c k) ↔ op.eval (v a) (v b)=v c := by
  cases op <;> first | exact eval_addc .. | exact eval_mulc .. | exact eval_pairc v S a b c k ha hb hc

inductive Expr
  | var (n : ℕ) | zero | one | bin (op : Op) (a b : Expr)
namespace Expr
def eval (v : ℕ→ℕ) : Expr→ℕ
  | .var i=>v i | .zero=>0 | .one=>1 | .bin op a b=>op.eval (eval v a) (eval v b)
def bound : Expr→ℕ
  | .var i=>i+1 | .zero | .one=>0 | .bin _ a b=>max a.bound b.bound
theorem stable (e : Expr) {k : ℕ} (h:e.bound≤k) (v : ℕ→ℕ) (a : ℕ) : e.eval (update v k a)=e.eval v := by
  induction e with
  | var i=>exact update_of_ne (Nat.ne_of_lt h) .. 
  | zero | one=>rfl
  | bin o x y ih jh=>simp [eval,ih ((le_max_left ..).trans h),jh ((le_max_right ..).trans h)]

def valueCode : Expr→ℕ→ℕ→C
  | .var i,t,_=>eqc i t
  | .zero,t,_=>zeroc t
  | .one,t,_=>onec t
  | .bin o a b,t,k=>exN k (exN (k+1) (conj (a.valueCode k (k+2))
      (conj (b.valueCode (k+1) (k+2)) (o.code k (k+1) t (k+2)))))

theorem value_correct (e : Expr) (v S t k) (h:e.bound≤k) (ht:t<k) :
    Second.eval v S (e.valueCode t k) ↔ e.eval v=v t := by
  induction e generalizing v t k with
  | var i=>exact eval_eqc .. 
  | zero=>exact (eval_zeroc ..).trans eq_comm
  | one=>exact (eval_onec ..).trans eq_comm
  | bin o a b ih jh=>
    have ha:= (le_max_left a.bound b.bound).trans h
    have hb:= (le_max_right a.bound b.bound).trans h
    simp only [valueCode,eval_exN,eval_conj,ih _ _ _ (by omega : a.bound≤k+2) (by omega : k<k+2),
      jh _ _ _ (by omega : b.bound≤k+2) (by omega : k+1<k+2),Op.correct _ _ _ _ _ _ _ (by omega : k<k+2)
      (by omega : k+1<k+2) (by omega : t<k+2),update_self,update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k)),
      update_of_ne (ne_of_lt ht),update_of_ne (ne_of_lt (Nat.lt_succ_of_lt ht)),
      stable a (Nat.le_succ_of_le ha),stable b (Nat.le_succ_of_le hb),stable a ha,stable b hb,eval]
    constructor
    · rintro ⟨_,_,rfl,rfl,H⟩;exact H
    · intro H;exact ⟨_,_,rfl,rfl,H⟩

end Expr
end ProfiniteGraph.Coding.Second
end

section
namespace ProfiniteGraph.Coding.Second
open Function
def iffCode (p q : C) := conj (imp p q) (imp q p)
@[simp] theorem eval_iffCode (v S p q) : eval v S (iffCode p q) ↔ (eval v S p ↔ eval v S q) := by simp [iffCode,iff_def]

abbrev var := Expr.var
abbrev add := Expr.bin .add
abbrev mul := Expr.bin .mul
abbrev pair := Expr.bin .pair
def equal (e f : Expr) : C :=
  let k:=max e.bound f.bound
  exN k (exN (k+1) (conj (e.valueCode k (k+2)) (conj (f.valueCode (k+1) (k+2)) (eqc k (k+1)))))
def member (e : Expr) (s : ℕ) : C := exN e.bound (conj (e.valueCode e.bound (e.bound+1)) (memc e.bound s))

@[simp] theorem eval_member (v S e s) : eval v S (member e s) ↔ e.eval v∈S s := by
  simp only [member,eval_exN,eval_conj,Expr.value_correct e _ _ _ _ (Nat.le_succ _) (Nat.lt_succ_self _),
    Expr.stable e le_rfl,eval_memc,update_self,exists_eq_left']

@[simp] theorem eval_equal (v S e f) : eval v S (equal e f) ↔ e.eval v=f.eval v := by
  let k:=max e.bound f.bound
  have he : e.bound≤k:=le_max_left ..
  have hf : f.bound≤k:=le_max_right ..
  change eval v S (exN k (exN (k+1) (conj (e.valueCode k (k+2)) (conj (f.valueCode (k+1) (k+2)) (eqc k (k+1)))))) ↔ _
  simp only [eval_exN,eval_conj,eval_eqc,Expr.value_correct e _ _ _ _ (by omega : e.bound≤k+2) (by omega : k<k+2),
    Expr.value_correct f _ _ _ _ (by omega : f.bound≤k+2) (by omega : k+1<k+2),Expr.stable e (Nat.le_succ_of_le he),
    Expr.stable f (Nat.le_succ_of_le hf),Expr.stable e he,Expr.stable f hf,update_self,
    update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k))]
  constructor
  · rintro ⟨_,_,rfl,rfl,H⟩;exact H
  · intro H;exact ⟨_,_,rfl,rfl,H⟩

/-- A set codes the entire graph of a total function with Mathlib's pairing. -/
def Graph (X : Set ℕ) (f : ℕ→ℕ) := ∀x y,Nat.pair x y∈X ↔ f x=y
def graphSet (f : ℕ→ℕ) := {z : ℕ | f z.unpair.1=z.unpair.2}
theorem graphSet_ok (f : ℕ→ℕ) : Graph (graphSet f) f := by intro x y;simp [graphSet]

def DefGraph (f : ℕ→ℕ) := ∀s : ℕ,∃p : C,∀v S,eval v S p ↔ Graph (S s) f
def graphCode (s : ℕ) (p : C) := allN 0 (allN 1 (iffCode (member (pair (var 0) (var 1)) s) p))

theorem eval_graphCode (v S s p) : eval v S (graphCode s p) ↔
    ∀x y,Nat.pair x y∈S s ↔ eval (update (update v 0 x) 1 y) S p := by
  simp [graphCode,Expr.eval,Op.eval,update_of_ne]

theorem diagram {f : ℕ→ℕ} (formula : C) (holds : ∀v S,eval v S formula ↔ f (v 0)=v 1) : DefGraph f := by
  intro s;refine ⟨graphCode s formula,fun v S=>?_⟩
  simp [eval_graphCode,holds,Graph,update_of_ne]

/-- The graph variables for two previously defined functions can be bound
locally around an arithmetical graph characterization. -/
theorem useGraphs {f g h : ℕ→ℕ} (hf : DefGraph f) (hg : DefGraph g)
    (make : ∀s A B,∃p,∀v S,Graph (S A) f→Graph (S B) g→(eval v S p ↔ Graph (S s) h)) : DefGraph h := by
  intro s
  let A:=s+1;let B:=s+2
  obtain ⟨pf,F⟩:=hf A
  obtain ⟨pg,G⟩:=hg B
  obtain ⟨p,P⟩:=make s A B
  refine ⟨exS A (exS B (conj pf (conj pg p))),fun v S=>?_⟩
  simp only [eval_exS,eval_conj,F,G,update_self,update_of_ne (by dsimp [A,B];omega : A≠B)]
  constructor
  · rintro ⟨a,b,fa,gb,hp⟩
    have x:=(P v (update (update S A a) B b) (by simpa [A,B,update_of_ne] using fa) (by simpa using gb)).mp hp
    simpa [A,B,update_of_ne] using x
  · intro H
    let a:=graphSet f;let b:=graphSet g
    refine ⟨a,b,graphSet_ok _,graphSet_ok _,(P v _ ?_ ?_).mpr ?_⟩
    · simpa [A,B,update_of_ne] using graphSet_ok f
    · simpa using graphSet_ok g
    · simpa [A,B,update_of_ne] using H

end ProfiniteGraph.Coding.Second
end

section
namespace ProfiniteGraph.Coding.Second
open Function

theorem def_zero : DefGraph (fun _=>0) := diagram (equal .zero (var 1)) (by intros;simp [Expr.eval])
theorem def_succ : DefGraph Nat.succ := diagram (equal (add (var 0) .one) (var 1)) (by intros;simp [Expr.eval,Op.eval])
theorem def_left : DefGraph (fun n : ℕ=>n.unpair.1) := by
  apply diagram (exN 2 (equal (pair (var 1) (var 2)) (var 0)))
  intro v S;simp [Expr.eval,Op.eval,update_of_ne]
  exact ⟨by rintro ⟨z,e⟩;rw [←e,Nat.unpair_pair],fun h=>⟨(v 0).unpair.2,by simpa [←h] using Nat.pair_unpair (v 0)⟩⟩
theorem def_right : DefGraph (fun n : ℕ=>n.unpair.2) := by
  apply diagram (exN 2 (equal (pair (var 2) (var 1)) (var 0)))
  intro v S;simp [Expr.eval,Op.eval,update_of_ne]
  exact ⟨by rintro ⟨z,e⟩;rw [←e,Nat.unpair_pair],fun h=>⟨(v 0).unpair.1,by simpa [←h] using Nat.pair_unpair (v 0)⟩⟩

abbrev atGraph (s : ℕ) (x y : Expr) := member (pair x y) s
@[simp] theorem eval_atGraph (v S s x y) : eval v S (atGraph s x y) ↔ Nat.pair (x.eval v) (y.eval v)∈S s := eval_member ..

theorem def_comp {f g} (hf : DefGraph f) (hg : DefGraph g) : DefGraph (fun n=>f (g n)) := by
  apply useGraphs hf hg;intro s A B
  refine ⟨graphCode s (exN 2 (conj (atGraph B (var 0) (var 2)) (atGraph A (var 2) (var 1)))),?_⟩
  intro v S F G;unfold Graph at F G;simp [eval_graphCode,Graph,F,G,Expr.eval,Op.eval,update_of_ne]

theorem def_pair {f g} (hf : DefGraph f) (hg : DefGraph g) : DefGraph (fun n=>Nat.pair (f n) (g n)) := by
  apply useGraphs hf hg;intro s A B
  let p:=exN 2 (exN 3 (conj (atGraph A (var 0) (var 2))
    (conj (atGraph B (var 0) (var 3)) (equal (pair (var 2) (var 3)) (var 1)))))
  refine ⟨graphCode s p,?_⟩
  intro v S F G;unfold Graph at F G;simp only [eval_graphCode,p,eval_exN,eval_conj,eval_atGraph,eval_equal,Expr.eval,Op.eval,F,G,Graph]
  simp [update_of_ne,exists_and_left]

def recurrence (s A B : ℕ) : C :=
  let x:=var 0;let n:=var 1;let y:=var 2;let prev:=var 3
  conj (allN 0 (allN 2 (iffCode (atGraph s (pair x .zero) y) (atGraph A x y))))
    (allN 0 (allN 1 (allN 2 (iffCode (atGraph s (pair x (add n .one)) y)
      (exN 3 (conj (atGraph s (pair x n) prev) (atGraph B (pair x (pair n prev)) y)))))))

theorem eval_recurrence (s A B : ℕ) (v S) :
    eval v S (recurrence s A B) ↔
    (∀x y,Nat.pair (Nat.pair x 0) y∈S s ↔ Nat.pair x y∈S A) ∧
    (∀x n y,Nat.pair (Nat.pair x (n+1)) y∈S s ↔ ∃w,Nat.pair (Nat.pair x n) w∈S s ∧ Nat.pair (Nat.pair x (Nat.pair n w)) y∈S B) := by
  simp [recurrence,Expr.eval,Op.eval,update_of_ne]

/-- Recursion is specified by its base and successor graphs on all natural
indices. Induction gives both existence and uniqueness of each indicated output. -/
theorem def_prec {f g} (hf : DefGraph f) (hg : DefGraph g) :
    DefGraph (Nat.unpaired fun x n=>Nat.rec (f x) (fun i prev=>g (Nat.pair x (Nat.pair i prev))) n) := by
  apply useGraphs hf hg;intro s A B
  refine ⟨recurrence s A B,?_⟩
  intro v S F G
  unfold Graph at F G
  let r (x n : ℕ) : ℕ := Nat.rec (f x) (fun i prev=>g (Nat.pair x (Nat.pair i prev))) n
  rw [eval_recurrence]
  constructor
  · rintro ⟨base,step⟩
    have eq (x n y : ℕ) : Nat.pair (Nat.pair x n) y∈S s ↔ r x n=y := by
      induction n generalizing y with
      | zero=>exact (base x y).trans (F x y)
      | succ n ih=>
        rw [step]
        change _ ↔ g (Nat.pair x (Nat.pair n (r x n)))=y
        simp only [ih,G,exists_eq_left']
    intro z y
    simpa [Nat.unpaired,r] using eq z.unpair.1 z.unpair.2 y
  · intro H
    have eq (x n y : ℕ) : Nat.pair (Nat.pair x n) y∈S s ↔ r x n=y := by simpa [Nat.unpaired,r] using H (Nat.pair x n) y
    constructor
    · intro x y;exact (eq x 0 y).trans (F x y).symm
    · intro x n y;rw [eq];simp only [eq,G,exists_eq_left'];rfl

theorem definable_primitive_graph {f : ℕ→ℕ} (h : Primrec f) : DefGraph f := by
  have h' := Primrec.nat_iff.mp h
  clear h
  induction h' with
  | zero=>exact def_zero
  | succ=>exact def_succ
  | left=>exact def_left
  | right=>exact def_right
  | pair _ _ hf hg=>exact def_pair hf hg
  | comp _ _ hf hg=>exact def_comp hf hg
  | prec _ _ hf hg=>exact def_prec hf hg

end ProfiniteGraph.Coding.Second
end

noncomputable section
namespace ProfiniteGraph.Coding
open Function Second

structure TablePrograms (T : Tower) where
  multiply : ℕ→ℕ
  inverse : ℕ→ℕ
  bond : ℕ→ℕ
  product_ok : ∀n (a b : (T.table n).Carrier),multiply (Nat.pair n (Nat.pair a.val b.val))=(a*b).val
  inv_ok : ∀n (a : (T.table n).Carrier),inverse (Nat.pair n a.val)=a⁻¹.val
  bond_ok : ∀n (a : (T.table (n+1)).Carrier),bond (Nat.pair n a.val)=(T.bond n a).val

namespace TablePrograms
variable {T : Tower}
def function (P : TablePrograms T) : Fin 5→ℕ→ℕ := ![fun n=>(T.table n).size,fun n=>(T.table n).unit.val,P.multiply,P.inverse,P.bond]

theorem exists_programs (h : T.HasPrimitiveRecursivePresentation) : ∃P : TablePrograms T,∀i,Primrec (P.function i) := by
  obtain ⟨size,unit,⟨m,hm,M⟩,⟨i,hi,I⟩,⟨d,hd,D⟩⟩:=h
  let P : TablePrograms T:=⟨fun z=>m (z.unpair.1,z.unpair.2.unpair),fun z=>i z.unpair.1 z.unpair.2,fun z=>d z.unpair.1 z.unpair.2,
    by intro n a b;simp only [Nat.unpair_pair];exact M n a b,by intro n a;simp only [Nat.unpair_pair];exact I n a,by intro n a;simp only [Nat.unpair_pair];exact D n a⟩
  refine ⟨P,fun j=>?_⟩
  fin_cases j
  · exact size
  · exact unit
  · exact hm.comp ((Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  · exact hi.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  · exact hd.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

def Graphs (P : TablePrograms T) (S : ℕ→Set ℕ) := ∀i : Fin 5,Graph (S i.val) (P.function i)
theorem Graphs.update {P : TablePrograms T} {S : ℕ→Set ℕ} (h : P.Graphs S) (j) (X : Set ℕ) :
    P.Graphs (Function.update S (5+j) X) := by
  intro i;rw [update_of_ne (show i.val≠5+j by have:=i.isLt;omega)];exact h i

end TablePrograms

/-- The formula recognizes the graphs of all coherent finite-coordinate paths. -/
def pathCode (s : ℕ) : C :=
  let n:=var 0;let a:=var 1;let b:=var 2
  let total:=allN 0 (exN 1 (atGraph s n a))
  let unique:=allN 0 (allN 1 (allN 2 (imp (conj (atGraph s n a) (atGraph s n b)) (equal a b))))
  let bounded:=allN 0 (allN 1 (imp (atGraph s n a) (exN 2 (conj (atGraph 0 n b) (ltc 1 2 3)))))
  let coherent:=allN 0 (allN 1 (allN 2 (imp (conj (atGraph s (add n .one) a) (atGraph s n b)) (atGraph 4 (pair n a) b))))
  conj total (conj unique (conj bounded coherent))

def coord {T : Tower} (x : T.limit) (n : ℕ) := (x.val n).val

def IsPath {T : Tower} (X : Set ℕ) := ∃x : T.limit,Graph X (coord x)

theorem path_correct {T : Tower} (P : TablePrograms T) (v S) (H : P.Graphs S) (s : ℕ) :
    Second.eval v S (pathCode s) ↔ IsPath (T:=T) (S s) := by
  have sz : Graph (S 0) (fun n=>(T.table n).size):=H 0
  have bond : Graph (S 4) P.bond:=H 4
  unfold pathCode
  simp only [eval_conj,eval_allN,eval_exN,eval_imp,eval_atGraph,eval_equal,Expr.eval,Op.eval,sz _ _,bond _ _,
    eval_ltc _ _ 1 2 3 (by decide) (by decide),Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠1),
    Function.update_of_ne (by decide : (0:ℕ)≠2),Function.update_of_ne (by decide : (1:ℕ)≠2),exists_eq_left']
  constructor
  · rintro ⟨total,unique,bounded,coh⟩
    let a (n : ℕ):=(total n).choose
    have mem (n) : Nat.pair n (a n)∈S s := (total n).choose_spec
    let f (n : ℕ) : (T.table n).Carrier:=⟨a n,bounded n _ (mem n)⟩
    have eq (n : ℕ) : T.bond n (f (n+1))=f n := by
      apply Fin.ext
      exact (P.bond_ok n (f (n+1))).symm.trans (coh n _ _ ⟨mem _,mem _⟩)
    refine ⟨⟨f,eq⟩,fun n b=>⟨fun hb=>unique n _ _ ⟨mem n,hb⟩,?_⟩⟩
    rintro rfl;exact mem n
  · rintro ⟨x,G⟩
    refine ⟨fun n=>⟨coord x n,(G _ _).mpr rfl⟩,fun n a b ⟨ha,hb⟩=>((G _ _).mp ha).symm.trans ((G _ _).mp hb),?_,?_⟩
    · intro n a ha;rw [←(G _ _).mp ha];exact (x.val n).isLt
    · intro n a b ⟨ha,hb⟩;rw [←(G _ _).mp ha,←(G _ _).mp hb];change P.bond (Nat.pair n (x.val (n+1)).val)=(x.val n).val
      rw [P.bond_ok]
      exact congrArg Fin.val (x.property n)

end ProfiniteGraph.Coding
end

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
end

noncomputable section
open Classical
namespace ProfiniteGraph.Coding
open Function Arithmetic Element Set Nat.Partrec
abbrev args (c : C) := ((val c).unpair.1,(val c).unpair.2.unpair.1,(val c).unpair.2.unpair.2)
def lowerBinder (tag : C) (p : C) :=
  let n:=val tag/2
  if val tag%2=0 then Pure.all (numName n) (imp (guardCode (numName n)) p) else Pure.all (setName n) p

/-- Compile arbitrary arithmetic syntax trees uniformly, using the even group
variables for numbers and the odd group variables for sets. -/
def lower : C→C
  | .succ=>top
  | .rfind' p=>neg (lower p)
  | .pair p q=>conj (lower p) (lower q)
  | .comp k p=>atomCode (val k) (args p).1 (args p).2.1 (args p).2.2
  | .prec t p=>lowerBinder t (lower p)
  | _=>bottom

/-- A strict upper bound on the arithmetic variable names read by any atom. -/
def support : C→ℕ
  | .rfind' p | .prec _ p=>support p
  | .pair p q=>max (support p) (support q)
  | .comp _ p=>(args p).1+(args p).2.1+(args p).2.2+1
  | _=>0

def Matches (u : ℕ→Element graph) (v : ℕ→ℕ) (S : ℕ→Set ℕ) (k : ℕ) :=
  (∀j<k,Good (u (numName j)) (v j)) ∧ (∀j<k,∀a,Reads (u (setName j)) a ↔ a∈S j)

theorem matches_mono {u v S k l} (h : Matches u v S k) (le : l≤k) : Matches u v S l :=
  ⟨fun j jh=>h.1 j (lt_of_lt_of_le jh le),fun j jh=>h.2 j (lt_of_lt_of_le jh le)⟩

theorem update_num {u v S k} (h : Matches u v S k) {g n a} (good : Good g a) :
    Matches (update u (numName n) g) (update v n a) S k := by
  constructor
  · intro j hj;by_cases e:j=n
    · subst j;simpa using good
    · simpa [e,show numName j≠numName n by unfold numName;omega] using h.1 j hj
  · intro j hj t;simpa [show setName j≠numName n by unfold setName numName;omega] using h.2 j hj t

theorem update_set {u v S k} (h : Matches u v S k) {g n A} (read : ∀a,Reads g a ↔ a∈A) :
    Matches (update u (setName n) g) v (update S n A) k := by
  constructor
  · intro j hj;simpa [show numName j≠setName n by unfold setName numName;omega] using h.1 j hj
  · intro j hj t;by_cases e:j=n
    · subst j;simpa using read t
    · simpa [e,show setName j≠setName n by unfold setName;omega] using h.2 j hj t

def representsSet (A : Set ℕ) : Element graph :=
  Element.sign (fun z=>decide (∃n,Arithmetic.index (numberNode n)=z ∧ n∈A))

theorem representsSet_correct (A : Set ℕ) (n : ℕ) : Reads (representsSet A) n ↔ n∈A := by
  change decide (∃a,Arithmetic.index (numberNode a)=Arithmetic.index (numberNode n) ∧ a∈A)=true ↔ _
  simp [numberNode]

theorem lower_correct (p : C) (u v S) (h : Matches u v S (support p)) :
    Pure.eval u (lower p) ↔ Second.eval v S p := by
  induction p generalizing u v S with
  | zero | succ | left | right=>rfl
  | rfind' p ih=>exact not_congr (ih u v S h)
  | pair p q ih jh=>exact and_congr (ih u v S (matches_mono h (le_max_left ..))) (jh u v S (matches_mono h (le_max_right ..)))
  | comp t p _ _=>
    exact atom_correct u v S _ _ _ _ (h.1 _ (by simp only [support];omega)) (h.1 _ (by simp only [support];omega))
      (h.1 _ (by simp only [support];omega)) (h.2 _ (by simp only [support];omega))
  | prec t p _ ih=>
    simp only [lower,lowerBinder,Second.eval]
    split
    · simp only [Pure.eval_all,Pure.eval_imp]
      constructor
      · intro f a
        let g : Element graph:=Element.vertex (Arithmetic.index (numberNode a))
        have good : Good g a:=vertex_rep _
        exact (ih _ _ _ (update_num h good)).mp (f g ((guard_correct _ _).mpr ⟨a,by simpa using good⟩))
      · intro f g guard'
        obtain ⟨a,good⟩:=(guard_correct _ _).mp guard'
        rw [update_self] at good
        exact (ih _ _ _ (update_num h good)).mpr (f a)
    · simp only [Pure.eval_all]
      constructor
      · intro f A
        exact (ih _ _ _ (update_set h (representsSet_correct A))).mp (f (representsSet A))
      · intro f g
        exact (ih _ _ _ (update_set (g:=g) h (A:={a|Reads g a}) (fun _=>Iff.rfl))).mpr (f _)

def guards : ℕ→C
  | 0=>top
  | k+1=>conj (guardCode (numName k)) (guards k)

theorem guards_correct (u : ℕ→Element graph) (k : ℕ) :
    Pure.eval u (guards k) ↔ ∀j<k,∃a,Good (u (numName j)) a := by
  induction k with
  | zero=>simp [guards,top,Pure.eval]
  | succ k ih=>
    change (Pure.eval u (guardCode (numName k)) ∧ Pure.eval u (guards k)) ↔ _
    rw [guard_correct,ih]
    constructor
    · intro h j hj;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact h.2 j lt
      · exact h.1
    · intro h;exact ⟨h k (Nat.lt_succ_self _),fun j hj=>h j (Nat.lt_succ_of_lt hj)⟩

/-- Truth under universal closure, a total convention on formula codes. -/
def arithmeticTruth (p : C) := ∀v S,Second.eval v S p
def groupTruth (G : Type*) [Group G] (p : C) := ∀v : ℕ→G,Pure.eval v p
def lowerClosed (p : C) := imp (guards (support p)) (lower p)

theorem lowerClosed_correct (p : C) : arithmeticTruth p ↔ groupTruth (Element graph) (lowerClosed p) := by
  constructor
  · intro f u
    apply (Pure.eval_imp ..).mpr;intro ok
    have H:=(guards_correct _ _).mp ok
    let v (n : ℕ) := if l:n<support p then (H n l).choose else 0
    let S (n : ℕ) := {a | Reads (u (setName n)) a}
    exact (lower_correct p u v S ⟨fun j l=>by simpa [v,l] using (H j l).choose_spec,fun _ _ _=>Iff.rfl⟩).mpr (f v S)
  · intro f v S
    let u (j : ℕ) : Element graph:=if j%2=0 then Element.vertex (Arithmetic.index (numberNode (v (j/2)))) else representsSet (S (j/2))
    have good (j : ℕ) : Good (u (numName j)) (v j) := by simpa [u,numName] using (vertex_rep (R:=graph) (Arithmetic.index (numberNode (v j))))
    have read (j a : ℕ) : Reads (u (setName j)) a ↔ a∈S j := by simpa [u,setName,show (2*j+1)/2=j by omega] using representsSet_correct (S j) a
    exact (lower_correct p u v S ⟨fun j _=>good j,fun j _=>read j⟩).mp
      ((Pure.eval_imp ..).mp (f u) ((guards_correct ..).mpr (fun j _=>⟨_,good j⟩)))

end ProfiniteGraph.Coding
end

section
namespace ProfiniteGraph.Coding
open Function Arithmetic Element Encodable Denumerable Nat.Partrec
variable {A B : Type*} [Primcodable A] [Primcodable B]

/-- Primitive recursion on the chosen syntax trees, with access to the original children. -/
def treeFold (z s l r : B) (f g h : C×C×B×B→B) (u : C×B→B) (c : C) : B :=
  Code.recOn c z s l r (fun a b x y=>f (a,b,x,y)) (fun a b x y=>g (a,b,x,y)) (fun a b x y=>h (a,b,x,y)) (fun a x=>u (a,x))

theorem prim_treeFold (z s l r : B) {f g h : C×C×B×B→B} {u : C×B→B}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hu : Primrec u) :
    Primrec (treeFold z s l r f g h u) :=
  Code.primrec_recOn Primrec.id (Primrec.const z) (Primrec.const s) (Primrec.const l) (Primrec.const r)
    (hf.comp Primrec.snd) (hg.comp Primrec.snd) (hh.comp Primrec.snd) (hu.comp Primrec.snd)

theorem prim_imp : Primrec₂ imp := Code.primrec_rfind'.comp₂
  (Code.primrec₂_pair.comp₂ Primrec₂.left (Code.primrec_rfind'.comp₂ Primrec₂.right))

theorem prim_all : Primrec₂ Pure.all := Code.primrec₂_prec.comp₂ ((Primrec.ofNat C).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_var : Primrec Pure.var := Code.primrec₂_comp.comp (Primrec.ofNat C) (Primrec.const Code.zero)

theorem prim_quoteTerm {n} (t : GTerm n) (x : Fin n→A→ℕ) (hx : ∀j,Primrec (x j)) :
    Primrec (fun a=>quoteTerm (fun j=>x j a) t) := by
  induction t with
  | one=>exact Primrec.const _
  | var i=>exact prim_var.comp (hx i)
  | mul t u ih jh=>exact Code.primrec₂_pair.comp ih jh
  | inv t ih=>exact Code.primrec_rfind'.comp ih

theorem prim_quoteGroup {n} (p : GFormula n) (x : Fin n→A→ℕ) (b : A→ℕ) (hx : ∀j,Primrec (x j)) (hb : Primrec b) :
    Primrec (fun a=>quoteGroup (fun j=>x j a) (b a) p) := by
  induction p generalizing b with
  | eq t u=>exact Code.primrec₂_comp.comp (prim_quoteTerm t x hx) (prim_quoteTerm u x hx)
  | neg p ih=>exact Code.primrec_rfind'.comp (ih x b hx hb)
  | conj p q ih jh=>exact Code.primrec₂_pair.comp (ih x b hx hb) (jh x b hx hb)
  | all p ih=>
    let y : Fin (_+1)→A→ℕ:=Fin.cons b x
    have hy (j) : Primrec (y j) := Fin.cases hb hx j
    have H:=prim_all.comp hb (ih y (fun a=>b a+1) hy (Primrec.succ.comp hb))
    apply H.of_eq;intro a
    have eq : (fun j=>y j a)=Fin.cons (b a) (fun j=>x j a) := funext (fun j=>Fin.cases rfl (fun _=>rfl) j)
    rw [eq];rfl

theorem prim_guardCode : Primrec guardCode := prim_quoteGroup indicator (fun _=>id) Nat.succ (fun _=>Primrec.id) Primrec.succ

theorem prim_numName : Primrec numName := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
theorem prim_setName : Primrec setName := Primrec.succ.comp prim_numName

theorem prim_atomFixed (p : GFormula 4) {a b c : A→ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun z=>quoteGroup (argumentNames (a z) (b z) (c z)) (freshBase (a z) (b z) (c z)) p) := by
  apply prim_quoteGroup
  · intro j;fin_cases j <;> first | exact prim_numName.comp ha | exact prim_numName.comp hb | exact prim_numName.comp hc | exact prim_setName.comp hb
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) hc)) (Primrec.const 2)

theorem prim_atomCode {k a b c : A→ℕ} (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun z=>atomCode (k z) (a z) (b z) (c z)) := by
  have fixed (j : ℕ) := prim_atomFixed (atomTemplate j) ha hb hc
  refine (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) (fixed 0) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (fixed 1)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) (fixed 2) (fixed 3)))).of_eq ?_
  intro z
  by_cases e:k z=0 <;> by_cases f:k z=1 <;> by_cases g:k z=2 <;>
    simp [e,f,g,atomCode,atomTemplate,arithmeticAtom]

theorem prim_binder : Primrec₂ lowerBinder := by
  let n : Primrec (fun p : C×C=>val p.1/2) := Primrec.nat_div.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
    (Primrec.const 0)) (prim_all.comp (prim_numName.comp n) (prim_imp.comp (prim_guardCode.comp (prim_numName.comp n)) Primrec.snd))
    (prim_all.comp (prim_setName.comp n) Primrec.snd))

theorem prim_args {p : A→C} (hp : Primrec p) : Primrec (fun a=>args (p a)) := by
  let u:=Primrec.unpair.comp (Primrec.encode.comp hp)
  exact (Primrec.fst.comp u).pair (Primrec.unpair.comp (Primrec.snd.comp u))

theorem prim_lower : Primrec lower := by
  let f (p : C×C×C×C):=conj p.2.2.1 p.2.2.2
  let g (p : C×C×C×C):=atomCode (val p.1) (args p.2.1).1 (args p.2.1).2.1 (args p.2.1).2.2
  let h (p : C×C×C×C):=lowerBinder p.1 p.2.2.2
  let u (p : C×C):=neg p.2
  have H:=prim_treeFold bottom top bottom bottom (f:=f) (g:=g) (h:=h) (u:=u)
    (Code.primrec₂_pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (prim_atomCode (Primrec.encode.comp Primrec.fst) (Primrec.fst.comp (prim_args (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd)))))
    (prim_binder.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Code.primrec_rfind'.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,lower,f,g,h,u]

theorem prim_support : Primrec support := by
  let f (p : C×C×ℕ×ℕ):=max p.2.2.1 p.2.2.2
  let g (p : C×C×ℕ×ℕ):=(args p.2.1).1+(args p.2.1).2.1+(args p.2.1).2.2+1
  let h (p : C×C×ℕ×ℕ):=p.2.2.2
  let u (p : C×ℕ):=p.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp (prim_args (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd))))) (Primrec.snd.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd))))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,support,f,g,h,u]

theorem prim_guards : Primrec guards := by
  apply (Primrec.nat_rec₁ top (Code.primrec₂_pair.comp₂ ((prim_guardCode.comp prim_numName).comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change conj _ _=conj _ (guards n);rw [ih]

theorem lower_reduction : arithmeticTruth ≤₀ groupTruth (Element graph) :=
  ⟨lowerClosed,(prim_imp.comp (prim_guards.comp prim_support) prim_lower).to_comp,lowerClosed_correct⟩

end ProfiniteGraph.Coding
end

section
namespace ProfiniteGraph.Coding
open Function
theorem term_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (v : ℕ→G) (p : C) :
    Pure.term (e ∘ v) p=e (Pure.term v p) := by
  induction p <;> simp [Pure.term, *]

theorem pure_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (v : ℕ→G) (p : C) :
    Pure.eval (e ∘ v) p ↔ Pure.eval v p := by
  induction p generalizing v with
  | zero | succ | left | right=>rfl
  | pair p q ih jh=>exact and_congr (ih v) (jh v)
  | comp t u _ _=>simp [Pure.eval,term_equiv]
  | rfind' p ih=>exact not_congr (ih v)
  | prec t p _ ih=>
    have eq (x : G) : update (e ∘ v) (val t) (e x)=e ∘ update v (val t) x := by
      funext i;by_cases h:i=val t <;> simp [h,Function.comp_def]
    constructor
    · intro g x;exact (ih _).mp (eq x ▸ g (e x))
    · intro g y;obtain ⟨x,rfl⟩:=e.surjective y;rw [eq];exact (ih _).mpr (g x)

theorem truth_equiv {G H : Type*} [Group G] [Group H] (e : G≃*H) (p : C) : groupTruth G p ↔ groupTruth H p := by
  constructor
  · intro f v;have eq : e ∘ (e.symm ∘ v)=v := by funext i;simp
    exact eq ▸ (pure_equiv e (e.symm ∘ v) p).mpr (f _)
  · intro f v;exact (pure_equiv e v p).mp (f _)

noncomputable def fixedTower := Effective.tower Arithmetic.adjacency
noncomputable def fixedEquiv : Element Arithmetic.graph ≃* fixedTower.limit := by
  have h : Element (Effective.Rel Arithmetic.adjacency)=Element Arithmetic.graph := congrArg Element Arithmetic.adj_rel
  exact (MulEquiv.cast (by rw [Arithmetic.adj_rel])).trans (Effective.equiv Arithmetic.adjacency)

theorem fixed_primitive : fixedTower.HasPrimitiveRecursivePresentation := Effective.tower_primitive Arithmetic.prim_adjacency

/-- The reduction is a total primitive recursive compiler on Gödel codes.
Its target is the pure group theory of one uniformly computable tower. -/
theorem computable_tower_hardness : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧ arithmeticTruth ≤₀ groupTruth T.limit := by
  refine ⟨fixedTower,fixed_primitive,lowerClosed,(prim_imp.comp (prim_guards.comp prim_support) prim_lower).to_comp,?_⟩
  intro p;exact (lowerClosed_correct p).trans (truth_equiv fixedEquiv _)

end ProfiniteGraph.Coding
end

noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Nat.Partrec
variable {T : Tower}

def pathName (j : ℕ) := 5+j
def useOutput (i : ℕ) (p : C) := exN 1 (conj (eqc 1 i) p)
theorem eval_useOutput (v S i p) (hi : i≠1) :
    Second.eval v S (useOutput i p) ↔ Second.eval (update v 1 (v i)) S p := by simp [useOutput,update_of_ne hi]

def productTerm (p q : C) := exN 2 (exN 3 (conj (useOutput 2 p) (conj (useOutput 3 q)
  (atGraph 2 (pair (var 0) (pair (var 2) (var 3))) (var 1)))))

def inverseTerm (p : C) := exN 2 (conj (useOutput 2 p) (atGraph 3 (pair (var 0) (var 2)) (var 1)))

def termCode : C→C
  | .comp t _=>atGraph (pathName (val t)) (var 0) (var 1)
  | .pair t u=>productTerm (termCode t) (termCode u)
  | .rfind' t=>inverseTerm (termCode t)
  | _=>atGraph 1 (var 0) (var 1)

def termSupport : C→ℕ
  | .comp t _=>val t+1 | .pair a b=>max (termSupport a) (termSupport b)
  | .rfind' a=>termSupport a | _=>0

def PathMatches (S : ℕ→Set ℕ) (u : ℕ→T.limit) (k : ℕ) := ∀j<k,Graph (S (pathName j)) (coord (u j))
theorem PathMatches.mono {S u k l} (h : PathMatches (T:=T) S u k) (hl : l≤k) : PathMatches S u l :=
  fun j hj=>h j (lt_of_lt_of_le hj hl)

theorem term_correct (P : TablePrograms T) (t : C) (v S) (u : ℕ→T.limit) (H : P.Graphs S) (h : PathMatches S u (termSupport t)) :
    Second.eval v S (termCode t) ↔ coord (Pure.term u t) (v 0)=v 1 := by
  have unit : Graph (S 1) (fun n=>(T.table n).unit.val):=H 1
  have prod : Graph (S 2) P.multiply:=H 2
  have inv : Graph (S 3) P.inverse:=H 3
  induction t generalizing v with
  | zero | succ | left | right | prec _ _ _ _=>exact (eval_atGraph ..).trans (unit _ _)
  | comp t x _ _=>exact (eval_atGraph ..).trans (h (val t) (Nat.lt_succ_self _) _ _)
  | pair t z ih jh=>
    have I:=fun w=>ih w (h.mono (le_max_left ..))
    have J:=fun w=>jh w (h.mono (le_max_right ..))
    simp only [termCode,productTerm,eval_exN,eval_conj,eval_useOutput _ _ _ _ (by decide : 2≠1),
      eval_useOutput _ _ _ _ (by decide : 3≠1),eval_atGraph,Expr.eval,Op.eval,I,J,prod _ _]
    simp only [update_self,update_of_ne (by decide : (0:ℕ)≠1),update_of_ne (by decide : (0:ℕ)≠2),
      update_of_ne (by decide : (0:ℕ)≠3),update_of_ne (by decide : (1:ℕ)≠2),update_of_ne (by decide : (1:ℕ)≠3),
      update_of_ne (by decide : (2:ℕ)≠3)]
    constructor
    · rintro ⟨_,_,rfl,rfl,e⟩;rw [coord,coord,P.product_ok] at e;exact e
    · intro e;refine ⟨_,_,rfl,rfl,?_⟩;rw [coord,coord,P.product_ok];exact e
  | rfind' t ih=>
    simp only [termCode,inverseTerm,eval_exN,eval_conj,eval_useOutput _ _ _ _ (by decide : 2≠1),ih _ h,
      eval_atGraph,Expr.eval,Op.eval,inv _ _,update_self,update_of_ne (by decide : (0:ℕ)≠1),
      update_of_ne (by decide : (0:ℕ)≠2),update_of_ne (by decide : (1:ℕ)≠2),exists_eq_left'];rw [coord,P.inv_ok];rfl

def groupEquality (p q : C) := allN 0 (allN 1 (iffCode p q))
def upperBinder (j : ℕ) (p : C) := allS (pathName j) (imp (pathCode (pathName j)) p)

def upper : C→C
  | .succ=>top
  | .comp t z=>groupEquality (termCode t) (termCode z)
  | .pair p q=>conj (upper p) (upper q)
  | .rfind' p=>neg (upper p)
  | .prec j p=>upperBinder (val j) (upper p)
  | _=>bottom

def groupSupport : C→ℕ
  | .comp t z=>max (termSupport t) (termSupport z)
  | .pair p q=>max (groupSupport p) (groupSupport q)
  | .rfind' p | .prec _ p=>groupSupport p
  | _=>0

theorem PathMatches.extend {S u k} (h : PathMatches (T:=T) S u k) {j X g} (hx : Graph X (coord g)) :
    PathMatches (update S (pathName j) X) (update u j g) k := by
  intro i hi;by_cases e:i=j
  · subst i;simpa using hx
  · simpa [e,show pathName i≠pathName j by unfold pathName;omega] using h i hi

theorem upper_correct (P : TablePrograms T) (p : C) (v S) (u : ℕ→T.limit) (H : P.Graphs S) (h : PathMatches S u (groupSupport p)) :
    Second.eval v S (upper p) ↔ Pure.eval u p := by
  induction p generalizing u S with
  | zero | succ | left | right=>rfl
  | rfind' p ih=>exact not_congr (ih S u H h)
  | pair p q ih jh=>exact and_congr (ih S u H (h.mono (le_max_left ..))) (jh S u H (h.mono (le_max_right ..)))
  | comp t z _ _=>
    simp only [upper,groupEquality,eval_allN,eval_iffCode,term_correct P t _ _ u H (h.mono (le_max_left ..)),
      term_correct P z _ _ u H (h.mono (le_max_right ..)),update_self,update_of_ne (by decide : (0:ℕ)≠1),Pure.eval]
    constructor
    · intro f
      apply Subtype.ext;funext n;apply Fin.ext;exact ((f n _).mp rfl).symm
    · rintro e;rw [e];simp
  | prec j p _ ih=>
    simp only [upper,upperBinder,eval_allS,eval_imp]
    constructor
    · intro w g
      let X:=graphSet (coord g)
      have hx:Graph X (coord g):=graphSet_ok _
      have H':=H.update (val j) X
      have path:Second.eval v (update S (pathName (val j)) X) (pathCode (pathName (val j))) :=
        (path_correct P _ _ H' _).mpr ⟨g,by simpa [pathName] using hx⟩
      exact (ih _ _ H' (h.extend hx)).mp (w X path)
    · intro w X xp
      have H':=H.update (val j) X
      obtain ⟨g,hx⟩:=(path_correct P _ _ H' _).mp xp
      simp only [pathName,update_self] at hx
      exact (ih _ _ H' (h.extend hx)).mpr (w g)

end ProfiniteGraph.Coding
end

noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Nat.Partrec Encodable Denumerable
variable {A : Type*} [Primcodable A] {T : Tower}

theorem prim_allN : Primrec₂ allN := Code.primrec₂_prec.comp₂ (((Primrec.ofNat C).comp prim_numName).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_allS : Primrec₂ allS := Code.primrec₂_prec.comp₂ (((Primrec.ofNat C).comp prim_setName).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_exN : Primrec₂ exN := Code.primrec_rfind'.comp₂ (prim_allN.comp₂ Primrec₂.left (Code.primrec_rfind'.comp₂ Primrec₂.right))
theorem prim_iffCode : Primrec₂ iffCode := Code.primrec₂_pair.comp₂ prim_imp prim_imp.swap
theorem prim_useOut (i : ℕ) : Primrec (useOutput i) :=
  prim_exN.comp (Primrec.const 1) (Code.primrec₂_pair.comp (Primrec.const _) Primrec.id)
theorem prim_productTerm : Primrec₂ productTerm := Primrec₂.mk (prim_exN.comp (Primrec.const 2) (prim_exN.comp (Primrec.const 3)
  (Code.primrec₂_pair.comp ((prim_useOut 2).comp Primrec.fst) (Code.primrec₂_pair.comp ((prim_useOut 3).comp Primrec.snd) (Primrec.const _)))))
theorem prim_inverseTerm : Primrec inverseTerm := prim_exN.comp (Primrec.const 2) (Code.primrec₂_pair.comp (prim_useOut 2) (Primrec.const _))

theorem prim_pathName : Primrec pathName := Primrec.nat_add.comp (Primrec.const 5) Primrec.id

theorem prim_atGraph (x y : Expr) : Primrec (fun s=>atGraph s x y) := by
  let e:=pair x y
  exact prim_exN.comp (Primrec.const e.bound) (Code.primrec₂_pair.comp (Primrec.const (e.valueCode e.bound (e.bound+1)))
    (Code.primrec₂_comp.comp (Primrec.const (label 3)) ((Primrec.ofNat C).comp (Primrec₂.natPair.comp (Primrec.const e.bound)
      (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))))))

theorem prim_pathCode : Primrec pathCode := by
  let n:=var 0;let a:=var 1;let b:=var 2
  have All (i : ℕ) {f : ℕ→C} (h : Primrec f) : Primrec (fun s=>allN i (f s)) := prim_allN.comp (Primrec.const i) h
  have Ex (i : ℕ) {f : ℕ→C} (h : Primrec f) : Primrec (fun s=>exN i (f s)) := prim_exN.comp (Primrec.const i) h
  have total := All 0 (Ex 1 (prim_atGraph n a))
  have unique := All 0 (All 1 (All 2 (prim_imp.comp (Code.primrec₂_pair.comp (prim_atGraph n a) (prim_atGraph n b)) (Primrec.const (equal a b)))))
  have bounded := All 0 (All 1 (prim_imp.comp (prim_atGraph n a) (Primrec.const (exN 2 (conj (atGraph 0 n b) (ltc 1 2 3))))))
  have coherent := All 0 (All 1 (All 2 (prim_imp.comp (Code.primrec₂_pair.comp (prim_atGraph (add n .one) a) (prim_atGraph n b)) (Primrec.const (atGraph 4 (pair n a) b)))))
  exact Code.primrec₂_pair.comp total (Code.primrec₂_pair.comp unique (Code.primrec₂_pair.comp bounded coherent))

theorem prim_termCode : Primrec termCode := by
  let k:=atGraph 1 (var 0) (var 1)
  let f (z : C×C×C×C):=productTerm z.2.2.1 z.2.2.2
  let g (z : C×C×C×C):=atGraph (pathName (val z.1)) (var 0) (var 1)
  let h (_ : C×C×C×C):=k
  let u (z : C×C):=inverseTerm z.2
  have H:=prim_treeFold k k k k (f:=f) (g:=g) (h:=h) (u:=u)
    (prim_productTerm.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    ((prim_atGraph ..).comp (prim_pathName.comp (Primrec.encode.comp Primrec.fst))) (Primrec.const k) (prim_inverseTerm.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,termCode,f,g,h,u,k]

theorem prim_termSupport : Primrec termSupport := by
  let f (z : C×C×ℕ×ℕ):=max z.2.2.1 z.2.2.2
  let g (z : C×C×ℕ×ℕ):=val z.1+1
  let h (_ : C×C×ℕ×ℕ):=0
  let u (z : C×ℕ):=z.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.encode.comp Primrec.fst)) (Primrec.const 0) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,termSupport,f,g,h,u]

theorem prim_groupEquality : Primrec₂ groupEquality := Primrec₂.mk
  (prim_allN.comp (Primrec.const 0) (prim_allN.comp (Primrec.const 1) (prim_iffCode.comp Primrec.fst Primrec.snd)))
theorem prim_upperBinder : Primrec₂ upperBinder := Primrec₂.mk (prim_allS.comp (prim_pathName.comp Primrec.fst)
  (prim_imp.comp ((prim_pathCode.comp prim_pathName).comp Primrec.fst) Primrec.snd))

theorem prim_upper : Primrec upper := by
  let f (z : C×C×C×C):=conj z.2.2.1 z.2.2.2
  let g (z : C×C×C×C):=groupEquality (termCode z.1) (termCode z.2.1)
  let h (z : C×C×C×C):=upperBinder (val z.1) z.2.2.2
  let u (z : C×C):=neg z.2
  have H:=prim_treeFold bottom top bottom bottom (f:=f) (g:=g) (h:=h) (u:=u)
    (Code.primrec₂_pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (prim_groupEquality.comp (prim_termCode.comp Primrec.fst) (prim_termCode.comp (Primrec.fst.comp Primrec.snd)))
    (prim_upperBinder.comp (Primrec.encode.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Code.primrec_rfind'.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,upper,f,g,h,u]

theorem prim_groupSupport : Primrec groupSupport := by
  let f (z : C×C×ℕ×ℕ):=max z.2.2.1 z.2.2.2
  let g (z : C×C×ℕ×ℕ):=max (termSupport z.1) (termSupport z.2.1)
  let h (z : C×C×ℕ×ℕ):=z.2.2.2
  let u (z : C×ℕ):=z.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_max.comp (prim_termSupport.comp Primrec.fst) (prim_termSupport.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,groupSupport,f,g,h,u]

def pathGuards : ℕ→C | 0=>top | n+1=>conj (pathCode (pathName n)) (pathGuards n)
theorem prim_pathGuards : Primrec pathGuards := by
  apply (Primrec.nat_rec₁ top (Code.primrec₂_pair.comp₂ ((prim_pathCode.comp prim_pathName).comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change conj _ _=conj _ (pathGuards n);rw [ih]

end ProfiniteGraph.Coding
end

noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Encodable Denumerable
variable {T : Tower}

theorem pathGuards_correct (P : TablePrograms T) (v S) (H : P.Graphs S) (k : ℕ) :
    Second.eval v S (pathGuards k) ↔ ∀j<k,IsPath (T:=T) (S (pathName j)) := by
  induction k with
  | zero=>simp [pathGuards,top,Second.eval]
  | succ k ih=>
    rw [pathGuards,eval_conj,path_correct P v S H,ih]
    constructor
    · intro h j lt;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact h.2 j l
      · exact h.1
    · intro h;exact ⟨h _ (Nat.lt_succ_self _),fun j l=>h j (Nat.lt_succ_of_lt l)⟩

theorem program_certificate (P : TablePrograms T) (pf : ∀i,Primrec (P.function i)) :
    ∃p : C,∀v S,Second.eval v S p ↔ P.Graphs S := by
  choose f F using fun i : Fin 5=>definable_primitive_graph (pf i) i.val
  refine ⟨conj (f 0) (conj (f 1) (conj (f 2) (conj (f 3) (f 4)))),?_⟩
  intro v S;simp only [eval_conj,F]
  constructor
  · rintro ⟨a,b,c,d,e⟩ j;fin_cases j <;> assumption
  · intro h;exact ⟨h 0,h 1,h 2,h 3,h 4⟩

def upperClosed (certificate p : C) := imp (conj certificate (pathGuards (groupSupport p))) (upper p)

theorem upperClosed_correct (P : TablePrograms T) {c : C} (cert : ∀v S,Second.eval v S c ↔ P.Graphs S) (p : C) :
    groupTruth T.limit p ↔ arithmeticTruth (upperClosed c p) := by
  constructor
  · intro f v S
    apply (Second.eval_imp ..).mpr
    rintro ⟨cok,gok⟩
    have H:=(cert _ _).mp cok
    have paths:=(pathGuards_correct P v S H _).mp gok
    let u (j : ℕ) : T.limit := if hj:j<groupSupport p then (paths j hj).choose else 1
    have M : PathMatches S u (groupSupport p) := fun j hj=>by simpa [u,hj] using (paths j hj).choose_spec
    exact (upper_correct P p v S u H M).mpr (f u)
  · intro f u
    let v : ℕ→ℕ:=fun _=>0
    let S (j : ℕ) := if hj:j<5 then graphSet (P.function ⟨j,hj⟩) else graphSet (coord (u (j-5)))
    have H : P.Graphs S:=fun i=>by simp [S,i.isLt,graphSet_ok]
    have M (j : ℕ) : Graph (S (pathName j)) (coord (u j)) := by simp [S,pathName,graphSet_ok]
    have gok:=(pathGuards_correct P v S H (groupSupport p)).mpr (fun j _=>⟨_,M j⟩)
    exact (upper_correct P p v S u H (fun j _=>M j)).mp ((Second.eval_imp ..).mp (f v S) ⟨(cert _ _).mpr H,gok⟩)

/-- Coherent paths of every primitive-recursively presented tower give a
uniform second-order arithmetic interpretation of its pure group theory. -/
theorem tower_theory_reduction (h : T.HasPrimitiveRecursivePresentation) : groupTruth T.limit ≤₀ arithmeticTruth := by
  obtain ⟨P,pf⟩:=TablePrograms.exists_programs h
  obtain ⟨c,cert⟩:=program_certificate P pf
  exact ⟨upperClosed c,(prim_imp.comp (Nat.Partrec.Code.primrec₂_pair.comp (Primrec.const c) (prim_pathGuards.comp prim_groupSupport)) prim_upper).to_comp,
    upperClosed_correct P cert⟩

theorem number_reduction {P Q : C→Prop} (h : P ≤₀ Q) : (fun n : ℕ=>P (label n)) ≤₀ (fun n : ℕ=>Q (label n)) := by
  obtain ⟨f,F,ok⟩:=h
  refine ⟨fun n=>val (f (label n)),Primrec.encode.to_comp.comp (F.comp (Primrec.ofNat C).to_comp),?_⟩
  intro n;simpa [label,val,ofNat_encode] using ok (label n)

/-- On ordinary natural-number Gödel codes, truth in full second-order
arithmetic and the pure first-order theory of one computable tower have
exactly the same many-one degree. -/
theorem computable_tower_truth_degree : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧
    ManyOneEquiv (fun n : ℕ=>arithmeticTruth (label n)) (fun n : ℕ=>groupTruth T.limit (label n)) := by
  obtain ⟨T,H,lower⟩:=computable_tower_hardness
  exact ⟨T,H,number_reduction lower,number_reduction (tower_theory_reduction H)⟩

end ProfiniteGraph.Coding
end
