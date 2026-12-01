module

public import SolvedProblems.ProfiniteWitnessCharacters

@[expose] public section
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
