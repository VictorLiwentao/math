module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace BellSurplus

def Proper {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :=
  ∀ x y, G.Adj x y → c x ≠ c y

/-- An unlabeled partition is its same-block relation. Realizability by k
named colors is exactly the bound of k on its number of nonempty parts. -/
def Part {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  {r : V → V → Prop // ∃ c : V → Fin k, Proper G c ∧ ∀ x y, r x y ↔ c x = c y}

def partition {V : Type*} {G : SimpleGraph V} {k : ℕ} (c : V → Fin k) (h : Proper G c) :
    Part G k := ⟨fun x y => c x = c y,c,h,fun _ _ => Iff.rfl⟩

def bell {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Part G k) where
  Adj a b := a ≠ b ∧ ∃ v, ∀ x, x ≠ v → ∀ y, y ≠ v → (a.val x y ↔ b.val x y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by obtain ⟨v,hv⟩ := h.2; exact ⟨v,fun x hx y hy => (hv x hx y hy).symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def same {V : Type*} {k : ℕ} (f g : V → Fin k) := ∀ x y, f x = f y ↔ g x = g y

def adjacent {V : Type*} {k : ℕ} (f g : V → Fin k) :=
  ∃ v, ∀ x, x ≠ v → ∀ y, y ≠ v → (f x = f y ↔ g x = g y)

/-- A complete list of distinct partitions, pairwise adjacent after deleting
one vertex, identifies the whole Bell graph with a complete graph. -/
theorem certificate {V : Type*} {k n : ℕ} (G : SimpleGraph V) (c : Fin n → V → Fin k)
    (valid : ∀ i, Proper G (c i)) (all : ∀ f, Proper G f → ∃ i, same f (c i))
    (unique : ∀ i j, same (c i) (c j) → i = j)
    (edges : ∀ i j, i ≠ j → adjacent (c i) (c j)) :
    Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g bell G k) := by
  let f i := partition (c i) (valid i)
  have inj : Function.Injective f := fun {i j} eq => unique i j (fun x y =>
    Iff.of_eq (congrArg (fun p : Part G k => p.val x y) eq))
  have sur : Function.Surjective f := by
    rintro ⟨r,g,hg,e⟩
    obtain ⟨i,hi⟩ := all g hg
    exact ⟨i,Subtype.ext (funext fun x => funext fun y => propext ((hi x y).symm.trans (e x y).symm))⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj,sur⟩,?_⟩⟩
  intro i j
  change (f i ≠ f j ∧ _) ↔ i ≠ j
  exact ⟨fun h eq => h.1 (congrArg f eq),fun ne => ⟨fun eq => ne (inj eq),edges i j ne⟩⟩

abbrev V := Fin 5

def first : SimpleGraph V where
  Adj i j := i ≠ j ∧ i.val < 4 ∧ j.val < 4
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def second : SimpleGraph V where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def firstCodes (t : Fin 4) : V → Fin 4 := ![0,1,2,3,t]
def secondCodes : Fin 4 → V → Fin 4 :=
  ![![0,1,2,2,2],![0,1,3,2,2],![0,1,2,3,2],![0,1,2,2,3]]

theorem five_values {A : Type*} (f : V → A) : f = ![f 0,f 1,f 2,f 3,f 4] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

theorem first_classifies (f : V → Fin 4) (hf : Proper first f) : ∃ i, same f (firstCodes i) := by
  have check : ∀ a b c d e : Fin 4, Proper first ![a,b,c,d,e] → ∃ i, same ![a,b,c,d,e] (firstCodes i) := by
    unfold Proper same first firstCodes
    decide
  simpa only [← five_values f] using check (f 0) (f 1) (f 2) (f 3) (f 4) (by simpa only [← five_values f] using hf)

theorem second_classifies (f : V → Fin 4) (hf : Proper second f) : ∃ i, same f (secondCodes i) := by
  have check : ∀ a b c d e : Fin 4, Proper second ![a,b,c,d,e] → ∃ i, same ![a,b,c,d,e] (secondCodes i) := by
    unfold Proper same second secondCodes
    decide
  simpa only [← five_values f] using check (f 0) (f 1) (f 2) (f 3) (f 4) (by simpa only [← five_values f] using hf)

theorem first_bell : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g bell first 4) :=
  certificate first firstCodes (by unfold Proper first firstCodes; decide) first_classifies
    (by unfold same firstCodes; decide) (by unfold adjacent firstCodes; decide)

theorem second_bell : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g bell second 4) :=
  certificate second secondCodes (by unfold Proper second secondCodes; decide) second_classifies
    (by unfold same secondCodes; decide) (by unfold adjacent secondCodes; decide)

theorem optimal : first.Colorable 4 ∧ ¬first.Colorable 3 := by
  constructor
  · have p : Proper first (firstCodes 0) := by unfold Proper first firstCodes; decide
    exact ⟨.mk (firstCodes 0) (fun {i j} => p i j)⟩
  · rintro ⟨c⟩
    have impossible : ∀ a b c d e : Fin 3, ¬Proper first ![a,b,c,d,e] := by unfold Proper first; decide
    apply impossible (c 0) (c 1) (c 2) (c 3) (c 4)
    rw [← five_values (fun i => c i)]
    exact fun _ _ h => c.valid h

theorem surplus : second.Colorable 3 := by
  let f : V → Fin 3 := ![0,1,2,2,2]
  have proper : Proper second f := by unfold Proper second f; decide
  exact ⟨.mk f (fun {i j} => proper i j)⟩

/-- The palette and host order coincide, and even the entire Bell graph is
the same, while four is optimal for the first host and surplus for the other. -/
theorem counterexample :
    ∃ G H : SimpleGraph (Fin 5), G.Colorable 4 ∧ ¬G.Colorable 3 ∧ H.Colorable 3 ∧
      Nonempty (bell G 4 ≃g bell H 4) :=
  ⟨first,second,optimal.1,optimal.2,surplus,⟨first_bell.some.symm.trans second_bell.some⟩⟩

end BellSurplus
