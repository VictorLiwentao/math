module

public import SolvedProblems.AffineCompactSat
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace AffineCompact.TwoSAT
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

/-- An induced embedding of posets with an auxiliary linear order. -/
structure Emb {B C : Type*} [LinearOrder B] [LinearOrder C] (Q : B → B → Prop) (R : C → C → Prop) where
  toFun : B → C
  mono : StrictMono toFun
  rel : ∀ x y, R (toFun x) (toFun y) ↔ Q x y

/-- The two defining properties used of the homogeneous universal ordered
poset. Universality ranges over all finite posets with an independent order. -/
structure Generic (P : A → A → Prop) : Prop where
  trans : ∀ {a b c}, P a b → P b c → P a c
  irrefl : ∀ a, ¬ P a a
  universal (B : Type u) [Finite B] [LinearOrder B] (Q : B → B → Prop)
      (tr : ∀ {a b c}, Q a b → Q b c → Q a c) (ir : ∀ a, ¬Q a a) : Nonempty (Emb Q P)
  homogeneous (B : Type u) [Finite B] [LinearOrder B] (Q : B → B → Prop) (e f : Emb Q P) :
    ∃ g : Aut P, ∀ b, g.ord (e.toFun b) = f.toFun b

/-- A fresh point is later in the auxiliary order and incomparable with all
points of the finite support. -/
def Fresh (P : A → A → Prop) (E : Finset A) (b : A) : Prop :=
  ∀ a ∈ E, a < b ∧ ¬P a b ∧ ¬P b a

private def over {B : Type*} (E : Finset A) (Q : B → B → Prop) : (E ⊕ₗ B) → (E ⊕ₗ B) → Prop
  | .inlₗ a, .inlₗ b => P a.val b.val
  | .inrₗ a, .inrₗ b => Q a b
  | _, _ => False

/-- Realize any finite poset of fresh points over any existing finite support.
An ambient automorphism aligns the old copy of the support with its actual points. -/
theorem Generic.fresh_copy (gen : Generic P) (E : Finset A) {n : ℕ} (Q : Fin n → Fin n → Prop)
    (tr : ∀ {a b c}, Q a b → Q b c → Q a c) (ir : ∀ a, ¬Q a a) :
    ∃ f : Fin n → A, StrictMono f ∧ (∀ i j, P (f i) (f j) ↔ Q i j) ∧ ∀ i, Fresh P E (f i) := by
  let B := E ⊕ₗ Fin n
  let : Finite B := inferInstanceAs (Finite (E ⊕ Fin n))
  let R := over (P := P) E Q
  have rt {a b c : B} : R a b → R b c → R a c := by
    cases a <;> cases b <;> cases c <;> first | exact gen.trans | exact tr | exact False.elim | exact fun _ => False.elim
  have ri : ∀ a : B, ¬R a a := by rintro (a|a); exact gen.irrefl _; exact ir _
  obtain ⟨e⟩ := gen.universal B R rt ri
  let base (a b : E) := P a.val b.val
  let e0 : Emb base P := {
    toFun a := e.toFun (.inlₗ a)
    mono := fun _ _ h => e.mono (Sum.Lex.inl_lt_inl_iff.mpr h)
    rel a b := e.rel _ _ }
  let incl : Emb base P := ⟨Subtype.val,fun _ _ h => h,fun _ _ => Iff.rfl⟩
  obtain ⟨g,fix⟩ := gen.homogeneous E base e0 incl
  let f (i : Fin n) := g.ord (e.toFun (.inrₗ i))
  refine ⟨f, fun _ _ h => g.ord.strictMono (e.mono (Sum.Lex.inr_lt_inr_iff.mpr h)), ?_, ?_⟩
  · exact fun i j => (g.rel _ _).trans (e.rel _ _)
  · intro i a ha
    let b : E := ⟨a,ha⟩
    have old : g.ord (e.toFun (.inlₗ b)) = a := fix b
    rw [← old]
    refine ⟨g.ord.strictMono (e.mono (Sum.Lex.inl_lt_inr b i)),?_,?_⟩
    · exact fun h => (e.rel _ _).mp ((g.rel _ _).mp h)
    · exact fun h => (e.rel _ _).mp ((g.rel _ _).mp h)

private def arm (E : Finset A) (p : Pair P) : (E ⊕ₗ Bool) → A
  | .inlₗ a => a.val
  | .inrₗ false => p.src
  | .inrₗ true => p.dst

private def armEmb (gen : Generic P) (E : Finset A) (p : Pair P) (inc : p.src < p.dst)
    (fs : Fresh P E p.src) (ft : Fresh P E p.dst) :
    Emb (over (P := P) E (fun _ _ : Bool => False)) P where
  toFun := arm E p
  mono := by
    rintro (a|a) (b|b) h
    · exact (show a < b from Sum.Lex.inl_lt_inl_iff.mp h)
    · cases b
      · exact (fs a a.property).1
      · exact (ft a a.property).1
    · exact (Sum.Lex.not_inr_lt_inl h).elim
    · have hab := Sum.Lex.inr_lt_inr_iff.mp h
      cases a <;> cases b <;> first | exact inc | contradiction
  rel := by
    rintro (a|a) (b|b)
    · exact Iff.rfl
    · cases b
      · exact iff_false_intro (fs a a.property).2.1
      · exact iff_false_intro (ft a a.property).2.1
    · cases a
      · exact iff_false_intro (fs b b.property).2.2
      · exact iff_false_intro (ft b b.property).2.2
    · cases a <;> cases b <;> apply iff_false_intro
      · exact gen.irrefl _
      · exact p.noForward
      · exact p.noBackward
      · exact gen.irrefl _

/-- All auxiliary-increasing pairs of fresh incomparable points are in the
same orbit of the pointwise stabilizer of the support. -/
theorem Generic.pair_orbit (gen : Generic P) (E : Finset A) (p q : Pair P)
    (pi : p.src < p.dst) (qi : q.src < q.dst)
    (ps : Fresh P E p.src) (pt : Fresh P E p.dst) (qs : Fresh P E q.src) (qt : Fresh P E q.dst) :
    ∃ g : Aut P, (∀ a ∈ E, g.ord a = a) ∧ p.move g = q := by
  let : Finite (E ⊕ₗ Bool) := inferInstanceAs (Finite (E ⊕ Bool))
  obtain ⟨g,h⟩ := gen.homogeneous (E ⊕ₗ Bool) _ (armEmb gen E p pi ps pt) (armEmb gen E q qi qs qt)
  exact ⟨g,fun a ha => h (.inlₗ ⟨a,ha⟩), Pair.ext (h (.inrₗ false)) (h (.inrₗ true))⟩

end AffineCompact.TwoSAT
