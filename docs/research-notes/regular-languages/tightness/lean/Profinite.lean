module

public import Tightness

/-! The finite-quotient model of profinite words. A point in the product of
all finite evaluations is in the closure of ordinary words exactly when
each finite list of its coordinates is realized by one ordinary word. -/
@[expose] public section
namespace Tightness.Profinite
open scoped Pointwise

structure Test (A : Type) where
  X : Type
  mon : Monoid X
  fin : Finite X
  letter : A → X

attribute [instance] Test.mon Test.fin
variable {A : Type}

def eval (t : Test A) (w : List A) : t.X := (w.map t.letter).prod

structure Word (A : Type) where
  atTest : (t : Test A) → t.X
  approx : ∀ tests : List (Test A), ∃ w : List A, ∀ t ∈ tests, eval t w = atTest t

def ordinary (u : List A) : Word A := ⟨fun t => eval t u, fun _ => ⟨u, fun _ _ => rfl⟩⟩

structure SL (t : Test A) : Prop where
  comm : ∀ a b : t.X, a * b = b * a
  idem : ∀ a : t.X, a * a = a

/-- All compatible partial orders, in particular the discrete order. -/
structure OrderTest (t : Test A) (r : t.X → t.X → Prop) : Prop where
  refl : ∀ a, r a a
  trans : ∀ a b c, r a b → r b c → r a c
  antisymm : ∀ a b, r a b → r b a → a = b
  stable : ∀ a b c d, r a b → r c d → r (a*c) (b*d)

def Below (u v : Word A) : Prop :=
  ∀ (t : Test A), SL t → ∀ r, OrderTest t r → r (u.atTest t) (v.atTest t)

theorem eq_order (t : Test A) : OrderTest t Eq :=
  ⟨fun _ => rfl, fun _ _ _ => Eq.trans, fun _ _ h _ => h, fun _ _ _ _ => congrArg₂ (· * ·)⟩

theorem absorb {t : Test A} (h : SL t) {a : A} {w : List A} (ha : a ∈ w) :
    t.letter a * eval t w = eval t w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    change t.letter a * (t.letter b * eval t w) = t.letter b * eval t w
    rcases List.mem_cons.mp ha with rfl | h'
    · rw [← mul_assoc, h.idem]
    · rw [← mul_assoc, h.comm (t.letter a), mul_assoc, ih h']

theorem subset_absorb {t : Test A} (h : SL t) {u v : List A}
    (hu : ∀ a ∈ u, a ∈ v) : eval t u * eval t v = eval t v := by
  induction u with
  | nil => simp [eval]
  | cons a w ih =>
    change (t.letter a * eval t w) * eval t v = eval t v
    rw [mul_assoc, ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)),
      absorb h (hu a (by simp))]

theorem below_of_same {u v : List A} (huv : Same u v) :
    Below (ordinary u) (ordinary v) := by
  intro t h r hr
  change r (eval t u) (eval t v)
  have h₁ := subset_absorb h fun a => (huv a).mp
  have h₂ := subset_absorb h fun a => (huv a).mpr
  rw [h.comm] at h₂
  rw [← h₁, h₂]
  exact hr.refl _

structure Content (A : Type) where
  supp : Set A

instance : Monoid (Content A) where
  one := ⟨∅⟩
  mul x y := ⟨x.supp ∪ y.supp⟩
  one_mul x := by cases x; exact congrArg Content.mk (Set.empty_union _)
  mul_one x := by cases x; exact congrArg Content.mk (Set.union_empty _)
  mul_assoc x y z := congrArg Content.mk (Set.union_assoc _ _ _)

instance [Finite A] : Finite (Content A) := by
  classical
  let _ := Fintype.ofFinite A
  exact Finite.of_injective Content.supp (by rintro ⟨s⟩ ⟨t⟩ h; exact congrArg Content.mk h)

def contents (A : Type) [Finite A] : Test A :=
  ⟨Content A,inferInstance,inferInstance,fun a => ⟨{a}⟩⟩

lemma content_sl [Finite A] : SL (contents A) :=
  ⟨fun x y => congrArg Content.mk (Set.union_comm (Content.supp x) (Content.supp y)),
   fun x => by change Content A at x; cases x; exact congrArg Content.mk (Set.union_self _)⟩

lemma mem_content [Finite A] (a : A) (w : List A) :
    a ∈ Content.supp (eval (contents A) w) ↔ a ∈ w := by
  induction w with
  | nil => exact iff_of_false (fun h => h) (by simp)
  | cons b w ih =>
    change a ∈ ({b} : Set A) ∪ Content.supp (eval (contents A) w) ↔ _
    rw [Set.mem_union,Set.mem_singleton_iff,ih,List.mem_cons]

def SLPair (t : Test A) (x y : t.X) : Prop :=
  ∃ u v : Word A, Below u v ∧ u.atTest t = x ∧ v.atTest t = y

theorem finite_witness [Finite A] (t : Test A) (x y : t.X) :
    SLPair t x y ↔ ∃ u v : List A, Same u v ∧ eval t u = x ∧ eval t v = y := by
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    obtain ⟨a,ha⟩ := u.approx [t,contents A]
    obtain ⟨b,hb⟩ := v.approx [t,contents A]
    refine ⟨a,b,?_,ha t (by simp),hb t (by simp)⟩
    intro z
    rw [← mem_content z a,← mem_content z b,ha _ (by simp),hb _ (by simp),
        h _ content_sl _ (eq_order _)]
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact ⟨ordinary u,ordinary v,below_of_same h,rfl,rfl⟩

abbrev base : Test M := ⟨M,inferInstance,inferInstance,id⟩
theorem base_pair (x y : M) : SLPair base x y ↔ Pair x y := by
  rw [finite_witness]
  have ev (w : List M) : eval base w = w.prod := by
    change (w.map id).prod = w.prod
    rw [List.map_id]
  change (∃ u v : List M, Same u v ∧ eval base u = x ∧ eval base v = y) ↔ _
  simp only [ev,Pair]

/- A faithful representation of a semigroup with a new identity. The new
identity has flag false and ambient value 1. Every other element has
flag true. This keeps an old internal identity distinct from a new one. -/
structure Tagged where
  used : Bool
  value : Entry

instance : Monoid Tagged where
  one := ⟨false,1⟩
  mul x y := ⟨x.used || y.used,x.value*y.value⟩
  one_mul x := by
    change Tagged.mk (false || x.used) (1 * x.value) = x
    simp
  mul_one x := by
    change Tagged.mk (x.used || false) (x.value * 1) = x
    simp
  mul_assoc x y z := congrArg₂ Tagged.mk (Bool.or_assoc _ _ _) (mul_assoc _ _ _)

instance : Finite Entry := by
  classical
  let _ := Fintype.ofFinite M
  exact inferInstanceAs (Finite (M × Set M))

instance : Finite Tagged := by
  classical
  let _ := Fintype.ofFinite M
  exact Finite.of_injective (fun x : Tagged => (x.used,x.value)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact congrArg₂ Tagged.mk (Prod.mk.inj h).1 (Prod.mk.inj h).2)

variable {P : Pool}
def letterOne : Option P → Tagged
  | none => 1
  | some x => ⟨true,x.val⟩

abbrev added (P : Pool) : Test (Option P) :=
  ⟨Tagged,inferInstance,inferInstance,letterOne⟩

def raw (w : List (Option P)) : List Entry :=
  w.filterMap (Option.map Subtype.val)

lemma raw_cons (a : P) (w : List (Option P)) :
    raw (some a :: w) = a.val :: raw w := rfl

lemma prod_raw (w : List (Option P)) :
    eval (added P) w = Tagged.mk (!(raw w).isEmpty) (raw w).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change letterOne a * eval (added P) w = _
    cases a with
    | none => exact (one_mul _).trans ih
    | some a =>
      rw [ih,raw_cons,List.prod_cons]
      change Tagged.mk (true || _) _ = Tagged.mk true _
      simp [letterOne]

lemma raw_same {u v : List (Option P)} (h : Same u v) : Same (raw u) (raw v) := by
  intro z
  unfold Same at h
  simp only [raw,List.mem_filterMap,h]

lemma raw_mem {u : List (Option P)} {z : Entry} (h : z ∈ raw u) : z ∈ P := by
  obtain ⟨a,_,hh⟩ := List.mem_filterMap.mp h
  cases a with
  | none => contradiction
  | some a =>
    obtain rfl : a.val = z := Option.some.inj hh
    exact a.property

def code (u : List Entry) (h : ∀ a ∈ u, a ∈ P) : List (Option P) :=
  u.attach.map (fun z => some ⟨z.val,h _ z.property⟩)

lemma decode (u : List Entry) (h : ∀ a ∈ u, a ∈ P) : raw (code u h) = u := by
  unfold raw code
  rw [List.filterMap_map]
  change u.attach.filterMap (some ∘ Subtype.val) = u
  rw [← List.filterMap_map,List.filterMap_some]
  exact (List.attach_map_val (l:=u) (f:=id)).trans (List.map_id _)

lemma mem_code {u : List Entry} (h : ∀ a ∈ u, a ∈ P) (a : Option P) :
    a ∈ code u h ↔ ∃ z : P, a = some z ∧ z.val ∈ u := by
  constructor
  · intro ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨z.val,h _ z.property⟩,rfl,z.property⟩
  · rintro ⟨z,rfl,hz⟩
    exact List.mem_map.mpr ⟨⟨z.val,hz⟩,List.mem_attach _ _,rfl⟩

lemma added_pair (P : Pool) (x y : Entry) :
    SLPair (added P) (Tagged.mk true x) (Tagged.mk true y) ↔ Related P x y := by
  rw [finite_witness]
  constructor
  · rintro ⟨u,v,h,hx,hy⟩
    rw [prod_raw] at hx hy
    refine ⟨raw u,raw v,?_,?_,fun _ hz => raw_mem hz,raw_same h,
      (Tagged.mk.inj hx).2,(Tagged.mk.inj hy).2⟩
    · intro e; rw [e] at hx; exact Bool.false_ne_true (Tagged.mk.inj hx).1
    · intro e; rw [e] at hy; exact Bool.false_ne_true (Tagged.mk.inj hy).1
  · rintro ⟨u,v,hu,hv,hp,h,rfl,rfl⟩
    have hp' : ∀ z ∈ v, z ∈ P := fun z hz => hp z ((h z).mpr hz)
    refine ⟨code u hp,code v hp',?_,?_,?_⟩
    · intro z; unfold Same at h; simp only [mem_code,h]
    · rw [prod_raw,decode]; cases u <;> first | rfl | contradiction
    · rw [prod_raw,decode]; cases v <;> first | rfl | contradiction


/-- No ordered semilattice pair can start at an old element and end at
the newly adjoined unit, even if one allows that candidate explicitly. -/
lemma no_escape (P : Pool) (x : Entry) (y : Tagged)
    (h : SLPair (added P) (Tagged.mk true x) y) : y.used = true := by
  obtain ⟨u,v,hc,hu,rfl⟩ := (finite_witness (added P) _ _).mp h
  rw [prod_raw] at hu ⊢
  have hne : raw u ≠ [] := by
    intro e; rw [e] at hu; exact Bool.false_ne_true (Tagged.mk.inj hu).1
  have hne' : raw v ≠ [] := by
    intro e
    have hs := raw_same hc
    rw [e] at hs
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.not_mem_nil ((hs z).mp hz)
  cases e : raw v with
  | nil => exact (hne' e).elim
  | cons => rfl

/-- Existing monoid case. Only the multiplication need agree with the ambient
monoid. Requiring its unit to be the ambient unit would be unjustified. -/
abbrev internalTest (P : Pool) [Monoid P] : Test P := ⟨P,inferInstance,inferInstance,id⟩

def Compatible (P : Pool) [Monoid P] : Prop :=
  ∀ a b : P, (a*b).val = a.val*b.val

lemma eval_old [Monoid P] (h : Compatible P) (w : List P) (hn : w ≠ []) :
    (eval (internalTest P) w).val = (w.map Subtype.val).prod := by
  change ((w.map id).prod : P).val = _
  rw [List.map_id]
  induction w with
  | nil => contradiction
  | cons z w ih =>
    cases w with
    | nil => simp
    | cons a l =>
      rw [List.prod_cons,h,ih (by simp)]
      rfl

def liftWord (u : List Entry) (h : ∀ a ∈ u, a ∈ P) : List P :=
  u.attach.map fun z => ⟨z.val,h _ z.property⟩

lemma lift_val (u : List Entry) (h : ∀ a ∈ u, a ∈ P) :
    (liftWord u h).map Subtype.val = u := by
  unfold liftWord
  rw [List.map_map]
  exact (List.attach_map_val (l:=u) (f:=id)).trans (List.map_id _)

lemma lift_same {u v : List Entry} (h : Same u v)
    (hu : ∀ a ∈ u, a ∈ P) (hv : ∀ a ∈ v, a ∈ P) :
    Same (liftWord u hu) (liftWord v hv) := by
  have eq {l : List Entry} (hl : ∀ a ∈ l, a ∈ P) (z : P) :
      z ∈ liftWord l hl ↔ z.val ∈ l := by
    constructor
    · intro hz
      have hh := List.mem_map_of_mem (f:=Subtype.val) hz
      rwa [lift_val] at hh
    · intro hz
      exact List.mem_map.mpr ⟨⟨z.val,hz⟩,List.mem_attach _ _,rfl⟩
  intro a
  rw [eq,eq,h a.val]

def OldPair (P : Pool) [Monoid P] (x y : Entry) : Prop :=
  ∃ a b : P, SLPair (internalTest P) a b ∧ a.val = x ∧ b.val = y

lemma old_pair (P : Pool) [Monoid P] (h : Compatible P) (x y : Entry) :
    OldPair P x y ↔ Related P x y := by
  constructor
  · rintro ⟨a,b,hab,rfl,rfl⟩
    obtain ⟨u,v,hc,rfl,rfl⟩ := (finite_witness _ _ _).mp hab
    by_cases hu : u = []
    · subst u
      have hv : v = [] := by
        cases v with
        | nil => rfl
        | cons a l => exact False.elim (List.not_mem_nil ((hc a).mpr (by simp)))
      subst v
      exact ⟨[(1 : P).val],[(1 : P).val],by simp,by simp,
        by simp [(1 : P).property],fun _ => Iff.rfl,by simp [eval],by simp [eval]⟩
    have hv : v ≠ [] := by
      intro e
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hu
      rw [e] at hc
      exact List.not_mem_nil ((hc z).mp hz)
    refine ⟨u.map Subtype.val,v.map Subtype.val,by simpa using hu,by simpa using hv,?_,?_,
       (eval_old h u hu).symm,(eval_old h v hv).symm⟩
    · intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact a.property
    · intro z; unfold Same at hc; simp only [List.mem_map,hc]
  · rintro ⟨u,v,hu,hv,hp,hc,rfl,rfl⟩
    have hp' : ∀ z ∈ v, z ∈ P := fun z hz => hp z ((hc z).mpr hz)
    refine ⟨_,_,(finite_witness (internalTest P) _ _).mpr
      ⟨_,_,lift_same hc hp hp',rfl,rfl⟩,?_,?_⟩
    · have hn : liftWord u hp ≠ [] := by
        intro e; apply hu; simpa [e] using (lift_val u hp).symm
      rw [eval_old h _ hn,lift_val]
    · have hn : liftWord v hp' ≠ [] := by
        intro e; apply hv; simpa [e] using (lift_val v hp').symm
      rw [eval_old h _ hn,lift_val]

/-- Use the original monoid when it has a unit, adjoining one otherwise. -/
def StagePair (P : Pool) (x y : Entry) : Prop :=
  (∃ inst : Monoid P, @Compatible P inst ∧ @OldPair P inst x y) ∨
  ((¬ ∃ inst : Monoid P, @Compatible P inst) ∧
    ∃ t : Tagged, SLPair (added P) (Tagged.mk true x) t ∧ t.value = y)

theorem stage_pair (P : Pool) (x y : Entry) : StagePair P x y ↔ Related P x y := by
  constructor
  · rintro (⟨inst,hm,ho⟩|⟨_,⟨b,z⟩,hs,rfl⟩)
    · exact (@old_pair P inst hm x y).mp ho
    · have he : b = true := no_escape P x _ hs
      subst b
      exact (added_pair P x z).mp hs
  · intro h
    by_cases h₁ : ∃ inst : Monoid P, @Compatible P inst
    · obtain ⟨inst,hm⟩ := h₁
      exact Or.inl ⟨inst,hm,(@old_pair P inst hm x y).mpr h⟩
    · exact Or.inr ⟨h₁,⟨true,y⟩,(added_pair P x y).mpr h,rfl⟩

def profUpdate (P : Pool) (x : Entry) : Entry :=
  (x.1, {z | z ∈ x.2 ∨ (x*x=x ∧ ∃ y b d,
    StagePair P x y ∧
      b ∈ x.2 ∧ d ∈ x.2 ∧ z = b*y.1*d)})

theorem updates_agree (P : Pool) (x : Entry) : profUpdate P x = update P x := by
  simp only [profUpdate,update,stage_pair]

inductive Next (P : Pool) : Entry → Prop
  | start {x} (hx : MaxAt P x) : Next P (profUpdate P x)
  | mul {x y} : Next P x → Next P y → Next P (x*y)

def chain : Nat → Pool
  | 0 => {x | x.2 = {x.1}}
  | i+1 => {x | Next (chain i) x}

theorem chain_eq (i : Nat) : chain i = stages i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [chain,ih,stages]
    ext x
    change Next (stages i) x ↔ Generated (stages i) x
    constructor
    · intro h
      induction h with
      | start h => rw [updates_agree]; exact Generated.start h
      | mul _ _ h k => exact Generated.mul h k
    · intro h
      induction h with
      | start h => rw [← updates_agree]; exact Next.start h
      | mul _ _ h k => exact Next.mul h k

def IsTight (P : Pool) : Prop :=
  ∀ s t b d : M, s*s=s → SLPair base s t → graph P s b → graph P s d →
    graph P s (b*t*d)

theorem no_tight_stage (i : Nat) : ¬ IsTight (chain i) := by
  rw [chain_eq]
  intro h
  apply never_tight i
  intro s t b d hsq hst
  exact h s t b d hsq ((base_pair s t).mpr hst)

end Tightness.Profinite
