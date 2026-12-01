module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Extension.Linear
public import Mathlib.Logic.Relation
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace AffineCompact
variable {A : Type u} [DecidableEq A]
structure Word (P : A → A → Prop) (S : Finset A) where
  letters : List A
  nodup : letters.Nodup
  support : ∀ a, a ∈ letters ↔ a ∈ S
  respects : letters.Pairwise (fun a b => ¬ P b a)

namespace Word
variable {P : A → A → Prop} {S : Finset A}

omit [DecidableEq A] in
theorem ext {x y : Word P S} (h : x.letters = y.letters) : x = y := by
  cases x
  cases y
  congr

def restrict (w : Word P S) (h : T ⊆ S) : Word P T where
  letters := w.letters.filter (fun x => decide (x ∈ T))
  nodup := w.nodup.filter _
  support x := ⟨fun hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    fun hx => List.mem_filter.mpr ⟨(w.support x).mpr (h hx), decide_eq_true hx⟩⟩
  respects := w.respects.sublist (List.filter_sublist ..)

end Word

def Extension (P : A → A → Prop) := {x : (S : Finset A) → Word P S //
  ∀ (S T : Finset A) (h : T ⊆ S), (x S).restrict h = x T}

end AffineCompact

namespace AffineCompact
variable {A : Type u} [LinearOrder A]
structure Aut (P : A → A → Prop) where
  ord : A ≃o A
  rel : ∀ x y, P (ord x) (ord y) ↔ P x y

end AffineCompact

namespace AffineCompact
variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

/-- A global linear extension in the usual binary-relation presentation. -/
@[ext] structure OrderExtension (P : A → A → Prop) where
  le : A → A → Prop
  ordered : IsLinearOrder A le
  extends_poset : ∀ {a b}, P a b → le a b

theorem rank_filter (l : List A) {a b : A} (p : A → Bool) (ha : p a = true) (hb : p b = true) :
    (l.filter p).idxOf a ≤ (l.filter p).idxOf b ↔ l.idxOf a ≤ l.idxOf b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases xa : x = a
    · subst x
      simp [ha]
    by_cases xb : x = b
    · subst x
      simp [hb,List.idxOf_cons_ne _ xa]
    by_cases px : p x = true <;> simp [px, List.idxOf_cons_ne _ xa,List.idxOf_cons_ne _ xb,ih]

/-- Recover the ordinary global linear order by comparing the two-point restriction. -/
def Extension.le (x : Extension P) (a b : A) : Prop :=
  let w := x.val {a,b}
  w.letters.idxOf a ≤ w.letters.idxOf b

theorem Extension.le_at (x : Extension P) {a b} {S : Finset A} (ha : a ∈ S) (hb : b ∈ S) :
    x.le a b ↔ (x.val S).letters.idxOf a ≤ (x.val S).letters.idxOf b := by
  let T : Finset A := {a,b}
  have h : T ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have ka : a ∈ T := by simp [T]
  have kb : b ∈ T := by simp [T]
  unfold Extension.le
  rw [← x.property S T h]
  exact rank_filter _ (fun v => decide (v ∈ T)) (decide_eq_true ka) (decide_eq_true kb)

theorem rank_rel {R : A → A → Prop} {l : List A} {a b : A} (hr : l.Pairwise R)
    (ha : a ∈ l) (hb : b ∈ l) (hlt : l.idxOf a < l.idxOf b) : R a b := by
  have ia := List.idxOf_lt_length_of_mem ha
  have ib := List.idxOf_lt_length_of_mem hb
  simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp hr _ _ ia ib hlt

def Extension.toOrder (x : Extension P) : OrderExtension P where
  le := x.le
  ordered := {
    refl a := le_rfl
    trans a b c ab bc := by
      let S : Finset A := {a,b,c}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      have hc : c ∈ S := by simp [S]
      exact (x.le_at ha hc).mpr (((x.le_at ha hb).mp ab).trans ((x.le_at hb hc).mp bc))
    antisymm a b ab ba := by
      let S : Finset A := {a,b}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      exact (List.idxOf_inj ((x.val S).support a |>.mpr ha)).mp
        (le_antisymm ((x.le_at ha hb).mp ab) ((x.le_at hb ha).mp ba))
    total a b := by
      let S : Finset A := {a,b}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      exact (le_total ((x.val S).letters.idxOf a) _).imp (x.le_at ha hb).mpr (x.le_at hb ha).mpr }
  extends_poset {a b} p := by
    let w := x.val {a,b}
    apply le_of_not_gt
    intro bad
    exact rank_rel w.respects ((w.support _).mpr (by simp)) ((w.support _).mpr (by simp)) bad p

theorem pairwise_ranks (x : Extension P) (S : Finset A) : (x.val S).letters.Pairwise x.le := by
  apply List.pairwise_iff_get.mpr
  intro i j h
  let l := (x.val S).letters
  have ha := ((x.val S).support _).mp (l.get_mem i)
  have hb := ((x.val S).support _).mp (l.get_mem j)
  apply (x.le_at ha hb).mpr
  change l.idxOf (l.get i) ≤ l.idxOf (l.get j)
  rw [List.get_idxOf (x.val S).nodup, List.get_idxOf (x.val S).nodup]
  exact h.le

namespace OrderExtension

noncomputable def word (o : OrderExtension P) (S : Finset A) : Word P S := by
  classical
  letI := o.ordered
  exact {
    letters := S.sort o.le
    nodup := S.sort_nodup _
    support := fun _ => Finset.mem_sort _
    respects := ((S.pairwise_sort _).and (S.sort_nodup _)).imp fun h p =>
      h.2 (o.ordered.antisymm _ _ h.1 (o.extends_poset p)) }

omit [DecidableEq A] in
theorem word_sorted (o : OrderExtension P) (S : Finset A) : (o.word S).letters.Pairwise o.le := by
  classical
  let := o.ordered
  exact S.pairwise_sort _

omit [DecidableEq A] in
theorem same_sorted (o : OrderExtension P) {S : Finset A} {v w : Word P S}
    (hv : v.letters.Pairwise o.le) (hw : w.letters.Pairwise o.le) : v = w := by
  let := o.ordered
  apply Word.ext
  exact ((List.perm_ext_iff_of_nodup v.nodup w.nodup).mpr (fun a => (v.support a).trans (w.support a).symm)).eq_of_pairwise' hv hw

noncomputable def toExtension (o : OrderExtension P) : Extension P :=
  ⟨o.word, fun S T _ => same_sorted o ((o.word_sorted S).sublist (List.filter_sublist ..)) (o.word_sorted T)⟩

theorem toOrder_toExtension (o : OrderExtension P) : o.toExtension.toOrder = o := by
  apply OrderExtension.ext
  funext a b
  apply propext
  let w := o.word {a,b}
  have ha : a ∈ w.letters := (w.support _).mpr (by simp)
  have hb : b ∈ w.letters := (w.support _).mpr (by simp)
  change w.letters.idxOf a ≤ w.letters.idxOf b ↔ o.le a b
  constructor
  · intro cmp
    rcases Nat.eq_or_lt_of_le cmp with eq | lt
    · exact ((List.idxOf_inj ha).mp eq) ▸ o.ordered.refl b
    · exact rank_rel (o.word_sorted _) ha hb lt
  · intro hab
    apply le_of_not_gt
    intro rev
    have hba := rank_rel (o.word_sorted _) hb ha rev
    exact (ne_of_lt rev) (congrArg w.letters.idxOf (o.ordered.antisymm _ _ hba hab))

/-- Coherent finite words describe exactly the global linear orders extending the poset. -/
noncomputable def equiv (P : A → A → Prop) : Extension P ≃ OrderExtension P where
  toFun := Extension.toOrder
  invFun := toExtension
  left_inv x := Subtype.ext (funext fun S => same_sorted x.toOrder (x.toOrder.word_sorted S) (pairwise_ranks x S))
  right_inv := toOrder_toExtension
end OrderExtension

/-- Reading the ordinary binary relation from the coherent finite restrictions
gives a bijection onto the set of every global linear extension. -/
theorem Extension.toOrder_bijective : Function.Bijective (Extension.toOrder (P := P)) :=
  (OrderExtension.equiv P).bijective

end AffineCompact

namespace AffineCompact
namespace TwoSAT
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

/-- The variables of the paper's instance are the ordered incomparable pairs. -/
@[ext] structure Pair (P : A → A → Prop) where
  src : A
  dst : A
  ne : src ≠ dst
  noForward : ¬ P src dst
  noBackward : ¬ P dst src

def Pair.swap (p : Pair P) : Pair P := ⟨p.dst,p.src,p.ne.symm,p.noBackward,p.noForward⟩

def Pair.move (g : Aut P) (p : Pair P) : Pair P where
  src := g.ord p.src
  dst := g.ord p.dst
  ne h := p.ne (g.ord.injective h)
  noForward h := p.noForward ((g.rel _ _).mp h)
  noBackward h := p.noBackward ((g.rel _ _).mp h)

inductive Clause (V : Type*) where
  | opposite : V → V → Clause V
  | implies : V → V → Clause V

def Clause.eval {V : Type*} (f : V → Bool) : Clause V → Prop
  | .opposite x y => f y = !(f x)
  | .implies x y => f x = true → f y = true

def Clause.move (g : Aut P) : Clause (Pair P) → Clause (Pair P)
  | .opposite x y => .opposite (x.move g) (y.move g)
  | .implies x y => .implies (x.move g) (y.move g)

/-- A forbidden simultaneous orientation creates a nonempty directed cycle. -/
def Edge (p q : Pair P) (x y : A) : Prop :=
  P x y ∨ (x = p.src ∧ y = p.dst) ∨ (x = q.src ∧ y = q.dst)

def Cyclic (p q : Pair P) : Prop := ∃ a, Relation.TransGen (Edge p q) a a

inductive Constraint (P : A → A → Prop) : Clause (Pair P) → Prop where
  | opposite (p) : Constraint P (.opposite p p.swap)
  | forbid (p q) (cycle : Cyclic p q) : Constraint P (.implies p q.swap)

def Solution (P : A → A → Prop) (f : Pair P → Bool) : Prop :=
  ∀ c, Constraint P c → c.eval f

def FinitelySupported (f : Pair P → Bool) : Prop :=
  ∃ E : Finset A, ∀ (g : Aut P), (∀ a ∈ E, g.ord a = a) → ∀ p, f (p.move g) = f p

theorem constraint_invariant (g : Aut P) {c} (h : Constraint P c) : Constraint P (c.move g) := by
  cases h with
  | opposite p => exact .opposite _
  | forbid p q cycle =>
    apply Constraint.forbid (p.move g) (q.move g)
    obtain ⟨a,ha⟩ := cycle
    refine ⟨g.ord a, ?_⟩
    have maps {b c : A} (e : Edge p q b c) : Edge (p.move g) (q.move g) (g.ord b) (g.ord c) := by
      rcases e with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ((g.rel _ _).mpr h)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    exact ha.lift g.ord (fun _ _ e => maps e)

omit [LinearOrder A] in
private theorem order_solves (o : OrderExtension P) (ir : ∀ a, ¬P a a) :
    ∃ f : Pair P → Bool, Solution P f := by
  classical
  let f (p : Pair P) := decide (o.le p.src p.dst)
  have flip (p : Pair P) : f p.swap = !(f p) := by
    change decide (o.le p.dst p.src) = !decide (o.le p.src p.dst)
    by_cases h : o.le p.src p.dst
    · have nh : ¬o.le p.dst p.src := fun h' => p.ne (o.ordered.antisymm _ _ h h')
      simp [h,nh]
    · simp [h,(o.ordered.total p.src p.dst).resolve_left h]
  refine ⟨f, fun c hc => ?_⟩
  cases hc with
  | opposite p => exact flip p
  | forbid p q cycle =>
    intro hp
    rw [flip]
    by_contra! hq
    have qtrue : f q = true := by simpa using hq
    let lt (a b : A) := o.le a b ∧ a ≠ b
    have forward {a b} (edge : Edge p q a b) : lt a b := by
      rcases edge with bg | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨o.extends_poset bg, fun e => ir _ (e ▸ bg)⟩
      · exact ⟨of_decide_eq_true hp,p.ne⟩
      · exact ⟨of_decide_eq_true qtrue,q.ne⟩
    have chain {a b} (h : Relation.TransGen (Edge p q) a b) : lt a b := by
      induction h with
      | single ab => exact forward ab
      | tail _ bc ab =>
        obtain ⟨hle,hne⟩ := forward bc
        exact ⟨o.ordered.trans _ _ _ ab.1 hle, fun e => hne (o.ordered.antisymm _ _ hle (e ▸ ab.1))⟩
    obtain ⟨a,hh⟩ := cycle
    exact (chain hh).2 rfl

omit [LinearOrder A] in
/-- In the ground universe an actual global linear extension gives a solution
of the whole instance and of every one of its finite subinstances. -/
theorem ground_solution (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a) :
    ∃ f : Pair P → Bool, Solution P f := by
  let r (a b : A) := a = b ∨ P a b
  let : IsPartialOrder A r := {
    refl _ := Or.inl rfl
    trans := by rintro a b c (rfl | h) (rfl | q) <;> first | exact Or.inl rfl | exact Or.inr h | exact Or.inr q | exact Or.inr (tr h q)
    antisymm := by rintro a b (e | h) (e' | q) <;> first | exact e | exact e'.symm | exact (ir a (tr h q)).elim }
  obtain ⟨le,ord,incl⟩ := extend_partialOrder r
  exact order_solves (P := P) ⟨le,ord,fun {a b} h => incl _ _ (Or.inr h)⟩ ir

end TwoSAT
end AffineCompact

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

namespace AffineCompact.TwoSAT
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

omit [LinearOrder A] in
private theorem forbidden {f : Pair P → Bool} (sol : Solution P f) (p q : Pair P)
    (h : P p.dst q.src) (k : P q.dst p.src) (fp : f p = true) (fq : f q = true) : False := by
  have e1 : Edge p q p.src p.dst := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have e2 : Edge p q p.dst q.src := Or.inl h
  have e3 : Edge p q q.src q.dst := Or.inr (Or.inr ⟨rfl,rfl⟩)
  have e4 : Edge p q q.dst p.src := Or.inl k
  have cycle : Cyclic p q := ⟨p.src,(((Relation.TransGen.single e1).tail e2).tail e3).tail e4⟩
  have qt : f q.swap = true := sol _ (.forbid p q cycle) fp
  have qn : f q.swap = !(f q) := sol _ (.opposite q)
  simp [fq,qt] at qn

/-- Four incomparable pairs in increasing auxiliary order, containing one
cycle if all are directed upward and a second cycle if all are directed downward. -/
private abbrev crossed (a b : Fin 8) : Prop :=
  (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 4 ∧ b = 7) ∨ (a = 6 ∧ b = 5)

private def first (i : Fin 4) : Fin 8 := ⟨2*i.val,by omega⟩
private def last (i : Fin 4) : Fin 8 := ⟨2*i.val+1,by omega⟩

/-- No solution is fixed by the pointwise stabilizer of a finite set. The proof
uses only universality for finite ordered posets and ultrahomogeneity. -/
theorem Generic.no_supported_solution (gen : Generic P) (v : Pair P → Bool) :
    Solution P v → ¬FinitelySupported v := by
  intro sol
  rintro ⟨E,stable⟩
  have tr : ∀ a b c : Fin 8, crossed a b → crossed b c → crossed a c := by decide
  have ir : ∀ a : Fin 8, ¬crossed a a := by decide
  obtain ⟨z,mono,bg,fresh⟩ := gen.fresh_copy E crossed (fun {a b c} => tr a b c) ir
  have inc : ∀ i, first i < last i := by decide
  have aside : ∀ i, ¬crossed (first i) (last i) ∧ ¬crossed (last i) (first i) := by decide
  let p (i : Fin 4) : Pair P := {
    src := z (first i), dst := z (last i)
    ne := (mono (inc i)).ne
    noForward := fun h => (aside i).1 ((bg _ _).mp h)
    noBackward := fun h => (aside i).2 ((bg _ _).mp h) }
  have same (i : Fin 4) : v (p i) = v (p 0) := by
    obtain ⟨g,fix,eq⟩ := gen.pair_orbit E (p 0) (p i) (mono (inc 0)) (mono (inc i))
      (fresh _) (fresh _) (fresh _) (fresh _)
    exact eq ▸ stable g fix (p 0)
  cases h : v (p 0) with
  | true =>
    exact forbidden sol (p 0) (p 1) ((bg _ _).mpr (by decide)) ((bg _ _).mpr (by decide))
      h ((same 1).trans h)
  | false =>
    have flips (i : Fin 4) : v (p i).swap = true := by
      have opp : v (p i).swap = !(v (p i)) := sol _ (.opposite _)
      rw [opp,same i,h]
      rfl
    exact forbidden sol (p 2).swap (p 3).swap ((bg _ _).mpr (by decide)) ((bg _ _).mpr (by decide))
      (flips 2) (flips 3)

private noncomputable def clauseVars {V : Type*} (c : Clause V) : Finset V := by
  classical
  cases c with
  | opposite p q | implies p q => exact {p,q}

/-- Restrict a ground solution to the finitely many variables mentioned in a
finite subinstance. Its extension by false is supported by their endpoints. -/
theorem finite_supported_solution (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬P a a) (F : Finset (Clause (Pair P))) (sub : ∀ c ∈ F, Constraint P c) :
    ∃ f : Pair P → Bool, FinitelySupported f ∧ ∀ c ∈ F, c.eval f := by
  classical
  obtain ⟨v,sol⟩ := ground_solution (P := P) tr ir
  let V := F.biUnion clauseVars
  let E := V.biUnion (fun p => {p.src,p.dst})
  let f (p : Pair P) := if p ∈ V then v p else false
  refine ⟨f, ⟨E, ?_⟩, ?_⟩
  · intro g fix p
    have stays (q : Pair P) (hq : q ∈ V) : q.move g = q := by
      apply Pair.ext
      · exact fix _ (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩)
      · exact fix _ (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩)
    by_cases hp : p ∈ V
    · rw [stays p hp]
    · have hm : p.move g ∉ V := by
        intro h
        have eq := stays (p.move g) h
        have peq : p.move g = p := Pair.ext (g.ord.injective (congrArg Pair.src eq))
          (g.ord.injective (congrArg Pair.dst eq))
        exact hp (peq ▸ h)
      simp [f,hp,hm]
  · intro c hc
    have has : clauseVars c ⊆ V := Finset.subset_biUnion_of_mem clauseVars hc
    have good := sol c (sub c hc)
    cases c with
    | opposite p q | implies p q =>
      have hp : p ∈ V := has (by simp [clauseVars])
      have hq : q ∈ V := has (by simp [clauseVars])
      simpa only [Clause.eval,f,ite_eq_left hp,ite_eq_left hq] using good

/-- The paper's explicit 2-SAT instance is invariant, all its finite
subinstances have solutions, and it has no finitely supported solution. -/
theorem twoSAT_obstruction (gen : Generic P) :
    (∀ (g : Aut P) c, Constraint P c → Constraint P (c.move g)) ∧
    (∀ F : Finset (Clause (Pair P)), (∀ c ∈ F, Constraint P c) →
      ∃ f : Pair P → Bool, FinitelySupported f ∧ ∀ c ∈ F, c.eval f) ∧
    ¬ ∃ f : Pair P → Bool, Solution P f ∧ FinitelySupported f := by
  refine ⟨fun g _ => constraint_invariant g, ?_, ?_⟩
  · intro F sub
    exact finite_supported_solution (P := P) gen.trans gen.irrefl F sub
  · rintro ⟨f,sol,support⟩
    exact gen.no_supported_solution _ sol support

end AffineCompact.TwoSAT

