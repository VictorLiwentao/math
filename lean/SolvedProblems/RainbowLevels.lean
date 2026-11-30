module

public import SolvedProblems.RainbowFrames
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace RainbowChoice
noncomputable section
open Classical

variable {K : Type*} [Group K]

/-- Coordinate restriction for a tower of nested finite frames. -/
structure Tower (K : Type*) [Group K] where
  cut : ℕ → K →* K
  restrict {i n} (h : i ≤ n) (g : K) : cut i (cut n g) = cut i g

namespace Tower
variable (T : Tower K)

abbrev Point (K : Type*) := ℕ × K

def move (g : K) : Point K ≃ Point K where
  toFun z := (z.1,T.cut z.1 g*z.2)
  invFun z := (z.1,(T.cut z.1 g)⁻¹*z.2)
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp

@[simp] theorem move_pair (g : K) (i : ℕ) (x : K) : T.move g (i,x) = (i,T.cut i g*x) := rfl
@[simp] theorem move_level (g : K) (p : Point K) : (T.move g p).1 = p.1 := rfl

def actSet (g : K) (A : Finset (Point K)) : Finset (Point K) := A.map (T.move g).toEmbedding

@[simp] theorem act_insert (g : K) (a : Point K) (A : Finset (Point K)) :
    T.actSet g (insert a A) = insert (T.move g a) (T.actSet g A) := Finset.map_insert ..

theorem act_cancel (g : K) (A : Finset (Point K)) : T.actSet g⁻¹ (T.actSet g A) = A := by
  ext ⟨n,x⟩
  simp [actSet,Finset.mem_map,move,mul_assoc]

/-- Special inputs have one lowest frame, two frames at the next occupied
level, and an arbitrary pad of points at strictly higher levels. -/
structure Shape (K : Type*) where
  lo : ℕ
  hi : ℕ
  x : K
  u : K
  v : K
  pad : Finset (Point K)
  lt : lo < hi
  ne : u ≠ v
  later : ∀ z ∈ pad, hi < z.1

namespace Shape
def context (s : Shape K) : Finset (Point K) := insert (s.hi,s.u) (insert (s.hi,s.v) s.pad)
def input (s : Shape K) : Finset (Point K) := insert (s.lo,s.x) s.context
def label (s : Shape K) := (s.lo,s.context,pairMark (T.cut s.lo) s.u s.v s.x)

theorem above (s : Shape K) {p : Point K} (h : p ∈ s.context) : s.lo < p.1 := by
  simp only [context,Finset.mem_insert] at h
  rcases h with rfl | rfl | h
  · exact s.lt
  · exact s.lt
  · exact s.lt.trans (s.later _ h)

theorem early {s t : Shape K} (e : s.input = t.input) : (s.lo,s.x) = (t.lo,t.x) ∧ s.context = t.context := by
  have mem (a b : Shape K) (eq : a.input = b.input) :
      (a.lo,a.x) = (b.lo,b.x) ∨ b.lo < a.lo := by
    have inc : (a.lo,a.x) ∈ b.input := eq ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp inc).imp_right b.above
  have m := mem s t e
  have n := mem t s e.symm
  have same : (s.lo,s.x) = (t.lo,t.x) := by rcases m with e | m <;> rcases n with f | n <;> first | exact e | exact f.symm | omega
  refine ⟨same,?_⟩
  have excl (a : Shape K) : (a.lo,a.x) ∉ a.context := fun h => Nat.lt_irrefl _ (a.above h)
  have := congrArg (fun F => F.erase (s.lo,s.x)) e
  change (insert (s.lo,s.x) s.context).erase (s.lo,s.x) = (insert (t.lo,t.x) t.context).erase (s.lo,s.x) at this
  rwa [Finset.erase_insert (excl s),same,Finset.erase_insert (excl t)] at this

theorem middle {s t : Shape K} (e : s.context = t.context) :
    (s.u = t.u ∧ s.v = t.v) ∨ (s.u = t.v ∧ s.v = t.u) := by
  have mem (a b : Shape K) (eq : a.context = b.context) (y : K) (hy : y = a.u ∨ y = a.v) :
      (a.hi = b.hi ∧ (y = b.u ∨ y = b.v)) ∨ b.hi < a.hi := by
    have hx : (a.hi,y) ∈ a.context := by rcases hy with rfl | rfl <;> simp [context]
    rw [eq] at hx
    simp only [context,Finset.mem_insert,Prod.mk.injEq] at hx
    rcases hx with e | e | h
    · exact Or.inl ⟨e.1,Or.inl e.2⟩
    · exact Or.inl ⟨e.1,Or.inr e.2⟩
    · exact Or.inr (b.later _ h)
  have a := mem s t e s.u (Or.inl rfl)
  have b := mem s t e s.v (Or.inr rfl)
  have c := mem t s e.symm t.u (Or.inl rfl)
  have ns := s.ne
  have nt := t.ne
  grind

theorem colors_eq {s t : Shape K} (e : s.input = t.input) : s.label T = t.label T := by
  obtain ⟨fst,ctx⟩ := early e
  obtain ⟨l,x⟩ := Prod.mk.inj fst
  rcases middle ctx with ⟨u,v⟩ | ⟨u,v⟩
  · simp only [label,l,x,ctx,u,v]
  · simp only [label,l,x,ctx,u,v,pairMark_swap (T.cut t.lo) t.v t.u]

def moved (s : Shape K) (g : K) : Shape K where
  lo := s.lo
  hi := s.hi
  x := T.cut s.lo g*s.x
  u := T.cut s.hi g*s.u
  v := T.cut s.hi g*s.v
  pad := T.actSet g s.pad
  lt := s.lt
  ne := fun e => s.ne (mul_left_cancel e)
  later := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
    exact s.later p hp

theorem context_moved (s : Shape K) (g : K) : (s.moved T g).context = T.actSet g s.context := by
  simp [context,moved]
theorem input_moved (s : Shape K) (g : K) : (s.moved T g).input = T.actSet g s.input := by
  change insert _ (s.moved T g).context = T.actSet g (insert _ s.context)
  rw [context_moved,act_insert]; rfl

theorem mark_moved (s : Shape K) (g : K) :
    pairMark (T.cut s.lo) (T.cut s.hi g*s.u) (T.cut s.hi g*s.v) (T.cut s.lo g*s.x) =
      (fun y => T.cut s.lo g*y) '' pairMark (T.cut s.lo) s.u s.v s.x := by
  simpa only [T.restrict s.lt.le] using pairMark_left (T.cut s.lo) (T.cut s.hi g) s.u s.v s.x

end Shape

abbrev Tag (K : Type*) := (ℕ × Finset (Point K) × Set K) ⊕ Finset (Point K)

def color (F : Finset (Point K)) : Tag K :=
  if h : ∃ s : Shape K, s.input = F then Sum.inl (h.choose.label T) else Sum.inr F

theorem shape_color (s : Shape K) : T.color s.input = Sum.inl (s.label T) := by
  have h : ∃ t : Shape K, t.input = s.input := ⟨s,rfl⟩
  simp only [color,dif_pos h,Sum.inl.injEq]
  exact Shape.colors_eq T h.choose_spec

theorem plain_color {F : Finset (Point K)} (h : ¬∃ s : Shape K, s.input = F) :
    T.color F = Sum.inr F := dif_neg h

theorem label_bounded {s t q : Shape K} (st : s.label T = t.label T) (sq : s.label T = q.label T) :
    s.input = t.input ∨ s.input = q.input ∨ t.input = q.input := by
  obtain ⟨l,ct,mt⟩ := Prod.mk.inj st |>.imp_right Prod.mk.inj
  obtain ⟨k,cq,mq⟩ := Prod.mk.inj sq |>.imp_right Prod.mk.inj
  have rewriteMark (i : Shape K) (hs : s.lo = i.lo) (hc : s.context = i.context) :
      pairMark (T.cut i.lo) i.u i.v i.x = pairMark (T.cut s.lo) s.u s.v i.x := by
    rw [←hs]
    rcases Shape.middle hc with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]
    · rw [u,v,pairMark_swap]
  rw [rewriteMark t l ct] at mt
  rw [rewriteMark q k cq] at mq
  rcases pairMark_two (T.cut s.lo) s.u s.v _ _ _ mt mq with h | h | h
  · exact Or.inl (by simp only [Shape.input,l,h,ct])
  · exact Or.inr (Or.inl (by simp only [Shape.input,k,h,cq]))
  · exact Or.inr (Or.inr (by simp only [Shape.input,←l,←k,←ct,←cq,h]))

theorem color_bounded : BoundedTwo T.color := by
  intro A B C ab ac
  by_cases a : ∃ s : Shape K, s.input = A
  · obtain ⟨s,rfl⟩ := a
    by_cases b : ∃ t : Shape K, t.input = B
    · obtain ⟨t,rfl⟩ := b
      by_cases c : ∃ q : Shape K, q.input = C
      · obtain ⟨q,rfl⟩ := c
        rw [shape_color,shape_color,Sum.inl.injEq] at ab ac
        exact label_bounded T ab ac
      · rw [shape_color,plain_color T c] at ac; contradiction
    · rw [shape_color,plain_color T b] at ab; contradiction
  · rw [plain_color T a] at ab
    by_cases b : ∃ t : Shape K, t.input = B
    · obtain ⟨t,rfl⟩ := b
      rw [shape_color] at ab; contradiction
    · rw [plain_color T b] at ab; exact Or.inl (Sum.inr.inj ab)

def moveTag (g : K) : Tag K → Tag K
  | .inl (l,F,C) => .inl (l,T.actSet g F,(fun y => T.cut l g*y) '' C)
  | .inr F => .inr (T.actSet g F)

theorem color_move (g : K) (F : Finset (Point K)) :
    T.color (T.actSet g F) = T.moveTag g (T.color F) := by
  by_cases h : ∃ s : Shape K, s.input = F
  · obtain ⟨s,rfl⟩ := h
    rw [←Shape.input_moved,shape_color,shape_color]
    change Sum.inl _ = Sum.inl _
    rw [Sum.inl.injEq]
    change (s.lo,(s.moved T g).context,_) = (_,T.actSet g s.context,_)
    rw [Shape.context_moved]
    exact congrArg (fun C => (s.lo,T.actSet g s.context,C)) (Shape.mark_moved T s g)
  · have no : ¬ ∃ s : Shape K, s.input = T.actSet g F := by
      rintro ⟨s,hs⟩
      exact h ⟨s.moved T g⁻¹,by rw [Shape.input_moved,hs,act_cancel]⟩
    rw [plain_color T no,plain_color T h]
    rfl

theorem same_after (g : K) {A B : Finset (Point K)} (h : T.color A = T.color B) :
    T.color (T.actSet g A) = T.color (T.actSet g B) := by
  rw [color_move,color_move,h]

/-- The rainbow condition uses literal finite subsets of cardinality m. -/
def Rainbow (c : Finset (Point K) → Tag K) (m : ℕ) (Y : Set (Point K)) : Prop :=
  ∀ A B : Finset (Point K), A.card = m → B.card = m → (A : Set _) ⊆ Y → (B : Set _) ⊆ Y →
    c A = c B → A = B

theorem card_shape (s : Shape K) : s.input.card = s.pad.card + 3 := by
  have h₁ : (s.lo,s.x) ∉ s.context := fun h => Nat.lt_irrefl _ (s.above h)
  have h₂ : (s.hi,s.u) ∉ insert (s.hi,s.v) s.pad := by
    intro h
    rcases Finset.mem_insert.mp h with e | e
    · exact s.ne (Prod.mk.inj e).2
    · exact Nat.lt_irrefl _ (s.later _ e)
  have h₃ : (s.hi,s.v) ∉ s.pad := fun h => Nat.lt_irrefl _ (s.later _ h)
  rw [Shape.input,Finset.card_insert_of_notMem h₁,Shape.context,
    Finset.card_insert_of_notMem h₂,Finset.card_insert_of_notMem h₃]

theorem choose_pad {Y : Set (Point K)} (unbounded : ∀ n, ∃ z ∈ Y, n < z.1) (n d : ℕ) :
    ∃ P : Finset (Point K), P.card = d ∧ ∀ z ∈ P, z ∈ Y ∧ n < z.1 := by
  induction d with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ d ih =>
    obtain ⟨P,card,inside⟩ := ih
    obtain ⟨z,hz,hz'⟩ := unbounded (max n (P.sup Prod.fst))
    have new : z ∉ P := fun mem => (not_lt_of_ge (le_trans (Finset.le_sup mem) (le_max_right ..))) hz'
    exact ⟨insert z P,by simp [new,card],by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨hz,lt_of_le_of_lt (le_max_left ..) hz'⟩
      · exact inside _ h⟩

/-- Every symmetry of an infinite rainbow family fixes all frames on every
occupied lower level, as soon as the occupied levels are unbounded. -/
theorem rainbow_fixes {m : ℕ} (arity : 3 ≤ m) {Y : Set (Point K)}
    (unbounded : ∀ n, ∃ z ∈ Y, n < z.1) (rain : Rainbow T.color m Y)
    (g : K) (stable : ∀ (i : ℤ) z, z ∈ Y → T.move (g^i) z ∈ Y)
    {l : ℕ} {x : K} (hx : (l,x) ∈ Y) : T.cut l g = 1 := by
  by_contra h
  obtain ⟨⟨n,u⟩,hu,ln⟩ := unbounded l
  change l < n at ln
  let v := T.cut n g*u
  have hv : (n,v) ∈ Y := by simpa [v] using stable 1 (n,u) hu
  have nne : T.cut l (T.cut n g) ≠ 1 := by rwa [T.restrict ln.le]
  have uv : u ≠ v := by
    intro he
    have z : T.cut n g = 1 := mul_eq_right.mp he.symm
    exact nne (by rw [z,map_one])
  let S : Set K := {a | (l,a) ∈ Y}
  have inv (i : ℤ) (a : K) (ha : a ∈ S) : (T.cut l (T.cut n g))^i*a ∈ S := by
    change (l,_) ∈ Y
    simpa [T.restrict ln.le] using stable i (l,a) ha
  obtain ⟨a,ha,b,hb,ne,col⟩ := pairMark_hit (T.cut l) (T.cut n g) u S nne ⟨x,hx⟩ inv
  obtain ⟨P,hP,pad⟩ := choose_pad unbounded n (m-3)
  let sh (y : K) : Shape K := ⟨l,n,y,u,v,P,ln,uv,fun z hz => (pad z hz).2⟩
  have card (y : K) : (sh y).input.card = m := (card_shape _).trans (by dsimp [sh]; omega)
  have inc (y : K) (hy : y ∈ S) : ((sh y).input : Set _) ⊆ Y := by
    intro z hz
    change z ∈ insert (l,y) (insert (n,u) (insert (n,v) P)) at hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | rfl | h
    · exact hy
    · exact hu
    · exact hv
    · exact (pad _ h).1
  have equal : T.color (sh a).input = T.color (sh b).input := by
    rw [shape_color,shape_color]
    exact congrArg (fun C => Sum.inl (α := ℕ × Finset (Point K) × Set K)
      (β := Finset (Point K)) (l,(sh a).context,C)) col
  exact ne (Prod.mk.inj (Shape.early (rain _ _ (card _) (card _) (inc _ ha) (inc _ hb) equal)).1).2

end Tower
end
end RainbowChoice
