module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

section
namespace RainbowChoice
open Set
noncomputable section
open Classical

/-- A map may use moving color names. Its equality relation is what matters. -/
def BoundedTwo {X C : Type*} (f : X → C) : Prop :=
  ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c

section Cycles
variable {K : Type*} [Group K]

def cyc (w x : K) : Set K := {y | ∃ i : ℤ, w ^ i * x = y}

theorem cyc_self (w x : K) : x ∈ cyc w x := ⟨0,by simp⟩

theorem cyc_shift {w x y : K} (h : y ∈ cyc w x) : cyc w y = cyc w x := by
  obtain ⟨i,rfl⟩ := h
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j + i, by rw [zpow_add,mul_assoc]⟩
  · rintro ⟨j,rfl⟩
    refine ⟨j-i,?_⟩
    rw [←mul_assoc,←zpow_add,sub_add_cancel]

def cycleRoot (w x : K) : K := if h : (cyc w x).Nonempty then h.choose else x

theorem root_mem (w x : K) : cycleRoot w x ∈ cyc w x := by
  classical
  rw [cycleRoot,dif_pos ⟨x,cyc_self w x⟩]
  exact Exists.choose_spec _

theorem root_eq {w x y : K} (h : y ∈ cyc w x) : cycleRoot w y = cycleRoot w x := by
  classical
  rw [cycleRoot,dif_pos ⟨y,cyc_self w y⟩,cycleRoot,dif_pos ⟨x,cyc_self w x⟩]
  congr 1
  exact cyc_shift h

def cycleMark (w x : K) : Set K :=
  let r := cycleRoot w x
  if x = r ∨ x = w*r then {r,w*r} else {x}

theorem cycleMark_mem (w x : K) : x ∈ cycleMark w x := by
  classical
  simp only [cycleMark]
  split <;> simp_all

theorem cycleMark_two (w : K) : BoundedTwo (cycleMark w) := by
  classical
  intro a b c hab hac
  have bb := hab.symm ▸ cycleMark_mem w b
  have cc := hac.symm ▸ cycleMark_mem w c
  have aa := cycleMark_mem w a
  simp only [cycleMark] at aa bb cc
  split at aa <;> rename_i e <;> simp [e] at bb cc <;> simp_all only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> grind

theorem cycleMark_collision (w x : K) (nw : w ≠ 1) :
    ∃ a ∈ cyc w x, ∃ b ∈ cyc w x, a ≠ b ∧ cycleMark w a = cycleMark w b := by
  classical
  let a := cycleRoot w x
  have ha : a ∈ cyc w x := root_mem _ _
  have hb : w*a ∈ cyc w x := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨1+i,by rw [zpow_add,zpow_one,mul_assoc,hi]⟩
  refine ⟨a,ha,w*a,hb,fun h => nw (mul_eq_right.mp h.symm),?_⟩
  simp [cycleMark,root_eq ha,root_eq hb,a]

end Cycles

/- Coordinate form of the fiber-two coloring on triples with a lower point
and a pair of upper frames. A frame is a bijection from a fixed finite list
of coordinate positions. Relabeling the objects acts on frames on the left.
Only equality of the resulting colors is required to commute with relabeling. -/
section PairFrames
variable {U K : Type*} [Group U] [Group K]

def preferred (w : U) : U := Classical.choose (show ({w,w⁻¹} : Set U).Nonempty from ⟨w,by simp⟩)

theorem preferred_mem (w : U) : preferred w = w ∨ preferred w = w⁻¹ := by
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
    (show preferred w ∈ ({w,w⁻¹} : Set U) from Classical.choose_spec _)

theorem preferred_inv (w : U) : preferred w⁻¹ = preferred w := by
  unfold preferred
  congr 1
  simp only [inv_inv]
  exact Set.pair_comm _ _

def direction (u v : U) : U := if preferred (u⁻¹*v) = u⁻¹*v then u else v

theorem direction_swap {u v : U} (h : v⁻¹*u ≠ u⁻¹*v) : direction v u = direction u v := by
  have hi : v⁻¹*u = (u⁻¹*v)⁻¹ := by simp
  have eq : preferred (v⁻¹*u) = preferred (u⁻¹*v) := hi ▸ preferred_inv _
  obtain e | e := preferred_mem (u⁻¹*v)
  · rw [direction,direction,eq,if_pos e,if_neg (fun en => h (en.symm.trans e))]
  · have ev : preferred (u⁻¹*v) = v⁻¹*u := e.trans hi.symm
    rw [direction,direction,eq,if_pos ev,if_neg (fun en => h (ev.symm.trans en))]

theorem direction_left (g u v : U) : direction (g*u) (g*v) = g * direction u v := by
  simp only [direction,mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  split <;> rfl

/-- In the involutive case the intrinsic operation on lower frames is a swap.
Otherwise the unordered upper pair determines an oriented frame, in which
one edge is marked on every nontrivial cycle. -/
def pairMark (p : U →* K) (u v : U) (x : K) : Set K := by
  classical
  exact if v⁻¹*u = u⁻¹*v then {x,p (v*u⁻¹)*x} else
    let a := direction u v
    let w := if a = u then u⁻¹*v else v⁻¹*u
    (fun y => p a*y) '' cycleMark (p w) ((p a)⁻¹*x)

theorem inv_relative {u v : U} (h : v⁻¹*u = u⁻¹*v) : v*u⁻¹ = u*v⁻¹ := by
  calc v*u⁻¹ = v*(u⁻¹*v)*v⁻¹ := by group
       _ = v*(v⁻¹*u)*v⁻¹ := by rw [←h]
       _ = u*v⁻¹ := by group

theorem pairMark_swap (p : U →* K) (u v : U) (x : K) :
    pairMark p v u x = pairMark p u v x := by
  classical
  by_cases h : v⁻¹*u = u⁻¹*v
  · simp only [pairMark,if_pos h,if_pos h.symm,inv_relative h]
  · have hh := Ne.symm h
    have ne : u ≠ v := by rintro rfl; exact h rfl
    have d := direction_swap h
    simp only [pairMark,if_neg h,if_neg hh,d]
    rcases show direction u v = u ∨ direction u v = v by
      unfold direction; split <;> simp with e | e
    · simp [e,ne,Ne.symm ne]
    · simp [e,ne,Ne.symm ne]

theorem pairMark_mem (p : U →* K) (u v : U) (x : K) : x ∈ pairMark p u v x := by
  classical
  unfold pairMark
  split
  · simp
  · exact ⟨_,cycleMark_mem _ _,mul_inv_cancel_left ..⟩

theorem pairMark_two (p : U →* K) (u v : U) : BoundedTwo (pairMark p u v) := by
  classical
  intro a b c ab ac
  have ma := pairMark_mem p u v a
  have mb := ab.symm ▸ pairMark_mem p u v b
  have mc := ac.symm ▸ pairMark_mem p u v c
  unfold pairMark at ma mb mc ab ac
  split at ma
  · rename_i e; simp [e] at mb mc; grind
  · rename_i e; simp only [if_neg e] at ab ac
    have inj : Function.Injective (fun y : K => p (direction u v)*y) := mul_right_injective _
    have h := cycleMark_two _ _ _ _ (Set.image_injective.mpr inj ab) (Set.image_injective.mpr inj ac)
    simpa using h

theorem pairMark_left (p : U →* K) (g u v : U) (x : K) :
    pairMark p (g*u) (g*v) (p g*x) = (fun y => p g*y) '' pairMark p u v x := by
  classical
  simp only [pairMark,direction_left,mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_right_inj,
    map_mul,map_inv]
  split
  · ext z; simp
  · rw [Set.image_image]

/-- When two upper frames differ by a symmetry preserving a nonempty lower
level, any nontrivial action there forces a collision inside that level. -/
theorem pairMark_hit (p : U →* K) (g u : U) (S : Set K) (hne : p g ≠ 1)
    (inh : S.Nonempty) (stable : ∀ (i : ℤ) x, x ∈ S → (p g)^i*x ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ pairMark p u (g*u) a = pairMark p u (g*u) b := by
  classical
  obtain ⟨x,hx⟩ := inh
  let v := g*u
  have rel : v*u⁻¹ = g := by simp [v]
  by_cases eq : v⁻¹*u = u⁻¹*v
  · have hself : p g*p g = 1 := by
      have e : g = g⁻¹ := by simpa [v,mul_assoc] using inv_relative eq
      have gg : g*g = 1 := calc g*g = g*g⁻¹ := congrArg (g*·) e
                                _ = 1 := by simp
      rw [←map_mul,gg,map_one]
    refine ⟨x,hx,p g*x,by simpa using stable 1 x hx, fun h => hne (mul_eq_right.mp h.symm),?_⟩
    change pairMark p u v x = pairMark p u v (p g*x)
    simp only [pairMark,if_pos eq,rel,←mul_assoc,hself,one_mul]
    exact Set.pair_comm .. 
  · let a := direction u v
    let w := if a = u then u⁻¹*v else v⁻¹*u
    have cases' : (a = u ∧ w = a⁻¹*g*a) ∨ (a = v ∧ w = a⁻¹*g⁻¹*a) := by
      by_cases e : a = u
      · exact Or.inl ⟨e,by simp [w,e,v,mul_assoc]⟩
      · have ev : a = v := by unfold a direction at *; split <;> simp_all
        exact Or.inr ⟨ev,by simp only [w,if_neg e,ev,v]; group⟩
    have nontriv : p w ≠ 1 := by
      rcases cases' with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e,map_mul,map_mul,map_inv] <;>
        intro h <;> apply hne
      · calc p g = p a * ((p a)⁻¹ * p g * p a) * (p a)⁻¹ := by group
             _ = 1 := by rw [h]; simp
      · rw [map_inv] at h
        have hh : (p g)⁻¹ = 1 := calc
          (p g)⁻¹ = p a * ((p a)⁻¹*(p g)⁻¹*p a) * (p a)⁻¹ := by group
          _ = 1 := by rw [h]; simp
        simpa using hh
    obtain ⟨y,hy,z,hz,ne,marks⟩ := cycleMark_collision (p w) ((p a)⁻¹*x) nontriv
    have inside (q : K) (hq : q ∈ cyc (p w) ((p a)⁻¹*x)) : p a*q ∈ S := by
      obtain ⟨i,rfl⟩ := hq
      have same (r : K) (ew : p w = (p a)⁻¹*r*p a) :
          p a*((p w)^i*((p a)⁻¹*x)) = r^i*x := by
        rw [ew,show (p a)⁻¹*r*p a = (p a)⁻¹*r*((p a)⁻¹)⁻¹ by simp,conj_zpow]
        group
      rcases cases' with ⟨_,e⟩ | ⟨_,e⟩
      · rw [same (p g) (by simp [e])]
        exact stable i x hx
      · rw [same ((p g)⁻¹) (by simp [e]),inv_zpow,←zpow_neg]
        exact stable (-i) x hx
    refine ⟨p a*y,inside y hy,p a*z,inside z hz,fun h => ne (mul_left_cancel h),?_⟩
    change pairMark p u v (p a*y) = pairMark p u v (p a*z)
    simp only [pairMark,if_neg eq]
    change (fun t => p a*t) '' cycleMark (p w) ((p a)⁻¹*(p a*y)) =
        (fun t => p a*t) '' cycleMark (p w) ((p a)⁻¹*(p a*z))
    simpa using congrArg (fun T => (fun t => p a*t) '' T) marks

end PairFrames
end
end RainbowChoice

end

section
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

end

section
namespace RainbowChoice
noncomputable section
open Classical

universe u
variable {A : Type u} {H : Type u} [Group H]

/-- A support is a finite set of atoms. The symmetry group may already be
the pointwise stabilizer of the support of the original family or graph. -/
def Fixes (ρ : H →* Equiv.Perm A) (E : Finset A) (g : H) : Prop :=
  ∀ a ∈ E, ρ g a = a

def Supported (ρ : H →* Equiv.Perm A) (P : H → Prop) : Prop :=
  ∃ E : Finset A, ∀ g, Fixes ρ E g → P g

theorem fixed_zpow (ρ : H →* Equiv.Perm A) {E : Finset A} {g : H}
    (h : Fixes ρ E g) (i : ℤ) : Fixes ρ E (g^i) := by
  intro a ha
  rw [map_zpow]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (h a ha) i

/-- Finite intersections of support requirements still have finite support. -/
theorem supported_finite (ρ : H →* Equiv.Perm A) {I : Type*} [Finite I] (P : I → H → Prop)
    (h : ∀ i, Supported ρ (P i)) : Supported ρ (fun g => ∀ i, P i g) := by
  letI := Fintype.ofFinite I
  choose e he using h
  refine ⟨Finset.univ.biUnion e,fun g hg i => he i g ?_⟩
  exact fun a ha => hg a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

def Within {X : Type*} (m : ℕ) (Z : Set X) (F : Finset X) : Prop := F.card = m ∧ (F : Set X) ⊆ Z

/-- Multiplicity bounded by b, tested on actual m-subsets of the carrier. -/
def BoundOn {X C : Type*} (m b : ℕ) (Z : Set X) (c : Finset X → C) : Prop :=
  ∀ (B : Finset (Finset X)), (∀ F ∈ B, Within m Z F) →
    (∀ F ∈ B, ∀ F' ∈ B, c F = c F') → B.card ≤ b

theorem boundOn_of_two {X C : Type*} {c : Finset X → C} (h : BoundedTwo c)
    (m : ℕ) {b : ℕ} (hb : 2 ≤ b) (Z : Set X) : BoundOn m b Z c := by
  intro B _ mono
  by_contra e
  have large : 2 < B.card := lt_of_le_of_lt hb (Nat.lt_of_not_ge e)
  obtain ⟨a,b',c',ha,hb',hc',ab,ac,bc⟩ := Finset.two_lt_card_iff.mp large
  rcases h a b' c' (mono a ha b' hb') (mono a ha c' hc') with h|h|h <;> contradiction

/-- Global bounded rainbow Ramsey principle on smooth, supported carriers.
Color names can move: finite support is required only of their equality
relation on the m-element subsets of the carrier. -/
def GlobalRainbow (ρ : H →* Equiv.Perm A) (m b : ℕ) : Prop :=
  ∀ (X C : Type u) (σ : H →* Equiv.Perm X) (Z : Set X) (c : Finset X → C),
    Z.Infinite → (∀ x ∈ Z, Supported ρ (fun g => σ g x = x)) →
    Supported ρ (fun g => ∀ x ∈ Z, σ g x ∈ Z) → BoundOn m b Z c →
    Supported ρ (fun g => ∀ F F', Within m Z F → Within m Z F' → c F = c F' →
      c (F.map (σ g).toEmbedding) = c (F'.map (σ g).toEmbedding)) →
    ∃ Y ⊆ Z, Y.Infinite ∧ Supported ρ (fun g => ∀ x ∈ Y, σ g x ∈ Y) ∧
      ∀ F F', Within m Y F → Within m Y F' → c F = c F' → F = F'

/-- Countable families of finite nonempty, smooth H-sets have supported
choice functions, with one common finite support for every coordinate. -/
def FiniteChoice (ρ : H →* Equiv.Perm A) : Prop :=
  ∀ (D : ℕ → Type u) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (σ : ∀ i, H →* Equiv.Perm (D i)),
    (∀ i (x : D i), Supported ρ (fun g => σ i g x = x)) →
    ∃ f : ∀ i, D i, Supported ρ (fun g => ∀ i, σ i g (f i) = f i)

namespace Prefix
variable (D : ℕ → Type u)

abbrev K := ∀ i, Equiv.Perm (D i)

def cut (n : ℕ) : K D →* K D where
  toFun g i := if i < n then g i else 1
  map_one' := by ext i x; by_cases h : i < n <;> simp [h]
  map_mul' x y := by ext i z; by_cases h : i < n <;> simp [h]

def tower : Tower (K D) where
  cut := cut D
  restrict {l n} h g := by
    funext i
    by_cases hi : i < l
    · simp only [cut,MonoidHom.coe_mk,OneHom.coe_mk,hi,lt_of_lt_of_le hi h,ite_true]
    · simp only [cut,MonoidHom.coe_mk,OneHom.coe_mk,hi,ite_false]

def action (σ : ∀ i, H →* Equiv.Perm (D i)) : H →* K D where
  toFun g i := σ i g
  map_one' := funext (fun i => (σ i).map_one)
  map_mul' g h := funext (fun i => (σ i).map_mul g h)

def frameAction (σ : ∀ i, H →* Equiv.Perm (D i)) : H →* Equiv.Perm (Tower.Point (K D)) where
  toFun g := (tower D).move (action D σ g)
  map_one' := by
    apply Equiv.ext; rintro ⟨i,x⟩
    change (i,(cut D i (action D σ 1))*x) = (i,x)
    rw [map_one,map_one,one_mul]
  map_mul' g h := by
    apply Equiv.ext; rintro ⟨i,x⟩
    change (i,cut D i (action D σ (g*h))*x) = (i,cut D i (action D σ g)*(cut D i (action D σ h)*x))
    rw [map_mul,map_mul,mul_assoc]

def carrier : Set (Tower.Point (K D)) := {p | cut D p.1 p.2 = p.2}

theorem carrier_infinite : (carrier D).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n,(1 : K D)))
  · exact fun _ _ e => (Prod.mk.inj e).1
  · intro n; exact map_one _

theorem prefix_finite [∀ i, Finite (D i)] (N : ℕ) :
    {z ∈ carrier D | z.1 ≤ N}.Finite := by
  let extend (v : (i : Fin N) → Equiv.Perm (D i)) : K D :=
    fun i => if h : i < N then v ⟨i,h⟩ else 1
  let box := Set.range (fun p : Fin (N+1) × ((i : Fin N) → Equiv.Perm (D i)) => (p.1.val,extend p.2))
  have hf : box.Finite := Set.finite_range _
  apply hf.subset
  rintro ⟨n,x⟩ ⟨hx,hn⟩
  refine ⟨(⟨n,by omega⟩,fun i => x i),?_⟩
  apply congrArg (Prod.mk n)
  change extend (fun i => x i) = x
  funext i
  dsimp [extend]
  split
  · rfl
  · rename_i h
    have hi : ¬ i < n := by omega
    simpa [carrier,cut,hi] using congrFun hx i

theorem unbounded_levels [∀ i, Finite (D i)] {Y : Set (Tower.Point (K D))}
    (sub : Y ⊆ carrier D) (inf : Y.Infinite) : ∀ n, ∃ z ∈ Y, n < z.1 := by
  intro n
  by_contra e
  push_neg at e
  exact inf ((prefix_finite D n).subset (fun z hz => ⟨sub hz,e z hz⟩))

/-- Strong form: a common finite support fixes each element in every finite
level, not just the selected value in that level. -/
theorem fix_family (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : GlobalRainbow ρ m b) [∀ i, Finite (D i)] (σ : ∀ i, H →* Equiv.Perm (D i))
    (smooth : ∀ i (x : D i), Supported ρ (fun g => σ i g x = x)) :
    Supported ρ (fun g => ∀ i, σ i g = 1) := by
  let T := tower D
  let δ := action D σ
  let τ := frameAction D σ
  have sm (n : ℕ) : Supported ρ (fun g => ∀ i : Fin n, ∀ x : D i, σ i g x = x) :=
    supported_finite ρ _ (fun i => supported_finite ρ _ (smooth i))
  have points (z : Tower.Point (K D)) (_ : z ∈ carrier D) :
      Supported ρ (fun g => τ g z = z) := by
    obtain ⟨E,hE⟩ := sm z.1
    refine ⟨E,fun g hg => ?_⟩
    have fixed : cut D z.1 (δ g) = 1 := by
      funext i; apply Equiv.ext; intro x
      by_cases hi : i < z.1
      · exact (show (if i < z.1 then σ i g else 1) x = x by rw [if_pos hi]; exact hE g hg ⟨i,hi⟩ x)
      · simp [cut,hi]
    change (z.1,cut D z.1 (δ g)*z.2) = z
    simp [fixed]
  have inv (g : H) (z : Tower.Point (K D)) (mem : z ∈ carrier D) : τ g z ∈ carrier D := by
    change cut D z.1 (cut D z.1 (δ g)*z.2) = _
    change cut D z.1 z.2 = z.2 at mem
    rw [map_mul,mem,(show cut D z.1 (cut D z.1 (δ g)) = _ from T.restrict (le_refl _) _)]
    rfl
  obtain ⟨Y,sub,inf,⟨E,stable⟩,rain⟩ := rrt _ _ τ (carrier D) T.color (carrier_infinite D)
    points ⟨∅,fun g _ => inv g⟩ (boundOn_of_two T.color_bounded m hb _) ⟨∅,fun g _ _ _ _ _ eq =>
      T.same_after (δ g) eq⟩
  have unb := unbounded_levels D sub inf
  have rainbow : Tower.Rainbow T.color m Y := fun F F' h₁ h₂ h₃ h₄ => rain F F' ⟨h₁,h₃⟩ ⟨h₂,h₄⟩
  refine ⟨E,fun g hg i => ?_⟩
  obtain ⟨⟨l,x⟩,hx,hl⟩ := unb i
  have stab (j : ℤ) (z : Tower.Point (K D)) (hz : z ∈ Y) : T.move ((δ g)^j) z ∈ Y := by
    rw [←map_zpow]
    exact stable (g^j) (fixed_zpow ρ hg j) z hz
  have fixed := T.rainbow_fixes hm unb rainbow (δ g) stab hx
  simpa [T,tower,cut,δ,action,show i < l from hl] using congrFun fixed i

end Prefix

theorem finite_choice_of_rainbow (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : GlobalRainbow ρ m b) : FiniteChoice ρ := by
  intro D _ _ σ sm
  obtain ⟨E,h⟩ := Prefix.fix_family D ρ hm hb rrt σ sm
  refine ⟨fun i => Classical.choice (inferInstance : Nonempty (D i)),E,fun g hg i => ?_⟩
  rw [h g hg i]; rfl

end
end RainbowChoice

end

section
namespace RainbowChoice
noncomputable section
open Classical Set
universe u
variable {A H V : Type u} [Group H]

namespace Graph
variable (J : SimpleGraph V)

/-- The radius-n closed ball, computed by adjoining all neighbors. -/
def ball (o : V) : ℕ → Set V
  | 0 => {o}
  | n+1 => ball o n ∪ {x | ∃ y ∈ ball o n, J.Adj y x}

theorem mono (o : V) : Monotone (ball J o) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Set.subset_union_left

theorem vertex_mem {o v : V} (p : J.Walk o v) (n : ℕ) : p.getVert n ∈ ball J o n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    by_cases h : n < p.length
    · exact Or.inr ⟨_,ih,p.adj_getVert_succ h⟩
    · have eq : p.getVert (n+1) = p.getVert n := by
        rw [p.getVert_of_length_le (by omega),p.getVert_of_length_le (by omega)]
      exact eq ▸ Or.inl ih

theorem ball_finite (o : V) (lf : ∀ v : V, (J.neighborSet v).Finite) :
    ∀ n, (ball J o n).Finite := by
  intro n
  induction n with
  | zero => exact Set.finite_singleton o
  | succ n ih =>
    apply ih.union
    apply (ih.biUnion fun x _ => lf x).subset
    rintro x ⟨y,hy,adj⟩
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,adj⟩⟩

theorem ground_ray [Infinite V] (conn : J.Connected) (lf : ∀ v : V, (J.neighborSet v).Finite)
    (o : V) : ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, J.Adj (f i) (f (i+1))) := by
  let B (i : ℕ) := ↥(ball J o i)
  let I := (i : ℕ) → B i
  letI (i : ℕ) : TopologicalSpace (B i) := ⊥
  letI (i : ℕ) : DiscreteTopology (B i) := ⟨rfl⟩
  letI (i : ℕ) : Finite (B i) := (ball_finite J o lf i).to_subtype
  let test (p : ℕ × ℕ) : Set I := {f | J.Adj (f p.1).val (f (p.1+1)).val ∧
    (p.1 = p.2 ∨ (f p.1).val ≠ (f p.2).val)}
  have closed (p : ℕ × ℕ) : IsClosed (test p) := by
    have rule (i j : ℕ) (R : V → V → Prop) :
        IsClosed {f : I | R (f i).val (f j).val} :=
      (isClosed_discrete {z : B i × B j | R z.1.val z.2.val}).preimage
        ((continuous_apply i).prodMk (continuous_apply j))
    exact (rule _ _ J.Adj).inter (rule _ _ (fun x y => p.1=p.2 ∨ x ≠ y))
  have fin (F : Finset (ℕ × ℕ)) : (⋂ p ∈ F, test p).Nonempty := by
    let N := F.sup (fun p => max p.1 p.2 + 1)
    obtain ⟨z,hz⟩ := (ball_finite J o lf N).exists_notMem
    obtain ⟨p,path⟩ := conn.exists_isPath o z
    have big : N < p.length := by
      by_contra! small
      apply hz ((mono J o small) ?_)
      simpa using vertex_mem J p p.length
    let f : I := fun i => ⟨_,vertex_mem J p i⟩
    refine ⟨f,Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => ?_))⟩
    have bound := Finset.le_sup (f := fun p : ℕ×ℕ => max p.1 p.2 + 1) hi
    change max i.1 i.2 + 1 ≤ N at bound
    have h₁ : i.1 < p.length := by omega
    have h₂ : i.2 < p.length := by omega
    refine ⟨p.adj_getVert_succ h₁,or_iff_not_imp_left.mpr (fun ne eq => ne ?_)⟩
    exact path.getVert_injOn h₁.le h₂.le eq
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty closed fin
  have tests (i j) := Set.mem_iInter.mp hf (i,j)
  exact ⟨fun i => (f i).val,fun {i j} e => (tests i j).2.resolve_right (not_not.mpr e),
    fun i => (tests i i).1⟩

theorem ball_preserved {o : V} (σ : Equiv.Perm V) (root : σ o = o)
    (hom : ∀ x y, J.Adj x y → J.Adj (σ x) (σ y)) :
    ∀ n x, x ∈ ball J o n → σ x ∈ ball J o n := by
  intro n
  induction n with
  | zero => rintro x (rfl : x=o); exact root
  | succ n ih =>
    rintro x (hx | ⟨y,hy,h⟩)
    · exact Or.inl (ih _ hx)
    · exact Or.inr ⟨_,ih _ hy,hom _ _ h⟩

end Graph

/-- Point stabilizer of a finite set of parameters. -/
def fixing (ρ : H →* Equiv.Perm A) (E : Finset A) : Subgroup H where
  carrier := {g | Fixes ρ E g}
  one_mem' := fun a _ => by simp
  mul_mem' {g h} hg hh := fun a ha => by rw [map_mul,Equiv.Perm.mul_apply,hh _ ha,hg _ ha]
  inv_mem' {g} hg := fun a ha => by
    have eq := hg a ha
    apply (ρ g).injective
    rw [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,eq]; rfl

/-- Allow a common finite support for the parameters of an assertion. -/
def InternalRainbow (ρ : H →* Equiv.Perm A) (m b : ℕ) : Prop :=
  ∀ E : Finset A, GlobalRainbow (ρ.comp (fixing ρ E).subtype) m b

/-- The global rainbow property for every infinite supported carrier yields
a supported ray in every infinite connected locally finite supported graph. -/
theorem konig_of_rainbow (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : InternalRainbow ρ m b) (σ : H →* Equiv.Perm V) [Infinite V] (J : SimpleGraph V)
    (conn : J.Connected) (lf : ∀ v, (J.neighborSet v).Finite)
    (smooth : ∀ x : V, Supported ρ (fun g => σ g x = x))
    (sym : Supported ρ (fun g => ∀ x y, J.Adj x y → J.Adj (σ g x) (σ g y))) :
    ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, J.Adj (f i) (f (i+1))) ∧
      Supported ρ (fun g => ∀ i, σ g (f i) = f i) := by
  let o := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨E,root⟩ := smooth o
  obtain ⟨F,adj⟩ := sym
  let base := E ∪ F
  let H' := fixing ρ base
  let ρ' := ρ.comp H'.subtype
  let B (i : ℕ) := ↥(Graph.ball J o i)
  letI (i : ℕ) : Finite (B i) := (Graph.ball_finite J o lf i).to_subtype
  have preserves (g : H') (n : ℕ) (x : V) (hx : x ∈ Graph.ball J o n) :
      σ g.val x ∈ Graph.ball J o n :=
    Graph.ball_preserved J _ (root g.val (fun _ ha => g.property _ (Finset.mem_union_left _ ha)))
      (adj g.val (fun _ ha => g.property _ (Finset.mem_union_right _ ha))) n x hx
  let τ (i : ℕ) : H' →* Equiv.Perm (B i) := {
    toFun g := {
      toFun x := ⟨_,preserves g i x.val x.property⟩
      invFun x := ⟨_,preserves g⁻¹ i x.val x.property⟩
      left_inv x := Subtype.ext (by simp)
      right_inv x := Subtype.ext (by simp) }
    map_one' := by apply Equiv.ext; intro x; apply Subtype.ext; simp
    map_mul' g h := by apply Equiv.ext; intro x; apply Subtype.ext; simp }
  have smB (i : ℕ) (x : B i) : Supported ρ' (fun g => τ i g x = x) := by
    obtain ⟨S,hs⟩ := smooth x.val
    exact ⟨S,fun g hg => Subtype.ext (hs _ hg)⟩
  obtain ⟨S,hs⟩ := Prefix.fix_family B ρ' hm hb (rrt base) τ smB
  obtain ⟨f,inj,ray⟩ := Graph.ground_ray J conn lf o
  refine ⟨f,inj,ray,base ∪ S,fun g hg i => ?_⟩
  let h : H' := ⟨g,fun _ ha => hg _ (Finset.mem_union_left _ ha)⟩
  obtain ⟨p,hp⟩ := conn.exists_isPath o (f i)
  let x : B p.length := ⟨f i,by simpa using Graph.vertex_mem J p p.length⟩
  exact congrArg (fun u : Equiv.Perm (B p.length) => (u x).val)
    (hs h (fun _ ha => hg _ (Finset.mem_union_right _ ha)) p.length)

end
end RainbowChoice

end
