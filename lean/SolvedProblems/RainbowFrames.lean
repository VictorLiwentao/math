module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Conj

@[expose] public section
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
