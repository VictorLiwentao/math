module

public import SolvedProblems.ProjectiveRamsey
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace EdgeAvoidance
open Set Function

/-- Every finite palette on six possibly repeated ordered entries becomes
invariant under all increasing substitutions on one infinite subsequence. -/
theorem six {C : Type*} [Finite C] (color : (Fin 6 → ℕ) → C) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ (p : Fin 6 → ℕ) (u v : ℕ → ℕ),
      StrictMono u → StrictMono v → color (t ∘ u ∘ p) = color (t ∘ v ∘ p) := by
  classical
  letI := Fintype.ofFinite C
  let table (s : Fin 6 → ℕ) := fun r : Fin 6 → Fin 6 => color (s ∘ r)
  obtain ⟨T,_,inf,c,hc⟩ :=
    ProjectiveIndiscernibles.ramseyTuples 6 table univ infinite_univ
  let t := Nat.nth (· ∈ T)
  have inc : StrictMono t := Nat.nth_strictMono inf
  have mem (n : ℕ) : t n ∈ T := Nat.nth_mem_of_infinite inf n
  refine ⟨t,inc,?_⟩
  intro p u v hu hv
  let s := Finset.univ.image p
  have card : s.card ≤ 6 := Finset.card_image_le.trans_eq (by simp)
  let big := s ∪ Finset.range 6
  have hit : 6 ≤ big.card := by
    simpa using Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := Finset.range 6))
  obtain ⟨d,sd,_,hd⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left (s₂ := Finset.range 6)) card hit
  let e := d.orderIsoOfFin hd
  let r (i : Fin 6) : Fin 6 := e.symm ⟨p i,sd (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let g (j : Fin 6) : ℕ := (e j).val
  have cut : g ∘ r = p := funext fun i => congrArg Subtype.val (e.apply_symm_apply _)
  have gs : StrictMono g := fun _ _ h => e.strictMono h
  have match' (f : ℕ → ℕ) (hf : StrictMono f) :
      color (t ∘ f ∘ p) = c r := by
    have eq := congrFun (hc (t ∘ f ∘ g) (inc.comp (hf.comp gs)) (fun _ => mem _)) r
    change color ((t ∘ f ∘ g) ∘ r) = c r at eq
    simpa only [Function.comp_assoc,cut] using eq
  exact (match' u hu).trans (match' v hv).symm

abbrev Edge := ℕ × ℕ
abbrev Labels := ℕ → ℕ → ℝ
def val (L : Labels) (p : Edge) := L p.1 p.2
def lift (u : ℕ → ℕ) (p : Edge) : Edge := (u p.1,u p.2)

structure Relation where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  total : a+b+c=0

def holds (L : Labels) (R : Relation) (p q r : Edge) :=
  R.a*val L p + R.b*val L q + R.c*val L r = 0

def law (L : Labels) (R : Relation) (p q r : Edge) :=
  ∀ u : ℕ → ℕ, StrictMono u → holds L R (lift u p) (lift u q) (lift u r)

def Invariant (L : Labels) (R : Relation) :=
  ∀ (p q r : Edge) (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    (holds L R (lift u p) (lift u q) (lift u r) ↔ holds L R (lift v p) (lift v q) (lift v r))

def EqInvariant (L : Labels) :=
  ∀ (p q : Edge) (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    (val L (lift u p) = val L (lift u q) ↔ val L (lift v p) = val L (lift v q))

theorem stabilize {n : ℕ} (f : Labels) (R : Fin n → Relation) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      let L := fun x y => f (t x) (t y)
      EqInvariant L ∧ ∀ i, Invariant L (R i) := by
  classical
  let col (z : Fin 6 → ℕ) := (decide (f (z 0) (z 1) = f (z 2) (z 3)),
    fun j : Fin n => decide (holds f (R j) (z 0,z 1) (z 2,z 3) (z 4,z 5)))
  obtain ⟨t,ht,stable⟩ := six col
  refine ⟨t,ht,?_,?_⟩
  · intro p q u v hu hv
    have h := congrArg Prod.fst (stable ![p.1,p.2,q.1,q.2,0,0] u v hu hv)
    apply decide_eq_decide.mp
    exact h
  · intro i p q r u v hu hv
    have eq := congrFun (congrArg Prod.snd (stable ![p.1,p.2,q.1,q.2,r.1,r.2] u v hu hv)) i
    apply decide_eq_decide.mp
    exact eq

end EdgeAvoidance
