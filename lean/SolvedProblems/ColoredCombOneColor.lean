module

public import SolvedProblems.MultiweightedOrder
public import SolvedProblems.ColoredCombEnumeration
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section

namespace ColoredComb.OneColor
open Multiweighted Finset

/-- With n+2 labels, remove the discrete bottom partition. -/
abbrev Vertex (n : ℕ) := {p : Weighted (n+2) 1 // p ≠ ⊥}

private theorem blocks_lt {n r : ℕ} {p q : Weighted n r} (lt : p < q) :
    q.1.val < p.1.val := by
  obtain ⟨s,hs⟩ := lt.le
  apply lt_of_le_of_ne s.blocks_le
  intro equal
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  have e : a=b := Fin.ext equal.symm
  subst b
  change p.compose s=q at hs
  rw [s.unique_top_level,p.compose_one] at hs
  subst q
  exact lt.ne rfl

private theorem positive {n} (p : Vertex n) : 0 < p.val.1.val :=
  Nat.zero_lt_of_lt (p.val.2.block 0).isLt

private theorem bounded {n} (p : Vertex n) : p.val.1.val ≤ n+1 := by
  have := blocks_lt (lt_of_le_of_ne (show ⊥ ≤ p.val from bot_le) p.property.symm)
  exact Nat.le_of_lt_succ this

/-- Rank in the order complex above the bottom, starting with zero. -/
def rank {n} (p : Vertex n) : Fin (n+1) := ⟨n+1-p.val.1.val,by have := positive p; omega⟩

theorem rank_strict {n} : StrictMono (@rank n) := by
  intro p q pq
  have a := bounded p
  have b := blocks_lt (show p.val < q.val from pq)
  change n+1-p.val.1.val < n+1-q.val.1.val
  omega

abbrev Simplex (n m : ℕ) := Fin m ↪o Vertex n

/-- With n+2 labels there are no chains in dimension n+1. -/
theorem no_higher_simplex (n : ℕ) : IsEmpty (Simplex n (n+2)) := by
  refine ⟨fun c => ?_⟩
  have h := Fintype.card_le_of_injective _ ((rank_strict.comp c.strictMono).injective)
  simp at h

private theorem rank_top {n} (c : Simplex n (n+1)) (i : Fin (n+1)) :
    rank (c i) = i := congrFun (rank_strict.comp c.strictMono).eq_id i

private theorem final_blocks {n} (c : Simplex n (n+1)) : (c (Fin.last n)).val.1.val = 1 := by
  have h := congrArg Fin.val (rank_top c (Fin.last n))
  have z := bounded (c (Fin.last n))
  change n+1-(c (Fin.last n)).val.1.val = n at h
  omega

private theorem unique_final {n} (p q : Vertex n)
    (hp : p.val.1.val=1) (hq : q.val.1.val=1) : p=q := by
  apply Subtype.ext
  rcases p with ⟨⟨⟨i,hi⟩,p⟩,_⟩
  rcases q with ⟨⟨⟨j,hj⟩,q⟩,_⟩
  change i=1 at hp
  change j=1 at hq
  subst i
  subst j
  have blocks : p.block=q.block := Subsingleton.elim _ _
  have e : p=q := by
    apply Multiweighted.Part.ext _ _ blocks
    funext b t
    have psize := p.total b
    have qsize := q.total b
    rw [blocks] at psize
    have ht : t = 0 := Subsingleton.elim _ _
    simp [ht] at psize qsize ⊢
    omega
  cases e
  rfl

def face {n m} (i : Fin (m+1)) (c : Simplex n (m+1)) : Simplex n m :=
  (Fin.succAboveOrderEmb i).trans c

private theorem last_face_injective (n : ℕ) :
    Function.Injective (face (n := n) (Fin.last n)) := by
  intro c d h
  apply DFunLike.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact unique_final _ _ (final_blocks c) (final_blocks d)
  · simpa [face] using DFunLike.congr_fun h j

private theorem other_face {n} (i : Fin (n+1)) (hi : i≠Fin.last n) (c d : Simplex n (n+1)) :
    face i c ≠ face (Fin.last n) d := by
  intro h
  obtain ⟨j,hj⟩ := (Fin.range_succAboveOrderEmb i ▸
    (show Fin.last n ∈ ({i}ᶜ : Set (Fin (n+1))) from hi.symm))
  have hface := DFunLike.congr_fun h j
  change c (Fin.succAboveOrderEmb i j) = d (Fin.succAboveOrderEmb (Fin.last n) j) at hface
  rw [hj] at hface
  have e := congrArg rank hface
  rw [rank_top,rank_top] at e
  exact (Fin.succAbove_ne _ _ e.symm)

variable (F : Type*) [Field F]

/-- The augmented simplicial coboundary on the order complex. Chain lengths
count vertices, so a length-zero chain is the augmented degree −1 simplex. -/
def coboundary (n m : ℕ) : (Simplex n m → F) →ₗ[F] (Simplex n (m+1) → F) where
  toFun f c := ∑ i : Fin (m+1), (-1:F)^i.val * f (face i c)
  map_add' a b := by ext c; simp [mul_add,sum_add_distrib]
  map_smul' a f := by ext c; simp [Finset.mul_sum,mul_left_comm]

/-- Every top-dimensional cochain is a cocycle since longer chains are
absent. Top reduced cohomology is thus this quotient by coboundaries. -/
abbrev TopReduced (n : ℕ) :=
  (Simplex n (n+1) → F) ⧸ LinearMap.range (coboundary F n n)

/-- Prescribe the primitive on last faces only. They are distinct for
distinct maximal chains and disjoint from every nonlast face. -/
theorem coboundary_onto (n : ℕ) : Function.Surjective (coboundary F n n) := by
  classical
  intro f
  let extend (s : Simplex n n) : F :=
    if h : ∃ d : Simplex n (n+1), face (Fin.last n) d = s then
      (-1:F)^n * f h.choose else 0
  refine ⟨extend,funext (fun c => ?_)⟩
  change (∑ i : Fin (n+1), (-1:F)^i.val * extend (face i c)) = f c
  rw [Fintype.sum_eq_single (Fin.last n)]
  · have h : ∃ d : Simplex n (n+1), face (Fin.last n) d = face (Fin.last n) c := ⟨c,rfl⟩
    have e : h.choose = c := last_face_injective _ h.choose_spec
    simp [extend,h,e,← mul_assoc,← mul_pow]
  · intro i hi
    have h : ¬∃ d : Simplex n (n+1), face (Fin.last n) d = face i c :=
      fun ⟨d,e⟩ => other_face i hi c d e.symm
    simp [extend,h]

theorem cohomology_vanishes (n : ℕ) : Subsingleton (TopReduced F n) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (coboundary_onto F n))

theorem no_comb (n : ℕ) : IsEmpty (Allowed (n+2) 0) := by
  refine ⟨fun ⟨t,_,h,s⟩ => ?_⟩
  have len := s.length_eq
  cases t with
  | leaf x => simp [Tree.leaves] at len
  | node c l r =>
    change c < Fin.last 0 at h
    exact Nat.not_lt_zero _ (show c.val < 0 from h)

/-- For any n+2 labels and one color, the root restriction leaves the empty
family. That family is a basis of the actual degree-n reduced cohomology. -/
theorem one_color_basis (n : ℕ) :
    ∃ b : Module.Basis (Allowed (n+2) 0) F (TopReduced F n), ∀ i, b i = 0 := by
  let := no_comb n
  let := cohomology_vanishes F n
  exact ⟨Module.Basis.empty _,fun i => isEmptyElim i⟩

end ColoredComb.OneColor
