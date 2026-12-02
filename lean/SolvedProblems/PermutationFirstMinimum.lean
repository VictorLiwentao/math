module

public import SolvedProblems.AtomicGrowthBlocks
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Finset AtomicGrowth
open scoped Topology

namespace PermutationLimit

/-- The two orders on a word are position order and the order of its values.
This is the satisfaction relation for the sentence with prefix ∃ x ∀ y. -/
def firstMinimum (w : Word) : Prop :=
  ∃ x : Fin w.length, ∀ y : Fin w.length, ¬y<x ∧ ¬w.get y < w.get x

def prepend (w : Word) : Word := direct [0] w

@[simp] theorem prepend_eq (w : Word) : prepend w = 0 :: w.map (1+·) := rfl

theorem prepend_injective : Function.Injective prepend := by
  intro u v h
  have hm : u.map (1+·) = v.map (1+·) := (List.cons.inj h).2
  exact List.map_injective_iff.mpr (fun _ _ => Nat.add_left_cancel) hm

theorem singleton_perm : IsPerm [0] := List.Perm.refl _

theorem prepend_min (w : Word) : firstMinimum (prepend w) := by
  refine ⟨⟨0,by simp⟩,fun y => ⟨by change ¬y.val<0; omega,?_⟩⟩
  simp

theorem prepend_tail (w : Word) (hp : IsPerm w) : Contains w (prepend w) :=
  ⟨w.map (1+·),List.Sublist.cons _ (List.Sublist.refl _),(standard_shift w 1).trans (standard_of_perm hp)⟩

theorem of_firstMinimum {w : Word} (hp : IsPerm w) (hm : firstMinimum w) :
    ∃ u, IsPerm u ∧ w = prepend u := by
  cases w with
  | nil => obtain ⟨x,_⟩ := hm; exact Fin.elim0 x
  | cons a as =>
    obtain ⟨x,hx⟩ := hm
    let z : Fin (a::as).length := ⟨0,by simp⟩
    have ex : x=z := Fin.ext (by change x.val=0; have := (hx z).1; change ¬0<x.val at this; omega)
    subst x
    have mem : 0∈a::as := hp.mem_iff.mpr (by simp)
    obtain ⟨i,hb,hi⟩ := List.getElem_of_mem mem
    have ha : a=0 := by
      have hs := (hx ⟨i,hb⟩).2
      change ¬ (a::as)[i] < a at hs
      rw [hi] at hs
      omega
    subst a
    have perm : as.Perm ((List.range as.length).map (1+·)) := by
      have e : List.range (0::as).length = 0::(List.range as.length).map (1+·) := by
        rw [List.length_cons,List.range_succ_eq_map]
        simp [Nat.add_comm]
      exact (List.perm_cons 0).mp (e ▸ hp)
    let u := as.map (·-1)
    have hu : IsPerm u := by
      have eqf : (fun x : ℕ => 1+x-1) = id := funext (fun x => by change 1+x-1=x; omega)
      have h := perm.map (·-1)
      rw [List.map_map] at h
      change u.Perm ((List.range as.length).map fun x => 1+x-1) at h
      rw [eqf,List.map_id] at h
      simpa [IsPerm,u] using h
    refine ⟨u,hu,?_⟩
    simp only [prepend_eq,List.cons.injEq,true_and,u,List.map_map]
    symm
    calc
      _ = as.map id := by
        apply List.map_congr_left
        intro x hx
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
        simp [Function.comp_def,Nat.add_comm 1]
      _ = _ := List.map_id _

noncomputable def witnesses (A : Class) (n : ℕ) : Finset Word := by
  classical
  exact (level A n).filter firstMinimum

@[simp] theorem mem_witnesses {w : Word} {A n} :
    w ∈ witnesses A n ↔ w ∈ level A n ∧ firstMinimum w := by classical simp [witnesses]

noncomputable def probability (A : Class) (n : ℕ) : ℝ :=
  ((witnesses A n).card : ℝ)/(level A n).card

def SumClosed (A : Class) : Prop := ∀ u ∈ A, ∀ v ∈ A, direct u v ∈ A

/-- Deletion and insertion of the first minimum are inverse on a hereditary
sum-closed class containing the singleton. -/
theorem sumClosed_witnesses {A : Class} (ha : Hereditary A) (hs : SumClosed A)
    (one : [0] ∈ A) (n : ℕ) :
    witnesses A (n+1) = (level A n).image prepend := by
  classical
  ext w
  constructor
  · rintro hw
    obtain ⟨hl,hm⟩ := mem_witnesses.mp hw
    obtain ⟨hp,hn,hwA⟩ := mem_level.mp hl
    obtain ⟨u,hu,rfl⟩ := of_firstMinimum hp hm
    exact mem_image.mpr ⟨u,mem_level.mpr ⟨hu,by simpa using hn,ha _ hwA _ (prepend_tail _ hu)⟩,rfl⟩
  · intro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,hn,hA⟩ := mem_level.mp hu
    exact mem_witnesses.mpr ⟨mem_level.mpr ⟨direct_perm singleton_perm hp,by simp [hn],hs _ one _ hA⟩,prepend_min _⟩

theorem sumClosed_probability {A : Class} (ha : Hereditary A) (hs : SumClosed A)
    (one : [0] ∈ A) (n : ℕ) :
    probability A (n+1) = ((level A n).card : ℝ)/(level A (n+1)).card := by
  rw [probability,sumClosed_witnesses ha hs one,Finset.card_image_of_injective _ prepend_injective]

end PermutationLimit
