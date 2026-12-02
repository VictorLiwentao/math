module

public import SolvedProblems.BernoulliCanonicalCover
public import SolvedProblems.BernoulliBlockAvoidance

@[expose] public section
namespace BernoulliJointType
open Finset BernoulliBlockAvoidance

/-- Data at one stage. The prescribed second-coordinate block is 'observed'.
The two joint counts refer to input ones inside and outside its support. -/
structure Block where
  width : ℕ
  observed : Word width
  insideOnes : ℕ
  outsideOnes : ℕ
  choicesMinusOne : ℕ
  spare : ℕ
  chunk : ℕ
  bookSize : ℕ

def Block.feasible (s : Block) : Prop :=
  s.choicesMinusOne+1+s.spare ≤ s.observed.card.choose s.insideOnes *
    (s.width-s.observed.card).choose s.outsideOnes ∧
  2*s.width.choose (s.insideOnes+s.outsideOnes) ≤ s.chunk*s.spare ∧
  s.chunk*(s.width+(s.choicesMinusOne+1)+1) ≤ s.bookSize ∧
  s.bookSize ≤ s.width.choose (s.insideOnes+s.outsideOnes)

def Block.book (s : Block) := canonicalCover s.width s.observed.card s.insideOnes s.outsideOnes
  (s.choicesMinusOne+1) s.bookSize

theorem Block.choices (s : Block) (feasible : s.feasible) :
    ∃ (B : Finset (Word s.width)) (label : Fin (s.choicesMinusOne+1) → Word s.width),
        s.book=some B ∧ B.card=s.bookSize ∧ Function.Injective label ∧ ∀ j,
          label j∈B ∧ ((label j)∩s.observed).card=s.insideOnes ∧ ((label j)\s.observed).card=s.outsideOnes := by
  obtain ⟨deg,budget,small,large⟩ := feasible
  obtain ⟨B,hB⟩ := canonicalCover_exists _ _ _ _ _ _ _ _ deg budget small large
  obtain ⟨_,size,meets⟩ := canonicalCover_correct hB
  have enough := meets s.observed rfl
  obtain ⟨D,sub,count⟩ := exists_subset_card_eq enough
  let e := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using count :
    Fintype.card D = s.choicesMinusOne+1)).symm
  refine ⟨B,fun i => (e i).val,hB,size,Subtype.val_injective.comp e.injective,fun i => ?_⟩
  have mem := mem_inter.mp (sub (e i).property)
  exact ⟨mem.2,(mem_candidates _ _ _ _).mp mem.1⟩

def assembled {width : ℕ → ℕ} (u : ∀ n, Word (width n)) (n : ℕ) : List Bool :=
  (List.range n).flatMap (fun i => bits (u i))

/-- An infinite prescribed second-coordinate sequence is represented by its
consecutive observed blocks. The chosen input satisfies every joint table,
belongs at each stage to the canonical small codebook, and has the simultaneous
conditional program lower bound for its actual endpoint prefixes. -/
theorem prescribed_type_path (s : ℕ → Block) (ok : ∀ n,(s n).feasible)
    (positive : ∀ n,0<(s n).width) (machine : List Bool → List Bool → Option (List Bool))
    (side : ℕ → List Bool) :
    ∃ (X : ℕ → Bool) (u : ∀ n,Word (s n).width),
      (∀ n,∃ B,(s n).book=some B ∧ B.card=(s n).bookSize ∧ u n∈B ∧
        (u n ∩ (s n).observed).card=(s n).insideOnes ∧ (u n \ (s n).observed).card=(s n).outsideOnes) ∧
      ∀ n, firstBits X (∑ i∈range n,(s i).width) = assembled u n ∧
        ∀ p,machine (side n) p=some (firstBits X (∑ i∈range n,(s i).width)) →
          prefixCount (fun i => (s i).choicesMinusOne) n < 2^(p.length+1)*((n+1)*(n+2)) := by
  classical
  choose B label known size inj hit using fun n => (s n).choices (ok n)
  let words := fun n (j : Fin ((s n).choicesMinusOne+1)) => bits (label n j)
  obtain ⟨X,digits,est⟩ := conditional_prefix_lower_bound words (fun n => (s n).width)
    (fun _ _ => bits_length _) positive (fun n => (bits_injective _).comp (inj n)) machine side
  let u := fun n => label n (digits n)
  have join (n : ℕ) : wordPrefix words digits n = assembled u n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [wordPrefix,assembled,List.range_succ,ih,u,words]
  refine ⟨X,u,(fun n => ⟨B n,known n,size n,hit n (digits n)⟩),fun n => ?_⟩
  exact ⟨(est n).1.trans (join n),(est n).2⟩
end BernoulliJointType
