module

public import SolvedProblems.BernoulliTypeMulticover
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace BernoulliJointType
open Finset

/-- A binary word is its set of one positions in a fixed finite block. -/
abbrev Word (n : ℕ) := Finset (Fin n)

def typeClass (n ones : ℕ) : Finset (Word n) := (univ : Word n).powersetCard ones

theorem mem_typeClass {n ones} (u : Word n) : u∈typeClass n ones ↔ u.card=ones := by
  simp [typeClass]

theorem card_typeClass (n ones : ℕ) : (typeClass n ones).card=n.choose ones := by
  simp [typeClass,card_powersetCard]

/-- Choose the a positions carrying X=1 in the V=1 column and b more
positions in the V=0 column. -/
def candidates {n} (v : Word n) (a b : ℕ) : Finset (Word n) :=
  ((v.powersetCard a) ×ˢ ((univ \ v : Word n).powersetCard b)).image (fun t => t.1 ∪ t.2)

theorem split_columns {n} (v P Q : Word n) (hp : P⊆v) (hq : Q⊆univ \ v) :
    ((P∪Q)∩v=P) ∧ ((P∪Q)\v=Q) := by
  constructor <;> ext j
  · simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨p|q,h⟩
      · exact p
      · exact ((mem_sdiff.mp (hq q)).2 h).elim
    · exact fun p => ⟨Or.inl p,hp p⟩
  · simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨p|q,h⟩
      · exact (h (hp p)).elim
      · exact q
    · exact fun q => ⟨Or.inr q,(mem_sdiff.mp (hq q)).2⟩

theorem mem_candidates {n} (v u : Word n) (a b : ℕ) :
    u∈candidates v a b ↔ (u∩v).card=a ∧ (u\v).card=b := by
  constructor
  · intro h
    obtain ⟨⟨P,Q⟩,parts,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp parts
    obtain ⟨sp,cp⟩ := mem_powersetCard.mp hp
    obtain ⟨sq,cq⟩ := mem_powersetCard.mp hq
    obtain ⟨s,t⟩ := split_columns v P Q sp sq
    simpa only [s,t] using And.intro cp cq
  · rintro ⟨inside,outside⟩
    apply mem_image.mpr
    refine ⟨(u∩v,u\v),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,inside⟩,
      mem_powersetCard.mpr ⟨?_,outside⟩⟩,?_⟩
    · intro j hj
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
    · ext j;simp only [mem_union,mem_inter,mem_sdiff];tauto

theorem card_candidates {n} (v : Word n) (a b : ℕ) :
    (candidates v a b).card = v.card.choose a * (n-v.card).choose b := by
  unfold candidates
  rw [card_image_of_injOn]
  · simp [card_product,card_powersetCard,card_sdiff_of_subset (subset_univ v)]
  · rintro ⟨P,Q⟩ hp ⟨R,S⟩ hr eq
    obtain ⟨p,q⟩ := mem_product.mp hp
    obtain ⟨r,s⟩ := mem_product.mp hr
    obtain ⟨one,two⟩ := split_columns v P Q (mem_powersetCard.mp p).1 (mem_powersetCard.mp q).1
    obtain ⟨three,four⟩ := split_columns v R S (mem_powersetCard.mp r).1 (mem_powersetCard.mp s).1
    change P∪Q=R∪S at eq
    rw [eq,three] at one
    rw [eq,four] at two
    exact Prod.ext one.symm two.symm

theorem candidates_subset {n} (v : Word n) (a b : ℕ) :
    candidates v a b ⊆ typeClass n (a+b) := by
  intro u hu
  obtain ⟨i,j⟩ := (mem_candidates _ _ _ _).mp hu
  have size := card_sdiff_add_card_inter u v
  rw [i,j] at size
  exact (mem_typeClass _).mpr (by omega)

/-- A single set of exactly L input words works at once for every observed
output word of the prescribed type. Every candidate satisfies the actual
joint 2-by-2 count table, and all the degree and budget estimates are explicit
integers in the block length and counts. -/
theorem binary_type_multicover (n c a b k r t L : ℕ)
    (deg : k+r≤c.choose a * (n-c).choose b)
    (budget : 2*n.choose (a+b)≤t*r) (small : t*(n+k+1)≤L) (large : L≤n.choose (a+b)) :
    ∃ B ⊆ typeClass n (a+b),B.card=L ∧
       ∀ v : Word n,v.card=c → k≤((candidates v a b) ∩ B).card := by
  have bound : (typeClass n c).card ≤ 2^n := by
    calc
      _ ≤ (univ : Word n).powerset.card := card_le_card (fun u h => mem_powerset.mpr (subset_univ u))
      _ = _ := by simp
  obtain ⟨B,sub,size,every⟩ := BernoulliTypeMulticover.multicover_exact
    (typeClass n (a+b)) (typeClass n c) (fun v => candidates v a b)
    (fun v _ => candidates_subset v a b) k r t n L (fun v h => by
      rw [card_candidates,(mem_typeClass v).mp h];exact deg) bound
    (by simpa [card_typeClass] using budget) small (by simpa [card_typeClass] using large)
  exact ⟨B,sub,size,fun v h => every v ((mem_typeClass v).mpr h)⟩
end BernoulliJointType
