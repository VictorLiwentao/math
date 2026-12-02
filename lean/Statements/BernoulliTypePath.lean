module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

section
namespace BernoulliTypeMulticover
open Finset

/-- Potential is positive precisely while a right vertex still needs neighbors. -/
def deficit (k c : ℕ) : ℚ := if c<k then 2^(k-c) else 0

theorem deficit_nonneg (k c) : 0≤deficit k c := by unfold deficit;split <;> positivity

theorem deficit_halves (k c) : 2*deficit k (c+1) ≤ deficit k c := by
  unfold deficit
  by_cases hit : c+1<k
  · have old : c<k := by omega
    have e : k-c=(k-(c+1))+1 := by omega
    simp only [hit,old,ite_true,e,pow_succ]
    ring_nf
    rfl
  · simp only [hit,ite_false,mul_zero]
    split <;> positivity

variable {U V : Type} [DecidableEq U]

def need (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (v : V) :=
  deficit k ((rows v) ∩ chosen).card

def potential (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) : ℚ :=
  ∑ v∈right, need rows k chosen v

def score (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) : ℚ :=
  ∑ v∈right, if u∈rows v \ chosen then need rows k chosen v else 0

theorem local_drop (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) (v : V) :
    2*need rows k (insert u chosen) v ≤ 2*need rows k chosen v -
    (if u∈rows v \ chosen then need rows k chosen v else 0) := by
  by_cases h : u∈rows v \ chosen
  · obtain ⟨inRow,new⟩ := mem_sdiff.mp h
    have sets : rows v ∩ insert u chosen = insert u (rows v ∩ chosen) := by
      ext a
      by_cases e : a=u <;> simp [e,inRow]
    have fresh : u∉rows v ∩ chosen := by simp [new]
    simp only [h,ite_true,need,sets,card_insert_of_notMem fresh]
    linarith [deficit_halves k ((rows v)∩chosen).card]
  · have sets : rows v ∩ insert u chosen=rows v ∩ chosen := by
      ext a
      by_cases e : a=u
      · subst a
        simp_all
      · simp [e]
    simp [h,need,sets]

theorem step_drop (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) :
    2*potential right rows k (insert u chosen) ≤ 2*potential right rows k chosen-score right rows k chosen u := by
  simp only [potential,score,mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun v _ => local_drop rows k chosen u v

theorem score_sum (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k : ℕ) (chosen : Finset U) :
    ∑ u∈left,score right rows k chosen u =
    ∑ v∈right,((rows v \ chosen).card:ℚ)*need rows k chosen v := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have sub : rows v \ chosen ⊆ left := fun x h => inside _ hv (mem_sdiff.mp h).1
  rw [←sum_filter]
  have sets : left.filter (fun u => u∈rows v \ chosen) = rows v \ chosen := by ext x;simp only [mem_filter];exact and_iff_right_of_imp (sub (x:=x))
  rw [sets,sum_const,nsmul_eq_mul]

theorem score_bound (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k r : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (chosen : Finset U) : (r:ℚ)*potential right rows k chosen ≤ ∑ u∈left,score right rows k chosen u := by
  rw [score_sum left right rows inside,potential,mul_sum]
  apply sum_le_sum
  intro v hv
  by_cases active : ((rows v) ∩ chosen).card<k
  · have counts := card_sdiff_add_card_inter (rows v) chosen
    have d := degree v hv
    have enough : r≤((rows v) \ chosen).card := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast enough) (deficit_nonneg _ _)
  · simp [need,deficit,active]

/-- A greedy insertion decays the sum of deficits by the same factor at
every stage, even though elements are picked without replacement. -/
theorem choose_steps (left : Finset U) (nonempty : left.Nonempty) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k r : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (radius : r≤left.card) (L : ℕ) :
    ∃ chosen ⊆ left, chosen.card≤L ∧ potential right rows k chosen ≤
      (1-(r:ℚ)/(2*left.card))^L * (right.card:ℚ)*2^k := by
  classical
  have pos : 0<(left.card:ℚ) := by exact_mod_cast card_pos.mpr nonempty
  have R : (r:ℚ)≤left.card := by exact_mod_cast radius
  have factor : 0≤1-(r:ℚ)/(2*left.card) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  induction L with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    by_cases z : k=0
    · subst k;simp [potential,need,deficit]
    · simp [potential,need,deficit,Nat.zero_lt_of_ne_zero z]
  | succ L ih =>
    obtain ⟨s,hs,length,bound⟩ := ih
    obtain ⟨u,hu,great⟩ := left.exists_max_image (score right rows k s) nonempty
    refine ⟨insert u s,insert_subset hu hs,(card_insert_le _ _).trans (Nat.succ_le_succ length),?_⟩
    have scoremax : (r:ℚ)*potential right rows k s ≤ (left.card:ℚ)*score right rows k s u := by
      calc
        _ ≤ _ := score_bound left right rows inside k r degree s
        _ ≤ ∑ _x∈left, score right rows k s u := sum_le_sum (fun x hx => great x hx)
        _ = _ := by simp
    have data := step_drop right rows k s u
    have drop : potential right rows k (insert u s) ≤ (1-(r:ℚ)/(2*left.card))*potential right rows k s := by
      have ss : (r:ℚ)*potential right rows k s / left.card ≤ score right rows k s u :=
        (div_le_iff₀ pos).mpr (by simpa [mul_comm] using scoremax)
      linarith only [data,ss,show (r:ℚ)/(2*left.card)*potential right rows k s =
        ((r:ℚ)*potential right rows k s / left.card)/2 by ring]
    apply drop.trans
    convert mul_le_mul_of_nonneg_left bound factor using 1; ring

theorem decay_by_half (z : ℚ) (lo : 0≤z) (hi : z≤1) (t : ℕ) (enough : 1≤(t:ℚ)*z) :
    (1-z)^t≤1/2 := by
  have pos : 0≤1-z := sub_nonneg.mpr hi
  have tw : (2:ℚ)≤(1+z)^t := (by linarith : 2≤1+(t:ℚ)*z).trans (one_add_mul_le_pow (by linarith) t)
  have product : (1-z)^t*(1+z)^t ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg pos (by linarith)) (by nlinarith [sq_nonneg z])
  linarith only [product,mul_le_mul_of_nonneg_left tw (pow_nonneg pos t)]

/-- With at most 2^m right vertices, r spare neighbors per row beyond the
target k, and t r ≥ 2|left|, a single set of at most t(m+k+1) selected vertices
has at least k different neighbors in every row. -/
theorem multicover (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v⊆left) (k r t m : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (num : right.card≤2^m) (budget : 2*left.card≤t*r) :
    ∃ chosen ⊆ left, chosen.card≤t*(m+k+1) ∧ ∀ v∈right,k≤((rows v) ∩ chosen).card := by
  classical
  rcases right.eq_empty_or_nonempty with rfl|someRight
  · exact ⟨∅,empty_subset _,by simp,by simp⟩
  obtain ⟨v,hv⟩ := someRight
  have rad : r≤left.card := (Nat.le_add_left _ _).trans ((degree v hv).trans (card_le_card (inside v hv)))
  by_cases nonempty : left.Nonempty
  · let z : ℚ := (r:ℚ)/(2*left.card)
    have pos : 0<(left.card:ℚ) := by exact_mod_cast card_pos.mpr nonempty
    have lo : 0≤z := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) pos.le)
    have hi : z≤1 := (div_le_iff₀ (by positivity)).mpr (by
      have : (r:ℚ)≤left.card := by exact_mod_cast rad
      linarith)
    have enough : 1≤(t:ℚ)*z := by
      dsimp [z];rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast budget
    have half := decay_by_half z lo hi t enough
    obtain ⟨B,within,size,pot⟩ := choose_steps left nonempty right rows inside k r degree rad (t*(m+k+1))
    refine ⟨B,within,size,?_⟩
    have bound : potential right rows k B < 1 := by
      change _ ≤ (1-z)^(t*(m+k+1)) * (right.card:ℚ)*2^k at pot
      rw [pow_mul] at pot
      have powbound := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hi) t) half (m+k+1)
      have C : (right.card:ℚ)≤2^m := by exact_mod_cast num
      calc
        _ ≤ _ := pot
        _ ≤ ((1:ℚ)/2)^(m+k+1)*2^m*2^k := by gcongr
        _ < 1 := by rw [one_div, inv_pow, pow_add, pow_add];norm_num;field_simp;ring_nf;norm_num
    intro w hw
    by_contra! tooSmall
    have lower : (1:ℚ) ≤ need rows k B w := by
      simp only [need,deficit,tooSmall,ite_true]
      exact one_le_pow₀ (by norm_num)
    have included : need rows k B w ≤ potential right rows k B :=
      single_le_sum (fun i _ => deficit_nonneg _ _) hw
    linarith
  · have eq : left=∅ := not_nonempty_iff_eq_empty.mp nonempty
    have small := (degree v hv).trans (card_le_card (inside v hv))
    rw [eq,card_empty] at small
    have zero : k=0 := by omega
    exact ⟨∅,empty_subset _,by simp,by simp [zero]⟩

/-- The left set can be padded to any prescribed size between the greedy
budget and the original type-class size. -/
theorem multicover_exact (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v⊆left) (k r t m L : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (num : right.card≤2^m) (budget : 2*left.card≤t*r) (small : t*(m+k+1)≤L) (large : L≤left.card) :
    ∃ chosen ⊆ left, chosen.card=L ∧ ∀ v∈right,k≤((rows v) ∩ chosen).card := by
  obtain ⟨B,sub,count,meets⟩ := multicover left right rows inside k r t m degree num budget
  obtain ⟨C,hBC,hCL,size⟩ := exists_subsuperset_card_eq sub (count.trans small) large
  exact ⟨C,hCL,size,fun v hv => (meets v hv).trans (card_le_card
    (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hBC (mem_inter.mp hx).2⟩))⟩

end BernoulliTypeMulticover

end

section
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

end

section
namespace BernoulliJointType
open Finset

/-- Explicit deterministic enumeration, independent of any choice of ordering
on a quotient presentation of finite sets. -/
def enumerateSubsets {α : Type} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a::xs => let rest := enumerateSubsets xs; rest ++ rest.map (insert a)

theorem enumerateSubsets_complete {α : Type} [DecidableEq α] (xs : List α) (B : Finset α)
    (sub : B⊆xs.toFinset) : B∈enumerateSubsets xs := by
  induction xs generalizing B with
  | nil =>
    have eq : B=∅ := by simpa using sub
    simp [eq,enumerateSubsets]
  | cons a xs ih =>
    rw [enumerateSubsets,List.mem_append]
    by_cases ha : a∈B
    · apply Or.inr
      apply List.mem_map.mpr
      refine ⟨B.erase a,ih _ (fun j hj => ?_),insert_erase ha⟩
      have j' := sub (mem_erase.mp hj).2
      simpa [(mem_erase.mp hj).1] using j'
    · exact Or.inl (ih _ fun j hj => by
        have ne : j≠a := by rintro rfl;exact ha hj
        simpa [ne] using sub hj)

def binaryWords (n : ℕ) := enumerateSubsets (List.finRange n)

theorem mem_binaryWords {n} (v : Word n) : v∈binaryWords n :=
  enumerateSubsets_complete _ v (fun j _ => List.mem_toFinset.mpr (List.mem_finRange j))

def coverTest (n c a b k L : ℕ) (B : Finset (Word n)) :=
  decide (B⊆typeClass n (a+b)) && decide (B.card=L) &&
  (binaryWords n).all (fun v => decide (v.card=c → k≤((candidates v a b) ∩ B).card))

theorem coverTest_iff {n c a b k L} (B : Finset (Word n)) :
    coverTest n c a b k L B=true ↔ B⊆typeClass n (a+b) ∧ B.card=L ∧
      ∀ v : Word n,v.card=c → k≤((candidates v a b) ∩ B).card := by
  simp only [coverTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_binaryWords,forall_const,and_assoc]

/-- For fixed integer counts the codebook is built by exhaustive search. -/
def canonicalCover (n c a b k L : ℕ) : Option (Finset (Word n)) :=
  (enumerateSubsets (binaryWords n)).find? (coverTest n c a b k L)

theorem canonicalCover_correct {n c a b k L} {B : Finset (Word n)}
    (h : canonicalCover n c a b k L=some B) :
    B⊆typeClass n (a+b) ∧ B.card=L ∧ ∀ v : Word n,v.card=c → k≤((candidates v a b) ∩ B).card :=
  (coverTest_iff B).mp (List.find?_some h)

theorem canonicalCover_exists (n c a b k r t L : ℕ) (deg : k+r≤c.choose a*(n-c).choose b)
    (budget : 2*n.choose (a+b)≤t*r) (small : t*(n+k+1)≤L) (large : L≤n.choose (a+b)) :
    ∃ B,canonicalCover n c a b k L=some B := by
  obtain ⟨B,sub,size,meets⟩ := binary_type_multicover n c a b k r t L deg budget small large
  have yes : (canonicalCover n c a b k L).isSome := List.find?_isSome.mpr
    ⟨B,enumerateSubsets_complete _ _ (fun x _ => List.mem_toFinset.mpr (mem_binaryWords x)),
      (coverTest_iff B).mpr ⟨sub,size,meets⟩⟩
  exact Option.isSome_iff_exists.mp yes

def bits {n} (v : Word n) : List Bool := List.ofFn fun j : Fin n => decide (j∈v)

@[simp] theorem bits_length {n} (v : Word n) : (bits v).length=n := by simp [bits]

theorem bits_injective (n : ℕ) : Function.Injective (@bits n) := by
  intro u v eq
  ext j
  have h := List.ofFn_inj.mp eq
  simpa only [decide_eq_decide] using congrFun h j

end BernoulliJointType

end

section
namespace BernoulliBlockAvoidance
open Finset Filter

/-- A block with m+1 admissible choices is indexed by a digit in base m+1. -/
def prefixCount (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => prefixCount b n * (b n+1)

theorem count_pos (b : ℕ → ℕ) (n) : 0<prefixCount b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem count_dvd (b : ℕ → ℕ) {n N : ℕ} (h : n≤N) : prefixCount b n ∣ prefixCount b N := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (dvd_mul_right _ _)

def short (b : ℕ → ℕ) (n : ℕ) := prefixCount b n / ((n+1)*(n+2))

/-- A program that names one prefix rules out one residue class in every
longer prefix space. -/
def extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (n N : ℕ) : Finset ℕ :=
  (range (short b n)).biUnion fun k => (range (prefixCount b N / prefixCount b n)).image
    fun j => decode n k + prefixCount b n*j

theorem card_extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (n N : ℕ) :
    (extensions b decode n N).card ≤ short b n * (prefixCount b N / prefixCount b n) := by
  calc
    _ ≤ ∑ k ∈ range (short b n), ((range (prefixCount b N / prefixCount b n)).image
          (fun j => decode n k + prefixCount b n*j)).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (short b n), (range (prefixCount b N / prefixCount b n)).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem mem_extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) {n N x k : ℕ}
    (h : n≤N) (hx : x<prefixCount b N) (hk : k<short b n) (eq : x%prefixCount b n = decode n k) :
    x∈extensions b decode n N := by
  apply mem_biUnion.mpr
  refine ⟨k,mem_range.mpr hk,mem_image.mpr ⟨x/prefixCount b n,mem_range.mpr ?_,?_⟩⟩
  · apply (Nat.div_lt_iff_lt_mul (count_pos b n)).mpr
    rwa [Nat.div_mul_cancel (count_dvd b h)]
  · rw [←eq,Nat.mod_add_div]

theorem telescope (M : ℕ) :
    ∑ n ∈ range M, (1 : ℚ)/(((n:ℚ)+1)*(n+2)) = 1-1/((M:ℚ)+1) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    have h : (n:ℚ)+1≠0 := by positivity
    have g : (n:ℚ)+2≠0 := by positivity
    rw [show (n:ℚ)+1+1=n+2 by ring]
    field_simp
    ring

theorem avoided_at_length (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (N : ℕ) :
    ∃ x<prefixCount b N, ∀ n≤N,∀ k<short b n,x%prefixCount b n ≠ decode n k := by
  classical
  let bad := (range (N+1)).biUnion (fun n => extensions b decode n N)
  have atN (n : ℕ) (hn : n∈range (N+1)) :
      ((short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) ≤
      (prefixCount b N : ℚ) * (1/(((n:ℚ)+1)*(n+2))) := by
    have pos : 0<((n:ℚ)+1)*((n:ℚ)+2) := by positivity
    have hn' : n≤N := Nat.le_of_lt_succ (mem_range.mp hn)
    have h1 := Nat.div_mul_le_self (prefixCount b n) ((n+1)*(n+2))
    have h2 := Nat.div_mul_cancel (count_dvd b hn')
    have mul : short b n * (prefixCount b N / prefixCount b n) * ((n+1)*(n+2)) ≤ prefixCount b N := by
      calc
        _ = (prefixCount b N / prefixCount b n) * (short b n * ((n+1)*(n+2))) := by ring
        _ ≤ (prefixCount b N / prefixCount b n) * prefixCount b n := Nat.mul_le_mul_left _ h1
        _ = _ := h2
    rw [mul_one_div,le_div_iff₀ pos]
    exact_mod_cast mul
  have hb : (bad.card : ℚ) ≤ (prefixCount b N : ℚ) * (1-1/(((N+1:ℕ):ℚ)+1)) := by
    calc
      _ ≤ ((∑ n ∈ range (N+1), short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) := by
        exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun n _ => card_extensions b decode n N))
      _ = ∑ n ∈ range (N+1), ((short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) := by simp only [Nat.cast_sum]
      _ ≤ _ := (sum_le_sum atN).trans_eq (by rw [←Finset.mul_sum,telescope])
  have strict : bad.card < (range (prefixCount b N)).card := by
    rw [card_range]
    have positive : (0:ℚ)<prefixCount b N := by exact_mod_cast count_pos b N
    have small : (1:ℚ)-1/(((N+1:ℕ):ℚ)+1)<1 := by
      have : (0:ℚ)<1/(((N+1:ℕ):ℚ)+1) := one_div_pos.mpr (by positivity)
      linarith
    have bound : (bad.card : ℚ) < (prefixCount b N : ℚ) := hb.trans_lt (by simpa using mul_lt_mul_of_pos_left small positive)
    exact_mod_cast bound
  obtain ⟨x,hx,hb'⟩ := exists_mem_notMem_of_card_lt_card strict
  refine ⟨x,mem_range.mp hx,fun n hn k hk eq => hb' ?_⟩
  exact mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn),mem_extensions b decode hn (mem_range.mp hx) hk eq⟩

/-- Mixed-radix numbering gives actual, mutually consistent choices on all blocks. -/
def prefixIndex (b : ℕ → ℕ) (digits : ∀ i, Fin (b i + 1)) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixIndex b digits n + prefixCount b n * (digits n).val

/-- For any sequence of conditional decoders, one sequence of block choices
avoids every decoder's first floor(Pₙ / ((n+1)(n+2))) descriptions at every
length. Nothing about the decoder or the block sizes needs to be computable. -/
theorem exists_incompressible_path (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) :
    ∃ digits : ∀ i, Fin (b i + 1), ∀ n,∀ k<short b n,prefixIndex b digits n ≠ decode n k := by
  classical
  choose sample hsample avoid using fun N => avoided_at_length b decode N
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have stable (n : ℕ) : ∃ a : Fin (prefixCount b n),
      ∀ᶠ N in (U : Filter ℕ), sample N % prefixCount b n = a.val :=
    (Ultrafilter.eventually_exists_iff (f := U)).mp (Eventually.of_forall fun N =>
      ⟨⟨_, Nat.mod_lt _ (count_pos b n)⟩, rfl⟩)
  choose r hr using stable
  have consistent (n : ℕ) : (r (n+1)).val % prefixCount b n = (r n).val := by
    obtain ⟨N,lo,hi⟩ := ((hr n).and (hr (n+1))).exists
    rw [←hi,←lo,Nat.mod_mod_of_dvd _ (count_dvd b (Nat.le_succ n))]
  let digits (n : ℕ) : Fin (b n+1) :=
    ⟨(r (n+1)).val / prefixCount b n,(Nat.div_lt_iff_lt_mul (count_pos b n)).mpr
      (by simpa [prefixCount,Nat.mul_comm] using (r (n+1)).isLt)⟩
  have values (n : ℕ) : prefixIndex b digits n = (r n).val := by
    induction n with
    | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (r 0).isLt)).symm
    | succ n ih => rw [prefixIndex,ih,←consistent n];exact Nat.mod_add_div _ _
  refine ⟨digits, fun n k hk => ?_⟩
  have large : ∀ᶠ N in (U : Filter ℕ), n≤N :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨N,e,hN⟩ := ((hr n).and large).exists
  rw [values,←e]
  exact avoid N n hN k hk

def wordPrefix {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (digits : ∀ i, Fin (b i+1)) : ℕ → List Bool
  | 0 => []
  | n+1 => wordPrefix words digits n ++ words n (digits n)

theorem index_of_same_word {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i)
    (distinct : ∀ i,Function.Injective (words i)) (x y : ∀ i, Fin (b i+1)) (n : ℕ)
    (h : wordPrefix words x n = wordPrefix words y n) : prefixIndex b x n=prefixIndex b y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨previous,last⟩ := List.append_inj' h ((fixed n _).trans (fixed n _).symm)
    have e := distinct n last
    simp only [prefixIndex,ih previous,e]

/-- Fix any lists of distinct equal-length binary blocks on each stage, and
any side information (absorbed into the conditional decoder). A single
concatenation escapes all short descriptions of each endpoint prefix. -/
theorem exists_word_path {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i)
    (distinct : ∀ i,Function.Injective (words i)) (decode : ℕ → ℕ → Option (List Bool)) :
    ∃ digits : ∀ i,Fin (b i+1), ∀ n,∀ k<short b n,decode n k ≠ some (wordPrefix words digits n) := by
  classical
  let emits (n k : ℕ) (x : ∀ i,Fin (b i+1)) := decode n k = some (wordPrefix words x n)
  let index (n k : ℕ) := if h : ∃ x,emits n k x then prefixIndex b h.choose n else 0
  obtain ⟨digits,avoid⟩ := exists_incompressible_path b index
  refine ⟨digits,fun n k hk eq => ?_⟩
  have h : ∃ x,emits n k x := ⟨digits,eq⟩
  apply avoid n k hk
  simp only [index,dite_eq_left h]
  exact index_of_same_word words width fixed distinct _ _ _ (Option.some.inj (eq.symm.trans h.choose_spec))

/-- Number binary programs in length classes: there are fewer than 2^(l+1)
indices through length l, including the empty program. -/
def programIndex : List Bool → ℕ
  | [] => 0
  | bit::p => 2*programIndex p + if bit then 2 else 1

theorem programIndex_injective : Function.Injective programIndex := by
  intro p
  induction p with
  | nil => intro q eq;cases q with
           | nil => rfl
           | cons b q => cases b <;> simp [programIndex] at eq
  | cons a p ih =>
    intro q eq
    cases q with
    | nil => cases a <;> simp [programIndex] at eq
    | cons b q =>
      cases a <;> cases b <;> simp only [programIndex,Bool.false_eq_true,ite_false,ite_true] at eq
      all_goals first | exact congrArg _ (ih (by omega)) | omega

theorem programIndex_lt (p : List Bool) : programIndex p+1 < 2^(p.length+1) := by
  induction p with
  | nil => decide
  | cons a p ih =>
    cases a <;> simp only [programIndex,List.length_cons,Bool.false_eq_true,ite_false,ite_true]
    all_goals rw [pow_succ _ (p.length+1)];omega

theorem wordPrefix_le {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool) (digits : ∀ i,Fin (b i+1))
    {n m : ℕ} (h : n≤m) : List.IsPrefix (wordPrefix words digits n) (wordPrefix words digits m) := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans ⟨_,rfl⟩

theorem wordPrefix_length {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool) (digits : ∀ i,Fin (b i+1))
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i) (n : ℕ) :
    (wordPrefix words digits n).length=∑ i∈range n,width i := by
  induction n with
  | zero => simp [wordPrefix]
  | succ n ih => simp [wordPrefix,ih,fixed,sum_range_succ]

def firstBits (x : ℕ → Bool) (n : ℕ) := List.ofFn fun i : Fin n => x i

/-- The quantitative endpoint estimate in the prescribed-Bernoulli
construction, for genuine binary strings and arbitrary conditional machines.
Every program for an endpoint prefix satisfies
Pₙ < 2^(|p|+1)(n+1)(n+2), where Pₙ is the product of the list sizes. -/
theorem conditional_prefix_lower_bound {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i) (positive : ∀ i,0<width i)
    (distinct : ∀ i,Function.Injective (words i)) (machine : List Bool → List Bool → Option (List Bool))
    (side : ℕ → List Bool) :
    ∃ (x : ℕ → Bool) (digits : ∀ i,Fin (b i+1)), ∀ n,
      firstBits x (∑ i∈range n,width i) = wordPrefix words digits n ∧
      ∀ p,machine (side n) p=some (firstBits x (∑ i∈range n,width i)) →
        prefixCount b n < 2^(p.length+1)*((n+1)*(n+2)) := by
  classical
  let dec (n k : ℕ) := if h : ∃ p,programIndex p=k then machine (side n) h.choose else none
  obtain ⟨digits,h⟩ := exists_word_path words width fixed distinct dec
  let W := wordPrefix words digits
  have length_eq := wordPrefix_length words digits width fixed
  have at_least (n : ℕ) : n≤(W n).length := by
    rw [length_eq]
    calc
      n = ∑ _i∈range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => positive i
  let x (i : ℕ) := (W (i+1))[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (at_least _))
  have all (n : ℕ) : firstBits x (∑ i∈range n,width i)=W n := by
    apply List.ext_getElem
    · simp [firstBits,length_eq,W]
    · intro i hi hk
      simp only [firstBits,List.getElem_ofFn]
      let M := max (i+1) n
      have a := (wordPrefix_le words digits (n:=i+1) (m:=M) (le_max_left _ _)).getElem
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (at_least _))
      have b' := (wordPrefix_le words digits (n:=n) (m:=M) (le_max_right _ _)).getElem hk
      exact a.trans b'.symm
  refine ⟨x,digits,fun n => ⟨all n,fun p found => ?_⟩⟩
  by_contra! large
  have small := (Nat.le_div_iff_mul_le (show 0<(n+1)*(n+2) by positivity)).mpr large
  have valid : ∃ q, programIndex q=programIndex p := ⟨p,rfl⟩
  apply h n (programIndex p) ((Nat.lt_of_succ_lt (programIndex_lt p)).trans_le small)
  simpa only [dec,dite_eq_left valid,programIndex_injective valid.choose_spec,all n] using found

end BernoulliBlockAvoidance

end

section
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

end
