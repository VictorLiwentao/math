module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

section

namespace RandomSynchrony

/-- A candidate separates shores 0 and 1; label 2 marks the fault set. -/
abbrev Assignment (V : Type) := V → Fin 3

variable {V : Type} [Fintype V] [DecidableEq V]

def shore (s : Assignment V) (i : Fin 3) := Finset.univ.filter (fun v => s v=i)

def valid (h f : ℕ) (s : Assignment V) :=
  h≤(shore s 0).card ∧ h≤(shore s 1).card ∧ (shore s 2).card=f

def diff (s t : Assignment V) := Finset.univ.filter (fun v => s v≠t v)

def edit (s : Assignment V) (e : Option (V × Fin 3)) : Assignment V :=
  match e with
  | none => s
  | some (x,i) => Function.update s x i

def ball (s : Assignment V) (d : ℕ) := Finset.univ.filter (fun t => (diff s t).card≤d)

theorem ball_size (s : Assignment V) (d : ℕ) :
    (ball s d).card≤(3*Fintype.card V+1)^d := by
  classical
  induction d with
  | zero =>
    have sub : ball s 0⊆{s} := by
      intro t ht
      have z : diff s t=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (Finset.mem_filter.mp ht).2)
      simp only [Finset.mem_singleton]
      funext x
      by_contra ne
      have mem : x∈diff s t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm ne⟩
      simpa [z] using mem
    simpa using Finset.card_le_card sub
  | succ d ih =>
    let P := (ball s d) ×ˢ (Finset.univ : Finset (Option (V×Fin 3)))
    have sub : ball s (d+1) ⊆ P.image (fun p => edit p.1 p.2) := by
      intro t ht
      have bound := (Finset.mem_filter.mp ht).2
      by_cases small : (diff s t).card≤d
      · exact Finset.mem_image.mpr ⟨(t,none),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩,Finset.mem_univ _⟩,rfl⟩
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(diff s t).card by omega)
        let u := Function.update t x (s x)
        have eq : diff s u = (diff s t).erase x := by
          ext y
          by_cases e : y=x
          · subst y; simp [diff,u]
          · simp [diff,u,Function.update_of_ne e,e]
        have card : (diff s u).card≤d := by rw [eq,Finset.card_erase_of_mem hx]; omega
        refine Finset.mem_image.mpr ⟨(u,some (x,t x)),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,card⟩,Finset.mem_univ _⟩,?_⟩
        funext y
        by_cases e : y=x
        · subst y; simp [edit,u]
        · simp [edit,u,Function.update_of_ne e]
    calc
      _ ≤ P.card := (Finset.card_le_card sub).trans Finset.card_image_le
      _ = (ball s d).card*(3*Fintype.card V+1) := by simp [P,Fintype.card_option,Fintype.card_prod,Nat.mul_comm]
      _ ≤ _ := by rw [pow_succ]; gcongr

def flipColor (c : Fin 3) : Fin 3 := if c=0 then 1 else if c=1 then 0 else 2

def flip (s : Assignment V) (v : V) := flipColor (s v)

@[simp] theorem flip_twice (s : Assignment V) : flip (flip s)=s := by
  funext v
  change flipColor (flipColor (s v))=s v
  generalize s v=i
  exact (by decide : ∀ j : Fin 3, flipColor (flipColor j)=j) i

theorem flip_shore (s : Assignment V) (i : Fin 3) :
    shore (flip s) i=shore s (flipColor i) := by
  apply Finset.ext
  intro v
  rw [shore,shore,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  exact (by decide : ∀ a b : Fin 3, flipColor a=b ↔ a=flipColor b) _ _

def rect (A B : Finset V) : Finset (Sym2 V) := (A×ˢB).image (fun p => s(p.1,p.2))

theorem mem_rect {A B : Finset V} {x y : V} :
    s(x,y)∈rect A B ↔ (x∈A ∧ y∈B) ∨ (y∈A ∧ x∈B) := by
  constructor
  · intro mem
    obtain ⟨⟨u,v⟩,p,eq⟩ := Finset.mem_image.mp mem
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp p
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr ⟨a,b⟩,Sym2.eq_swap⟩

theorem rect_card {A B : Finset V} (d : Disjoint A B) : (rect A B).card=A.card*B.card := by
  rw [rect,Finset.card_image_of_injOn,Finset.card_product]
  intro p hp q hq eq
  rcases Sym2.mk_eq_mk_iff.mp eq with a|a
  · exact a
  · exact False.elim (Finset.disjoint_left.mp d (Finset.mem_product.mp hp).1
      (show p.1∈B by rw [a]; exact (Finset.mem_product.mp hq).2))

def cut (s : Assignment V) := rect (shore s 0) (shore s 1)

@[simp] theorem flip_cut (s : Assignment V) : cut (flip s)=cut s := by
  ext e
  induction e using Sym2.ind with | h x y =>
    simp only [cut,flip_shore,show flipColor 0=1 by decide,show flipColor 1=0 by decide,mem_rect]
    tauto

@[simp] theorem mem_shore {s : Assignment V} {v : V} {i : Fin 3} : v∈shore s i ↔ s v=i := by simp [shore]

theorem shore_disjoint (s : Assignment V) {i j : Fin 3} (ne : i≠j) : Disjoint (shore s i) (shore s j) := by
  exact Finset.disjoint_left.mpr fun _ h k => ne ((mem_shore.mp h).symm.trans (mem_shore.mp k))

end RandomSynchrony

end

section

namespace RandomSynchrony

variable {V : Type} [Fintype V] [DecidableEq V]

def entries (s t : Assignment V) :=
  (shore t 0 \ shore s 0).card+(shore t 1 \ shore s 1).card

theorem change_bound {s t : Assignment V} {h f} (a : valid h f s) (b : valid h f t) :
    (diff s t).card≤2*entries s t := by
  let U := (shore t 0 \ shore s 0) ∪ (shore t 1 \ shore s 1)
  have ct : U.card≤entries s t := Finset.card_union_le _ _
  have old : shore s 2 \ shore t 2 ⊆ U := by
    intro x hx
    simp only [Finset.mem_sdiff,mem_shore] at hx
    simp only [U,Finset.mem_union,Finset.mem_sdiff,mem_shore]
    have z := (show ∀ i : Fin 3, i≠2 → i=0 ∨ i=1 by decide) (t x) hx.2
    rw [hx.1]
    rcases z with z|z
    · exact Or.inl ⟨z,by decide⟩
    · exact Or.inr ⟨z,by decide⟩
  have eq : (shore t 2 \ shore s 2).card=(shore s 2 \ shore t 2).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (b.2.2.trans a.2.2.symm)
  have sub : diff s t⊆U∪(shore t 2 \ shore s 2) := by
    intro x hx
    have ne := (Finset.mem_filter.mp hx).2
    simp only [U,Finset.mem_union,Finset.mem_sdiff,mem_shore]
    exact (by decide : ∀ i j : Fin 3, i≠j → ((j=0 ∧ i≠0) ∨ j=1 ∧ i≠1) ∨ j=2 ∧ i≠2) _ _ ne
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have d := Finset.card_le_card old
  omega

theorem big_piece (s : Assignment V) (A : Finset V) {k : ℕ} (sz : 3*k≤A.card) :
    ∃ i, k≤(A∩shore s i).card := by
  by_contra! all
  have sub : A ⊆ (A∩shore s 0) ∪ (A∩shore s 1) ∪ (A∩shore s 2) := by
    intro x hx
    simp only [Finset.mem_union,Finset.mem_inter,mem_shore,hx,true_and]
    exact (by decide : ∀ i : Fin 3, (i=0 ∨ i=1) ∨ i=2) _
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have d := Finset.card_union_le (A∩shore s 0) (A∩shore s 1)
  have := all 0
  have := all 1
  have := all 2
  omega

theorem new_rect {s t : Assignment V} {A B : Finset V} (ta : A⊆shore t 0) (tb : B⊆shore t 1)
    (h : ∀ x∈A, ∀ y∈B, ¬((s x=0 ∧ s y=1) ∨ (s x=1 ∧ s y=0))) :
    rect A B ⊆ cut t \ cut s := by
  intro e he
  obtain ⟨⟨x,y⟩,xy,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a,b⟩ := Finset.mem_product.mp xy
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_rect.mpr (Or.inl ⟨ta a,tb b⟩),?_⟩
  simp only [cut,mem_rect,mem_shore]
  have no := h x a y b
  tauto

theorem oriented_disjoint {t : Assignment V} {A B C D : Finset V} (ta : A⊆shore t 0)
    (td : D⊆shore t 1) (ac : Disjoint A C) : Disjoint (rect A B) (rect C D) := by
  apply Finset.disjoint_left.mpr
  intro e ab cd
  obtain ⟨⟨x,y⟩,xy,rfl⟩ := Finset.mem_image.mp ab
  obtain ⟨a,b⟩ := Finset.mem_product.mp xy
  rcases mem_rect.mp cd with ⟨c,d⟩|⟨c,d⟩
  · exact Finset.disjoint_left.mp ac a c
  · exact Finset.disjoint_left.mp (shore_disjoint t (by decide : (0:Fin 3)≠1)) (ta a) (td d)

theorem aligned_new {s t : Assignment V} {k : ℕ} (a : k≤(shore t 0∩shore s 0).card)
    (b : k≤(shore t 1∩shore s 1).card) : k*entries s t ≤ (cut t \ cut s).card := by
  let A := shore t 0 \ shore s 0
  let B := shore t 1 ∩ shore s 1
  let C := shore t 0 ∩ shore s 0
  let D := shore t 1 \ shore s 1
  have sides := shore_disjoint t (by decide : (0:Fin 3)≠1)
  have a0 : A⊆shore t 0 := Finset.sdiff_subset
  have b1 : B⊆shore t 1 := Finset.inter_subset_left
  have c0 : C⊆shore t 0 := Finset.inter_subset_left
  have d1 : D⊆shore t 1 := Finset.sdiff_subset
  have r₁ : rect A B⊆cut t \ cut s := by
    apply new_rect a0 b1
    intro x hx y hy
    have e : s x≠0 := by simpa [A] using (Finset.mem_sdiff.mp hx).2
    have f : s y=1 := mem_shore.mp (Finset.mem_inter.mp hy).2
    simp [e,f]
  have r₂ : rect C D⊆cut t \ cut s := by
    apply new_rect c0 d1
    intro x hx y hy
    have e : s x=0 := mem_shore.mp (Finset.mem_inter.mp hx).2
    have f : s y≠1 := by simpa [D] using (Finset.mem_sdiff.mp hy).2
    simp [e,f]
  have disj : Disjoint A C := Finset.disjoint_left.mpr (fun x hx hc =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hc).2)
  have count := Finset.card_le_card (Finset.union_subset r₁ r₂)
  rw [Finset.card_union_of_disjoint (oriented_disjoint a0 d1 disj),rect_card (sides.mono a0 b1),
    rect_card (sides.mono c0 d1)] at count
  change k≤C.card at a
  change k≤B.card at b
  change k*(A.card+D.card)≤_
  rw [Nat.mul_add,Nat.mul_comm k A.card]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_right _ a)).trans count

theorem far_new {s t : Assignment V} {i j : Fin 3} {k} (a : k≤(shore t 0∩shore s i).card)
    (b : k≤(shore t 1∩shore s j).card) (off : ¬ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))) :
    k*k≤(cut t \ cut s).card := by
  let A := shore t 0∩shore s i
  let B := shore t 1∩shore s j
  have a0 : A⊆shore t 0 := Finset.inter_subset_left
  have b1 : B⊆shore t 1 := Finset.inter_subset_left
  have sub : rect A B⊆cut t \ cut s := by
    apply new_rect a0 b1
    intro x hx y hy
    rw [mem_shore.mp (Finset.mem_inter.mp hx).2,mem_shore.mp (Finset.mem_inter.mp hy).2]
    exact off
  exact (Nat.mul_le_mul a b).trans ((rect_card ((shore_disjoint t (by decide : (0:Fin 3)≠1)).mono a0 b1)).symm ▸ Finset.card_le_card sub)

theorem alternative {s t : Assignment V} {h f k} (sv : valid h f s) (tv : valid h f t)
    (kh : 3*k≤h) :
    k*k≤(cut t \ cut s).card ∨ ∃ u, (u=t ∨ u=flip t) ∧
      (diff s u).card≤2*entries s u ∧ k*entries s u≤(cut t \ cut s).card := by
  obtain ⟨i,a⟩ := big_piece s _ (kh.trans tv.1)
  obtain ⟨j,b⟩ := big_piece s _ (kh.trans tv.2.1)
  by_cases ok : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
  · right
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t,Or.inl rfl,change_bound sv tv,aligned_new a b⟩
    · have vv : valid h f (flip t) := by
        simpa only [valid,flip_shore,show flipColor 0=1 by decide,show flipColor 1=0 by decide,
          show flipColor 2=2 by decide] using (show h≤(shore t 1).card ∧ h≤(shore t 0).card ∧ _ from ⟨tv.2.1,tv.1,tv.2.2⟩)
      refine ⟨flip t,Or.inr rfl,change_bound sv vv,?_⟩
      rw [← flip_cut t]
      apply aligned_new
      · simpa only [flip_shore,show flipColor 0=1 by decide] using b
      · simpa only [flip_shore,show flipColor 1=0 by decide] using a
  · exact Or.inl (far_new a b ok)

end RandomSynchrony

end

section

namespace RandomSynchrony
open scoped NNReal

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def kernelBound (s t : Assignment V) (k n : ℕ) (q : ℝ≥0) : ℝ≥0 :=
  q^(k*k)+∑ r∈Finset.Icc 1 n,
    ((if t∈ball s (2*r) then 1 else 0)+(if flip t∈ball s (2*r) then 1 else 0))*q^(k*r)

theorem entries_le (s t : Assignment V) : entries s t≤Fintype.card V := by
  have d := (shore_disjoint t (by decide : (0:Fin 3)≠1)).mono
    (Finset.sdiff_subset (t:=shore s 0)) (Finset.sdiff_subset (t:=shore s 1))
  unfold entries
  rw [← Finset.card_union_of_disjoint d]
  exact Finset.card_le_univ _

theorem kernel_dominates {s t : Assignment V} {h f k} (a : valid h f s) (b : valid h f t)
    (kh : 3*k≤h) (ne : t≠s) (alt : flip t≠s) (q : ℝ≥0) (q1 : q≤1) :
    q^(cut t \ cut s).card≤kernelBound s t k (Fintype.card V) q := by
  rcases alternative a b kh with far|⟨u,eu,du,sz⟩
  · exact (pow_le_pow_right_of_le_one' q1 far).trans (le_add_of_nonneg_right zero_le)
  have pos : 0<entries s u := by
    by_contra! bad
    have d : diff s u=∅ := Finset.card_eq_zero.mp (by omega)
    have e : s=u := by
      funext x
      by_contra n
      have mem : x∈diff s u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩
      simpa [d] using mem
    rcases eu with rfl|rfl
    · exact ne e.symm
    · exact alt e.symm
  let r := entries s u
  have hr : r∈Finset.Icc 1 (Fintype.card V) := Finset.mem_Icc.mpr ⟨pos,entries_le s u⟩
  have ballMem : u∈ball s (2*r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,du⟩
  have term : q^(k*r)≤((if t∈ball s (2*r) then 1 else 0)+(if flip t∈ball s (2*r) then 1 else 0))*q^(k*r) := by
    apply le_mul_of_one_le_left' 
    rcases eu with rfl|rfl
    · simp [ballMem]
    · simp [ballMem]
  have single := Finset.single_le_sum (f:=fun j : ℕ =>
    ((if t∈ball s (2*j) then 1 else 0)+(if flip t∈ball s (2*j) then 1 else 0))*(q^(k*j))) (fun _ _ => zero_le) hr
  exact (pow_le_pow_right_of_le_one' q1 sz).trans (term.trans (single.trans (le_add_of_nonneg_left zero_le)))

noncomputable def errorBound (n k : ℕ) (q : ℝ≥0) :=
  3^n*q^(k*k)+2*∑ r∈Finset.Icc 1 n, (((3*n+1 : ℕ):ℝ≥0)^2*q^k)^r

theorem sum_kernel (s : Assignment V) (k : ℕ) (q : ℝ≥0) :
    ∑ t, kernelBound s t k (Fintype.card V) q ≤ errorBound (Fintype.card V) k q := by
  classical
  let n := Fintype.card V
  let e : Assignment V ≃ Assignment V := ⟨flip,flip,flip_twice,flip_twice⟩
  have oneBall (j : ℕ) : ∑ t : Assignment V, (if t∈ball s j then (1:ℝ≥0) else 0) = (ball s j).card := by
    simp
  have twoBall (j : ℕ) :
      (∑ t : Assignment V, ((if t∈ball s j then (1:ℝ≥0) else 0)+(if flip t∈ball s j then 1 else 0)))=2*(ball s j).card := by
    rw [Finset.sum_add_distrib,oneBall]
    have changeVar := Equiv.sum_comp e (fun t => if t∈ball s j then (1:ℝ≥0) else 0)
    change (ball s j).card+ (∑ t : Assignment V, if e t∈ball s j then (1:ℝ≥0) else 0)=_
    rw [changeVar,oneBall,two_mul]
  simp only [kernelBound,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat]
  unfold errorBound
  apply add_le_add (le_refl _)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  rw [← Finset.sum_mul,twoBall,mul_pow,← pow_mul,← pow_mul,mul_assoc]
  apply mul_le_mul_right
  apply mul_le_mul_left
  exact_mod_cast ball_size s (2*r)

end RandomSynchrony

end

section

namespace RandomSynchrony
open scoped NNReal

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

noncomputable def rank (s : Assignment V) : ℕ := (Fintype.equivFin _ s).val

noncomputable def candidates (V : Type) [Fintype V] [DecidableEq V] (h f : ℕ) : Finset (Assignment V) := by
  classical exact Finset.univ.filter (fun s => valid h f s ∧ rank s<rank (flip s))

theorem represented {h f} (hpos : 0<h) {s : Assignment V} (ok : valid h f s) :
    s∈candidates V h f ∨ flip s∈candidates V h f := by
  classical
  have ne : s≠flip s := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hpos.trans_le ok.1)
    intro eq
    have bad := congrFun eq x
    simp [flip,mem_shore.mp hx,flipColor] at bad
  have rn : rank s≠rank (flip s) := fun e => ne ((Fintype.equivFin _).injective (Fin.ext e))
  rcases lt_or_gt_of_ne rn with small|large
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,small⟩)
  · right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,by simpa using large⟩
    simpa only [valid,flip_shore,show flipColor 0=1 by decide,show flipColor 1=0 by decide,
      show flipColor 2=2 by decide] using (show h≤(shore s 1).card ∧ h≤(shore s 0).card ∧ _ from ⟨ok.2.1,ok.1,ok.2.2⟩)

def Proper (U : Finset (Sym2 V)) := ∀ x, s(x,x)∉U

theorem cut_proper (s : Assignment V) : Proper (cut s) := by
  intro x h
  rcases mem_rect.mp h with ⟨a,b⟩|⟨a,b⟩ <;>
    exact Finset.disjoint_left.mp (shore_disjoint s (by decide : (0:Fin 3)≠1)) a b

/-- A finite probability law on network topologies. The product formula on
all sets of off-diagonal edges is precisely independence of missing links. -/
structure Law (V Ω : Type) [Fintype Ω] [DecidableEq V] where
  weight : Ω → ℝ≥0
  total : ∑ w, weight w=1
  absent : Ω → Finset (Sym2 V)
  missing : Sym2 V → ℝ≥0
  independent : ∀ U, Proper U →
    (∑ w, if U⊆absent w then weight w else 0)=∏ e∈U,missing e

variable (m : Law V Ω)

noncomputable def Law.prob (P : Ω → Prop) : ℝ≥0 := by
  classical exact ∑ w,if P w then m.weight w else 0

noncomputable def Law.hits (h f : ℕ) (w : Ω) := (candidates V h f).filter (fun s => cut s⊆m.absent w)

noncomputable def Law.mean (h f : ℕ) : ℝ≥0 := ∑ s∈candidates V h f, ∏ e∈cut s,m.missing e

theorem pair_probability (s t : Assignment V) (q : ℝ≥0)
    (bound : ∀ x y : V, x≠y → m.missing s(x,y)≤q) :
    m.prob (fun w => cut s⊆m.absent w ∧ cut t⊆m.absent w) ≤
      (∏ e∈cut s,m.missing e)*q^(cut t \ cut s).card := by
  classical
  have proper : Proper (cut s ∪ cut t) := fun x => by simp [cut_proper s x,cut_proper t x]
  have pr := m.independent _ proper
  have factor : cut s ∪ cut t=(cut t\cut s)∪cut s := by ext e; simp; tauto
  have eq : m.prob (fun w => cut s⊆m.absent w ∧ cut t⊆m.absent w) =
      (∏ e∈cut s,m.missing e)*(∏ e∈cut t\cut s,m.missing e) := by
    unfold Law.prob
    simp only [Finset.union_subset_iff] at pr
    rw [factor,Finset.prod_union Finset.sdiff_disjoint,mul_comm] at pr
    convert pr using 1
    apply Finset.sum_congr rfl
    intro w _
    by_cases hit : cut s⊆m.absent w ∧ cut t⊆m.absent w <;> simp [hit]
  rw [eq]
  apply mul_le_mul_right
  calc
    _ ≤ ∏ _e∈cut t\cut s,q := by
      apply Finset.prod_le_prod
      intro e he
      induction e using Sym2.ind with | h x y =>
        apply bound
        intro eq
        subst y
        exact cut_proper t x (Finset.mem_sdiff.mp he).1
    _ = _ := Finset.prod_const q

theorem planted_sum {h f k : ℕ} (kh : 3*k≤h) {s : Assignment V} (hs : s∈candidates V h f)
    (q : ℝ≥0) (q1 : q≤1) (bound : ∀ x y : V, x≠y → m.missing s(x,y)≤q) :
    ∑ t∈(candidates V h f).erase s, m.prob (fun w => cut s⊆m.absent w ∧ cut t⊆m.absent w)
      ≤ (∏ e∈cut s,m.missing e)*errorBound (Fintype.card V) k q := by
  classical
  have a := (Finset.mem_filter.mp hs).2
  calc
    _ ≤ ∑ t∈(candidates V h f).erase s, (∏ e∈cut s,m.missing e)*kernelBound s t k (Fintype.card V) q := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
      have b := (Finset.mem_filter.mp mem).2
      have nor : flip t≠s := by
        intro eq
        have p := b.2
        have v := a.2
        rw [←eq,flip_twice] at v
        exact (not_lt_of_ge v.le) p
      exact (pair_probability m s t q bound).trans (mul_le_mul_right (kernel_dominates a.1 b.1 kh ne nor q q1) _)
    _ ≤ (∏ e∈cut s,m.missing e)* ∑ t,kernelBound s t k (Fintype.card V) q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset (f:=fun t : Assignment V => (∏ e∈cut s,m.missing e)*kernelBound s t k (Fintype.card V) q)
        (Finset.subset_univ ((candidates V h f).erase s))
    _ ≤ _ := mul_le_mul_right (sum_kernel s k q) _

end RandomSynchrony

end

section

namespace RandomSynchrony
open scoped NNReal

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] (m : Law V Ω)

theorem planted_decomposition {h f : ℕ} {s : Assignment V} (hs : s∈candidates V h f) :
    (∏ e∈cut s,m.missing e) ≤ m.prob (fun w => m.hits h f w={s})+
    ∑ t∈(candidates V h f).erase s, m.prob (fun w => cut s⊆m.absent w ∧ cut t⊆m.absent w) := by
  classical
  rw [← m.independent _ (cut_proper s)]
  simp only [Law.prob]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hit : cut s⊆m.absent w
  · rw [if_pos hit]
    have mem : s∈m.hits h f w := Finset.mem_filter.mpr ⟨hs,hit⟩
    by_cases solo : m.hits h f w={s}
    · simp [solo]
    · rw [if_neg solo,zero_add]
      have other : ∃ t∈m.hits h f w, t≠s := by
        by_contra! no
        exact solo (Finset.eq_singleton_iff_unique_mem.mpr ⟨mem,no⟩)
      obtain ⟨t,ht,ne⟩ := other
      obtain ⟨cand,cross⟩ := Finset.mem_filter.mp ht
      have term := Finset.single_le_sum (f:=fun t => @ite _ (cut s⊆m.absent w ∧ cut t⊆m.absent w) (Classical.propDecidable _) (m.weight w) 0)
        (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨ne,cand⟩)
      simpa only [if_pos (And.intro hit cross)] using term
  · simp [hit]

theorem sum_singleton (h f : ℕ) :
    ∑ s∈candidates V h f, m.prob (fun w => m.hits h f w={s}) = m.prob (fun w => (m.hits h f w).card=1) := by
  classical
  unfold Law.prob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases one : (m.hits h f w).card=1
  · obtain ⟨s,eq⟩ := Finset.card_eq_one.mp one
    have mem : s∈candidates V h f := (Finset.mem_filter.mp (show s∈m.hits h f w by simp [eq])).1
    simp [one,eq,mem]
  · have ne : ∀ s, m.hits h f w≠{s} := fun s eq => one (by simp [eq])
    simp [one,ne]

theorem finite_relative {h f k : ℕ} (kh : 3*k≤h) (q : ℝ≥0) (q1 : q≤1)
    (bound : ∀ x y : V, x≠y → m.missing s(x,y)≤q) :
    m.mean h f ≤ m.prob (fun w => (m.hits h f w).card=1) + m.mean h f*errorBound (Fintype.card V) k q ∧
    m.prob (fun w => (m.hits h f w).card=1) ≤ m.prob (fun w => (m.hits h f w).Nonempty) ∧
    m.prob (fun w => (m.hits h f w).Nonempty) ≤ m.mean h f := by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [← sum_singleton]
    unfold Law.mean
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s hs => (planted_decomposition m hs).trans
      (add_le_add_right (planted_sum m kh hs q q1 bound) _)
  · unfold Law.prob
    apply Finset.sum_le_sum
    intro w _
    by_cases one : (m.hits h f w).card=1
    · have mem := Finset.card_pos.mp (show 0<(m.hits h f w).card by omega)
      simp [one,mem]
    · simp [one]
  · unfold Law.mean Law.prob
    simp_rw [← m.independent _ (cut_proper _)]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    by_cases nonempty : (m.hits h f w).Nonempty
    · rw [if_pos nonempty]
      obtain ⟨s,hs⟩ := nonempty
      obtain ⟨candidate,hit⟩ := Finset.mem_filter.mp hs
      have term := Finset.single_le_sum (f:=fun s => if cut s⊆m.absent w then m.weight w else 0) (fun _ _ => zero_le) candidate
      simpa only [if_pos hit] using term
    · simp [nonempty]

end RandomSynchrony

end

section

namespace RandomSynchrony

variable {V : Type} [Fintype V] [DecidableEq V]

def step (missing : Finset (Sym2 V)) (F : Finset V) (x y : V) :=
  x∉F ∧ y∉F ∧ s(x,y)∉missing

noncomputable def reached (missing : Finset (Sym2 V)) (F U : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun y => ∃ x∈U,Relation.ReflTransGen (step missing F) x y)

/-- Some h starting parties can reach at most f parties after the f faults are removed. -/
def Fails (missing : Finset (Sym2 V)) (f : ℕ) :=
  ∃ F U : Finset V, F.card=f ∧ Disjoint U F ∧ U.card=Fintype.card V-2*f ∧ (reached missing F U).card≤f

theorem reached_mem {missing : Finset (Sym2 V)} {F U : Finset V} {y : V} :
    y∈reached missing F U ↔ ∃ x∈U,Relation.ReflTransGen (step missing F) x y := by simp [reached]

theorem witness_failure {s : Assignment V} {f : ℕ} {missing : Finset (Sym2 V)}
    (ok : valid (Fintype.card V-2*f) f s) (cutMissing : cut s ⊆ missing) : Fails missing f := by
  classical
  obtain ⟨U,sub,sz⟩ := Finset.exists_subset_card_eq ok.1
  let F := shore s 2
  have outside : Disjoint U F := (shore_disjoint s (by decide : (0:Fin 3)≠2)).mono_left sub
  refine ⟨F,U,ok.2.2,outside,sz,?_⟩
  have stay : reached missing F U⊆shore s 0 := by
    intro y hy
    obtain ⟨x,hx,p⟩ := reached_mem.mp hy
    clear hy
    induction p with
    | refl => exact sub hx
    | tail p last ih =>
      have out := last.2.1
      by_contra ne
      have col := (show ∀ i : Fin 3, i≠2 → i≠0 → i=1 by decide) _ (fun e => out (mem_shore.mpr e)) (fun e => ne (mem_shore.mpr e))
      exact last.2.2 (cutMissing (mem_rect.mpr (Or.inl ⟨ih,mem_shore.mpr col⟩)))
  have d01 := shore_disjoint s (by decide : (0:Fin 3)≠1)
  have d02 := shore_disjoint s (by decide : (0:Fin 3)≠2)
  have d12 := shore_disjoint s (by decide : (1:Fin 3)≠2)
  have total := Finset.card_le_univ ((shore s 0 ∪ shore s 1)∪shore s 2)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02,d12⟩),Finset.card_union_of_disjoint d01] at total
  have := Finset.card_le_card stay
  have := ok.2.1
  have := ok.2.2
  omega

theorem failure_witness {missing : Finset (Sym2 V)} {f} (pos : 2*f<Fintype.card V) (fail : Fails missing f) :
    ∃ s∈candidates V (Fintype.card V-2*f) f, cut s⊆missing := by
  classical
  obtain ⟨F,U,sz,out,seed,bound⟩ := fail
  let A := reached missing F U
  let B := (F∪A)ᶜ
  have start : U⊆A := fun x hx => reached_mem.mpr ⟨x,hx,.refl⟩
  have disj : Disjoint A F := by
    apply Finset.disjoint_left.mpr
    intro y hy sy
    obtain ⟨x,hx,p⟩ := reached_mem.mp hy
    cases p with
    | refl => exact Finset.disjoint_left.mp out hx sy
    | tail _ step => exact step.2.1 sy
  let s : Assignment V := fun v => if v∈F then 2 else if v∈A then 0 else 1
  have s0 : shore s 0=A := by
    ext x
    by_cases a : x∈A
    · simp [mem_shore,s,a,Finset.disjoint_left.mp disj a]
    · by_cases fx : x∈F <;> simp [mem_shore,s,a,fx]
  have s1 : shore s 1=B := by
    ext x
    by_cases a : x∈A <;> by_cases fx : x∈F <;> simp [mem_shore,s,B,a,fx]
  have s2 : shore s 2=F := by
    ext x
    by_cases a : x∈A <;> by_cases fx : x∈F <;> simp [mem_shore,s,a,fx]
  have ok : valid (Fintype.card V-2*f) f s := by
    unfold valid
    rw [s0,s1,s2]
    have bs : B.card=Fintype.card V-(F.card+A.card) := by rw [Finset.card_compl,Finset.card_union_of_disjoint disj.symm]
    have asz := Finset.card_le_card start
    change A.card≤f at bound
    exact ⟨by omega,by omega,sz⟩
  have hcut : cut s⊆missing := by
    intro e he
    obtain ⟨⟨x,y⟩,p,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,b⟩ := Finset.mem_product.mp p
    change x∈shore s 0 at a
    change y∈shore s 1 at b
    rw [s0] at a
    rw [s1] at b
    have bn : y∉F∪A := Finset.mem_compl.mp b
    by_contra ne
    obtain ⟨u,hu,p⟩ := reached_mem.mp a
    have st : step missing F x y := ⟨Finset.disjoint_left.mp disj a,fun f => bn (Finset.mem_union_left _ f),ne⟩
    exact bn (Finset.mem_union_right _ (reached_mem.mpr ⟨u,hu,p.tail st⟩))
  rcases represented (by omega : 0<Fintype.card V-2*f) ok with orig|sw
  · exact ⟨s,orig,hcut⟩
  · exact ⟨flip s,sw,by simpa only [flip_cut] using hcut⟩

theorem failure_iff {missing : Finset (Sym2 V)} {f} (pos : 2*f<Fintype.card V) :
    Fails missing f ↔ ∃ s∈candidates V (Fintype.card V-2*f) f, cut s⊆missing := by
  classical
  constructor
  · exact failure_witness pos
  · rintro ⟨s,hs,ok⟩
    exact witness_failure (Finset.mem_filter.mp hs).2.1 ok

end RandomSynchrony

end

section

namespace RandomSynchrony
open Filter
open scoped NNReal Topology

theorem missing_power {n k C : ℕ} (hn : 2≤n) (hc : 0<C) (nk : n≤C*k)
    {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (large : C*5≤n*(1-q)/Real.log n) :
    q^k≤1/(n:ℝ)^5 := by
  have npos : (0:ℝ)<n := by positivity
  have logpos : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have Cpos : (0:ℝ)<C := by positivity
  have l := (le_div_iff₀ logpos).mp large
  have pre : (5*Real.log n)*(C:ℝ) ≤ (k*(1-q))*C := by
    calc
      _ = C*5*Real.log n := by ring
      _ ≤ n*(1-q) := l
      _ ≤ (C*k)*(1-q) := mul_le_mul_of_nonneg_right (by exact_mod_cast nk) (sub_nonneg.mpr q1)
      _ = _ := by ring
  have bound := (le_of_mul_le_mul_right pre Cpos)
  have expq : q≤Real.exp (-(1-q)) := by linarith [Real.add_one_le_exp (-(1-q))]
  calc
    q^k ≤ (Real.exp (-(1-q)))^k := pow_le_pow_left₀ q0 expq _
    _ = Real.exp (-(k*(1-q))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(5*Real.log n)) := Real.exp_le_exp.mpr (neg_le_neg bound)
    _ = _ := by rw [Real.exp_neg,show (5:ℝ)*Real.log n=Real.log ((n:ℝ)^5) by norm_num [Real.log_pow],Real.exp_log (by positivity)]; simp

theorem real_error (n k : ℕ) (q : ℝ≥0) :
    (errorBound n k q : ℝ) =
      (3:ℝ)^n*(q:ℝ)^(k*k)+2*∑ r∈Finset.Icc 1 n, (((3:ℝ)*n+1)^2*(q:ℝ)^k)^r := by
  simp [errorBound]

theorem envelope {n k C : ℕ} {q : ℝ≥0} (hn : 4≤n) (nk : n≤C*k)
    (small : (q:ℝ)^k≤1/(n:ℝ)^5) (far : (3:ℝ)^C/(n:ℝ)^5≤1/2) :
    (errorBound n k q : ℝ) ≤ (1/2:ℝ)^k+32/(n:ℝ) := by
  have n4 : (4:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have farBase : 3^C*(q:ℝ)^k≤1/2 := by
    calc
      _ ≤ 3^C*(1/(n:ℝ)^5) := by gcongr
      _ = _ := by ring
      _ ≤ _ := far
  have farTerm : (3:ℝ)^n*(q:ℝ)^(k*k) ≤ (1/2:ℝ)^k := by
    calc
      _ ≤ (3:ℝ)^(C*k)*(q:ℝ)^(k*k) := by gcongr <;> norm_num
      _ = ((3:ℝ)^C*(q:ℝ)^k)^k := by rw [mul_pow,← pow_mul,← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) farBase _
  let R := ((3:ℝ)*n+1)^2*(q:ℝ)^k
  have R0 : 0≤R := by dsimp [R]; positivity
  have Rb : R≤16/(n:ℝ)^3 := by
    calc
      _ ≤ (4*(n:ℝ))^2*(1/(n:ℝ)^5) := by dsimp [R]; gcongr <;> linarith
      _ = _ := by field_simp; ring
  have n2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have R1 : R≤1 := Rb.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right n4 (sq_nonneg (n:ℝ)),sq_nonneg ((n:ℝ)-2)]))
  have nearTerm : (∑ r∈Finset.Icc 1 n,R^r)≤n*R := by
    calc
      _ ≤ ∑ _r∈Finset.Icc 1 n,R := Finset.sum_le_sum fun r hr => by
        simpa using pow_le_pow_of_le_one R0 R1 (Finset.mem_Icc.mp hr).1
      _ = _ := by simp [Nat.card_Icc]
  rw [real_error]
  apply add_le_add farTerm
  change 2*(∑ r∈Finset.Icc 1 n,R^r)≤_
  calc
    _ ≤ 2*(n*(16/(n:ℝ)^3)) := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact nearTerm.trans (mul_le_mul_of_nonneg_left Rb np.le)
    _ = 32/(n:ℝ)^2 := by field_simp; ring
    _ ≤ 32/(n:ℝ) := by gcongr; nlinarith [mul_nonneg np.le (show 0≤(n:ℝ)-1 by linarith)]

theorem error_vanishes {k : ℕ → ℕ} {q : ℕ → ℝ≥0} {C : ℕ} (cpos : 0<C)
    (linear : ∀ᶠ n in atTop, n≤C*k n) (q1 : ∀ᶠ n in atTop, q n≤1)
    (dense : Tendsto (fun n : ℕ => n*(1-(q n:ℝ))/Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ => (errorBound n (k n) (q n):ℝ)) atTop (𝓝 0) := by
  have ktop : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [linear,eventually_ge_atTop (C*b)] with n hn h
    by_contra! lt
    exact (not_lt_of_ge (h.trans hn)) (Nat.mul_lt_mul_of_pos_left lt cpos)
  have asym := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp ktop
  have vanish := asym.add (tendsto_const_div_atTop_nhds_zero_nat (32:ℝ))
  apply squeeze_zero' (Eventually.of_forall fun _ => NNReal.coe_nonneg _)
  · obtain ⟨B,hB⟩ := exists_nat_ge (2*(3:ℝ)^C)
    filter_upwards [linear,q1,dense.eventually_ge_atTop ((C:ℝ)*5),eventually_ge_atTop 4,eventually_ge_atTop B] with n nk qq hi hn nb
    have np : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have chain : (n:ℝ)≤(n:ℝ)^5 := by simpa using pow_le_pow_right₀ np (show 1≤5 by decide)
    have Bn : (B:ℝ)≤n := by exact_mod_cast nb
    exact envelope hn nk (missing_power (by omega) cpos nk (NNReal.coe_nonneg _) (by exact_mod_cast qq) hi)
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · simpa using vanish

end RandomSynchrony

end

section

namespace RandomSynchrony
open Filter
open scoped NNReal Topology

noncomputable def failureProb {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] (m : Law V Ω) (f : ℕ) : ℝ :=
  m.prob (fun w => Fails (m.absent w) f)

noncomputable def uniqueProb {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] (m : Law V Ω) (f : ℕ) : ℝ :=
  m.prob (fun w => (m.hits (Fintype.card V-2*f) f w).card=1)

/-- In independent, possibly nonidentically distributed networks the same
vanishing error controls the relative failure estimate and uniqueness of the
separating partition. Failure is stated using actual graph reachability. -/
theorem dense_failure {Ω : ℕ → Type} [∀ n,Fintype (Ω n)]
    (m : ∀ n, Law (Fin n) (Ω n)) (f : ℕ → ℕ) (p : ℕ → ℝ)
    (fraction : ∀ᶠ n in atTop, n≤3*f n ∧ 2*f n<n)
    (linear : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε*n≤(n-2*f n:ℕ))
    (probRange : ∀ n, p n∈Set.Icc 0 1)
    (minimumLink : ∀ n (x y : Fin n), x≠y → ((m n).missing s(x,y):ℝ)≤1-p n)
    (dense : Tendsto (fun n : ℕ => n*p n/Real.log n) atTop atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (1-err n)*((m n).mean (n-2*f n) (f n):ℝ) ≤ uniqueProb (m n) (f n) ∧
      uniqueProb (m n) (f n)≤failureProb (m n) (f n) ∧
      failureProb (m n) (f n)≤((m n).mean (n-2*f n) (f n):ℝ) := by
  classical
  obtain ⟨ε,ep,eh⟩ := linear
  obtain ⟨C,hC⟩ := exists_nat_ge (6/ε)
  have divpos : 0<6/ε := by positivity
  have cp : 0<C := by exact_mod_cast divpos.trans_le hC
  have boundC := (div_le_iff₀ ep).mp hC
  let k (n : ℕ) := (n-2*f n)/3
  let q (n : ℕ) : ℝ≥0 := ⟨1-p n,sub_nonneg.mpr (probRange n).2⟩
  have kl : ∀ᶠ n in atTop,n≤C*k n := by
    filter_upwards [eh,eventually_ge_atTop C] with n l hn
    have nC : (C:ℝ)≤n := by exact_mod_cast hn
    have six : 6≤ε*n := by nlinarith [mul_le_mul_of_nonneg_left nC ep.le]
    have sixH : (6:ℕ)≤n-2*f n := by exact_mod_cast six.trans l
    have h6 : n-2*f n≤6*k n := by dsimp [k]; omega
    have r6 : (n-2*f n:ℕ)≤(6:ℝ)*k n := by exact_mod_cast h6
    have rl : ε*(n:ℝ)≤ε*((C:ℝ)*k n) := by
      calc
        _ ≤ (6:ℝ)*k n := l.trans r6
        _ ≤ (C*ε)*k n := mul_le_mul_of_nonneg_right boundC (by positivity)
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_left rl ep)
  have q1 (n : ℕ) : q n≤1 := by change (1-p n:ℝ)≤1; linarith [(probRange n).1]
  have d : Tendsto (fun n : ℕ => n*(1-(q n:ℝ))/Real.log n) atTop atTop := by
    change Tendsto (fun n : ℕ => n*(1-(1-p n))/Real.log n) atTop atTop
    simpa using dense
  refine ⟨fun n => errorBound n (k n) (q n),error_vanishes cp kl (Eventually.of_forall q1) d,?_⟩
  filter_upwards [fraction] with n fr
  have inner : 3*k n≤n-2*f n := by dsimp [k]; omega
  have triple := finite_relative (m n) (f:=f n) inner (q n) (q1 n) (fun x y ne => minimumLink n x y ne)
  simp only [Fintype.card_fin] at triple
  have reach : (fun w => ((m n).hits (n-2*f n) (f n) w).Nonempty) = (fun w => Fails ((m n).absent w) (f n)) := by
    funext w
    apply propext
    rw [failure_iff (by simpa using fr.2)]
    simp [Law.hits,Finset.filter_nonempty_iff]
  rw [reach] at triple
  unfold uniqueProb failureProb
  simp only [Fintype.card_fin]
  refine ⟨?_,by exact_mod_cast triple.2.1,by exact_mod_cast triple.2.2⟩
  have inequality := NNReal.coe_le_coe.mpr triple.1
  push_cast at inequality
  linarith

/-- Conditional on a failure, the separating partition is unique up to
shore exchange with probability tending to one whenever the mean is positive. -/
theorem conditional_uniqueness {Ω : ℕ → Type} [∀ n,Fintype (Ω n)]
    (m : ∀ n, Law (Fin n) (Ω n)) (f : ℕ → ℕ) (p : ℕ → ℝ)
    (fraction : ∀ᶠ n in atTop, n≤3*f n ∧ 2*f n<n)
    (linear : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε*n≤(n-2*f n:ℕ))
    (probRange : ∀ n, p n∈Set.Icc 0 1)
    (minimumLink : ∀ n (x y : Fin n), x≠y → ((m n).missing s(x,y):ℝ)≤1-p n)
    (dense : Tendsto (fun n : ℕ => n*p n/Real.log n) atTop atTop)
    (positive : ∀ᶠ n in atTop, 0<(m n).mean (n-2*f n) (f n)) :
    Tendsto (fun n => uniqueProb (m n) (f n)/failureProb (m n) (f n)) atTop (𝓝 1) := by
  obtain ⟨err,limit,bounds⟩ := dense_failure m f p fraction linear probRange minimumLink dense
  have lb : Tendsto (fun n => 1-err n) atTop (𝓝 1) := by simpa using tendsto_const_nhds (x:=(1:ℝ)) |>.sub limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lb tendsto_const_nhds
  · filter_upwards [bounds,positive,limit.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n b pos small
    have mu : (0:ℝ)<(m n).mean (n-2*f n) (f n) := by exact_mod_cast pos
    have fp : 0<failureProb (m n) (f n) := ((mul_pos (sub_pos.mpr small) mu).trans_le b.1).trans_le b.2.1
    apply (le_div_iff₀ fp).mpr
    exact (mul_le_mul_of_nonneg_left b.2.2 (by linarith)).trans b.1
  · filter_upwards [bounds,positive,limit.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n b pos small
    have mu : (0:ℝ)<(m n).mean (n-2*f n) (f n) := by exact_mod_cast pos
    have fp : 0<failureProb (m n) (f n) := ((mul_pos (sub_pos.mpr small) mu).trans_le b.1).trans_le b.2.1
    exact (div_le_one fp).mpr b.2.1

end RandomSynchrony

end
