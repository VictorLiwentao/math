module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Preimage

@[expose] public section

namespace ProjectiveIndiscernibles

open Set Function

/-- Infinite Ramsey for a fixed tuple length and a finite palette. Restricting
to increasing tuples gives a single colour on an infinite subset of any
prescribed infinite set of natural numbers. -/
theorem ramseyTuples {C : Type*} [Finite C] (n : ℕ) (color : (Fin n → ℕ) → C)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ c : C, ∀ t : Fin n → ℕ, StrictMono t → (∀ i, t i ∈ T) → color t = c := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨S,Set.Subset.rfl,hS,color Fin.elim0,fun t _ _ => congrArg color (funext fun j => j.elim0)⟩
  | succ n ih =>
    let Host := {s : Set ℕ // s.Infinite}
    let p (s : Host) := s.property.nonempty.choose
    have mem (s : Host) : p s ∈ s.val := s.property.nonempty.choose_spec
    have step (s : Host) : ∃ t : Host, (t.val ⊆ s.val ∧ ∀ z ∈ t.val, p s < z) ∧
        ∃ c : C, ∀ v : Fin n → ℕ, StrictMono v → (∀ i, v i ∈ t.val) → color (Fin.cons (p s) v) = c := by
      have tail := s.property.sdiff (Set.finite_Iic (p s))
      obtain ⟨T,ht,large,c,hc⟩ := ih (fun v => color (Fin.cons (p s) v)) _ tail
      exact ⟨⟨_,large⟩,⟨ht.trans Set.sdiff_subset,fun z hz => lt_of_not_ge (ht hz).2⟩,c,hc⟩
    choose next spec using step
    let set : ℕ → Host := Nat.rec ⟨S,hS⟩ (fun _ s => next s)
    let v (i : ℕ) := p (set i)
    have decrease : Antitone fun i => (set i).val := antitone_nat_of_succ_le fun i => (spec (set i)).1.1
    have strict : StrictMono v := strictMono_nat_of_lt_succ fun i => (spec (set i)).1.2 _ (mem (set (i+1)))
    let col (i : ℕ) := (spec (set i)).2.choose
    obtain ⟨c,large⟩ := Finite.exists_infinite_fiber col
    let idx := {i | col i = c}
    have inf : idx.Infinite := Set.infinite_coe_iff.mp large
    refine ⟨v '' idx, ?_, inf.image strict.injective.injOn,c,?_⟩
    · rintro _ ⟨j,_,rfl⟩
      exact decrease (Nat.zero_le j) (mem (set j))
    · intro t mono inside
      choose pos hpos ep using inside
      let j := pos 0
      have eq (i : Fin n) : t i.succ ∈ (set (j+1)).val := by
        have lt : j < pos i.succ := strict.lt_iff_lt.mp (by rw [show v j = t 0 from ep 0, ep]; exact mono (Fin.succ_pos i))
        rw [← ep i.succ]
        exact decrease (Nat.succ_le_of_lt lt) (mem (set _))
      have hom := (spec (set j)).2.choose_spec (Fin.tail t) (mono.comp (fun _ _ h => Nat.succ_lt_succ h)) eq
      have reassemble : Fin.cons (p (set j)) (Fin.tail t) = t := by rw [show p (set j) = t 0 from ep 0,Fin.cons_self_tail]
      exact ((congrArg color reassemble).symm.trans hom).trans (hpos 0)

end ProjectiveIndiscernibles

namespace ArityHomogeneity

open Set Function

def MonoOn {X C : Type*} (n : ℕ) (c : Finset X → C) (Y : Set X) : Prop :=
  ∀ s : Finset X, (s : Set X) ⊆ Y → s.card = n →
  ∀ t : Finset X, (t : Set X) ⊆ Y → t.card = n → c s = c t

/-- An infinite host contains one finite all-positive test. Only the finite
set is retained; the intermediate enumeration need not belong to a family
of admissible infinite subsets. -/
theorem positive_test {X C : Type*} [Finite C] (n m : ℕ) (c : Finset X → C)
    {Y : Set X} (inf : Y.Infinite) : ∃ t : Finset X, (t : Set X) ⊆ Y ∧ t.card = m ∧
      MonoOn n c t := by
  classical
  let e := (inf.natEmbedding Y).trans (Embedding.subtype Y)
  let col (v : Fin n → ℕ) := c ((Finset.univ.image v).map e)
  obtain ⟨T,_,large,k,hk⟩ := ProjectiveIndiscernibles.ramseyTuples n col univ infinite_univ
  obtain ⟨u,inside,hu⟩ := large.exists_subset_card_eq m
  refine ⟨u.map e,?_,by simpa using hu,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact (inf.natEmbedding Y i).property
  · have constant (s : Finset X) (hs : (s : Set X) ⊆ (u.map e : Finset X)) (sn : s.card = n) :
        c s = k := by
      let v := u.filter (fun i => e i ∈ s)
      have vs : v.map e = s := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (hs hx)
          exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
      have vn : v.card = n := by simpa [← vs] using sn
      have hh := hk (v.orderEmbOfFin vn) (v.orderEmbOfFin vn).strictMono
        (fun i => inside ((Finset.mem_filter.mp ((v.orderIsoOfFin vn i).property)).1))
      simpa [col,Finset.image_orderEmbOfFin_univ,vs] using hh
    exact fun s hs sn t ht tn => (constant s hs sn).trans (constant t ht tn).symm

theorem extend_inside {X : Type*} {Y : Set X} (inf : Y.Infinite) {s : Finset X}
    (hs : (s : Set X) ⊆ Y) {m : ℕ} (hm : s.card ≤ m) :
    ∃ u : Finset X, s ⊆ u ∧ (u : Set X) ⊆ Y ∧ u.card = m := by
  classical
  obtain ⟨t,ht,tn⟩ := inf.exists_subset_card_eq m
  obtain ⟨u,su,ut,n⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left (s₂ := t) (s₁ := s))
    hm (tn ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := t)))
  exact ⟨u,su,fun _ hx => (Finset.mem_union.mp (ut hx)).elim (fun h => hs h) (fun h => ht h),n⟩

/-- Constancy on all local m-sets joins any two n-sets by exchanges.
The proof is a finite induction on the size of their difference. -/
theorem exchange {X C : Type*} {Y : Set X} (inf : Y.Infinite) {n m : ℕ} (lt : n < m)
    (c : Finset X → C)
    (localMono : ∀ u : Finset X, (u : Set X) ⊆ Y → u.card = m → MonoOn n c u) :
    MonoOn n c Y := by
  classical
  intro s hs sn t ht tn
  generalize hd : (s \ t).card = d
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases eq : s = t
    · rw [eq]
    have ns : ¬ s ⊆ t := fun sub => eq (Finset.eq_of_subset_of_card_le sub (by omega))
    have nt : ¬ t ⊆ s := fun sub => eq (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    obtain ⟨x,hx,xt⟩ := Finset.not_subset.mp ns
    obtain ⟨y,hy,ys⟩ := Finset.not_subset.mp nt
    let v := insert y (s.erase x)
    have card : v.card = n := by
      rw [show v = insert y (s.erase x) from rfl, Finset.card_insert_of_notMem
        (fun h => ys (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    have hall : (↑(insert y s) : Set X) ⊆ Y := by simpa using Set.insert_subset (ht hy) hs
    obtain ⟨u,su,hu,um⟩ := extend_inside inf hall (m := m) (by rw [Finset.card_insert_of_notMem ys,sn]; omega)
    have vs : v ⊆ insert y s := Finset.insert_subset_insert _ (Finset.erase_subset ..)
    have sv := localMono u hu um s (fun _ h => su (Finset.mem_insert_of_mem h)) sn v (vs.trans su) card
    have proper : v \ t ⊂ s \ t := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro z hz
        obtain ⟨hz,zt⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact False.elim (zt hy)
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz,zt⟩
      · intro e
        have mem : x ∈ v \ t := e ▸ Finset.mem_sdiff.mpr ⟨hx,xt⟩
        have xy : x ≠ y := fun eq => xt (eq ▸ hy)
        simpa [v,xy] using (Finset.mem_sdiff.mp mem).1
    exact sv.trans (ih _ (hd ▸ Finset.card_lt_card proper) v (fun z hz => hall (vs hz)) card rfl)

/-- The admissible family F of possible infinite witnesses is arbitrary.
The one-bit test makes its lower-arity witness belong to that same family. -/
theorem lower_arity {X C : Type*} [Finite C] {n m : ℕ} (lt : n < m)
    (F : Set (Set X))
    (binary : ∀ f : Finset X → Bool, ∃ Y ∈ F, Y.Infinite ∧ MonoOn m f Y)
    (c : Finset X → C) : ∃ Y ∈ F, Y.Infinite ∧ MonoOn n c Y := by
  classical
  let test (s : Finset X) := decide (MonoOn n c s)
  obtain ⟨Y,hY,inf,mono⟩ := binary test
  obtain ⟨t,ht,tm,pos⟩ := positive_test n m c inf
  refine ⟨Y,hY,inf,exchange inf lt c (fun u hu um => ?_)⟩
  have eq := mono u hu um t ht tm
  exact of_decide_eq_true (eq.trans (decide_eq_true pos))

/-- Full positive two-summand conclusion in the Boolean group of finite
subsets. The witnesses form the star of a single vertex of the pair-homogeneous set. -/
theorem two_summands {X : Type*} [DecidableEq X] {m : ℕ} (hm : 2 ≤ m)
    (binary : ∀ f : Finset X → Bool, ∃ Y : Set X, Y.Infinite ∧ MonoOn m f Y)
    (c : Finset X → Bool) :
    ∃ Z : Set (Finset X), Z.Infinite ∧ ∃ b, (∀ s ∈ Z, c s = b) ∧
      ∀ s ∈ Z, ∀ t ∈ Z, s ≠ t → c (symmDiff s t) = b := by
  classical
  have hpair : ∃ Y : Set X, Y.Infinite ∧ MonoOn 2 c Y := by
    rcases hm.eq_or_lt with rfl | lt
    · exact binary c
    · obtain ⟨Y,_,inf,mono⟩ := lower_arity lt Set.univ
        (fun f => (binary f).imp fun Z h => ⟨Set.mem_univ _,h⟩) c
      exact ⟨Y,inf,mono⟩
  obtain ⟨Y,inf,mono⟩ := hpair
  obtain ⟨a,ha⟩ := inf.nonempty
  let U := Y \ {a}
  have uinf : U.Infinite := inf.sdiff (Set.finite_singleton a)
  obtain ⟨d,hd⟩ := uinf.nonempty
  let star (x : X) : Finset X := {a,x}
  have inY {x : X} (hx : x ∈ U) : (↑(star x) : Set X) ⊆ Y := by simpa [star] using
    (Set.insert_subset ha (Set.singleton_subset_iff.mpr hx.1))
  have ne {x : X} (hx : x ∈ U) : a ≠ x := fun e => hx.2 (e ▸ Set.mem_singleton a)
  have two {x : X} (hx : x ∈ U) : (star x).card = 2 := by simp [star,ne hx]
  have inj : Set.InjOn star U := by
    intro x hx y hy eq
    have mem : x ∈ star y := eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    exact (Finset.mem_insert.mp mem).resolve_left (ne hx).symm |> Finset.mem_singleton.mp
  refine ⟨star '' U,uinf.image inj,c (star d),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact mono _ (inY hx) (two hx) _ (inY hd) (two hd)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ diff
    have xy : x ≠ y := fun e => diff (congrArg _ e)
    have eq : symmDiff (star x) (star y) = {x,y} := by
      ext i
      simp only [star,Finset.mem_symmDiff,Finset.mem_insert,Finset.mem_singleton]
      have := ne hx
      have := ne hy
      grind
    rw [eq]
    apply mono _ _ (by simp [xy]) _ (inY hd) (two hd)
    simpa using Set.insert_subset hx.1 (Set.singleton_subset_iff.mpr hy.1)

end ArityHomogeneity
