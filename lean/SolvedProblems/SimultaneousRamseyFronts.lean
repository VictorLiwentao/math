module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold

/-! A front on the strictly increasing sequences of natural numbers can be
specified by its stopping length. Its colored members are the prefixes at
these lengths. Stability is exactly the prefix condition: every continuation
of a stopping segment stops there and receives the same color. -/
@[expose] public section
namespace SimultaneousRamseyFronts

abbrev Stream := ℕ ↪o ℕ

def Agree (x y : Stream) (k : ℕ) := ∀ i < k, x i = y i

structure ColoredFront (C : Type) where
  stop : Stream → ℕ
  color : Stream → C
  stable : ∀ x y, Agree x y (stop x) → stop y = stop x ∧ color y = color x

/-- Every finite member of the front supported on H participates, including
members with arbitrary continuations outside H. -/
def Supported {C} (F : ColoredFront C) (H : Set ℕ) (x : Stream) :=
  ∀ i < F.stop x, x i ∈ H

def Homogeneous {C} (F : ColoredFront C) (H : Set ℕ) :=
  ∀ x, Supported F H x → ∀ y, Supported F H y → F.color x = F.color y

private def tail (x : Stream) (k : ℕ) : Stream :=
  OrderEmbedding.ofStrictMono (fun i => x (k + i)) (fun _ _ h => x.strictMono (by omega))

private def splice (x : Stream) (k : ℕ) (y : Stream) (h : x k ≤ y 0) : Stream := by
  let f := fun n => if n < k then x n else y (n-k)
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [f]
    split_ifs with h₁ h₂ h₂
    · exact x.strictMono (by omega)
    · exact (x.strictMono (show n < k by omega)).trans_le
        (h.trans (y.monotone (Nat.zero_le _)))
    · omega
    · apply y.strictMono
      omega
  exact OrderEmbedding.ofStrictMono f hmono

private theorem splice_agree (x : Stream) (k : ℕ) (y : Stream) (h : x k ≤ y 0) :
    Agree x (splice x k y h) k := by
  intro i hi
  simp [splice, hi]

private theorem tail_splice (x : Stream) (k : ℕ) (y : Stream) (h : x k ≤ y 0) :
    tail (splice x k y h) k = y := by
  ext i
  simp [tail, splice]

private noncomputable def vector {n} {C : Fin n → Type}
    (F : ∀ i, ColoredFront (C i)) : ColoredFront (∀ i, C i) where
  stop x := max 1 (Finset.univ.sup fun i => (F i).stop x)
  color x i := (F i).color x
  stable x y h := by
    have hi (i : Fin n) := (F i).stable x y (fun j hj => h j
      (hj.trans_le ((Finset.le_sup (f := fun i => (F i).stop x)
        (Finset.mem_univ i)).trans (le_max_right _ _))))
    exact ⟨by simp only [(show (fun i => (F i).stop y) = fun i => (F i).stop x
        from funext fun i => (hi i).1)], funext fun i => (hi i).2⟩

private noncomputable def compare {C} (F : ColoredFront C) : ColoredFront Bool := by
  classical
  exact {
    stop := fun x => F.stop x + F.stop (tail x (F.stop x))
    color := fun x => decide (F.color x = F.color (tail x (F.stop x)))
    stable := by
      intro x y h
      have hs := F.stable x y (fun i hi => h i (by omega))
      have ht := F.stable (tail x (F.stop x)) (tail y (F.stop y)) (by
        intro j hj
        change x (F.stop x + j) = y (F.stop y + j)
        rw [hs.1]
        exact h _ (by omega))
      simp [hs.1, hs.2, hs.1 ▸ ht.1, hs.1 ▸ ht.2] }

private def Within (H : Set ℕ) (x : Stream) := ∀ i, x i ∈ H

private theorem homogeneous_iff {C} (F : ColoredFront C) (H : Set ℕ) (hH : H.Infinite) :
    Homogeneous F H ↔ ∀ x, Within H x → ∀ y, Within H y → F.color x = F.color y := by
  refine ⟨fun h x hx y hy => h x (fun i _ => hx i) y (fun i _ => hy i), ?_⟩
  intro h x hx y hy
  have extend (v : Stream) (hv : Supported F H v) :
      ∃ w, Within H w ∧ F.color w = F.color v := by
    let z := OrderEmbedding.ofStrictMono _ (Nat.nth_strictMono (p := fun t => t ∈ H) hH)
    let a := tail z (v (F.stop v))
    have ha : v (F.stop v) ≤ a 0 := z.strictMono.le_apply
    let w := splice v (F.stop v) a ha
    refine ⟨w, ?_, (F.stable v w (splice_agree v (F.stop v) a ha)).2⟩
    intro i
    change (if i < F.stop v then v i else a (i - F.stop v)) ∈ H
    split_ifs with hi
    · exact hv i hi
    · exact Nat.nth_mem_of_infinite (p := fun t => t ∈ H) hH _
  obtain ⟨x', hx', hc⟩ := extend x hx
  obtain ⟨y', hy', hd⟩ := extend y hy
  exact hc.symm.trans ((h x' hx' y' hy').trans hd)

private theorem paired {C} (F : ColoredFront C) {H : Set ℕ} (x y : Stream)
    (hx : Within H x) (hy : Within H y) (hlt : x (F.stop x) ≤ y 0) :
    ∃ w, Within H w ∧ ((compare F).color w = true ↔ F.color x = F.color y) := by
  classical
  let w := splice x (F.stop x) y hlt
  have hs := F.stable x w (splice_agree x (F.stop x) y hlt)
  refine ⟨w, ?_, ?_⟩
  · intro i
    change (if i < F.stop x then x i else y (i - F.stop x)) ∈ H
    split_ifs
    · exact hx i
    · exact hy _
  · change (decide (F.color w = F.color (tail w (F.stop w))) = true) ↔ _
    rw [hs.1, hs.2, tail_splice]
    simp

private theorem compare_homogeneous {C} [Finite C] (F : ColoredFront C)
    (H : Set ℕ) (hH : H.Infinite) :
    Homogeneous (compare F) H ↔ Homogeneous F H := by
  classical
  rw [homogeneous_iff _ H hH, homogeneous_iff _ H hH]
  let z := OrderEmbedding.ofStrictMono _ (Nat.nth_strictMono (p := fun t => t ∈ H) hH)
  have inside (a : ℕ) : Within H (tail z a) := fun _ =>
    Nat.nth_mem_of_infinite (p := fun t => t ∈ H) hH _
  constructor
  · intro hom
    let c := fun i => F.color (tail z i)
    obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber c
    have hf : (c ⁻¹' {d}).Infinite := Set.infinite_coe_iff.mp hd
    obtain ⟨i, hi⟩ := hf.nonempty
    let v := tail z i
    obtain ⟨j, hj, hjv⟩ := hf.exists_gt (v (F.stop v))
    have late : v (F.stop v) ≤ tail z j 0 :=
      hjv.le.trans (show j ≤ z j from z.strictMono.le_apply)
    obtain ⟨u, hu, hcolor⟩ := paired F v (tail z j) (inside i) (inside j) late
    have equal : F.color v = F.color (tail z j) :=
      (show c i = d from hi).trans (show c j = d from hj).symm
    have always (w : Stream) (hw : Within H w) : (compare F).color w = true :=
      (hom w hw u hu).trans (hcolor.mpr equal)
    intro x hx y hy
    let m := max (x (F.stop x)) (y (F.stop y))
    have hlate : m ≤ tail z m 0 := z.strictMono.le_apply
    obtain ⟨u₁, hu₁, he₁⟩ := paired F x _ hx (inside m) ((le_max_left ..).trans hlate)
    obtain ⟨u₂, hu₂, he₂⟩ := paired F y _ hy (inside m) ((le_max_right ..).trans hlate)
    exact (he₁.mp (always _ hu₁)).trans (he₂.mp (always _ hu₂)).symm
  · intro hom x hx y hy
    have one (v : Stream) (hv : Within H v) : (compare F).color v = true := by
      change decide (_ = _) = true
      apply decide_eq_true
      exact hom v hv (tail v (F.stop v)) (fun i => hv _)
    exact (one x hx).trans (one y hy).symm

/-- A single binary-colored front has exactly the simultaneously homogeneous
infinite sets of any finite sequence of finite-valued colored fronts. -/
theorem simultaneous_fronts (n : ℕ) (C : Fin n → Type) [∀ i, Finite (C i)]
    (F : ∀ i, ColoredFront (C i)) :
    ∃ G : ColoredFront Bool, ∀ H : Set ℕ, H.Infinite →
      (Homogeneous G H ↔ ∀ i, Homogeneous (F i) H) := by
  classical
  let (i : Fin n) : Fintype (C i) := Fintype.ofFinite (C i)
  refine ⟨compare (vector F), ?_⟩
  intro H hH
  rw [compare_homogeneous _ H hH, homogeneous_iff _ H hH]
  constructor
  · intro h i
    apply (homogeneous_iff _ H hH).2
    intro x hx y hy
    exact congrFun (h x hx y hy) i
  · intro h x hx y hy
    exact funext fun i => (homogeneous_iff _ H hH).1 (h i) x hx y hy


/-- The list of the first k elements of an increasing enumeration. -/
def firstTerms (x : Stream) (k : ℕ) : List ℕ := List.ofFn fun i : Fin k => x i

/-- A front consists of finite increasing sequences, with exactly one initial
segment of each infinite increasing sequence in the family. The uniqueness
condition is equivalent to incomparability of distinct front members. -/
structure ListFront (C : Type) where
  members : Set (List ℕ)
  realized : ∀ s ∈ members, ∃ x k, firstTerms x k = s
  meets : ∀ x, ∃! k, firstTerms x k ∈ members
  paint : ∀ s ∈ members, C

def ListHomogeneous {C} (F : ListFront C) (H : Set ℕ) :=
  ∀ s (hs : s ∈ F.members), (∀ j ∈ s, j ∈ H) →
  ∀ t (ht : t ∈ F.members), (∀ j ∈ t, j ∈ H) → F.paint s hs = F.paint t ht

private theorem prefix_eq {x y : Stream} {k : ℕ} :
    firstTerms x k = firstTerms y k ↔ Agree x y k := by
  rw [firstTerms, firstTerms, List.ofFn_inj]
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun i => h i i.isLt⟩

private theorem prefix_inside (x : Stream) (k : ℕ) (H : Set ℕ) :
    (∀ j ∈ firstTerms x k, j ∈ H) ↔ ∀ i < k, x i ∈ H := by
  constructor
  · intro h i hi
    exact h _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩)
  · intro h j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact h i i.isLt

private noncomputable def rule {C} (F : ListFront C) : ColoredFront C where
  stop x := (F.meets x).choose
  color x := F.paint _ (F.meets x).choose_spec.1
  stable x y h := by
    have he := prefix_eq.mpr h
    have hm : firstTerms y (F.meets x).choose ∈ F.members := by
      rw [← he]
      exact (F.meets x).choose_spec.1
    have hk := ((F.meets y).choose_spec.2 _ hm).symm
    exact ⟨hk, by congr 1; rw [hk, he]⟩

private theorem rule_homogeneous {C} (F : ListFront C) (H : Set ℕ) :
    Homogeneous (rule F) H ↔ ListHomogeneous F H := by
  constructor
  · intro h s hs hsH t ht htH
    obtain ⟨x,k,rfl⟩ := F.realized s hs
    obtain ⟨y,l,rfl⟩ := F.realized t ht
    have hk : k = (rule F).stop x := (F.meets x).choose_spec.2 _ hs
    have hl : l = (rule F).stop y := (F.meets y).choose_spec.2 _ ht
    subst k
    subst l
    exact h x ((prefix_inside ..).mp hsH) y ((prefix_inside ..).mp htH)
  · intro h x hx y hy
    exact h _ (F.meets x).choose_spec.1 ((prefix_inside ..).mpr hx)
      _ (F.meets y).choose_spec.1 ((prefix_inside ..).mpr hy)

private theorem same_prefix {C} (F : ColoredFront C) (x y : Stream) (k : ℕ)
    (h : firstTerms x (F.stop x) = firstTerms y k) : F.stop y = k ∧ F.color y = F.color x := by
  have hk : F.stop x = k := by simpa [firstTerms] using congrArg List.length h
  subst k
  exact F.stable x y (prefix_eq.mp h)

private noncomputable def lists {C} (F : ColoredFront C) : ListFront C where
  members := Set.range fun x => firstTerms x (F.stop x)
  realized := by rintro _ ⟨x,rfl⟩; exact ⟨x,_,rfl⟩
  meets x := ⟨F.stop x, ⟨x,rfl⟩, by
    rintro k ⟨y,hy⟩
    exact (same_prefix F y x k hy).1.symm⟩
  paint := fun _ hs => F.color (Classical.choose hs)

private theorem lists_paint {C} (F : ColoredFront C) (x : Stream) :
    (lists F).paint (firstTerms x (F.stop x)) ⟨x,rfl⟩ = F.color x := by
  let hx : firstTerms x (F.stop x) ∈ (lists F).members := ⟨x,rfl⟩
  exact (same_prefix F (Classical.choose hx) x _ (Classical.choose_spec hx)).2.symm

private theorem lists_homogeneous {C} (F : ColoredFront C) (H : Set ℕ) :
    ListHomogeneous (lists F) H ↔ Homogeneous F H := by
  constructor
  · intro h x hx y hy
    rw [← lists_paint F x, ← lists_paint F y]
    exact h _ _ ((prefix_inside ..).mpr hx) _ _ ((prefix_inside ..).mpr hy)
  · rintro h _ ⟨x,rfl⟩ hx _ ⟨y,rfl⟩ hy
    rw [lists_paint, lists_paint]
    exact h x ((prefix_inside ..).mp hx) y ((prefix_inside ..).mp hy)

/-- The simultaneous-homogeneity theorem for actual families of finite lists.
The same binary coloring works for every infinite subset of the naturals. -/
theorem simultaneous_list_fronts (n : ℕ) (C : Fin n → Type) [∀ i, Finite (C i)]
    (F : ∀ i, ListFront (C i)) :
    ∃ G : ListFront Bool, ∀ H : Set ℕ, H.Infinite →
      (ListHomogeneous G H ↔ ∀ i, ListHomogeneous (F i) H) := by
  obtain ⟨G, hG⟩ := simultaneous_fronts n C (fun i => rule (F i))
  exact ⟨lists G, fun H hH => (lists_homogeneous ..).trans
    ((hG H hH).trans (forall_congr' fun i => rule_homogeneous (F i) H))⟩

end SimultaneousRamseyFronts
