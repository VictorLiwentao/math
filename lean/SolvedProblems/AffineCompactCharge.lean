module

public import SolvedProblems.AffineCompactRelabel
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace AffineCompact

theorem marginal_comp {X Y Z : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (g : Y → Z) (v : X → ℤ) (z : Z) :
    marginal (g ∘ f) v z = marginal g (marginal f v) z := by
  classical
  unfold marginal
  calc
    _ = ∑ x, ∑ y, if f x = y then (if g y = z then v x else 0) else 0 := by simp
    _ = ∑ y, ∑ x, if f x = y then (if g y = z then v x else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : g y = z <;> simp [h]

theorem mass_marginal {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (v : X → ℤ) :
    ∑ y, marginal f v y = ∑ x, v x := by
  classical
  simp [marginal, Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset X))]

private theorem change_coords {X Y X' Y' : Type*} [Fintype X] [Fintype X']
    (a : X ≃ X') (b : Y ≃ Y') (f : X → Y) (g : X' → Y')
    (comm : ∀ x, b (f x) = g (a x)) (v : X' → ℤ) (y : Y) :
    marginal f (fun x => v (a x)) y = marginal g v (b y) := by
  classical
  unfold marginal
  rw [← a.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← comm, b.apply_eq_iff_eq]

variable {A : Type u} [LinearOrder A] (P : A → A → Prop)
private abbrev Weights := (S : Finset A) → Word P S → ℤ

private def copies : Setoid (Finset A) where
  r S T := Nonempty (Relabel P S T)
  iseqv := ⟨fun S => ⟨Relabel.refl _ S⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

private noncomputable def representative (S : Finset A) : Finset A :=
  (Quotient.mk (copies P) S).out

private noncomputable def label (S : Finset A) : Relabel P S (representative P S) :=
  Classical.choice (show Nonempty (Relabel P S (representative P S)) from
    (Quotient.mk_out (s := copies P) S).elim fun e => ⟨e.symm⟩)

private theorem copy_card (S : Finset A) : (representative P S).card = S.card := by
  simpa using (Fintype.card_congr (label P S).ord.toEquiv).symm

/-- Choose on one representative of each finite ordered-poset type and
transport along its unique isomorphism. -/
private noncomputable def transport (v : Weights P) : Weights P :=
  fun S w => v (representative P S) ((label P S).move w)

private theorem transport_natural (v : Weights P) {S T : Finset A} (e : Relabel P S T)
    (w : Word P S) : transport P v T (e.move w) = transport P v S w := by
  have eq := congrArg Quotient.out (Quotient.sound (s := copies P) (show Nonempty (Relabel P S T) from ⟨e⟩))
  have aux {C D : Finset A} (eq : C = D) (a : Relabel P S C) (b : Relabel P T D) :
      v D (b.move (e.move w)) = v C (a.move w) := by
    subst D
    rw [Relabel.move_trans, Subsingleton.elim (e.trans b) a]
  exact aux eq (label P S) (label P T)

private def Fits (v : Weights P) (S : Finset A) (a : Word P S → ℤ) : Prop :=
  ∀ i : S, ∀ w : Word P (S.erase i.val),
    marginal (fun x => x.drop i.val) a w = v (S.erase i.val) w

private noncomputable def fill (v : Weights P) (S : Finset A) : Word P S → ℤ := by
  classical
  exact if h : ∃ c, Fits P v S c then h.choose else fun _ => 0

private theorem fill_fits {v : Weights P} {S : Finset A} (h : ∃ c, Fits P v S c) :
    Fits P v S (fill P v S) := by
  classical
  simpa [fill,h] using h.choose_spec

private noncomputable def stage : ℕ → Weights P
  | 0 => fun _ _ => 1
  | n + 1 => transport P (fill P (stage n))

private theorem stage_natural (n : ℕ) {S T : Finset A} (e : Relabel P S T)
    (w : Word P S) : stage P n T (e.move w) = stage P n S w := by
  cases n with
  | zero => rfl
  | succ _ => exact transport_natural P _ e w

private theorem fits_of_smaller (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬P a a) (v old : Weights P) {n : ℕ}
    (ih : ∀ T : Finset A, T.card = n → Fits P old T (v T))
    (S : Finset A) (card : S.card = n+1) : ∃ c, Fits P v S c := by
  classical
  apply lift_relation (P := P) tr ir S
  intro i j r
  by_cases same : i = j
  · subst j
    rfl
  have ji : j.val ≠ i.val := fun e => same (Subtype.ext e.symm)
  let j' : (S.erase i.val : Finset A) := ⟨j.val,Finset.mem_erase.mpr ⟨ji,j.property⟩⟩
  let i' : (S.erase j.val : Finset A) := ⟨i.val,Finset.mem_erase.mpr ⟨Ne.symm ji,i.property⟩⟩
  have hi := ih (S.erase i.val) (by rw [Finset.card_erase_of_mem i.property,card]; rfl)
  have hj := ih (S.erase j.val) (by rw [Finset.card_erase_of_mem j.property,card]; rfl)
  let L := (S.erase i.val).erase j.val
  let R := (S.erase j.val).erase i.val
  change marginal (Word.letters ∘ (fun x : Word P (S.erase i.val) => x.drop j.val)) (v _) r =
    marginal (Word.letters ∘ (fun x : Word P (S.erase j.val) => x.drop i.val)) (v _) r
  have hL : marginal (fun x : Word P (S.erase i.val) => x.drop j.val) (v _) = old L :=
    funext (hi j')
  have hR : marginal (fun x : Word P (S.erase j.val) => x.drop i.val) (v _) = old R :=
    funext (hj i')
  rw [marginal_comp, marginal_comp, hL, hR]
  exact congrArg (fun F : Finset A => marginal Word.letters (old F) r) (show L = R from Finset.erase_right_comm)

private theorem stage_fits (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a)
    (n : ℕ) : ∀ S : Finset A, S.card = n → Fits P (stage P (n-1)) S (stage P n S) := by
  induction n with
  | zero =>
    intro S hc i
    have empty := Finset.card_eq_zero.mp hc
    obtain ⟨a,ha⟩ := i
    exact (Finset.notMem_empty a (empty ▸ ha)).elim
  | succ n ih =>
    intro S card
    let T := representative P S
    let e := label P S
    have tc : T.card = n+1 := (copy_card P S).trans card
    have ht := fill_fits P (fits_of_smaller P tr ir (stage P n) (stage P (n-1)) ih T tc)
    intro i w
    have ident := change_coords e.wordEquiv (e.erase i).wordEquiv
      (fun z : Word P S => z.drop i.val) (fun z : Word P T => z.drop (e.ord i).val)
      (e.move_drop i) (fill P (stage P n) T) w
    exact ident.trans ((ht (e.ord i) ((e.erase i).move w)).trans (stage_natural P n (e.erase i) w))

/-- For any poset with an independent auxiliary linear order there are normalized
integer weights on the linear extensions of all of its finite induced subposets.
They respect every one-point deletion and every isomorphism of finite ordered
posets, whether or not that finite isomorphism extends to a global automorphism. -/
theorem natural_integral_weights (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a) :
    ∃ c : (S : Finset A) → Word P S → ℤ,
      (∀ S, ∑ w, c S w = 1) ∧
      (∀ (S : Finset A) (i : S) w, marginal (fun z => z.drop i.val) (c S) w = c (S.erase i.val) w) ∧
      ∀ {S T : Finset A} (e : Relabel P S T) w, c T (e.move w) = c S w := by
  classical
  let c := fun S => stage P S.card S
  have drop (S : Finset A) (i : S) (w : Word P (S.erase i.val)) :
      marginal (fun z => z.drop i.val) (c S) w = c (S.erase i.val) w := by
    simpa only [c,Finset.card_erase_of_mem i.property] using stage_fits P tr ir S.card S rfl i w
  refine ⟨c, ?_, drop, ?_⟩
  · intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      obtain empty | ne := S.eq_empty_or_nonempty
      · subst S
        let w : Word P ∅ := ⟨[],.nil,fun _ => by simp,.nil⟩
        have only : ∀ v : Word P ∅, v = w := by
          intro v
          apply Word.ext
          exact List.eq_nil_iff_forall_not_mem.mpr (fun x h => Finset.notMem_empty _ ((v.support _).mp h))
        rw [Finset.sum_eq_single w]
        · rfl
        · exact fun v _ hn => (hn (only v)).elim
        · simp
      · obtain ⟨a,ha⟩ := ne
        let i : S := ⟨a,ha⟩
        rw [← mass_marginal (fun v : Word P S => v.drop a) (c S)]
        simpa only [show marginal (fun z => z.drop a) (c S) = c (S.erase a) from funext (drop S i)] using
          ih (S.erase a) (Finset.erase_ssubset ha)
  · intro S T e w
    have eq : T.card = S.card := by simpa using (Fintype.card_congr e.ord.toEquiv).symm
    exact (congrArg (fun n => stage P n T (e.move w)) eq).trans (stage_natural P S.card e w)

end AffineCompact
