module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Minimal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! Independent bounded-VC transversal enumeration, co-bipartite reduction and extremal bound. -/
namespace DominationVC
def Visible {V : Type*} [PartialOrder V] (v w : V) : Prop := ¬v < w ∧ ¬w < v
def incomparability (V : Type*) [PartialOrder V] : SimpleGraph V where
  Adj v w := v ≠ w ∧ Visible v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
noncomputable def closedFamily {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.image fun v => Finset.univ.filter fun w => w = v ∨ G.Adj v w
def twoCliques {a b : ℕ} (P : Fin a → Fin b → Prop) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inr x, .inr y => x ≠ y
    | .inl x, .inr y => P x y
    | .inr y, .inl x => P x y
  symm := ⟨fun x y => by
    cases x <;> cases y
    · exact Ne.symm
    · exact id
    · exact id
    · exact Ne.symm⟩
  loopless := ⟨fun x => by cases x <;> exact fun h => h rfl⟩
def threshold (a b : ℕ) : ℕ := 2 * (2*a + 2*max 1 (Nat.clog 2 (b^2)))
end DominationVC

namespace DominationVC
variable {V : Type*} [PartialOrder V] [Fintype V] [DecidableEq V] {S : Finset V}
omit [Fintype V] in
theorem closed_iff_visible (w v : V) : v = w ∨ (incomparability V).Adj w v ↔ Visible w v := by
  constructor
  · rintro (rfl | h)
    · exact ⟨lt_irrefl _, lt_irrefl _⟩
    · exact h.2
  · intro h
    by_cases he : v = w
    · exact .inl he
    · exact .inr ⟨Ne.symm he, h⟩
theorem realize (hs : (closedFamily (incomparability V)).Shatters S) (P : V → Prop) :
    ∃ w, ∀ v ∈ S, Visible w v ↔ P v := by
  classical
  obtain ⟨N, hN, h⟩ := hs (Finset.filter_subset P S)
  unfold closedFamily at hN
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hN
  refine ⟨w, fun v hv => ?_⟩
  have he := Finset.ext_iff.mp h v
  simpa only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hv,
    closed_iff_visible] using he
theorem no_three_chain (hs : (closedFamily (incomparability V)).Shatters S)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z) : False := by
  obtain ⟨w, hw⟩ := realize hs (fun q => q ≠ y)
  have hvx := (hw x hx).2 hxy.ne
  have hvz := (hw z hz).2 (Ne.symm hyz.ne)
  have hn : ¬Visible w y := fun hv => (hw y hy).1 hv rfl
  by_cases hwy : w < y
  · exact hvz.1 (hwy.trans hyz)
  · exact hn ⟨hwy, fun hyw => hvx.2 (hxy.trans hyw)⟩
theorem large_antichain {I : Type*} [Fintype I] (hs : (closedFamily (incomparability V)).Shatters S)
    (hsize : 2 * Fintype.card I ≤ S.card) :
    ∃ f : I ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j, ¬f i < f j := by
  classical
  let minimal (v : V) := ¬ ∃ w ∈ S, w < v
  have sizes := Finset.card_filter_add_card_filter_not (s := S) minimal
  have side (T : Finset V) (hsub : T ⊆ S) (hc : Fintype.card I ≤ T.card)
      (hanti : ∀ v ∈ T, ∀ w ∈ T, ¬v < w) :
      ∃ f : I ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j, ¬f i < f j := by
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hc
    have hx (i : I) : f i ∈ T := hf ⟨i, rfl⟩
    exact ⟨f, fun i => hsub (hx i), fun i j => hanti _ (hx i) _ (hx j)⟩
  by_cases h : Fintype.card I ≤ (S.filter minimal).card
  · apply side (S.filter minimal) (Finset.filter_subset ..) h
    intro x hx y hy hlt
    exact (Finset.mem_filter.mp hy).2 ⟨x, (Finset.mem_filter.mp hx).1, hlt⟩
  · apply side (S.filter fun v => ¬minimal v) (Finset.filter_subset ..) (by omega)
    intro x hx y hy hlt
    have hnm := (Finset.mem_filter.mp hx).2
    obtain ⟨w, hw, hlt'⟩ := not_not.mp hnm
    exact no_three_chain hs hw (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hlt' hlt
end DominationVC

namespace DominationVC
abbrev Slots (a m : ℕ) := Fin a ⊕ (Fin a ⊕ (Fin m × Bool))
abbrev Index (b : ℕ) := Fin b × Fin b
def trace {a b m : ℕ} (P : Fin a → Fin b → Prop) (code : Index b ↪ (Fin m → Bool))
    (i : Index b) : Slots a m → Prop
  | .inl x => P x i.1
  | .inr (.inl x) => P x i.2
  | .inr (.inr (k,bit)) => bit = code i k
structure WitnessArray (V : Type*) [PartialOrder V] {a b m : ℕ}
    (P : Fin a → Fin b → Prop) (code : Index b ↪ (Fin m → Bool)) where
  A : Slots a m ↪ V
  antichain : ∀ r s, ¬A r < A s
  w : Index b → V
  sees : ∀ i r, Visible (w i) (A r) ↔ trace P code i r
theorem array_exists {V : Type*} [PartialOrder V] [Fintype V] [DecidableEq V]
    {a b m : ℕ} {S : Finset V} (hs : (closedFamily (incomparability V)).Shatters S)
    (hsize : 2 * (2*a + 2*m) ≤ S.card) (P : Fin a → Fin b → Prop)
    (code : Index b ↪ (Fin m → Bool)) : Nonempty (WitnessArray V P code) := by
  classical
  have hc : Fintype.card (Slots a m) = 2*a + 2*m := by simp [Slots]; omega
  obtain ⟨A, ha, anti⟩ := large_antichain (I := Slots a m) hs (hc ▸ hsize)
  have ex (i : Index b) : ∃ w, ∀ r, Visible w (A r) ↔ trace P code i r := by
    obtain ⟨w, hw⟩ := realize hs (fun v => ∃ q, A q = v ∧ trace P code i q)
    refine ⟨w, fun r => (hw _ (ha r)).trans ?_⟩
    constructor
    · rintro ⟨q, he, hq⟩
      exact A.injective he ▸ hq
    · exact fun h => ⟨r, rfl, h⟩
  exact ⟨⟨A, anti, fun i => (ex i).choose, fun i => (ex i).choose_spec⟩⟩
namespace WitnessArray
variable {V : Type*} [PartialOrder V] {a b m : ℕ}
    {P : Fin a → Fin b → Prop} {code : Index b ↪ (Fin m → Bool)} (d : WitnessArray V P code)
theorem distinguishes {i j : Index b} (hn : i ≠ j) :
    ∃ r, Visible (d.w i) (d.A r) ∧ ¬Visible (d.w j) (d.A r) := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, code i k ≠ code j k := by
    by_contra! he
    exact hn (code.injective (funext he))
  refine ⟨.inr (.inr (k, code i k)), (d.sees _ _).2 rfl, ?_⟩
  exact fun h => hk ((d.sees _ _).1 h)
theorem w_injective : Function.Injective d.w := by
  intro i j h
  by_contra hn
  obtain ⟨r, hi, hj⟩ := d.distinguishes hn
  exact hj (h ▸ hi)
theorem outside (hm : 0 < m) (i : Index b) (r : Slots a m) : d.w i ≠ d.A r := by
  intro he
  let k : Fin m := ⟨0, hm⟩
  let s : Slots a m := .inr (.inr (k, !(code i k)))
  have h : Visible (d.w i) (d.A s) := he ▸ ⟨d.antichain r s, d.antichain s r⟩
  have hv : (!(code i k)) = code i k := (d.sees i s).1 h
  cases c : code i k <;> simp [c] at hv
def positive (i : Index b) : Prop := ∃ r, d.w i < d.A r
theorem same_orientation {i j : Index b} (hne : i ≠ j) (hc : d.positive i ↔ d.positive j) :
    ¬d.w i < d.w j := by
  intro hlt
  by_cases hpos : d.positive j
  · obtain ⟨r,hi,hj⟩ := d.distinguishes hne
    obtain ⟨s,hs⟩ := hpos
    have hbefore : d.w j < d.A r := by
      by_contra h
      exact hj ⟨h, fun h' => d.antichain r s (h'.trans hs)⟩
    exact hi.1 (hlt.trans hbefore)
  · obtain ⟨r,hj,hi⟩ := d.distinguishes hne.symm
    have hi' : ¬d.positive i := fun h => hpos (hc.1 h)
    have hafter : d.A r < d.w i := by
      by_contra h
      exact hi ⟨fun h' => hi' ⟨r,h'⟩, h⟩
    exact hj.2 (hafter.trans hlt)
end WitnessArray
end DominationVC

namespace DominationVC.WitnessArray
variable {V : Type*} [PartialOrder V] {a b m : ℕ}
    {P : Fin a → Fin b → Prop} {code : Index b ↪ (Fin m → Bool)} (d : WitnessArray V P code)
theorem assemble (hm : 0 < m) (block : Fin a → Slots a m) (hb : Function.Injective block)
    (pick : Fin b → Index b) (hp : Function.Injective pick)
    (orient : ∀ i j, d.positive (pick i) ↔ d.positive (pick j))
    (data : ∀ x i, trace P code (pick i) (block x) ↔ P x i) :
    Nonempty (twoCliques P ↪g incomparability V) := by
  let left := fun x => d.A (block x)
  let right := fun i => d.w (pick i)
  have hl : Function.Injective left := d.A.injective.comp hb
  have hr : Function.Injective right := d.w_injective.comp hp
  have hsep (x i) : left x ≠ right i := (d.outside hm _ _).symm
  have cross (x i) : (incomparability V).Adj (left x) (right i) ↔ P x i := by
    constructor
    · exact fun h => (data x i).1 ((d.sees _ _).1 ⟨h.2.2,h.2.1⟩)
    · intro h
      have hv := (d.sees _ _).2 ((data x i).2 h)
      exact ⟨hsep x i, hv.2, hv.1⟩
  refine ⟨{ toFun := Sum.elim left right, inj' := hl.sumElim hr hsep, map_rel_iff' := ?_ }⟩
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change (left x ≠ left y ∧ Visible (left x) (left y)) ↔ x ≠ y
      exact ⟨fun h => fun e => h.1 (congrArg _ e),
        fun h => ⟨hl.ne h, d.antichain _ _, d.antichain _ _⟩⟩
    | inr y => exact cross x y
  | inr x =>
    cases y with
    | inl y => exact ((incomparability V).adj_comm _ _).trans (cross y x)
    | inr y =>
      change (right x ≠ right y ∧ Visible (right x) (right y)) ↔ x ≠ y
      exact ⟨fun h => fun e => h.1 (congrArg _ e), fun h => ⟨hr.ne h,
        d.same_orientation (hp.ne h) (orient _ _), d.same_orientation (hp.ne h.symm) (orient _ _)⟩⟩
include d in
theorem induced_copy (hm : 0 < m) : Nonempty (twoCliques P ↪g incomparability V) := by
  classical
  by_cases hrows : ∀ i : Fin b, ∃ j : Fin b, d.positive (i,j)
  · let j (i : Fin b) := (hrows i).choose
    have hpos (i) : d.positive (i,j i) := (hrows i).choose_spec
    apply d.assemble hm Sum.inl Sum.inl_injective (fun i => (i,j i))
    · exact fun _ _ h => congrArg Prod.fst h
    · exact fun i k => ⟨fun _ => hpos k, fun _ => hpos i⟩
    · exact fun _ _ => Iff.rfl
  · push Not at hrows
    obtain ⟨i, hi⟩ := hrows
    apply d.assemble hm (fun x => Sum.inr (Sum.inl x))
      (Sum.inr_injective.comp Sum.inl_injective) (fun j => (i,j))
    · exact fun _ _ h => congrArg Prod.snd h
    · exact fun j k => ⟨fun h => False.elim (hi j h), fun h => False.elim (hi k h)⟩
    · exact fun _ _ => Iff.rfl
end DominationVC.WitnessArray

namespace DominationVC
theorem shattering {V : Type*} [PartialOrder V] [Fintype V] [DecidableEq V]
    {a b : ℕ} (P : Fin a → Fin b → Prop) (S : Finset V)
    (hs : (closedFamily (incomparability V)).Shatters S) (hsize : threshold a b ≤ S.card) :
    Nonempty (twoCliques P ↪g incomparability V) := by
  classical
  let m := max 1 (Nat.clog 2 (b^2))
  have hbits : Fintype.card (Index b) ≤ Fintype.card (Fin m → Bool) := by
    simpa only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_bool,
      ← sq] using (Nat.clog_le_iff_le_pow (b := 2) (by decide)).1 (le_max_right 1 (Nat.clog 2 (b^2)))
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hbits
  obtain ⟨array⟩ := array_exists hs (m := m) hsize P code
  exact array.induced_copy (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
theorem vc_bound {V : Type*} [PartialOrder V] [Fintype V] [DecidableEq V]
    {a b : ℕ} (P : Fin a → Fin b → Prop) (avoids : ¬ Nonempty (twoCliques P ↪g incomparability V)) :
    (closedFamily (incomparability V)).vcDim < threshold a b := by
  classical
  have pos : 0 < threshold a b := by unfold threshold; omega
  apply lt_of_le_of_lt (b := threshold a b - 1) _ (by omega)
  apply Finset.sup_le
  intro s hs
  have hsmall : ¬threshold a b ≤ s.card := fun h => avoids (shattering P s (Finset.mem_shatterer.mp hs) h)
  omega
end DominationVC

namespace DominationVC
def Dominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, v = w ∨ G.Adj v w
def Hits {V : Type*} (edges : Finset (Finset V)) (D : Finset V) : Prop :=
  ∀ E ∈ edges, ∃ w ∈ D, w ∈ E
theorem dominates_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : Finset V) :
    Dominates G D ↔ Hits (closedFamily G) D := by
  classical
  constructor
  · intro h E hE
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨w, hw, hvis⟩ := h v
    exact ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvis.elim (fun he => Or.inl he.symm) Or.inr⟩⟩
  · intro h v
    let E := Finset.univ.filter fun w => w = v ∨ G.Adj v w
    have he : E ∈ closedFamily G := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
    obtain ⟨w, hw, hv⟩ := h E he
    exact ⟨w,hw,(Finset.mem_filter.mp hv).2.elim (fun e => Or.inl e.symm) Or.inr⟩
end DominationVC

namespace DominationVC
namespace Listing
variable {V : Type*} [DecidableEq V]
def hitTest (H : Finset (Finset V)) (A : Finset V) : Bool :=
  decide (∀ e ∈ H, ∃ x ∈ e, x ∈ A)
theorem hitTest_spec (H : Finset (Finset V)) (A : Finset V) :
    hitTest H A = true ↔ Hits H A := by
  simp only [hitTest,decide_eq_true_eq,Hits]
  grind
theorem hits_mono {H : Finset (Finset V)} {A B : Finset V} (h : A ⊆ B) (ha : Hits H A) :
    Hits H B := by
  intro e he
  obtain ⟨x,hx,hxe⟩ := ha e he
  exact ⟨x,h hx,hxe⟩
def prune (H : Finset (Finset V)) : List V → Finset V → Finset V
  | [], A => A
  | x::xs, A => prune H xs (if hitTest H (A.erase x) then A.erase x else A)
theorem prune_subset (H : Finset (Finset V)) (xs : List V) (A : Finset V) : prune H xs A ⊆ A := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    simp only [prune]
    split
    · exact (ih _).trans (Finset.erase_subset ..)
    · exact ih _
theorem prune_hits (H : Finset (Finset V)) (xs : List V) {A : Finset V} (h : Hits H A) :
    Hits H (prune H xs A) := by
  induction xs generalizing A with
  | nil => exact h
  | cons x xs ih =>
    simp only [prune]
    split
    · apply ih; apply (hitTest_spec ..).1; assumption
    · exact ih h
theorem prune_essential (H : Finset (Finset V)) {x : V} (xs : List V) (hx : x ∈ xs)
    (A : Finset V) (hin : x ∈ prune H xs A) : ¬ Hits H ((prune H xs A).erase x) := by
  induction xs generalizing A with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [prune] at hin ⊢
    by_cases h : x = y
    · subst y
      by_cases he : hitTest H (A.erase x) = true
      · rw [if_pos he] at hin
        exact (Finset.notMem_erase x A (prune_subset _ _ _ hin)).elim
      · rw [if_neg he]
        intro hh
        apply he
        exact (hitTest_spec ..).2 (hits_mono (Finset.erase_subset_erase _ (prune_subset ..)) hh)
    · exact ih (List.mem_cons.mp hx |>.resolve_left h) _ hin
theorem prune_minimal (H : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    {A : Finset V} (ha : Hits H A) : Minimal (Hits H) (prune H xs A) := by
  refine ⟨prune_hits _ _ ha,?_⟩
  intro B hB hs x hx
  by_contra hn
  apply prune_essential H xs (full x) A hx
  exact hits_mono (Finset.subset_erase.mpr ⟨hs,hn⟩) hB
theorem private_edge {H : Finset (Finset V)} {Y : Finset V} (hy : Minimal (Hits H) Y)
    {x : V} (hx : x ∈ Y) : ∃ e ∈ H, x ∈ e ∧ ∀ z ∈ e, z ∈ Y → z = x := by
  have hn : ¬ Hits H (Y.erase x) := fun hh => Finset.notMem_erase _ _ (hy.2 hh (Finset.erase_subset ..) hx)
  unfold Hits at hn
  push Not at hn
  obtain ⟨e,he,h⟩ := hn
  obtain ⟨v,hv,hve⟩ := hy.1 e he
  have uniq (w) (hw : w ∈ e) (hy : w ∈ Y) : w = x := by
    by_contra hne
    exact h w (Finset.mem_erase.mpr ⟨hne,hy⟩) hw
  exact ⟨e,he,uniq v hve hv ▸ hve,uniq⟩
end Listing
end DominationVC

namespace DominationVC.Listing
variable {V : Type*} [DecidableEq V]
def supports (A : Finset V) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | d+1 => supports A d ∪ A.biUnion (fun x => (supports A d).image (insert x))
theorem supports_spec {A T : Finset V} {k : ℕ} : T ∈ supports A k ↔ T ⊆ A ∧ T.card ≤ k := by
  induction k generalizing T with
  | zero => simp [supports]; rintro rfl; simp
  | succ k ih =>
    rw [supports,Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact ⟨(ih.1 h).1,(ih.1 h).2.trans (Nat.le_succ _)⟩
      · obtain ⟨x,hx,W,hw,rfl⟩ := by simpa only [Finset.mem_biUnion,Finset.mem_image] using h
        obtain ⟨sub,le⟩ := ih.1 hw
        exact ⟨Finset.insert_subset hx sub,(Finset.card_insert_le ..).trans (by omega)⟩
    · rintro ⟨hs,hc⟩
      by_cases h : T.card ≤ k
      · exact .inl (ih.2 ⟨hs,h⟩)
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<T.card)
        exact .inr (Finset.mem_biUnion.mpr ⟨x,hs hx,Finset.mem_image.mpr
          ⟨T.erase x,ih.2 ⟨(Finset.erase_subset ..).trans hs,by rw [Finset.card_erase_of_mem hx]; omega⟩,
            Finset.insert_erase hx⟩⟩)
theorem supports_card (A : Finset V) (k : ℕ) : (supports A k).card ≤ (A.card+1)^k := by
  induction k with
  | zero => simp [supports]
  | succ k ih =>
    let B := supports A k
    have h : (A.biUnion fun x => B.image (insert x)).card ≤ A.card * B.card := by
      calc
        _ ≤ ∑ x ∈ A, (B.image (insert x)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ A, B.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = _ := by simp
    calc
      _ ≤ B.card + (A.biUnion fun x => B.image (insert x)).card := Finset.card_union_le ..
      _ ≤ (A.card+1) * B.card := by rw [Nat.add_mul]; simpa [Nat.add_comm] using Nat.add_le_add_left h B.card
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih
def consistent (H : Finset (Finset V)) (k : ℕ) (P Y : Finset V) : Bool :=
  decide (∀ s ∈ supports P k, ∃ e ∈ H, s ∩ e = s ∩ Y)
theorem consistent_spec (H : Finset (Finset V)) (k : ℕ) (P Y : Finset V) :
    consistent H k P Y = true ↔ ∀ s ⊆ P, s.card ≤ k → ∃ e ∈ H, s ∩ e = s ∩ Y := by
  simp only [consistent,decide_eq_true_eq,supports_spec,and_imp]
def states (H : Finset (Finset V)) (k : ℕ) : List V → Finset (Finset V)
  | [] => ({∅} : Finset (Finset V)).filter (fun Y => consistent H k ∅ Y = true)
  | x::xs =>
      let B := states H k xs
      (B ∪ B.image (insert x)).filter (fun Y => consistent H k (x::xs).toFinset Y = true)
theorem states_spec (H : Finset (Finset V)) (k : ℕ) (xs : List V) (Y : Finset V) :
    Y ∈ states H k xs ↔ Y ⊆ xs.toFinset ∧ consistent H k xs.toFinset Y = true := by
  induction xs generalizing Y with
  | nil => simp [states]
  | cons x xs ih =>
    rw [states,Finset.mem_filter]
    apply and_congr_left
    intro hy
    rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact (ih _ |>.1 h).1.trans (by simp)
      · obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp h
        exact Finset.insert_subset (by simp) ((ih _ |>.1 hz).1.trans (by simp))
    · intro sub
      let Z := Y ∩ xs.toFinset
      have hz : Z ∈ states H k xs := by
        apply (ih Z).2
        refine ⟨Finset.inter_subset_right,(consistent_spec ..).2 ?_⟩
        intro s hs hc
        obtain ⟨h,hh,he⟩ := (consistent_spec ..).1 hy s (hs.trans (by simp)) hc
        exact ⟨h,hh,by rw [he]; ext v; simp only [Z,Finset.mem_inter]; grind⟩
      by_cases h : x ∈ Y
      · apply Or.inr
        refine Finset.mem_image.mpr ⟨Z,hz,?_⟩
        ext v
        have hv : v ∈ Y → v = x ∨ v ∈ xs.toFinset := by simpa using sub (x:=v)
        simp only [Finset.mem_insert, Z, Finset.mem_inter]
        grind
      · apply Or.inl
        convert hz using 1
        symm
        apply Finset.inter_eq_left.mpr
        intro v hv
        have := sub hv
        simp only [List.toFinset_cons,Finset.mem_insert] at this
        exact this.resolve_left (by grind)
theorem states_card [Fintype V] (H : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d)
    (xs : List V) : (states H (d+1) xs).card ≤ (Fintype.card V + 1)^d := by
  let B := states H (d+1) xs
  have sub : B.shatterer ⊆ supports Finset.univ d := by
    intro S hs
    have sh := Finset.mem_shatterer.1 hs
    apply supports_spec.2 ⟨Finset.subset_univ _,?_⟩
    by_contra! h
    obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (s:=S) h
    have sh' := sh.mono_right hu
    have hU : U ⊆ xs.toFinset := by
      obtain ⟨T,ht,ht'⟩ := sh'.exists_superset
      exact ht'.trans ((states_spec ..).1 ht).1
    have : H.Shatters U := by
      intro D hd'
      obtain ⟨T,ht,hT⟩ := sh' hd'
      obtain ⟨E,he,hE⟩ := (consistent_spec ..).1 ((states_spec ..).1 ht).2 U hU hc.le
      exact ⟨E,he,hE.trans hT⟩
    have := this.card_le_vcDim
    omega
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card sub).trans (by simpa using supports_card (Finset.univ : Finset V) d))
end DominationVC.Listing

namespace DominationVC.Listing
variable {V : Type*} [DecidableEq V] [Fintype V]
abbrev Mark (V : Type*) := V × Option (Finset V)
def marks (G : Finset (Finset V)) : Finset (Mark V) :=
  Finset.univ ×ˢ insert none (G.image some)
def permits (m : Mark V) (x : V) : Prop :=
  m.2.elim (decide (x ≠ m.1)) (fun e => decide (x = m.1 ∨ x ∉ e)) = true
instance permitsDecidable (m : Mark V) (x : V) : Decidable (permits m x) := by
  unfold permits
  infer_instance
def allowed (R : Finset (Mark V)) : Finset V := Finset.univ.filter fun x => ∀ m ∈ R, permits m x
theorem extension_witness (H G : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    {Y S : Finset V} {k : ℕ} (hy : Minimal (Hits G) Y) (hk : S.card ≤ k)
    (bad : ¬ ∃ h ∈ H, S ∩ h = S ∩ Y) :
    ∃ R ∈ supports (marks G) k,
      Minimal (Hits G) (prune G xs (allowed R)) ∧ prune G xs (allowed R) ∉ H := by
  classical
  have priv := fun x (hx : x ∈ Y) => private_edge hy hx
  let mark (x : V) : Mark V := (x, if hx : x ∈ Y then some ((priv x hx).choose) else none)
  let R := S.image mark
  have hm (x : V) : mark x ∈ marks G := by
    apply Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases hx : x ∈ Y
    · simpa [mark,hx] using (priv x hx).choose_spec.1
    · simp [mark,hx]
  have hR : R ∈ supports (marks G) k := by
    apply supports_spec.2
    exact ⟨Finset.image_subset_iff.mpr (fun x _ => hm x),Finset.card_image_le.trans hk⟩
  have sub : Y ⊆ allowed R := by
    intro z hz
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro m hmem
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hmem
    by_cases hx : x ∈ Y
    · simp only [mark,hx,dif_pos,permits,Option.elim_some,decide_eq_true_eq]
      by_cases h : z ∈ (priv x hx).choose
      · exact Or.inl ((priv x hx).choose_spec.2.2 z h hz)
      · exact Or.inr h
    · simpa [mark,hx,permits] using (show z ≠ x by grind)
  let Z := prune G xs (allowed R)
  have zmin : Minimal (Hits G) Z := prune_minimal G xs full (hits_mono sub hy.1)
  have zperm {z : V} (hz : z ∈ Z) {x : V} (hx : x ∈ S) : permits (mark x) z :=
    (Finset.mem_filter.mp (prune_subset G xs (allowed R) hz)).2 (mark x) (Finset.mem_image_of_mem mark hx)
  refine ⟨R,hR,zmin,?_⟩
  intro hZH
  apply bad ⟨Z,hZH,?_⟩
  ext z
  simp only [Finset.mem_inter]
  apply and_congr_right
  intro hz
  by_cases hzy : z ∈ Y
  · obtain ⟨w,hw,hwe⟩ := zmin.1 _ (priv z hzy).choose_spec.1
    have he := zperm hw hz
    simp only [mark,hzy,dif_pos,permits,Option.elim_some,decide_eq_true_eq] at he
    have heq := he.resolve_right (not_not_intro hwe)
    exact iff_of_true (heq ▸ hw) hzy
  · have hn : z ∉ Z := by
      intro hw
      have he := zperm hw hz
      simpa [mark,hzy,permits] using he
    exact iff_of_false hn hzy
def candidates (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : Finset (Finset V) :=
  states H (d+1) xs ∪ (supports (marks G) (d+1)).image (fun R => prune G xs (allowed R))
theorem candidates_card (H G : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    (candidates H G d xs).card ≤ (Fintype.card V + 1)^d +
      (Fintype.card V * (G.card + 1) + 1)^(d+1) := by
  have hcard : (marks G).card ≤ Fintype.card V * (G.card+1) := by
    rw [marks,Finset.card_product,Finset.card_univ]
    apply Nat.mul_le_mul_left
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
  apply (Finset.card_union_le ..).trans (Nat.add_le_add (states_card H hd xs) _)
  exact Finset.card_image_le.trans ((supports_card ..).trans (Nat.pow_le_pow_left (by omega) _))
end DominationVC.Listing

namespace DominationVC.Listing
variable {V : Type*} [DecidableEq V] [Fintype V]
theorem missing_certificate (H G : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    (old : ∀ T ∈ G, Minimal (Hits H) T) {T : Finset V} (ht : Minimal (Hits H) T) (ht' : T ∉ G) :
    ∃ Y, Minimal (Hits G) Y ∧ Y ∉ H := by
  classical
  let A := Finset.univ \ T
  have hA : Hits G A := by
    intro E he
    have hnt : ¬ E ⊆ T := by
      intro hsub
      have hT : T ⊆ E := ht.2 (old E he).1 hsub
      exact ht' (Finset.Subset.antisymm hsub hT ▸ he)
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hnt
    exact ⟨v,by simpa [A] using hn,hv⟩
  let Y := prune G xs A
  refine ⟨Y,prune_minimal G xs full hA,?_⟩
  intro hh
  obtain ⟨v,hv,hv'⟩ := ht.1 Y hh
  have h := prune_subset G xs A hv'
  exact (Finset.mem_sdiff.mp h).2 hv
theorem complement_hits {H G : Finset (Finset V)} (old : ∀ T ∈ G, Hits H T)
    {Y : Finset V} (hy : Minimal (Hits G) Y) (hn : Y ∉ H) : Hits H (Finset.univ \ Y) := by
  classical
  intro e he
  have hne : ¬e ⊆ Y := by
    intro h
    have hit : Hits G e := by
      intro T ht
      obtain ⟨x,hx,hxe⟩ := old T ht e he
      exact ⟨x,hxe,hx⟩
    exact hn ((Finset.Subset.antisymm h (hy.2 hit h)) ▸ he)
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hne
  exact ⟨v,by simpa using hv',hv⟩
def newBatch (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : Finset (Finset V) :=
  ((candidates H G d xs).filter (fun Y => hitTest G Y = true ∧ hitTest H (Finset.univ \ Y) = true)).image
    (fun Y => prune H xs (Finset.univ \ Y))
theorem batch_sound (H G : Finset (Finset V)) (d : ℕ) (xs : List V) (full : ∀ x, x ∈ xs)
    {T} (h : T ∈ newBatch H G d xs) : Minimal (Hits H) T ∧ T ∉ G := by
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_,hyG,hyH⟩ := Finset.mem_filter.mp hy
  refine ⟨prune_minimal H xs full ((hitTest_spec ..).1 hyH),?_⟩
  intro he
  obtain ⟨v,hv,hw⟩ := (hitTest_spec ..).1 hyG _ he
  exact (Finset.mem_sdiff.mp (prune_subset H xs _ hw)).2 hv
theorem batch_complete (H G : Finset (Finset V)) (d : ℕ) (xs : List V) (full : ∀ x, x ∈ xs)
    (old : ∀ T ∈ G, Minimal (Hits H) T) :
    (newBatch H G d xs).Nonempty ↔ ∃ T, Minimal (Hits H) T ∧ T ∉ G := by
  classical
  constructor
  · rintro ⟨T,hT⟩
    exact ⟨T,batch_sound H G d xs full hT⟩
  rintro ⟨T,hT,hn⟩
  obtain ⟨Y,hY,hYH⟩ := missing_certificate H G xs full old hT hn
  have mem (Z) (hc : Z ∈ candidates H G d xs) (hZ : Minimal (Hits G) Z) (hz : Z ∉ H) :
      (newBatch H G d xs).Nonempty := by
    refine ⟨_,Finset.mem_image.mpr ⟨Z,Finset.mem_filter.mpr ⟨hc,(hitTest_spec ..).2 hZ.1,?_⟩,rfl⟩⟩
    exact (hitTest_spec ..).2 (complement_hits (fun e he => (old e he).1) hZ hz)
  by_cases hgood : consistent H (d+1) xs.toFinset Y = true
  · apply mem Y _ hY hYH
    exact Finset.mem_union_left _ ((states_spec ..).2 ⟨fun x _ => List.mem_toFinset.mpr (full x),hgood⟩)
  · rw [consistent_spec] at hgood
    push Not at hgood
    obtain ⟨S,_,hk,hbad⟩ := hgood
    obtain ⟨R,hr,hmin,hn'⟩ := extension_witness H G xs full hY hk (by simpa using hbad)
    exact mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)) hmin hn'
def neighborhoods (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image fun v => Finset.univ.filter fun w => w = v ∨ G.Adj v w
theorem neighborhoods_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    neighborhoods G = closedFamily G := by
  classical
  unfold neighborhoods closedFamily
  congr 1
  funext v
  ext x
  simp
def graphBatch (G : SimpleGraph V) [DecidableRel G.Adj] (old : Finset (Finset V))
    (d : ℕ) (xs : List V) : Finset (Finset V) := newBatch (neighborhoods G) old d xs
theorem enumeration {a b : ℕ} (P : Fin a → Fin b → Prop) [PartialOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rep : G = incomparability V)
    (avoids : ¬ Nonempty (twoCliques P ↪g G)) (old : Finset (Finset V))
    (valid : ∀ D ∈ old, Minimal (Dominates G) D) (xs : List V) (full : ∀ x, x ∈ xs) :
    let d := threshold a b - 1
    let H := neighborhoods G
    let n := Fintype.card V
    (∀ D ∈ graphBatch G old d xs, Minimal (Dominates G) D ∧ D ∉ old) ∧
    ((graphBatch G old d xs).Nonempty ↔ ∃ D, Minimal (Dominates G) D ∧ D ∉ old) ∧
    (∀ part : List V, (states H (d+1) part).card ≤ (n+1)^d) ∧
    (candidates H old d xs).card ≤ (n+1)^d + (n*(old.card+1)+1)^(d+1) := by
  let d := threshold a b - 1
  let H := neighborhoods G
  have hf : Dominates G = Hits H := by
    funext T
    exact propext (by rw [show H = closedFamily G from neighborhoods_eq G]; exact dominates_iff G T)
  have hd : H.vcDim ≤ d := by
    rw [show H = closedFamily G from neighborhoods_eq G,rep]
    rw [rep] at avoids
    have h := vc_bound P avoids
    dsimp [d]; omega
  change (∀ D ∈ newBatch H old d xs, _) ∧ ((newBatch H old d xs).Nonempty ↔ _) ∧ _ ∧ _
  rw [hf] at valid ⊢
  exact ⟨fun _ h => batch_sound H old d xs full h,batch_complete H old d xs full valid,
    states_card H hd,candidates_card H old hd xs⟩
end DominationVC.Listing

namespace DominationVC.Listing
variable {V : Type*} [DecidableEq V] [Fintype V]
def traceTests (H : Finset (Finset V)) (k : ℕ) (xs : List V) : ℕ :=
  xs.rec 1 fun x ys previous =>
    let B := states H k ys
    previous + (B ∪ B.image (insert x)).card
theorem traceTests_le (H : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    traceTests H (d+1) xs ≤ 1 + xs.length * (2 * (Fintype.card V + 1)^d) := by
  induction xs with
  | nil => simp [traceTests]
  | cons x xs ih =>
    let B := states H (d+1) xs
    have hb : B.card ≤ (Fintype.card V+1)^d := states_card H hd xs
    have hu : (B ∪ B.image (insert x)).card ≤ (Fintype.card V+1)^d + (Fintype.card V+1)^d :=
      (Finset.card_union_le ..).trans (Nat.add_le_add hb (Finset.card_image_le.trans hb))
    change traceTests H (d+1) xs + (B ∪ B.image (insert x)).card ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega
theorem marks_card (G : Finset (Finset V)) :
    (marks G).card ≤ Fintype.card V * (G.card+1) := by
  rw [marks,Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_left _ ((Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1))
def comparisonBudget (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : ℕ :=
  traceTests H (d+1) xs * (supports (Finset.univ : Finset V) (d+1)).card * (H.card+1) +
  (supports (marks G) (d+1)).card * xs.length + (candidates H G d xs).card * (xs.length+2)
theorem incremental_work (H G : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    let n := Fintype.card V
    let L := xs.length
    let B := (n+1)^d
    let Q := (n*(G.card+1)+1)^(d+1)
    comparisonBudget H G d xs ≤
      (1+L*(2*B))*(n+1)^(d+1)*(H.card+1) + Q*L + (B+Q)*(L+2) := by
  dsimp only
  unfold comparisonBudget
  have h1 := traceTests_le H hd xs
  have h2 := supports_card (Finset.univ : Finset V) (d+1)
  rw [Finset.card_univ] at h2
  have h3 := (supports_card (marks G) (d+1)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (marks_card G) 1) (d+1))
  have h4 := candidates_card H G hd xs
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))
    (Nat.mul_le_mul_right _ h3)) (Nat.mul_le_mul_right _ h4)
end DominationVC.Listing

namespace DominationVC
inductive Host (d : ℕ) where
  | point (x : Fin d)
  | subset (s : Finset (Fin d))
  deriving DecidableEq, Fintype
namespace Host
variable {d : ℕ}
def below : Host d → Host d → Prop
  | .point x, .subset s => x ∉ s
  | _, _ => False
instance : PartialOrder (Host d) where
  le x y := x = y ∨ below x y
  le_refl _ := .inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact .inr h₁
    cases x <;> cases y <;> cases z <;> simp_all [below]
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    rcases h₂ with he | h₂
    · exact he.symm
    cases x <;> cases y <;> simp_all [below]
theorem lt_iff_below (x y : Host d) : x < y ↔ below x y := by
  change ((_ ∨ _) ∧ ¬(_ ∨ _)) ↔ _
  cases x <;> cases y <;> simp [below] <;> grind
def pointSide (d : ℕ) : Finset (Host d) := Finset.univ.image point
theorem point_card (d : ℕ) : (pointSide d).card = d := by
  rw [pointSide, Finset.card_image_of_injective _ (fun _ _ => Host.point.inj)]
  simp
theorem adjacency_point_subset (x : Fin d) (s : Finset (Fin d)) :
    (incomparability (Host d)).Adj (.point x) (.subset s) ↔ x ∈ s := by
  change (_ ≠ _ ∧ ¬_ < _ ∧ ¬_ < _) ↔ _
  simp [lt_iff_below, below]
theorem points_shattered (d : ℕ) :
    (closedFamily (incomparability (Host d))).Shatters (pointSide d) := by
  classical
  intro t ht
  let s : Finset (Fin d) := Finset.univ.filter fun x => point x ∈ t
  unfold closedFamily
  apply Exists.intro (Finset.univ.filter fun v => v = subset s ∨ (incomparability (Host d)).Adj (subset s) v)
  constructor
  · exact Finset.mem_image.mpr ⟨subset s, Finset.mem_univ _, rfl⟩
  · ext v
    cases v with
    | point x =>
      rw [Finset.mem_inter]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hin : point x ∈ pointSide d := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      rw [((incomparability (Host d)).adj_comm (subset s) _), adjacency_point_subset]
      simp [hin, s]
    | subset u =>
      have hn : subset u ∉ pointSide d := by simp [pointSide]
      have ht' : subset u ∉ t := fun h => hn (ht h)
      simp [hn,ht']
def isPoint : Host d → Bool
  | .point _ => true
  | .subset _ => false
theorem same_side_adj {x y : Host d} (h : isPoint x = isPoint y) (hne : x ≠ y) :
    (incomparability (Host d)).Adj x y := by
  refine ⟨hne, ?_, ?_⟩ <;> cases x <;> cases y <;> simp_all [isPoint, lt_iff_below, below]
theorem point_capacity {n : ℕ} (f : Fin n → Host d) (hf : Function.Injective f)
    (hp : ∀ i, isPoint (f i) = true) : n ≤ d := by
  classical
  have hv (i : Fin n) : ∃ q, f i = point q := by
    cases h : f i with
    | point x => exact ⟨x,rfl⟩
    | subset s => simpa [h,isPoint] using hp i
  have hinj : Function.Injective (fun i => (hv i).choose) := by
    intro x y h
    apply hf
    rw [(hv x).choose_spec, (hv y).choose_spec]
    exact congrArg point h
  simpa using Fintype.card_le_of_injective _ hinj
theorem card_host (d : ℕ) : Fintype.card (Host d) = d + 2^d := by
  let e : Host d ≃ Fin d ⊕ Finset (Fin d) :=
    ⟨(fun x => match x with | point p => .inl p | subset s => .inr s), Sum.elim point subset,
     (fun x => by cases x <;> rfl), (fun x => by cases x <;> rfl)⟩
  simp [Fintype.card_congr e]
end Host
end DominationVC

namespace DominationVC
theorem avoids_by_point_side {a b d : ℕ} (ha : d < a) (hb : d < b) :
    ¬Nonempty (twoCliques (fun (_ : Fin a) (_ : Fin b) => False) ↪g incomparability (Host d)) := by
  classical
  rintro ⟨e⟩
  have htag (x : Fin a) (y : Fin b) : (e (.inl x)).isPoint ≠ (e (.inr y)).isPoint := by
    intro h
    have hne : e (.inl x) ≠ e (.inr y) := e.injective.ne (by simp)
    exact e.map_rel_iff.mp (Host.same_side_adj h hne)
  by_cases all : ∀ x : Fin a, (e (.inl x)).isPoint = true
  · have h := Host.point_capacity (fun i : Fin a => e (.inl i))
      (e.injective.comp Sum.inl_injective) all
    omega
  · obtain ⟨x,hx⟩ := not_forall.mp all
    have all' (y : Fin b) : (e (.inr y)).isPoint = true := by
      have := htag x y
      cases he : (e (.inl x)).isPoint <;> cases he' : (e (.inr y)).isPoint <;> simp_all
    have h := Host.point_capacity (fun i : Fin b => e (.inr i)) (e.injective.comp Sum.inr_injective) all'
    omega
theorem avoids_by_size {a b d : ℕ} (h : d + 2^d < a+b) :
    ¬Nonempty (twoCliques (fun (_ : Fin a) (_ : Fin b) => False) ↪g incomparability (Host d)) := by
  rintro ⟨e⟩
  have hc := Fintype.card_le_of_embedding e.toEmbedding
  simp only [Fintype.card_sum, Fintype.card_fin, Host.card_host] at hc
  omega
def lowerSize (a b : ℕ) : ℕ := max (a-1) (Nat.log 2 (b+1) - 2)
theorem host_lower (d : ℕ) : d ≤ (closedFamily (incomparability (Host d))).vcDim := by
  have h := Finset.Shatters.card_le_vcDim (Host.points_shattered d)
  rw [Host.point_card] at h
  exact h
theorem vc_lower {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (¬Nonempty (twoCliques (fun (_ : Fin a) (_ : Fin b) => False) ↪g incomparability (Host (lowerSize a b)))) ∧
    lowerSize a b ≤ (closedFamily (incomparability (Host (lowerSize a b)))).vcDim := by
  constructor
  · unfold lowerSize
    by_cases h : Nat.log 2 (b+1) - 2 ≤ a-1
    · rw [max_eq_left h]
      exact avoids_by_point_side (by omega) (by omega)
    · rw [max_eq_right (by omega)]
      apply avoids_by_size
      let n := Nat.log 2 (b+1) - 2
      have hn : n + 2 = Nat.log 2 (b+1) := by dsimp [n]; omega
      have hpow := Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)
      rw [← hn, pow_add] at hpow
      have hl : n < 2^n := Nat.lt_two_pow_self
      change n + 2^n < a+b
      omega
  · exact host_lower _
end DominationVC

namespace DominationVC
def Dimensions (a b : ℕ) : Set ℕ :=
  {d | ∃ (V : Type) (o : PartialOrder V) (f : Fintype V) (q : DecidableEq V)
      (P : Fin a → Fin b → Prop),
      ¬Nonempty (twoCliques P ↪g @incomparability V o) ∧
      d = (@closedFamily V f q (@incomparability V o)).vcDim}
noncomputable def worstDimension (a b : ℕ) : ℕ := sSup (Dimensions a b)
theorem dimension_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    IsGreatest (Dimensions a b) (worstDimension a b) ∧
    lowerSize a b ≤ worstDimension a b ∧ worstDimension a b < threshold a b := by
  classical
  obtain ⟨hex, hlow⟩ := vc_lower ha hab
  let V := Host (lowerSize a b)
  have hmem : (closedFamily (incomparability V)).vcDim ∈ Dimensions a b :=
    ⟨V, inferInstance, inferInstance, inferInstance, _, hex, rfl⟩
  have hub : ∀ d ∈ Dimensions a b, d < threshold a b := by
    rintro _ ⟨W,o,f,q,P,h,rfl⟩
    exact vc_bound P h
  have hfin : (Dimensions a b).Finite := (Finset.range (threshold a b)).finite_toSet.subset
    fun n hn => Finset.mem_range.mpr (hub n hn)
  have hg : IsGreatest (Dimensions a b) (worstDimension a b) :=
    Set.Nonempty.isGreatest_csSup ⟨_,hmem⟩ hfin
  exact ⟨hg, hlow.trans (hg.2 hmem), hub _ hg.1⟩
theorem sharp_order {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let k := a + Nat.log 2 (b+1)
    IsGreatest (Dimensions a b) (worstDimension a b) ∧
    (6 ≤ k → k ≤ 4 * worstDimension a b) ∧ worstDimension a b ≤ 16*k := by
  dsimp only
  obtain ⟨hg,lo,hi⟩ := dimension_bounds ha hab
  have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)).le
  have hpow' : b ≤ 2 ^ (Nat.log 2 (b+1)+1) := by omega
  have hclog : Nat.clog 2 (b^2) ≤ 2 * (Nat.log 2 (b+1)+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hpow' 2
  dsimp [lowerSize] at lo
  dsimp [threshold] at hi
  exact ⟨hg, by omega, by omega⟩
end DominationVC

namespace DominationVC
namespace Gadget
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Node {V : Type*} (H : Finset (Finset V)) := Option V ⊕ {e // e ∈ H}
def below {V : Type*} (H : Finset (Finset V)) (p q : Node H) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False)
    (fun e : {e // e ∈ H} => Option.elim x True (fun v => v ∉ e.val)) q)
    (fun _ => False) p
def order {V : Type*} (H : Finset (Finset V)) : PartialOrder (Node H) where
  le x y := x = y ∨ below H x y
  le_refl _ := .inl rfl
  le_trans x y z h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact .inr h
    cases x <;> cases y <;> cases z <;> simp_all [below]
  le_antisymm x y h k := by
    rcases h with rfl | h
    · rfl
    rcases k with h' | k
    · exact h'.symm
    cases x <;> cases y <;> simp_all [below]
def graph {V : Type*} (H : Finset (Finset V)) := @incomparability (Node H) (order H)
theorem adj_iff {V : Type*} (H : Finset (Finset V)) (x y : Node H) :
    (graph H).Adj x y ↔ x ≠ y ∧ ¬below H x y ∧ ¬below H y x := by
  change (x ≠ y ∧ ¬((_ ∨ _) ∧ ¬(_ ∨ _)) ∧ ¬((_ ∨ _) ∧ ¬(_ ∨ _))) ↔ _
  have asymm (u v : Node H) : below H u v → ¬below H v u := by
    cases u <;> cases v <;> simp [below]
  have hxy := asymm x y
  have hyx := asymm y x
  constructor <;> rintro ⟨hne,h₁,h₂⟩ <;> refine ⟨hne,?_,?_⟩ <;> grind
def point {V : Type*} (H : Finset (Finset V)) (v : V) : Node H := .inl (some v)
theorem point_injective {V : Type*} (H : Finset (Finset V)) : Function.Injective (point H) :=
  fun _ _ h => Option.some.inj (Sum.inl.inj h)
def lift (H : Finset (Finset V)) (T : Finset V) : Finset (Node H) := T.image (point H)
def points (H : Finset (Finset V)) (D : Finset (Node H)) : Finset V :=
  Finset.univ.filter fun x => point H x ∈ D
theorem point_mem (H : Finset (Finset V)) (T : Finset V) (x : V) :
    point H x ∈ lift H T ↔ x ∈ T := by
  simp [lift, Finset.mem_image, (point_injective H).eq_iff]
theorem points_lift (H : Finset (Finset V)) (T : Finset V) : points H (lift H T) = T := by
  ext x
  simp [points,point_mem]
theorem lift_points_subset (H : Finset (Finset V)) (D : Finset (Node H)) :
    lift H (points H D) ⊆ D := by
  rintro w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hx).2
theorem lift_mono (H : Finset (Finset V)) {T U : Finset V} (h : T ⊆ U) : lift H T ⊆ lift H U :=
  Finset.image_subset_image h
theorem same_left {V : Type*} (H : Finset (Finset V)) (u v : Option V) :
    (Sum.inl u : Node H) = .inl v ∨ (graph H).Adj (.inl u) (.inl v) := by
  by_cases h : u = v
  · exact .inl (congrArg Sum.inl h)
  · exact .inr ((adj_iff ..).2 (by cases u <;> cases v <;> simp_all [below]))
theorem same_right {V : Type*} (H : Finset (Finset V)) (e f : {e // e ∈ H}) :
    (.inr e : Node H) = .inr f ∨ (graph H).Adj (.inr e) (.inr f) := by
  by_cases h : e = f
  · exact .inl (congrArg Sum.inr h)
  · exact .inr ((adj_iff ..).2 (by simp [h,below]))
theorem lift_dominates (H : Finset (Finset V)) (hne : H.Nonempty) (T : Finset V) :
    Dominates (graph H) (lift H T) ↔ Hits H T := by
  constructor
  · intro hd e he
    obtain ⟨w,hw,hw'⟩ := hd (.inr ⟨e,he⟩)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x,hx,by simpa [point,adj_iff,below] using hw'⟩
  · intro h w
    cases w with
    | inl v =>
      obtain ⟨e,he⟩ := hne
      obtain ⟨x,hx,_⟩ := h e he
      exact ⟨point H x,(point_mem ..).2 hx,same_left H v (some x)⟩
    | inr e =>
      obtain ⟨x,hx,he⟩ := h e.val e.prop
      exact ⟨point H x,(point_mem ..).2 hx,by simp [point,adj_iff,below,he]⟩
theorem lift_minimal (H : Finset (Finset V)) (hne : H.Nonempty) (T : Finset V) :
    Minimal (Dominates (graph H)) (lift H T) ↔ Minimal (Hits H) T := by
  constructor
  · rintro ⟨hd,hmin⟩
    refine ⟨(lift_dominates _ hne _).1 hd, ?_⟩
    intro U hu hsub x hx
    apply (point_mem _ U x).1
    apply hmin ((lift_dominates _ hne _).2 hu) (lift_mono _ hsub)
    exact (point_mem ..).2 hx
  · rintro ⟨ht,hmin⟩
    refine ⟨(lift_dominates _ hne _).2 ht,?_⟩
    intro D hd hsub
    have heq : lift H (points H D) = D := by
      apply Finset.Subset.antisymm (lift_points_subset ..)
      intro x hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact (point_mem ..).2 (by simp [points,hx])
    have hp : points H D ⊆ T := fun _ hx => (point_mem ..).1 (hsub (Finset.mem_filter.mp hx).2)
    have hd' : Dominates (graph H) (lift H (points H D)) := by rwa [heq]
    have hh := (lift_dominates H hne (points H D)).1 hd'
    rw [←heq]
    exact lift_mono H (hmin hh hp)
theorem mixed_dominates (H : Finset (Finset V)) (p : Option V) (e : {s // s ∈ H}) :
    Dominates (graph H) ({.inl p,.inr e} : Finset (Node H)) := by
  intro w
  cases w with
  | inl x => exact ⟨.inl p,by simp,same_left _ _ _⟩
  | inr f => exact ⟨.inr e,by simp,same_right _ _ _⟩
theorem only_mixed_extras (H : Finset (Finset V)) (hne : H.Nonempty)
    {D : Finset (Node H)} (hD : Minimal (Dominates (graph H)) D) :
    (∃ T, Minimal (Hits H) T ∧ D = lift H T) ∨
    ∃ (p : Option V) (e : {s // s ∈ H}), D = {.inl p,.inr e} := by
  have hasLeft : ∃ p : Option V, Sum.inl p ∈ D := by
    obtain ⟨w,hw,hh⟩ := hD.1 (.inl none)
    cases w with
    | inl p => exact ⟨p,hw⟩
    | inr e => simp [adj_iff,below] at hh
  by_cases hasRight : ∃ e : {s // s ∈ H}, Sum.inr e ∈ D
  · obtain ⟨p,hp⟩ := hasLeft
    obtain ⟨e,he⟩ := hasRight
    let M : Finset (Node H) := {.inl p,.inr e}
    have hsub : M ⊆ D := by simpa [M, Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp he
    exact .inr ⟨p,e,Finset.Subset.antisymm (hD.2 (mixed_dominates H p e) hsub) hsub⟩
  · let T := points H D
    have ht : Hits H T := by
      intro e he
      obtain ⟨w,hw,hh⟩ := hD.1 (.inr ⟨e,he⟩)
      cases w with
      | inr f => exact (hasRight ⟨f,hw⟩).elim
      | inl p =>
        cases p with
        | none => simp [adj_iff,below] at hh
        | some x =>
          refine ⟨x,?_,?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
          · simpa [adj_iff,below] using hh
    have eq : D = lift H T := Finset.Subset.antisymm
      (hD.2 ((lift_dominates _ hne _).2 ht) (lift_points_subset ..)) (lift_points_subset ..)
    exact .inl ⟨T,(lift_minimal H hne _).1 (eq ▸ hD),eq⟩
end Gadget
end DominationVC
