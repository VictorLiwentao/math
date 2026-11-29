module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace TracePalettes

open Filter Set
open scoped Classical

/-- Take the value attained on an ultrafilter-large fiber of a finite coloring. -/
theorem majority_exists {C : Type} [Finite C] (f : ℕ → C) :
    ∃ c, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = c := by
  have h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ c ∈ (univ : Set C), f n = c :=
    .of_forall (fun n => ⟨_,mem_univ _,rfl⟩)
  obtain ⟨c,_,hc⟩ := (Ultrafilter.eventually_exists_mem_iff finite_univ).mp h
  exact ⟨c,hc⟩

noncomputable def preference {C : Type} [Finite C] (color : Finset ℕ → C) :
    ℕ → Finset ℕ → C
  | 0, p => color p
  | k+1, p => (majority_exists (fun x => preference color k (insert x p))).choose

def Good {C : Type} [Finite C] (f : Finset ℕ → C) (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ T ⊆ S, T.card ≤ k → preference f (k-T.card) T = preference f k ∅

theorem extend_good {C : Type} [Finite C] (f : Finset ℕ → C) (k : ℕ) (S : Finset ℕ)
    (good : Good f k S) : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), Good f k (insert x S) := by
  classical
  have all : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), ∀ T ∈ S.powerset,
      T.card < k → preference f (k-T.card-1) (insert x T) = preference f (k-T.card) T := by
    apply (Filter.eventually_all_finset _).mpr
    intro T _
    by_cases h : T.card < k
    · have hk : k-T.card = (k-T.card-1)+1 := by omega
      have y := (majority_exists (fun x => preference f (k-T.card-1) (insert x T))).choose_spec
      filter_upwards [y] with x hx _
      conv_rhs => rw [hk]
      exact hx
    · exact .of_forall (fun _ h' => (h h').elim)
  filter_upwards [all] with x keep T sub size
  by_cases hxt : x ∈ T
  · let U := T.erase x
    have subU : U ⊆ S := by
      intro a ha
      exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp ha).2)).resolve_left (Finset.mem_erase.mp ha).1
    have hU : U.card+1 = T.card := Finset.card_erase_add_one hxt
    have hk : U.card < k := by omega
    have eq := keep U (Finset.mem_powerset.mpr subU) hk
    rw [show insert x U = T from Finset.insert_erase hxt] at eq
    rw [show k-T.card = k-U.card-1 by omega]
    exact eq.trans (good U subU hk.le)
  · apply good T _ size
    intro a ha
    exact (Finset.mem_insert.mp (sub ha)).resolve_left (fun e => hxt (e ▸ ha))

theorem both_sizes {C D : Type} [Finite C] [Finite D]
    (f : Finset ℕ → C) (g : Finset ℕ → D) (k l n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ Good f k S ∧ Good g l S := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,rfl,?_,?_⟩ <;> intro T sub h <;> simp [Finset.subset_empty.mp sub]
  | succ n ih =>
    obtain ⟨S,h,hs,ht⟩ := ih
    have fresh : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), x ∉ S := S.finite_toSet.compl_mem_hyperfilter
    obtain ⟨x,hx,hf,hg⟩ := (fresh.and ((extend_good f k S hs).and (extend_good g l S ht))).exists
    exact ⟨insert x S,by simp [hx,h],hf,hg⟩

theorem good_eval {C : Type} [Finite C] {f : Finset ℕ → C} {S T : Finset ℕ} {k : ℕ}
    (h : Good f k S) (sub : T ⊆ S) (size : T.card = k) : f T = preference f k ∅ := by
  simpa [size,preference] using h T sub size.le

theorem sublist_of_related {C : Type} {l l' : List C}
    (h : List.SublistForall₂ Eq l l') : l.Sublist l' := by
  induction h with
  | nil => exact List.nil_sublist _
  | cons e _ ih => subst_vars; exact ih.cons_cons _
  | cons_right _ ih => exact ih.cons _

/-- Higman's lemma for ordered vectors over a finite alphabet. -/
theorem vector_subsequence {C : Type} [Finite C] (v : (n : ℕ) → Fin (n+1) → C) :
    ∃ r s, r < s ∧ ∃ e : Fin (r+1) ↪o Fin (s+1), ∀ j, v r j = v s (e j) := by
  classical
  have h : (Set.univ : Set C).PartiallyWellOrderedOn Eq := Set.finite_univ.partiallyWellOrderedOn
  have hw := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Eq h
  obtain ⟨r,s,hrs,w⟩ := hw.exists_lt (f := fun n => List.ofFn (v n)) (fun _ => by simp)
  obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (sublist_of_related w)
  let E := ((Fin.castOrderIso (List.length_ofFn (f := v r)).symm).toOrderEmbedding.trans e).trans
    ((Fin.castOrderIso (List.length_ofFn (f := v s))).toOrderEmbedding)
  refine ⟨r,s,hrs,E,fun j => ?_⟩
  have hget := he (Fin.cast (List.length_ofFn (f := v r)).symm j)
  rw [List.get_ofFn,List.get_ofFn] at hget
  exact hget

/-- A one-letter trace has a color at the empty history and a color at the letter. -/
abbrev Coloring (C : Type) := Finset ℕ → Option ℕ → C

noncomputable def pattern {C : Type} (c : Coloring C) (k : ℕ) (S : Finset ℕ) :
    Fin k → C × C :=
  fun i => (c S none, if h : S.card = k then c S (some (S.orderEmbOfFin h i)) else c S none)

def Matches {C : Type} (c : Coloring C) (A B : Finset ℕ) :=
  A.Nonempty ∧ A ⊂ B ∧ c A none = c B none ∧ ∀ x ∈ A, c A (some x) = c B (some x)

theorem infinite_obstruction {C : Type} [Finite C] (c : Coloring C) :
    ∃ A B, Matches c A B := by
  classical
  let v (n : ℕ) := preference (pattern c (n+1)) (n+1) ∅
  obtain ⟨r,s,lt,e,letters⟩ := vector_subsequence v
  obtain ⟨B,hB,hr,hs⟩ := both_sizes (pattern c (r+1)) (pattern c (s+1)) (r+1) (s+1) (s+1)
  let f := e.trans (B.orderEmbOfFin hB)
  let A := Finset.univ.map f.toEmbedding
  have ha : A.card = r+1 := by simp [A]
  have sub : A ⊆ B := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    exact B.orderEmbOfFin_mem hB (e j)
  have sorted : f = A.orderEmbOfFin ha :=
    Finset.orderEmbOfFin_unique' ha (fun j => Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have EqAB (j : Fin (r+1)) : pattern c (r+1) A j = pattern c (s+1) B (e j) := by
    rw [good_eval hr sub ha,good_eval hs (Finset.Subset.refl B) hB]
    exact letters j
  refine ⟨A,B,Finset.card_pos.mp (by omega),Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩,?_,?_⟩
  · intro eq
    rw [eq,hB] at ha
    omega
  · exact congrArg Prod.fst (EqAB 0)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    have h := congrArg Prod.snd (EqAB j)
    simpa [pattern,ha,hB,← sorted,f] using h

/-- A single finite alphabet defeats every palette assignment. -/
theorem finite_obstruction (C : Type) [Finite C] :
    ∃ N, ∀ c : Coloring C, ∃ A B, B ⊆ Finset.range N ∧ Matches c A B := by
  classical
  by_contra! hn
  choose family avoids using hn
  let F : Filter ℕ := hyperfilter ℕ
  let c : Coloring C := fun A p => (majority_exists fun n => family n A p).choose
  have limit (A : Finset ℕ) (p : Option ℕ) : ∀ᶠ n in F, family n A p = c A p :=
    (majority_exists fun n => family n A p).choose_spec
  obtain ⟨A,B,ne,sub,root,letter⟩ := infinite_obstruction c
  have bound : ∀ᶠ n in F, B ⊆ Finset.range n := by
    apply (Filter.eventually_all_finset _).mpr
    intro x _
    have hx : ∀ᶠ n in F, n ∉ Finset.range (x+1) := (Finset.range (x+1)).finite_toSet.compl_mem_hyperfilter
    filter_upwards [hx] with n h
    simp only [Finset.mem_range] at h ⊢
    omega
  have eqroot := (limit A none).and (limit B none)
  have agree : ∀ᶠ n in F, ∀ x ∈ A, family n A (some x) = family n B (some x) := by
    apply (Filter.eventually_all_finset _).mpr
    intro x hx
    filter_upwards [limit A (some x),limit B (some x)] with n ha hb
    exact ha.trans ((letter x hx).trans hb.symm)
  obtain ⟨n,hN,hs,hm⟩ := (bound.and (eqroot.and agree)).exists
  exact avoids n A B hN ⟨ne,sub,hs.1.trans (root.trans hs.2.symm),hm⟩

/-- Words of each language are precisely the one-letter words in its support. -/
def language (A : Finset ℕ) : Set (List ℕ) := {w | ∃ x ∈ A, w = [x]}

/-- On one common finite alphabet, every assignment of arbitrary prefix-coloring functions
to the one-letter languages has a strictly nested pair with identical traces throughout
the smaller language. -/
theorem no_fixed_palette (C : Type) [Finite C] :
    ∃ N, ∀ assign : Set (List ℕ) → List ℕ → C,
      ∃ A B : Finset ℕ, B ⊆ Finset.range N ∧ A.Nonempty ∧ A ⊂ B ∧
        language A ⊂ language B ∧ ∀ w ∈ language A, ∀ p : List ℕ, p.IsPrefix w →
          assign (language A) p = assign (language B) p := by
  classical
  obtain ⟨N,hN⟩ := finite_obstruction C
  refine ⟨N,fun assign => ?_⟩
  let c : Coloring C := fun A token => assign (language A) token.toList
  obtain ⟨A,B,alphabet,ne,sub,root,letter⟩ := hN c
  refine ⟨A,B,alphabet,ne,sub,?_,?_⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,sub.le hx,rfl⟩
    · intro e
      obtain ⟨x,hB,hA⟩ := Finset.exists_of_ssubset sub
      have h : [x] ∈ language A := e ▸ (show [x] ∈ language B from ⟨x,hB,rfl⟩)
      obtain ⟨y,hy,eq⟩ := h
      exact hA ((List.singleton_inj.mp eq) ▸ hy)
  · rintro w ⟨x,hx,rfl⟩ p ⟨tail,hp⟩
    cases p with
    | nil => exact root
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at hp
      obtain ⟨rfl,rfl,rfl⟩ := hp
      exact letter _ hx

end TracePalettes
