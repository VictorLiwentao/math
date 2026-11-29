module

public import SolvedProblems.ContrastiveEffective

@[expose] public section
namespace RobustTelltales.Columns
open Nat.Partrec.Code MemorylessOracle Set

def clock (t e : ℕ) := (evaln t (Denumerable.ofNat Nat.Partrec.Code e.unpair.1) e.unpair.2).isSome

def firstHit (e t : ℕ) := clock t e && (decide (t=0) || !clock (t-1) e)

theorem clock_effective : Primrec₂ clock := by
  let xy := Primrec.unpair.comp (@Primrec.snd ℕ ℕ _ _)
  let code := (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp xy)
  exact Primrec.option_isSome.comp (primrec_evaln.comp ((Primrec.fst.pair code).pair (Primrec.snd.comp xy)))

theorem first_effective : Primrec₂ firstHit := by
  let a := @Primrec.fst ℕ ℕ _ _
  let b := @Primrec.snd ℕ ℕ _ _
  exact Primrec.and.comp (clock_effective.comp b a) (Primrec.or.comp
    (Primrec.eq.decide.comp b (Primrec.const 0))
    (Primrec.not.comp (clock_effective.comp (Primrec.nat_sub.comp b (Primrec.const 1)) a)))

theorem clock_mono {s t : ℕ} (le : s ≤ t) (e : ℕ) (yes : clock s e = true) : clock t e = true := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp yes
  exact Option.isSome_iff_exists.mpr ⟨r,evaln_mono le hr⟩

theorem first_iff (e t : ℕ) : firstHit e t = true ↔ clock t e = true ∧ ∀ s < t, clock s e = false := by
  simp only [firstHit,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨yes,h⟩
    refine ⟨yes,fun s lt => ?_⟩
    rcases h with rfl|no
    · omega
    · exact Bool.eq_false_iff.mpr (fun good => Bool.noConfusion (no.symm.trans (clock_mono (by omega) e good)))
  · rintro ⟨yes,h⟩
    exact ⟨yes,or_iff_not_imp_left.mpr (fun ne => h _ (by omega))⟩

theorem first_unique (e t s : ℕ) (a : firstHit e t = true) (b : firstHit e s = true) : t=s := by
  obtain ⟨ht,nt⟩ := (first_iff _ _).1 a
  obtain ⟨hs,ns⟩ := (first_iff _ _).1 b
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim (by simpa [ht] using ns t h)
  · exact h
  · exact False.elim (by simpa [hs] using nt s h)

theorem halts_iff_clock (e) : (eval (Denumerable.ofNat Nat.Partrec.Code e.unpair.1) e.unpair.2).Dom ↔ ∃ t,clock t e = true := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := evaln_complete.mp hr
    exact ⟨t,Option.isSome_iff_exists.mpr ⟨r,ht⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ht
    exact Part.dom_iff_mem.mpr ⟨r,evaln_sound hr⟩

theorem selector_computes_halting (q : ℕ) (hq : 0 < q) (O : ℕ →. ℕ)
    (sel : Selects O q (language firstHit q)) : Rel O halts := by
  classical
  obtain ⟨b,hb,bd⟩ := (selector_iff (presentation first_effective q) O q).1 sel
  let query (z : ℕ) := bif clock z.unpair.1 z.unpair.2 then 1 else 0
  have decideClock : Computable query := Computable.cond (clock_effective.to_comp.to₂.comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
    (Computable.const 1) (Computable.const 0)
  let baseC : Computable base := Primrec.nat_mul.to_comp.to₂.comp (Computable.const 2) Computable.id
  apply (rel_comp (rel_of_comp decideClock) (rel_pair (rel_comp hb (rel_of_comp baseC)) (rel_of_comp Computable.id))).of_eq
  intro e
  have test : clock (b (base e)) e = true ↔ ∃ t, clock t e = true := by
    refine ⟨fun h => ⟨_,h⟩,?_⟩
    intro has
    let t := Nat.find has
    have yes : clock t e = true := Nat.find_spec has
    have first : firstHit e t = true := (first_iff e t).2 ⟨yes,fun s lt => Bool.eq_false_iff.mpr (Nat.find_min has lt)⟩
    obtain ⟨T,tt,bound⟩ := bd (base e)
    exact clock_mono (bound_stage first hq tt bound) _ yes
  change Part.some (query (Nat.pair (b (base e)) e)) = Part.some (halts e)
  by_cases yes : clock (b (base e)) e = true
  · simp [query,yes,halts,(halts_iff_clock e).2 (test.1 yes)]
  · simp [query,Bool.eq_false_iff.mpr yes,halts]
    exact fun he => yes (test.2 ((halts_iff_clock e).1 he))

theorem proper (q i) : language firstHit q i ≠ Set.univ := by
  intro eq
  have h : marker (owner firstHit i) ∈ language firstHit q i := eq.symm ▸ Set.mem_univ _
  exact h.1 rfl

theorem infinite_common (q i j) : ((language firstHit q i) ∩ (language firstHit q j)).Infinite := by
  let c := max (owner firstHit i) (owner firstHit j)+1
  let f (n : ℕ) := Nat.pair c n
  have inj : Function.Injective f := fun x y h => by simpa [f] using congrArg (fun n : ℕ => n.unpair.2) h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  constructor
  · by_contra no
    have e := same_column no
    simp [f,c] at e
    omega
  · by_contra no
    have e := same_column no
    simp [f,c] at e
    omega

theorem indexed_injective (q : ℕ) (pos : 0<q) : Function.Injective (language firstHit q) := by
  intro i j eq
  have absent (v : ℕ) : marker (owner firstHit v) ∉ language firstHit q v := fun h => h.1 rfl
  have co : owner firstHit i = owner firstHit j := by
    have h := same_column (eq ▸ absent i)
    change (Nat.pair (owner firstHit i) 0).unpair.1 = _ at h
    simpa only [Nat.unpair_pair] using h
  have separate (i j : ℕ) (eq : language firstHit q i = language firstHit q j)
      (aa : active firstHit i = true) (bb : active firstHit j = false) : False := by
    let x := entry (owner firstHit i) (stage i) 0
    have markerFree : x ≠ marker (owner firstHit j) := by
      intro e
      have z := congrArg (fun n : ℕ => n.unpair.2) e
      simp [x,entry,marker] at z
    have yes : x ∈ language firstHit q j := ⟨markerFree,by simp [extra,bb]⟩
    have no : x ∉ language firstHit q i := fun h => h.2 (by
      simp only [extra,aa,ite_true]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr pos,rfl⟩)
    exact no (eq.symm ▸ yes)
  cases a : active firstHit i <;> cases b : active firstHit j
  · simpa [owner,a,b] using co
  · exact (separate j i eq.symm b a).elim
  · exact (separate i j eq a b).elim
  · exact unicity first_unique a b co

theorem minimal_tell {q L i} (minimal : ¬ ∃ j,L j ⊂ L i) (T : Finset ℕ) :
    Tell q L i T ↔ (↑T : Set ℕ) ⊆ L i :=
  ⟨fun h => h.1,fun h => ⟨h,fun j less => (minimal ⟨j,less⟩).elim⟩⟩

/-- A computable consistency oracle already decides full realizability of any
finite labeled sample, yet every completed selector computes ordinary halting. -/
theorem sharp_example (k : ℕ) :
    ∃ L : ℕ → Set ℕ, DecidablePresentation L ∧ Function.Injective L ∧ (∀ i,L i ≠ Set.univ) ∧
      (∀ i j,(L i ∩ L j).Infinite) ∧ Covering L ∧
      (∀ i,∃ T,Tell (2*k+1) L i T) ∧
      PrimrecRel (fun p n : List ℕ => ∃ i,fits L p n i) ∧
      ∀ O : ℕ →. ℕ, Selects O (2*k+1) L → Rel O halts := by
  exact ⟨_,presentation first_effective _,indexed_injective _ (by omega),proper _,infinite_common _,covering _ first_unique,
    promised _ first_unique,sample_decidable first_effective _,fun O => selector_computes_halting _ (by omega) O⟩

end RobustTelltales.Columns
