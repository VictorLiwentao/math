module

public import SolvedProblems.AffineCompactHomogeneous

@[expose] public section
namespace AffineCompact.TwoSAT
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

omit [LinearOrder A] in
private theorem forbidden {f : Pair P → Bool} (sol : Solution P f) (p q : Pair P)
    (h : P p.dst q.src) (k : P q.dst p.src) (fp : f p = true) (fq : f q = true) : False := by
  have e1 : Edge p q p.src p.dst := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have e2 : Edge p q p.dst q.src := Or.inl h
  have e3 : Edge p q q.src q.dst := Or.inr (Or.inr ⟨rfl,rfl⟩)
  have e4 : Edge p q q.dst p.src := Or.inl k
  have cycle : Cyclic p q := ⟨p.src,(((Relation.TransGen.single e1).tail e2).tail e3).tail e4⟩
  have qt : f q.swap = true := sol _ (.forbid p q cycle) fp
  have qn : f q.swap = !(f q) := sol _ (.opposite q)
  simp [fq,qt] at qn

/-- Four incomparable pairs in increasing auxiliary order, containing one
cycle if all are directed upward and a second cycle if all are directed downward. -/
private abbrev crossed (a b : Fin 8) : Prop :=
  (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 4 ∧ b = 7) ∨ (a = 6 ∧ b = 5)

private def first (i : Fin 4) : Fin 8 := ⟨2*i.val,by omega⟩
private def last (i : Fin 4) : Fin 8 := ⟨2*i.val+1,by omega⟩

/-- No solution is fixed by the pointwise stabilizer of a finite set. The proof
uses only universality for finite ordered posets and ultrahomogeneity. -/
theorem Generic.no_supported_solution (gen : Generic P) (v : Pair P → Bool) :
    Solution P v → ¬FinitelySupported v := by
  intro sol
  rintro ⟨E,stable⟩
  have tr : ∀ a b c : Fin 8, crossed a b → crossed b c → crossed a c := by decide
  have ir : ∀ a : Fin 8, ¬crossed a a := by decide
  obtain ⟨z,mono,bg,fresh⟩ := gen.fresh_copy E crossed (fun {a b c} => tr a b c) ir
  have inc : ∀ i, first i < last i := by decide
  have aside : ∀ i, ¬crossed (first i) (last i) ∧ ¬crossed (last i) (first i) := by decide
  let p (i : Fin 4) : Pair P := {
    src := z (first i), dst := z (last i)
    ne := (mono (inc i)).ne
    noForward := fun h => (aside i).1 ((bg _ _).mp h)
    noBackward := fun h => (aside i).2 ((bg _ _).mp h) }
  have same (i : Fin 4) : v (p i) = v (p 0) := by
    obtain ⟨g,fix,eq⟩ := gen.pair_orbit E (p 0) (p i) (mono (inc 0)) (mono (inc i))
      (fresh _) (fresh _) (fresh _) (fresh _)
    exact eq ▸ stable g fix (p 0)
  cases h : v (p 0) with
  | true =>
    exact forbidden sol (p 0) (p 1) ((bg _ _).mpr (by decide)) ((bg _ _).mpr (by decide))
      h ((same 1).trans h)
  | false =>
    have flips (i : Fin 4) : v (p i).swap = true := by
      have opp : v (p i).swap = !(v (p i)) := sol _ (.opposite _)
      rw [opp,same i,h]
      rfl
    exact forbidden sol (p 2).swap (p 3).swap ((bg _ _).mpr (by decide)) ((bg _ _).mpr (by decide))
      (flips 2) (flips 3)

private noncomputable def clauseVars {V : Type*} (c : Clause V) : Finset V := by
  classical
  cases c with
  | opposite p q | implies p q => exact {p,q}

/-- Restrict a ground solution to the finitely many variables mentioned in a
finite subinstance. Its extension by false is supported by their endpoints. -/
theorem finite_supported_solution (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬P a a) (F : Finset (Clause (Pair P))) (sub : ∀ c ∈ F, Constraint P c) :
    ∃ f : Pair P → Bool, FinitelySupported f ∧ ∀ c ∈ F, c.eval f := by
  classical
  obtain ⟨v,sol⟩ := ground_solution (P := P) tr ir
  let V := F.biUnion clauseVars
  let E := V.biUnion (fun p => {p.src,p.dst})
  let f (p : Pair P) := if p ∈ V then v p else false
  refine ⟨f, ⟨E, ?_⟩, ?_⟩
  · intro g fix p
    have stays (q : Pair P) (hq : q ∈ V) : q.move g = q := by
      apply Pair.ext
      · exact fix _ (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩)
      · exact fix _ (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩)
    by_cases hp : p ∈ V
    · rw [stays p hp]
    · have hm : p.move g ∉ V := by
        intro h
        have eq := stays (p.move g) h
        have peq : p.move g = p := Pair.ext (g.ord.injective (congrArg Pair.src eq))
          (g.ord.injective (congrArg Pair.dst eq))
        exact hp (peq ▸ h)
      simp [f,hp,hm]
  · intro c hc
    have has : clauseVars c ⊆ V := Finset.subset_biUnion_of_mem clauseVars hc
    have good := sol c (sub c hc)
    cases c with
    | opposite p q | implies p q =>
      have hp : p ∈ V := has (by simp [clauseVars])
      have hq : q ∈ V := has (by simp [clauseVars])
      simpa only [Clause.eval,f,ite_eq_left hp,ite_eq_left hq] using good

/-- The paper's explicit 2-SAT instance is invariant, all its finite
subinstances have solutions, and it has no finitely supported solution. -/
theorem twoSAT_obstruction (gen : Generic P) :
    (∀ (g : Aut P) c, Constraint P c → Constraint P (c.move g)) ∧
    (∀ F : Finset (Clause (Pair P)), (∀ c ∈ F, Constraint P c) →
      ∃ f : Pair P → Bool, FinitelySupported f ∧ ∀ c ∈ F, c.eval f) ∧
    ¬ ∃ f : Pair P → Bool, Solution P f ∧ FinitelySupported f := by
  refine ⟨fun g _ => constraint_invariant g, ?_, ?_⟩
  · intro F sub
    exact finite_supported_solution (P := P) gen.trans gen.irrefl F sub
  · rintro ⟨f,sol,support⟩
    exact gen.no_supported_solution _ sol support

end AffineCompact.TwoSAT
