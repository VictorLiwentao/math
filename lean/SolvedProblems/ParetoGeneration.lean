module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Countable.Basic

@[expose] public section

namespace ParetoGeneration

variable {I : Type*}

/-- A deadline stored as n means n+1 distinct observations. -/
def Active (L : I → Set ℕ) (d : I → ℕ) (s : Finset ℕ) (i : I) : Prop :=
  (↑s : Set ℕ) ⊆ L i ∧ d i < s.card

def Fresh (L : I → Set ℕ) (d : I → ℕ) (cut : Set I) (s : Finset ℕ) : Prop :=
  ∃ z ∉ s, ∀ i ∈ cut, Active L d s i → z ∈ L i

/-- Decisions see the ordered history, including repeated observations. -/
def Feasible (L : I → Set ℕ) (d : I → ℕ) : Prop :=
  ∃ generate : List ℕ → ℕ, ∀ history i, Active L d history.toFinset i →
    generate history ∉ history.toFinset ∧ generate history ∈ L i

def Minimal (L : I → Set ℕ) (d : I → ℕ) : Prop :=
  Feasible L d ∧ ∀ e, Feasible L e → (∀ i, e i ≤ d i) → e = d

theorem feasibility (L : I → Set ℕ) (d : I → ℕ) :
    Feasible L d ↔ ∀ s, Fresh L d Set.univ s := by
  classical
  constructor
  · rintro ⟨g,hg⟩ s
    by_cases existsActive : ∃ i, Active L d s i
    · rcases existsActive with ⟨i,hi⟩
      have good (j) (hj : Active L d s j) := hg s.toList j (by simpa using hj)
      refine ⟨g s.toList,by simpa using (good i hi).1,fun j _ hj => (good j hj).2⟩
    · obtain ⟨z,hz⟩ := s.exists_notMem
      exact ⟨z,hz,fun j _ hj => False.elim (existsActive ⟨j,hj⟩)⟩
  · intro h
    choose z hz good using h
    exact ⟨fun xs => z xs.toFinset,fun xs i hi => ⟨hz _,good _ i (Set.mem_univ _) hi⟩⟩

/-- Lexicographic rank in ℕ × ℕ encodes every order of type at most ω². -/
def Earlier (r : I → ℕ × ℕ) (j i : I) := Prod.Lex (· < ·) (· < ·) (r j) (r i)

def Forbidden (L : I → Set ℕ) (d : I → ℕ) (r : I → ℕ × ℕ) (i : I) (s : Finset ℕ) :=
  s.Nonempty ∧ (↑s : Set ℕ) ⊆ L i ∧
    ¬ ∃ z ∉ s, z ∈ L i ∧ ∀ j, Earlier r j i → Active L d s j → z ∈ L j

/-- A successor label is the largest forbidden size (zero by default).
The intersection condition is tested at all initial cuts, including the end. -/
def Passes (L : I → Set ℕ) (r : I → ℕ × ℕ) (d : I → ℕ) : Prop :=
  Function.Injective r ∧
  (∀ i, (∀ s, Forbidden L d r i s → s.card ≤ d i) ∧
    (d i = 0 ∨ ∃ s, Forbidden L d r i s ∧ s.card = d i)) ∧
  ∀ cut : Set I, (∀ i ∈ cut, ∀ j, Earlier r j i → j ∈ cut) → ∀ s, Fresh L d cut s

theorem minimal_of_passes {L : I → Set ℕ} {r : I → ℕ × ℕ} {d : I → ℕ}
    (pass : Passes L r d) : Minimal L d := by
  obtain ⟨_,succ,limit⟩ := pass
  refine ⟨(feasibility L d).2 (limit Set.univ (fun _ _ j _ => Set.mem_univ j)),?_⟩
  intro e fe le
  apply funext
  let wf : WellFounded (Earlier r) := InvImage.wf r (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  intro i
  induction i using wf.induction with
  | h i earlier =>
    by_contra ne
    have strict : e i < d i := lt_of_le_of_ne (le i) ne
    rcases (succ i).2 with zero | ⟨s,⟨_,sub,bad⟩,size⟩
    · omega
    · obtain ⟨z,hz,ok⟩ := (feasibility L e).1 fe s
      apply bad
      refine ⟨z,hz,ok i (Set.mem_univ i) ⟨sub,size.symm ▸ strict⟩,?_⟩
      intro j before act
      exact ok j (Set.mem_univ _) ⟨act.1, (earlier j before).symm ▸ act.2⟩

theorem passes_of_minimal [Countable I] {L : I → Set ℕ} {d : I → ℕ}
    (minimal : Minimal L d) : ∃ r, Passes L r d := by
  classical
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat I
  let r (i : I) := (d i,n i)
  have fresh := (feasibility L d).1 minimal.1
  refine ⟨r,fun _ _ e => hn (congrArg Prod.snd e),?_,?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · intro s forb
      by_contra! late
      obtain ⟨z,hz,ok⟩ := fresh s
      exact forb.2.2 ⟨z,hz,ok i (Set.mem_univ _) ⟨forb.2.1,late⟩,
        fun j _ a => ok j (Set.mem_univ _) a⟩
    · by_cases zero : d i = 0
      · exact Or.inl zero
      right
      let e (j : I) := if j = i then d i - 1 else d j
      have ei : e i = d i-1 := ite_eq_left rfl
      have ej {j} (h : j ≠ i) : e j = d j := ite_eq_right h
      have fails : ¬Feasible L e := by
        intro fe
        have eq := minimal.2 e fe (fun j => by by_cases hi : j=i; subst j; rw [ei]; omega; rw [ej hi])
        have diff := congrFun eq i
        omega
      rw [feasibility] at fails
      obtain ⟨s,bad⟩ := not_forall.mp fails
      have subsize : (↑s : Set ℕ) ⊆ L i ∧ s.card = d i := by
        by_contra no
        apply bad
        obtain ⟨z,hz,ok⟩ := fresh s
        refine ⟨z,hz,fun j _ active => ok j (Set.mem_univ _) ⟨active.1,?_⟩⟩
        by_cases hi : j=i
        · subst j
          have hs := active.1
          have hr := active.2
          rw [ei] at hr
          have dif : s.card ≠ d i := fun h => no ⟨hs,h⟩
          omega
        · simpa only [ej hi] using active.2
      refine ⟨s,⟨Finset.card_pos.mp (by omega),subsize.1,?_⟩,subsize.2⟩
      rintro ⟨z,hz,zi,ok⟩
      apply bad
      refine ⟨z,hz,?_⟩
      intro j _ active
      by_cases hi : j=i
      · exact hi ▸ zi
      · have bound : d j < s.card := by simpa only [ej hi] using active.2
        exact ok j (Prod.Lex.left _ _ (subsize.2 ▸ bound)) ⟨active.1,bound⟩
  · intro cut _ s
    obtain ⟨z,hz,ok⟩ := fresh s
    exact ⟨z,hz,fun j _ a => ok j (Set.mem_univ _) a⟩

/-- The local maximum rule assigns a unique deadline at every rank. -/
theorem order_unique {L : I → Set ℕ} {r : I → ℕ × ℕ} {d e : I → ℕ}
    (hd : Passes L r d) (he : Passes L r e) : d = e := by
  apply funext
  intro i
  let wf : WellFounded (Earlier r) := InvImage.wf r (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  induction i using wf.induction with
  | h i prev =>
    have same (s : Finset ℕ) : Forbidden L d r i s ↔ Forbidden L e r i s := by
      unfold Forbidden
      refine and_congr_right (fun _ => and_congr_right (fun _ => not_congr ?_))
      constructor
      · rintro ⟨z,hz,zi,ok⟩
        exact ⟨z,hz,zi,fun j hj a => ok j hj ⟨a.1,(prev j hj).symm ▸ a.2⟩⟩
      · rintro ⟨z,hz,zi,ok⟩
        exact ⟨z,hz,zi,fun j hj a => ok j hj ⟨a.1,(prev j hj) ▸ a.2⟩⟩
    apply Nat.le_antisymm
    · rcases (hd.2.1 i).2 with h | ⟨s,a,hs⟩
      · omega
      · exact hs ▸ (he.2.1 i).1 s ((same s).1 a)
    · rcases (he.2.1 i).2 with h | ⟨s,a,hs⟩
      · omega
      · exact hs ▸ (hd.2.1 i).1 s ((same s).2 a)

/-- The successful well-orders yield exactly all Pareto-minimal attainable
deadline profiles, with full tests at limit cuts and unrestricted generators. -/
theorem profile_classification [Countable I] (L : I → Set ℕ) (d : I → ℕ) :
    Minimal L d ↔ ∃ r, Passes L r d :=
  ⟨passes_of_minimal,fun ⟨_,h⟩ => minimal_of_passes h⟩

end ParetoGeneration
