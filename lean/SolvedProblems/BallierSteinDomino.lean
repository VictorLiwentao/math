module
public import SolvedProblems.BallierSteinCertifiedStage
public import SolvedProblems.BallierSteinGroupOffsets
public import SolvedProblems.BallierSteinInitial
public import SolvedProblems.BallierSteinLayers

@[expose] public section
namespace BallierStein.Domino
open Growth Recode StageDecision

/-- The computational state keeps the whole preceding marked quotient. -/
structure State where
  table : Growth.Table.{0}
  previous : Retainer table

def selected (i : ℕ) (s : Growth.Table.{0}) := select s (scheduled i).2

def advance (i : ℕ) (s : State) :=
  Growth.next s.table (s.previous.prod (selected i s.table))

def run : ℕ → State
  | 0 => ⟨Tower.initialTable,.trivial _⟩
  | i+1 =>
    let e := advance i (run i)
    ⟨e.nextTable,e.keep⟩

abbrev stage (i : ℕ) := (run i).table
abbrev successor (i : ℕ) := advance i (run i)

/-- The actual decision algorithm. Reconstruct the finite stages up to the
index of this input, then test its finite rational block-frequency system. -/
def decideCode (D : RuleCode) : Bool :=
  if D.1=0 ∨ []∈D.2 then false else bit (stage (stageIndex D)) D.2

private theorem product_fst {s : Growth.Table.{0}} (p q : Retainer s) :
    (MonoidHom.fst _ _).comp (p.prod q).hom = p.hom := by
  apply HNNExtension.hom_ext
  · ext k : 1; simp [Retainer.prod,Retainer.hom]
  · simp [Retainer.prod,Retainer.hom]

private theorem product_snd {s : Growth.Table.{0}} (p q : Retainer s) :
    (MonoidHom.snd _ _).comp (p.prod q).hom = q.hom := by
  apply HNNExtension.hom_ext
  · ext k : 1; simp [Retainer.prod,Retainer.hom]
  · simp [Retainer.prod,Retainer.hom]

/-- The sequence of marked HNN extensions and maps read from that exact run. -/
def trace : Tower.Trace where
  s i := (stage i).toStage
  a i := (stage i).a
  first_onto := Tower.initialTable_onto
  step i := (successor i).step
  onto i := (successor i).onto
  embed i := (successor i).embed
  base_comm i := (successor i).base_comm
  stable_letter i := (successor i).stable_letter
  mark_step _ := rfl
  conj_base i := (successor i).conj_base
  grow i := (successor i).grow
  Q i := (successor i).Q
  groupQ i := (successor i).groupQ
  finiteQ i := (successor i).finiteQ
  quotient i := (successor i).quotient
  quotient_onto i := (successor i).quotient_onto
  separates i := (successor i).separates
  back i := (MonoidHom.fst _ _).comp (successor (i+1)).project
  retain_prev i := by
    change (MonoidHom.fst _ _).comp (((successor (i+1)).project.comp
      (successor (i+1)).quotient).comp (successor (i+1)).step) = (successor i).quotient
    rw [(successor (i+1)).retained,product_fst]
    exact (successor i).keep_hom

abbrev G := trace.G
noncomputable abbrev a : G := trace.limitA
noncomputable abbrev t : G := trace.limitT
noncomputable abbrev directions := StageDecision.marks a t

private theorem retain_selected (i : ℕ) :
    ∃ f : G →* (selected i (stage i)).P,
      f.comp (trace.stages.project i) = (selected i (stage i)).hom := by
  apply trace.lift_selected i _ ((MonoidHom.snd _ _).comp (successor i).project)
  change (MonoidHom.snd _ _).comp (((successor i).project.comp
    (successor i).quotient).comp (successor i).step) = _
  rw [(successor i).retained,product_snd]

theorem stage_sound (i : ℕ) (yes : bit (stage i) (scheduled i).2 = true) :
    PeriodicWitness directions (scheduled i).2 := by
  obtain ⟨f,hf⟩ := retain_selected i
  let p := selected i (stage i)
  obtain ⟨c,hc⟩ := selected_coloring (stage i) (scheduled i).2 yes
  have ha : f a = p.base (stage i).a := by
    change f trace.limitA = _
    rw [←trace.project_mark i]
    change (f.comp (trace.stages.project i)) ((stage i).base (stage i).a) = _
    rw [hf]
    exact HNNExtension.lift_of ..
  have ht : f t = p.time := by
    change f trace.limitT = _
    rw [←trace.project_letter i]
    change (f.comp (trace.stages.project i)) (stage i).t = _
    rw [hf]; exact HNNExtension.lift_t ..
  apply periodic_of_finite_image f directions _ c
  rw [show f ∘ directions = marks (f a) (f t) from map_marks f a t]
  rw [ha,ht]
  exact hc

private theorem mapped_relation {V : Type*} [Group V] (s : Growth.Stage) (π : s.H →* V) (c : s.C) :
    (π.comp s.base) (s.theta c : s.K) * π s.t = π s.t * (π.comp s.base) c := by
  simp only [MonoidHom.comp_apply, ←map_mul]
  exact congrArg π (HNNExtension.t_mul_of (φ := s.theta) c).symm

theorem stage_complete (i : ℕ) (x : G → Fin (scheduled i).1) (hx : Legal directions (scheduled i).2 x) :
    bit (stage i) (scheduled i).2 = true := by
  obtain ⟨freq⟩ := trace.invariant_limit
  apply accept_of_tiling (FinEnum.toList (stage i).K) FinEnum.mem_toList (stage i).theta (stage i).a _
    freq (trace.limitBase i) t ?relation x ?legal
  case relation =>
    intro c
    have h := mapped_relation (trace.s i) (trace.stages.project i) c
    rw [trace.project_letter] at h
    exact h
  case legal =>
    change Legal (marks (trace.limitBase i (trace.a i)) t) _ _
    rw [trace.project_mark]
    exact hx

private theorem at_input (i : ℕ) (D : RuleCode) (same : scheduled i = D) :
    (bit (stage i) D.2=true ↔ ∃ x, Legal directions D.2 x) ∧
      ((∃ x,Legal directions D.2 x) → PeriodicWitness directions D.2) := by
  subst D
  exact ⟨⟨fun yes => (stage_sound i yes).nonempty,fun ⟨x,hx⟩ => stage_complete i x hx⟩,
    fun ⟨x,hx⟩ => stage_sound i (stage_complete i x hx)⟩

/-- Correctness for every finite alphabet size and finite list of forbidden
word patterns, including the empty alphabet and repeated offsets. -/
theorem decideCode_correct (D : RuleCode) :
    decideCode D=true ↔ ∃ x, Legal directions D.2 x := by
  unfold decideCode
  split
  next impossible =>
    simp only [Bool.false_eq_true,false_iff,not_exists]
    intro x legal
    rcases impossible with zero | empty
    · have bounded := (x 1).isLt
      omega
    · exact legal 1 [] empty (by simp)
  next => exact (at_input _ D (scheduled_index D)).1

theorem periodic {A : Type*} [Finite A] (D : Rules (Fin 4) A) (h : ∃ x,Legal directions D x) :
    PeriodicWitness directions D :=
  finite_alphabet_periodic directions (fun n r => (at_input _ ⟨n,r⟩ (scheduled_index ⟨n,r⟩)).2) D h

theorem generated : Subgroup.closure ({a,t} : Set G) = ⊤ := by
  convert trace.stages.tower.generated using 2
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨b,rfl⟩; cases b <;> simp [a,t,Tower.Trace.limitA,Tower.Trace.limitT]

/-- The periodic-point property stated directly for forbidden patterns on group elements. -/
theorem group_offsets_periodic {A : Type*} [Finite A] (D : List (List (G × A)))
    (tiling : ∃ x, GroupLegal D x) : GroupPeriodicWitness D :=
  finite_offsets_periodic directions (signed_word_surjective a t generated) periodic D tiling

/-- Theorem 1. The existential witness uses the fixed executable `decideCode`.
Its mathematical group is the marked direct limit of the same run. -/
theorem theorem_one :
    ∃ (Γ : Type) (_ : Group Γ) (a t : Γ),
      Subgroup.closure ({a,t} : Set Γ) = ⊤ ∧
      (∀ D : RuleCode, decideCode D=true ↔ ∃ x, Legal (StageDecision.marks a t) D.2 x) ∧
      (∀ n : ℕ, ∃ K : Subgroup Γ, Finite K ∧ n < Nat.card K) ∧
      (∀ (A : Type) [Finite A] (D : Rules (Fin 4) A),
        (∃ x, Legal (StageDecision.marks a t) D x) → PeriodicWitness (StageDecision.marks a t) D) ∧
      (∀ (A : Type) [Finite A] (D : List (List (Γ × A))),
        (∃ x, GroupLegal D x) → GroupPeriodicWitness D) :=
  ⟨G, inferInstance, a, t, generated, decideCode_correct, trace.unbounded, fun _ _ => periodic, fun _ _ => group_offsets_periodic⟩

theorem not_virtually_free : ¬ ∃ F : Subgroup G, F.FiniteIndex ∧ IsFreeGroup F :=
  not_virtually_free_of_unbounded trace.unbounded

end BallierStein.Domino
