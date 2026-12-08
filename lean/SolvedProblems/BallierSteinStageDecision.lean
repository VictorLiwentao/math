module
public import SolvedProblems.BallierSteinRecode
public import SolvedProblems.BallierSteinCountCertificate
public import SolvedProblems.BallierSteinSearch
public import SolvedProblems.BallierSteinBlockFrequencies
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace BallierStein.StageDecision
open Recode

abbrev Input (n : ℕ) := Rules (Fin 4) (Fin n)

def marks {G : Type*} [Group G] (a t : G) : Fin 4 → G := ![a,a⁻¹,t,t⁻¹]

theorem map_marks {G H : Type*} [Group G] [Group H] (π : G →* H) (a t : G) :
    π ∘ marks a t = marks (π a) (π t) := by
  funext i
  fin_cases i <;> simp [marks]

def alongA (D : Input n) (b c : Block D) :=
  CenterOK D b ∧ EdgeOK D 0 b c ∧ EdgeOK D 1 c b

def alongT (D : Input n) (b c : Block D) :=
  EdgeOK D 2 b c ∧ EdgeOK D 3 c b

instance (D : Input n) (b c : Block D) : Decidable (alongA D b c) := by unfold alongA; infer_instance
instance (D : Input n) (b c : Block D) : Decidable (alongT D b c) := by unfold alongT; infer_instance

/-- Combine the forwards and backwards tests into just two directed constraints. -/
theorem nearest_iff {G : Type*} [Group G] (a t : G) (D : Input n) (y : G → Block D) :
    NearestLegal (marks a t) D y ↔
    (∀ g, alongA D (y g) (y (g*a))) ∧ ∀ g, alongT D (y g) (y (g*t)) := by
  constructor
  · rintro ⟨hc,he⟩
    constructor
    · intro g
      refine ⟨hc g,he g 0,?_⟩
      simpa [marks,mul_assoc] using he (g*a) 1
    · intro g
      refine ⟨he g 2,?_⟩
      simpa [marks,mul_assoc] using he (g*t) 3
  · rintro ⟨ha,ht⟩
    refine ⟨fun g => (ha g).1,?_⟩
    intro g i
    fin_cases i
    · exact (ha g).2.1
    · simpa [marks,mul_assoc] using (ha (g*a⁻¹)).2.2
    · exact (ht g).1
    · simpa [marks,mul_assoc] using (ht (g*t⁻¹)).2

def windowList (D : Input n) : List ↥(window D) :=
  let ws := ([] :: D.flatMap (fun r => r.flatMap (fun e => tails e.1))).dedup
  ws.attach.map fun w => ⟨w.val, by
    simpa [window,ws] using w.property⟩

theorem windowList_complete (D : Input n) (w : ↥(window D)) : w∈windowList D := by
  unfold windowList
  apply List.mem_map.mpr
  refine ⟨⟨w.val,?_⟩,List.mem_attach _ _,rfl⟩
  simpa [window] using w.property

/-- This enumeration avoids a classical ordering of the finite block alphabet. -/
def allBlocks (D : Input (n+1)) : List (Block D) :=
  Search.assignments (List.finRange (n+1)) 0 (windowList D)

theorem allBlocks_complete (D : Input (n+1)) (b : Block D) : b∈allBlocks D :=
  Search.assignments_mem _ (fun _=>List.mem_finRange _) _ _ (windowList_complete D) b

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

def baseBlocks (D : Input (n+1)) (ks : List K) : List (K → Block D) :=
  Search.assignments (allBlocks D) (fun _=>0) ks

omit [Group K] [Fintype K] in
theorem baseBlocks_complete (D : Input (n+1)) (ks : List K) (cover : ∀ k,k∈ks)
    (b : K → Block D) : b∈baseBlocks D ks :=
  Search.assignments_mem _ (allBlocks_complete D) _ _ cover b

def inside (D : Input n) (a : K) (b : K → Block D) := ∀ k, alongA D (b k) (b (k*a))

instance (D : Input n) (a : K) (b : K → Block D) : Decidable (inside D a b) := by
  unfold inside; infer_instance

omit [Fintype K] [DecidableEq K] in
theorem decoded_on_quotient {P : Type*} [Group P] (ι : K →* P) (a : K) (t : P)
    (D : Input n) (x : P → Block D)
    (rule : ∀ h,inside D a (fun k=>x (h*ι k)) ∧ alongT D (x h) (x (h*t))) :
    Legal (marks (ι a) t) D (decode D x) := by
  apply decode_legal
  apply (nearest_iff ..).mpr
  exact ⟨fun h=>by simpa using (rule h).1 1,fun h=>(rule h).2⟩

def blockShift (k : K) (b : K → A) := fun j => b (k*j)

def joinOK (D : Input n) {C C' : Subgroup K} (θ : C ≃* C') (b d : K → Block D) : Prop :=
  ∀ c : C, alongT D (b (θ c : K)) (d c)

instance (D : Input n) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (b d : K → Block D) :
    Decidable (joinOK D θ b d) := by unfold joinOK; infer_instance

def weights (ks : List K) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) (D : Input (n+1)) :=
  Balance.solveCounts (baseBlocks D ks) ks blockShift
    (fun b => decide (inside D a b)) (fun b d => decide (joinOK D θ b d))

/-- The zero-letter alphabet is rejected immediately. All other inputs are
tested by an exact rational finite linear program on blocks of the finite base. -/
def decision (ks : List K) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) :
    {n : ℕ} → Input n → Bool
  | 0, _ => false
  | _+1, D => (weights ks θ a D).isSome

/-- A tiling of any marked image admitting invariant frequencies forces
the executable finite stage test to accept. -/
theorem accept_of_tiling {G : Type*} [Group G] (ks : List K) (cover : ∀ k,k∈ks)
    {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) (D : Input n)
    (freq : Frequencies.InvariantFrequencies G) (ι : K →* G) (t : G)
    (relation : ∀ c : C,ι (θ c : K)*t = t*ι c) (x : G → Fin n)
    (legal : Legal (marks (ι a) t) D x) : decision ks θ a D=true := by
  cases n with
  | zero => exact Fin.elim0 (x 1)
  | succ n =>
    let y := encode (marks (ι a) t) D x
    obtain ⟨ha,ht⟩ := (nearest_iff (ι a) t D y).1 (encode_legal legal)
    obtain ⟨p,q,hp,hm,hq,hr,hc,hk,hi,hj⟩ :=
      Frequencies.block_frequencies freq ι C.subtype (C'.subtype.comp θ.toMonoidHom)
        a t relation y (alongA D) (alongT D) ha ht
    apply (Balance.solveCounts_isSome (F:=ℝ) (baseBlocks D ks) (baseBlocks_complete D ks cover) ..).2
    refine ⟨p,q,hm,hp,hq,hr,hc,fun k _ b=>hk k b,?_,?_⟩
    · intro b no
      by_contra! ne
      have yes : inside D a b := hi b (lt_of_le_of_ne (hp b) (Ne.symm ne))
      simp [yes] at no
    · intro b d no
      by_contra! ne
      have yes : joinOK D θ b d := hj b d (lt_of_le_of_ne (hq b d) (Ne.symm ne))
      simp [yes] at no

/-- A finite marked quotient provides the invariant frequencies needed for the
converse test by averaging over its vertices. -/
noncomputable def finiteFrequencies (G : Type*) [Group G] [Fintype G] :
    Frequencies.InvariantFrequencies G where
  eval f := (∑ g,f g)/(Fintype.card G : ℝ)
  bounds f hf := by
    have card : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _=>(hf i).1) card.le, (div_le_one card).mpr ?_⟩
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈Finset.univ) => (hf i).2))
  const c _ := by simp [nsmul_eq_mul,Fintype.card_ne_zero]
  sum f _ _ := by rw [Finset.sum_comm]; simp [div_eq_mul_inv,Finset.sum_mul]
  shift f _ g := by
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) f

/-- Certificate read from a successful rational program, including the join
constraints at all corresponding associated-subgroup sites. -/
theorem successful_counts {K : Type} [Group K] [Fintype K] [DecidableEq K]
    (ks : List K) (cover : ∀ k,k∈ks) {C C' : Subgroup K} [Fintype C]
    (θ : C ≃* C') (a : K) (D : Input (n+1)) (yes : decision ks θ a D=true) :
    Nonempty (Stage.Counts C C' θ (inside D a) (alongT D)) := by
  obtain ⟨⟨p,q⟩,w⟩ := Option.isSome_iff_exists.mp (show (weights ks θ a D).isSome=true from yes)
  exact ⟨Balance.hnnCountsOfSuccess _ (baseBlocks_complete D ks cover) ks cover C C' θ _ _
    (fun b=>decide (inside D a b)) (fun b d=>decide (joinOK D θ b d))
    (fun _=>of_decide_eq_true) (fun _ _=>of_decide_eq_true) p q w⟩

theorem accepted_iff_finite_tiling {K : Type} [Group K] [Fintype K] [DecidableEq K]
    (ks : List K) (cover : ∀ k,k∈ks) {C C' : Subgroup K} [Fintype C]
    (θ : C ≃* C') (a : K) (D : Input n) :
    decision ks θ a D=true ↔
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : HNNExtension K C C' θ →* Q),
      Function.Surjective π ∧ ∃ x, Legal (marks (π (HNNExtension.of a)) (π HNNExtension.t)) D x := by
  constructor
  · intro yes
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨m⟩ := successful_counts ks cover θ a D yes
      obtain ⟨Q,g,f,π,onto,y,hy⟩ := Stage.hnn_quotient_of_counts m
      exact ⟨Q,g,f,π,onto,_,decoded_on_quotient (π.comp HNNExtension.of) a _ D y hy⟩
  · rintro ⟨Q,g,f,π,_,x,ok⟩
    classical
    let := Fintype.ofFinite Q
    apply accept_of_tiling ks cover θ a D (finiteFrequencies Q) (π.comp HNNExtension.of)
      (π HNNExtension.t) _ x ok
    intro c
    change π (HNNExtension.of (θ c : K)) * π HNNExtension.t =
      π HNNExtension.t * π (HNNExtension.of (c:K))
    rw [←map_mul,←map_mul,HNNExtension.t_mul_of]

end BallierStein.StageDecision
