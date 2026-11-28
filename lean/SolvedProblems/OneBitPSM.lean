module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.Fintype.Pi

@[expose] public section
open Filter MeasureTheory
namespace OneBitPSM

abbrev Input (n : ℕ) := Fin n → Bool
def conjunction {n : ℕ} (x : Input n) : Bool := decide (∀ i, x i = true)

structure Gate (n : ℕ) (M : Fin n → Type*) where
  owner : Fin n
  act : M owner → Bool → Bool

variable {n : ℕ} {M : Fin n → Type*} {R : Type*} [MeasurableSpace R]

def wire (E : ∀ i, R → Bool → M i) (r : R) (x : Input n) (i : Fin n) := E i r (x i)

def run (l : List (Gate n M)) (m : ∀ i, M i) (start : Bool) :=
  l.foldl (fun state g => g.act (m g.owner) state) start

def Reset (g : Gate n M) (m : ∀ i, M i) := g.act (m g.owner) false = g.act (m g.owner) true

/-- All message events have the same probability on inputs with equal output.
For bitstring messages the whole message alphabet is discrete. -/
def Private (μ : Measure R) (E : ∀ i, R → Bool → M i) : Prop :=
  ∀ x y : Input n, conjunction x = conjunction y → ∀ B : Set (∀ i, M i),
    μ {r | wire E r x ∈ B} = μ {r | wire E r y ∈ B}

def Quiet (μ : Measure R) (E : ∀ i, R → Bool → M i) (g : Gate n M) : Prop :=
  ∀ x : Input n, ∀ᵐ r ∂μ, ¬ Reset g (wire E r x)

/-- A finite schedule either consists entirely of almost surely invertible
gates, or contains a final non-negligible reset. -/
theorem last_event {A : Type*} (P : A → Prop) (l : List A) :
    (∀ x ∈ l, P x) ∨ ∃ left x right, l = left ++ x :: right ∧ ¬P x ∧ ∀ y ∈ right, P y := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases ih with all | ⟨left,x,right,rfl,bad,good⟩
    · by_cases h : P a
      · exact Or.inl (by simpa [h] using all)
      · exact Or.inr ⟨[],a,l,rfl,h,all⟩
    · exact Or.inr ⟨a::left,x,right,rfl,bad,good⟩

/-- All realizable witnesses can use one common tape for the finite set of
inputs and gates in the suffix. -/
theorem suffix_good (μ : Measure R) (E : ∀ i, R → Bool → M i) (right : List (Gate n M))
    (h : ∀ g ∈ right, Quiet μ E g) :
    ∀ᵐ r ∂μ, ∀ g ∈ right, ∀ x, ¬ Reset g (wire E r x) := by
  induction right with
  | nil => simp
  | cons g rest ih =>
    have first := ae_all_iff.mpr (h g List.mem_cons_self)
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    filter_upwards [first,tail] with r fst snd v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fst
    · exact snd v hv

theorem reset_on_true (μ : Measure R) (E : ∀ i, R → Bool → M i)
    (priv : Private μ E) (g : Gate n M) (bad : ¬ Quiet μ E g)
    {j : Fin n} (diff : j ≠ g.owner) :
    ∃ᶠ r in ae μ, g.act (E g.owner r true) false = g.act (E g.owner r true) true := by
  classical
  unfold Quiet at bad
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  let y : Input n := fun i => if i=j then false else x i
  let z : Input n := fun i => if i=j then false else true
  have common : conjunction y = conjunction z := by
    have hy : ¬∀ i, y i=true := fun h => by simpa [y] using h j
    have hz : ¬∀ i, z i=true := fun h => by simpa [z] using h j
    simp [conjunction,hy,hz]
  have eq := priv y z common {m | Reset g m}
  have ne : μ {r | Reset g (wire E r x)} ≠ 0 := by
    simpa only [Filter.Frequently,ae_iff,not_not] using hx
  have ey : μ {r | Reset g (wire E r x)} = μ {r | Reset g (wire E r y)} := by
    simp [Reset,wire,y,diff.symm]
  apply fun nh => ne ?_
  rw [ey]
  change μ {r | wire E r y ∈ {m | Reset g m}} = 0
  rw [eq]
  simpa [Filter.Frequently,ae_iff,Reset,wire,z,diff.symm] using nh

def corners (p q : Fin n) (a b : Bool) : Input n := fun i =>
  if i=p then a else if i=q then b else true

def Even (v : Bool → Bool → Bool) := (v false false ^^ v false true) = (v true false ^^ v true true)

theorem xor_mix (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_even (v w : Bool → Bool → Bool) (hv : Even v) (hw : Even w) :
    Even (fun a b => v a b ^^ w a b) := by
  unfold Even at *
  simp only
  calc (v false false ^^ w false false ^^ (v false true ^^ w false true)) =
      ((v false false ^^ v false true) ^^ (w false false ^^ w false true)) := xor_mix _ _ _ _
    _ = ((v true false ^^ v true true) ^^ (w true false ^^ w true true)) := by rw [hv,hw]
    _ = _ := xor_mix _ _ _ _

theorem local_even (p q i : Fin n) (f : Bool → Bool) : Even (fun a b => f (corners p q a b i)) := by
  by_cases hi : i=p
  · subst i; simp [Even,corners]
  · by_cases hj : i=q
    · subst i; simp [Even,corners,hi]
    · simp [Even,corners,hi,hj]

theorem unary_toggle (f : Bool → Bool) (h : f false ≠ f true) (x : Bool) :
    f x = (x ^^ f false) := by
  cases x <;> cases a : f false <;> cases b : f true <;> simp_all

omit [MeasurableSpace R] in
theorem even_suffix (r : R) (E : ∀ i, R → Bool → M i) (p q : Fin n) (l : List (Gate n M))
    (good : ∀ g ∈ l, ∀ x, ¬Reset g (wire E r x)) (v : Bool → Bool → Bool) (hv : Even v) :
    Even (fun a b => run l (wire E r (corners p q a b)) (v a b)) := by
  induction l generalizing v with
  | nil => exact hv
  | cons g l ih =>
    let u a b := g.act ((wire E r (corners p q a b)) g.owner) (v a b)
    apply ih (fun h hh => good h (List.mem_cons_of_mem _ hh)) u
    have eq : u = fun a b => v a b ^^ g.act ((wire E r (corners p q a b)) g.owner) false :=
      funext fun a => funext fun b => unary_toggle _ (good g List.mem_cons_self _) _
    rw [eq]
    exact xor_even v _ hv (local_even p q g.owner (fun t => g.act (E g.owner r t) false))

theorem and_corner {p q : Fin n} (ne : p ≠ q) (a b : Bool) :
    conjunction (corners p q a b) = (a && b) := by
  have eq : (∀ i, corners p q a b i = true) ↔ a=true ∧ b=true := by
    exact ⟨fun h => ⟨by simpa [corners] using h p,by simpa [corners,ne.symm] using h q⟩,
      fun ⟨ha,hb⟩ i => by simp [corners,ha,hb]⟩
  simp [conjunction,eq]


theorem two_away (hn : 3 ≤ n) (i : Fin n) : ∃ p q : Fin n, p ≠ q ∧ i ≠ p ∧ i ≠ q := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have ac : a ≠ c := fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e)
  have bc : b ≠ c := fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)
  by_cases ia : i=a
  · exact ia ▸ ⟨b,c,bc,ab,ac⟩
  by_cases ib : i=b
  · exact ib ▸ ⟨a,c,ac,ab.symm,bc⟩
  exact ⟨a,b,ab,ia,ib⟩

/-- The private protocol lower bound for AND, for arbitrary individual
message alphabets, shared probability space and finite directly controlled
one-bit schedules. -/
theorem private_and_impossible (hn : 3 ≤ n) (μ : Measure R) [IsProbabilityMeasure μ]
    (E : ∀ i, R → Bool → M i) (priv : Private μ E) (l : List (Gate n M)) (start : Bool) :
    ¬ ∀ x : Input n, ∀ᵐ r ∂μ, run l (wire E r x) start = conjunction x := by
  intro corr
  have correct := ae_all_iff.mpr corr
  have fails {p q : Fin n} (ne : p ≠ q) (r : R)
      (hr : ∀ x, run l (wire E r x) start = conjunction x) :
      ¬ Even (fun a b => run l (wire E r (corners p q a b)) start) := by
    simp [Even,hr,and_corner ne]
  rcases last_event (Quiet μ E) l with all | ⟨left,g,right,split,bad,good⟩
  · obtain ⟨p,q,ne,_,_⟩ := two_away hn ⟨0,by omega⟩
    obtain ⟨r,hr,quiet⟩ := (correct.and (suffix_good μ E l all)).exists
    exact fails ne r hr (even_suffix r E p q l quiet (fun _ _ => start) (by simp [Even]))
  · obtain ⟨p,q,ne,ip,iq⟩ := two_away hn g.owner
    have possible := reset_on_true μ E priv g bad ip.symm
    obtain ⟨r,reset,hr,quiet⟩ := (possible.and_eventually (correct.and (suffix_good μ E right good))).exists
    let fixed := g.act (E g.owner r true) false
    have clear (a b state : Bool) : g.act (wire E r (corners p q a b) g.owner) state = fixed := by
      simp only [wire,corners,ip,iq,ite_false]
      cases state
      · rfl
      · exact reset.symm
    have ev := even_suffix r E p q right quiet (fun _ _ => fixed) (by simp [Even])
    apply fails ne r hr
    simpa only [split,run,List.foldl_append,List.foldl_cons,clear] using ev

/-- The fixed all-AND schedule is a cleartext one-bit evaluator. -/
theorem clear_and (inputs : List Bool) :
    inputs.foldl (· && ·) true = inputs.all id := by
  have h (s : Bool) : inputs.foldl (· && ·) s = (s && inputs.all id) := by
    induction inputs generalizing s with
    | nil => simp
    | cons x l ih => simp [ih,Bool.and_assoc]
  simpa using h true

end OneBitPSM
