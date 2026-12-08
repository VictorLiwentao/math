module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Exact rational feasibility for the finite cylinder and matching systems of
Ballier–Stein. A constraint is an affine form required to be nonnegative. -/
namespace BallierStein.Balance

structure Form (n : ℕ) where
  constant : ℚ
  coeff : Fin n → ℚ
  deriving DecidableEq

def ofCoeffs (n : ℕ) (coeff : Fin n → ℚ) (constant : ℚ) : Form n :=
  ⟨constant, coeff⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def eval {n : ℕ} (p : Form n) (x : Fin n → K) : K :=
  p.constant + ∑ i, (p.coeff i : K) * x i

def Satisfies {n : ℕ} (sys : List (Form n)) (x : Fin n → K) : Prop :=
  ∀ p ∈ sys, 0 ≤ eval p x

def Feasible (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (sys : List (Form n)) : Prop := ∃ x : Fin n → K, Satisfies sys x

def tail {n : ℕ} (p : Form (n+1)) : Form n := ⟨p.constant, fun i => p.coeff i.succ⟩

def scaled {n : ℕ} (a : ℚ) (p : Form n) : Form n :=
  ⟨a * p.constant, fun i => a * p.coeff i⟩

def difference {n : ℕ} (p r : Form n) : Form n :=
  ⟨p.constant - r.constant, fun i => p.coeff i - r.coeff i⟩

def boundary {n : ℕ} (p : Form (n+1)) : Form n := scaled (-(p.coeff 0)⁻¹) (tail p)

theorem eval_scaled {n : ℕ} (a : ℚ) (p : Form n) (x : Fin n → K) :
    eval (scaled a p) x = (a : K) * eval p x := by
  simp [eval, scaled, mul_assoc, mul_add, Finset.mul_sum]

theorem eval_difference {n : ℕ} (p r : Form n) (x : Fin n → K) :
    eval (difference p r) x = eval p x - eval r x := by
  simp [eval, difference, sub_mul, Finset.sum_sub_distrib]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_tail {n : ℕ} (p : Form (n+1)) (x : Fin (n+1) → K) :
    eval p x = (p.coeff 0 : K) * x 0 + eval (tail p) (fun i => x i.succ) := by
  simp only [eval, tail, Fin.sum_univ_succ (fun i => (p.coeff i : K)*x i)]
  ring

theorem eval_boundary {n : ℕ} (p : Form (n+1)) (x : Fin n → K) :
    eval (boundary p) x = -(eval (tail p) x) / (p.coeff 0 : K) := by
  simp [boundary, eval_scaled, div_eq_mul_inv, mul_comm]

omit [IsStrictOrderedRing K] in
private theorem zero_iff {n} (p : Form (n+1)) (h : p.coeff 0 = 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ 0 ≤ eval (tail p) (fun i => x i.succ) := by simp [eval_tail p x,h]

private theorem lower_iff {n} (p : Form (n+1)) (h : 0 < p.coeff 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ eval (boundary p) (fun i => x i.succ) ≤ x 0 := by
  rw [eval_tail,eval_boundary,div_le_iff₀ (show 0 < (p.coeff 0 : K) by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

private theorem upper_iff {n} (p : Form (n+1)) (h : p.coeff 0 < 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ x 0 ≤ eval (boundary p) (fun i => x i.succ) := by
  rw [eval_tail,eval_boundary,le_div_iff_of_neg (show (p.coeff 0 : K) < 0 by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

def flat {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0=0))
def lower {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (0<p.coeff 0))
def upper {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0<0))

def eliminate {n} (sys : List (Form (n+1))) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).flatMap (fun p =>
    (upper sys).map (fun r => difference (boundary r) (boundary p)))

private theorem projected {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (eliminate sys) y ↔
    (∀ p ∈ flat sys, 0 ≤ eval (tail p) y) ∧
    (∀ p ∈ lower sys, ∀ r ∈ upper sys, eval (boundary p) y ≤ eval (boundary r) y) := by
  simp only [Satisfies,eliminate,List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · intro h
    exact ⟨fun p hp => h _ (Or.inl ⟨p,hp,rfl⟩),
      fun p hp r hr => sub_nonneg.mp (eval_difference _ _ y ▸ h _ (Or.inr ⟨p,hp,r,hr,rfl⟩))⟩
  · rintro ⟨hz,hp⟩ _ (⟨p,h,rfl⟩ | ⟨p,h,r,hr,rfl⟩)
    · exact hz p h
    · rw [eval_difference]; exact sub_nonneg.mpr (hp p h r hr)

def pick (L U : Finset K) : K :=
  if h : L.Nonempty then L.max' h else if j : U.Nonempty then U.min' j else 0

omit [IsStrictOrderedRing K] in
private theorem pick_bounds (L U : Finset K) (cross : ∀ x∈L, ∀ y∈U,x≤y) :
    (∀ x∈L,x≤pick L U) ∧ (∀ y∈U,pick L U≤y) := by
  by_cases h : L.Nonempty
  · simp only [pick,dite_eq_left h]
    exact ⟨fun x hx => L.le_max' x hx, cross _ (L.max'_mem h)⟩
  · refine ⟨fun x hx => False.elim (h ⟨x,hx⟩),?_⟩
    intro y hy
    have j : U.Nonempty := ⟨y,hy⟩
    simpa [pick,h,j] using U.min'_le y hy

def extend {n} (sys : List (Form (n+1))) (y : Fin n → K) : Fin (n+1) → K :=
  Fin.cons (pick ((lower sys).map (fun p => eval (boundary p) y)).toFinset
    ((upper sys).map (fun p => eval (boundary p) y)).toFinset) y

theorem extend_correct {n} (sys : List (Form (n+1))) (y : Fin n → K)
    (h : Satisfies (eliminate sys) y) : Satisfies sys (extend sys y) := by
  obtain ⟨hz,hp⟩ := (projected sys y).mp h
  let v := fun (p : Form (n+1)) => eval (boundary p) y
  let L := ((lower sys).map v).toFinset
  let U := ((upper sys).map v).toFinset
  have cross : ∀ x∈L, ∀ z∈U, x≤z := by
    intro x hx z hzz
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzz)
    exact hp _ pm _ rm
  obtain ⟨left,right⟩ := pick_bounds L U cross
  intro p pm
  rcases lt_trichotomy (p.coeff 0) 0 with neg|eq|pos
  · apply (upper_iff _ neg _).mpr
    change pick L U ≤ v p
    apply right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [upper,pm,neg],rfl⟩)
  · apply (zero_iff _ eq _).mpr
    exact hz p (by simp [flat,pm,eq])
  · apply (lower_iff _ pos _).mpr
    change v p ≤ pick L U
    apply left
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [lower,pm,pos],rfl⟩)

theorem eliminate_correct {n} (sys : List (Form (n+1))) (x : Fin (n+1) → K)
    (h : Satisfies sys x) : Satisfies (eliminate sys) (fun i => x i.succ) := by
  apply (projected _ _).mpr
  constructor
  · intro p hp
    simp [flat] at hp
    exact (zero_iff p hp.2 x).mp (h p hp.1)
  · intro p hp r hr
    simp [lower] at hp
    simp [upper] at hr
    exact ((lower_iff p hp.2 x).mp (h p hp.1)).trans ((upper_iff r hr.2 x).mp (h r hr.1))

/-- If both signs force the same boundary, substituting it avoids forming every
pair of upper and lower bounds. This occurs for the marginal equations. -/
def fixedProjection {n} (sys : List (Form (n+1))) (b : Form n) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).map (fun p => difference b (boundary p)) ++
    (upper sys).map (fun r => difference (boundary r) b)

private theorem fixedProjection_correct {n} (sys : List (Form (n+1))) (b : Form n)
    (lb : b ∈ (lower sys).map boundary) (ub : b ∈ (upper sys).map boundary) (y : Fin n → K) :
    Satisfies (fixedProjection sys b) y ↔ Satisfies (eliminate sys) y := by
  rw [projected]
  obtain ⟨l,hl,elb⟩ := List.mem_map.mp lb
  obtain ⟨u,hu,eub⟩ := List.mem_map.mp ub
  simp only [fixedProjection,Satisfies,List.mem_append,List.mem_map]
  constructor
  · intro h
    refine ⟨fun p hp => h _ (Or.inl (Or.inl ⟨p,hp,rfl⟩)),?_⟩
    intro p hp r hr
    exact (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inl (Or.inr ⟨p,hp,rfl⟩)))).trans
      (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inr ⟨r,hr,rfl⟩)))
  · rintro ⟨hz,hp⟩ _ ((⟨p,h,rfl⟩|⟨p,h,rfl⟩)|⟨r,h,rfl⟩)
    · exact hz p h
    · rw [eval_difference, ←eub]
      exact sub_nonneg.mpr (hp _ h u hu)
    · rw [eval_difference, ←elb]
      exact sub_nonneg.mpr (hp l hl _ h)

/-- Materialize coefficients so back-substitution and the next projection share
their values rather than evaluating nested closures repeatedly. -/
def materialize {n} (p : Form n) : Form n :=
  let v := Vector.ofFn p.coeff
  ⟨p.constant, fun i => v[i.val]⟩

@[simp] theorem materialize_eq {n} (p : Form n) : materialize p = p := by
  cases p
  simp [materialize]

/-- Deduplicate each projection and substitute any known equality first. -/
def compactProjection {n} (sys : List (Form (n+1))) :=
  let l := (lower sys).map boundary
  let u := (upper sys).map boundary
  (match l.find? (fun p => decide (p ∈ u)) with
    | some b => fixedProjection sys b
    | none => eliminate sys).map materialize |>.eraseDups

omit [IsStrictOrderedRing K] in
private theorem sat_eraseDups {n} (s : List (Form n)) (y : Fin n → K) :
    Satisfies s.eraseDups y ↔ Satisfies s y := by simp [Satisfies]

theorem compactProjection_correct {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (compactProjection sys) y ↔ Satisfies (eliminate sys) y := by
  unfold compactProjection
  simp only [sat_eraseDups]
  have hmap (l : List (Form n)) : l.map materialize = l := by induction l <;> simp [*]
  rw [hmap]
  split
  next b h =>
    exact fixedProjection_correct _ _ (List.mem_of_find?_eq_some h)
      (of_decide_eq_true (List.find?_some (p := fun p => decide (p ∈ (upper sys).map boundary)) h)) _
  next => rfl

def readPoint {n} (v : Vector ℚ n) (i : Fin n) := v[i.val]

/-- Store each reconstructed rational point so the next substitution shares
its coordinates. -/
def solveVector : {n : ℕ} → List (Form n) → Option (Vector ℚ n)
  | 0, sys => if sys.all (fun p => decide (0 ≤ p.constant)) then some #v[] else none
  | _+1, sys => (solveVector (compactProjection sys)).map fun y =>
    Vector.ofFn (extend sys (readPoint y))

/-- Fourier–Motzkin elimination, returning rational values for every variable
when feasible. All data operations use executable rational arithmetic. -/
def solve {n} (sys : List (Form n)) : Option (Fin n → ℚ) := (solveVector sys).map readPoint

private theorem solve_zero (sys : List (Form 0)) :
    solve sys = if sys.all (fun p => decide (0 ≤ p.constant)) then some Fin.elim0 else none := by
  simp only [solve,solveVector]
  split
  · apply congrArg some
    exact Subsingleton.elim _ _
  · rfl

private theorem solve_succ {n} (sys : List (Form (n+1))) :
    solve sys = (solve (compactProjection sys)).map (extend sys) := by
  simp only [solve,solveVector,Option.map_map]
  congr 1
  funext x i
  simp [readPoint]

theorem solve_sound : ∀ {n} (sys : List (Form n)) (x : Fin n → ℚ),
    solve sys = some x → Satisfies sys x := by
  intro n
  induction n with
  | zero =>
    intro sys x h p hp
    simp only [solve_zero] at h
    split at h
    next ok =>
      have c := List.all_eq_true.mp ok p hp
      simpa [eval] using (of_decide_eq_true c : 0 ≤ p.constant)
    next => contradiction
  | succ n ih =>
    intro sys x h
    simp only [solve_succ,Option.map_eq_some_iff] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact extend_correct sys y ((compactProjection_correct _ _).mp (ih _ _ hy))

theorem solve_complete {n} (sys : List (Form n)) (h : Feasible K sys) : (solve sys).isSome := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    have all : sys.all (fun p => decide (0≤p.constant)) := by
      apply List.all_eq_true.mpr
      intro p hp
      have z : (0:K)≤p.constant := by simpa [eval] using hx p hp
      exact decide_eq_true (by exact_mod_cast z)
    simp [solve_zero,all]
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    simpa [solve_succ] using ih (compactProjection sys) ⟨_,(compactProjection_correct _ _).mpr (eliminate_correct sys x hx)⟩

theorem solve_correct {n} (sys : List (Form n)) : (solve sys).isSome ↔ Feasible K sys := by
  refine ⟨?_,solve_complete sys⟩
  intro h
  cases eq : solve sys with
  | none => simp [eq] at h
  | some x =>
    refine ⟨fun i => (x i : K),?_⟩
    intro p hp
    have ok := solve_sound sys x eq p hp
    unfold eval at ok ⊢
    have castOk : (0:K) ≤ ((p.constant + ∑ i,p.coeff i*x i : ℚ) : K) := by exact_mod_cast ok
    change 0 ≤ (Rat.castHom K) (p.constant + ∑ i,p.coeff i*x i) at castOk
    simpa only [map_add,map_sum,map_mul,Rat.coe_castHom] using castOk

end BallierStein.Balance
