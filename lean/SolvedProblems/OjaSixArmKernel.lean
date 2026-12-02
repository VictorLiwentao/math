module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section
namespace OjaSixArm

/-- Polarization of two observed distances and their mutual distance. -/
def polar (r s d : ℝ) : ℝ := (r^2+s^2-d^2)/2

/-- The three-observation metric Oja kernel, including zero radii. -/
def mixed (r s t d e f : ℝ) : ℝ :=
  Real.sqrt (5*(r*s*t)^2-(polar r s d*t)^2-(polar r t e*s)^2-
    (polar s t f*r)^2+2*polar r s d*polar r t e*polar s t f)

private theorem repeat₁ {r t : ℝ} (hr : 0≤r) (ht : 0≤t) (e : ℝ) :
    mixed r r t 0 e e = 2*r*r*t := by
  unfold mixed
  rw [show 5*(r*r*t)^2-(polar r r 0*t)^2-(polar r t e*r)^2-
    (polar r t e*r)^2+2*polar r r 0*polar r t e*polar r t e = (2*r*r*t)^2 by unfold polar; ring]
  exact Real.sqrt_sq (by positivity)

theorem perm₁ (r s t d e f : ℝ) : mixed s r t d f e=mixed r s t d e f := by
  unfold mixed polar
  congr 1
  ring

theorem perm₂ (r s t d e f : ℝ) : mixed r t s e d f=mixed r s t d e f := by
  unfold mixed polar
  congr 1
  ring

private theorem repeat₂ {r t : ℝ} (hr : 0≤r) (ht : 0≤t) (d : ℝ) :
    mixed r t r d 0 d = 2*r*r*t := by rw [←perm₂,repeat₁ hr ht]

private theorem repeat₃ {r t : ℝ} (hr : 0≤r) (ht : 0≤t) (d : ℝ) :
    mixed t r r d d 0 = 2*r*r*t := by rw [←perm₁,repeat₂ hr ht]

abbrev Arm := Fin 6
abbrev Triple := Arm × Arm × Arm

def radius (r ρ : ℝ) (i : Arm) := if i=0 then r else ρ
def baseDistance (i j : Arm) : ℝ := if i=j then 0 else 2

def baseCost (r ρ : ℝ) (t : Triple) : ℝ :=
  mixed (radius r ρ t.1) (radius r ρ t.2.1) (radius r ρ t.2.2)
    (baseDistance t.1 t.2.1) (baseDistance t.1 t.2.2) (baseDistance t.2.1 t.2.2)

/-- Average over all ordered samples from the six uniformly weighted bases. -/
def collapsed (r ρ : ℝ) : ℝ := (∑ t : Triple, baseCost r ρ t)/216

inductive Kind
  | allSpecial | allOrdinary | twoSpecial | oneSpecial | repeatedOrdinary
  | distinctSpecial | distinctOrdinary
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.allSpecial,.allOrdinary,.twoSpecial,.oneSpecial,.repeatedOrdinary,.distinctSpecial,.distinctOrdinary}
  complete k := by cases k <;> decide

def kind (t : Triple) : Kind :=
  let (i,j,k) := t
  if i=j then
    if i=k then (if i=0 then .allSpecial else .allOrdinary)
    else if i=0 then .twoSpecial else if k=0 then .oneSpecial else .repeatedOrdinary
  else if i=k then
    if i=0 then .twoSpecial else if j=0 then .oneSpecial else .repeatedOrdinary
  else if j=k then
    if j=0 then .twoSpecial else if i=0 then .oneSpecial else .repeatedOrdinary
  else if i=0 ∨ j=0 ∨ k=0 then .distinctSpecial else .distinctOrdinary

def multiplicity : Kind → ℕ
  | .allSpecial => 1
  | .allOrdinary => 5
  | .twoSpecial | .oneSpecial => 15
  | .repeatedOrdinary | .distinctSpecial | .distinctOrdinary => 60

private theorem count (k : Kind) :
    (Finset.univ.filter (fun t : Triple => kind t=k)).card = multiplicity k := by
  cases k <;> decide

def payoff (r ρ : ℝ) : Kind → ℝ
  | .allSpecial => 2*r*r*r
  | .allOrdinary | .repeatedOrdinary => 2*ρ*ρ*ρ
  | .twoSpecial => 2*r*r*ρ
  | .oneSpecial => 2*ρ*ρ*r
  | .distinctSpecial => mixed r ρ ρ 2 2 2
  | .distinctOrdinary => mixed ρ ρ ρ 2 2 2

private theorem payoff_eq {r ρ : ℝ} (hr : 0≤r) (hρ : 0≤ρ) (t : Triple) :
    baseCost r ρ t=payoff r ρ (kind t) := by
  rcases t with ⟨i,j,k⟩
  by_cases a : i=j <;> by_cases b : i=k <;> by_cases c : j=k <;>
    by_cases x : i=0 <;> by_cases y : j=0 <;> by_cases z : k=0 <;>
    simp_all [baseCost,kind,payoff,radius,baseDistance,repeat₁,repeat₂,repeat₃]
  all_goals first | exact perm₁ .. | exact (perm₂ ..).trans (perm₁ ..)

private theorem weighted (f : Kind → ℝ) :
    (∑ t : Triple, f (kind t)) = ∑ k : Kind, (multiplicity k : ℝ)*f k := by
  calc
    _ = ∑ t : Triple, ∑ k : Kind, if kind t=k then f k else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [←Finset.sum_filter]
      simp [count]

def repeated (r ρ : ℝ) : ℝ := 2*(r^3+15*r^2*ρ+15*r*ρ^2+65*ρ^3)

theorem collapsed_formula {r ρ : ℝ} (hr : 0≤r) (hρ : 0≤ρ) :
    collapsed r ρ=(repeated r ρ+60*mixed r ρ ρ 2 2 2+60*mixed ρ ρ ρ 2 2 2)/216 := by
  unfold collapsed
  simp_rw [payoff_eq hr hρ]
  rw [weighted]
  have h : (Finset.univ : Finset Kind) =
      {.allSpecial,.allOrdinary,.twoSpecial,.oneSpecial,.repeatedOrdinary,.distinctSpecial,.distinctOrdinary} := by decide
  rw [h]
  simp [multiplicity,payoff,repeated]
  ring

theorem collapsed_hub : collapsed 1 1 = 192/216 := by
  rw [collapsed_formula (by norm_num) (by norm_num)]
  norm_num [repeated,mixed,polar]

theorem cubic (s : ℝ) : repeated (1-s) (1+s) = 2*(96+192*s+168*s^2+64*s^3) := by
  unfold repeated
  ring

private theorem repeated_mono {r R ρ P : ℝ} (hr : 0≤r) (hρ : 0≤ρ) (h₁ : r≤R) (h₂ : ρ≤P) :
    repeated r ρ ≤ repeated R P := by
  unfold repeated
  have hR := hr.trans h₁
  gcongr <;> positivity

/-- A uniform strict gap away from the first hub, including branch bases,
pendants and both core edge types. -/
theorem collapsed_growth {r ρ : ℝ} (hr : 0≤r) (hρ : 1<ρ) (htri : 2≤r+ρ) :
    collapsed 1 1 < collapsed r ρ := by
  let s := min (ρ-1) 1
  have hs : 0<s := lt_min (by linarith) (by norm_num)
  have hs₁ : s≤1 := min_le_right _ _
  have hr' : 1-s≤r := by
    by_cases small : ρ-1≤1
    · dsimp [s]; rw [min_eq_left small]; linarith
    · dsimp [s]; rw [min_eq_right (le_of_not_ge small)]; linarith
  have hρ' : 1+s≤ρ := by have := min_le_left (ρ-1) 1; dsimp [s]; linarith
  have rep := repeated_mono (r:=1-s) (ρ:=1+s) (by linarith) (by linarith) hr' hρ'
  rw [cubic] at rep
  rw [collapsed_hub,collapsed_formula hr (by linarith)]
  have hn₁ : 0≤mixed r ρ ρ 2 2 2 := Real.sqrt_nonneg _
  have hn₂ : 0≤mixed ρ ρ ρ 2 2 2 := Real.sqrt_nonneg _
  have h₃ : 0≤s^3 := by positivity
  nlinarith [sq_nonneg s]

/-- At δ=1/100 the intermediate base has greater expected cost, hence smaller
depth, than the far hub. -/
theorem collapsed_reversal : collapsed (101/100) (101/100) < collapsed 0 2 := by
  rw [collapsed_formula (by norm_num) (by norm_num),collapsed_formula (by norm_num) (by norm_num)]
  have h₁ : mixed (101/100) (101/100) (101/100) 2 2 2 < 2 := by
    unfold mixed polar
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  have h₂ : 16 < mixed 2 2 2 2 2 2 := by
    unfold mixed polar
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h₃ : 0 ≤ mixed 0 2 2 2 2 2 := Real.sqrt_nonneg _
  norm_num [repeated] at *
  linarith

end OjaSixArm

