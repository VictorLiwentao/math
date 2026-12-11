module
public import SolvedProblems.KazhdanLusztigPaths
public import SolvedProblems.KazhdanLusztigSelection
public import Mathlib.Algebra.GCDMonoid.Finset

/-! The first graph in §2. Sites are numbered from the right, so walking
to an earlier letter increases the site index. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open scoped Classical
variable {S : Type*} {n : ℕ} (M : CoxeterMatrix S) (w : Fin n → S)

abbrev Letter := Set.range w

def modulus : ℕ :=
  Nat.lcm 2 (Finset.univ.lcm fun ij : Fin n × Fin n =>
    if M (w ij.1) (w ij.2) = 0 then 1 else 2 * M (w ij.1) (w ij.2))

theorem even : 2 ∣ modulus M w := Nat.dvd_lcm_left _ _

instance : NeZero (modulus M w) := by
  refine ⟨Nat.lcm_ne_zero (by decide) (Finset.lcm_ne_zero_iff.mpr ?_)⟩
  intro ij _
  split <;> simp_all

theorem divisible (i j : Fin n) (h : M (w i) (w j) ≠ 0) : 2 * M (w i) (w j) ∣ modulus M w := by
  apply dvd_trans _ (Nat.dvd_lcm_right _ _)
  apply dvd_trans _ (Finset.dvd_lcm (Finset.mem_univ (i,j)))
  simp [h]

abbrev Phase := ZMod (modulus M w)

def jump (i j : Fin n) : Phase M w := Paths.label (modulus M w) (M (w i) (w j))

def occupied (a : Mask n) := (Finset.univ.filter fun i => a i = true).card

/-- Empty input columns are excluded. Each decoration multiplicity is at
most n by the slot degree equation. -/
abbrev Slot := {p : Mask n × Mask n × (Letter w → Fin (n+1)) //
  0 < occupied p.1 ∧ occupied p.2.1 + (∑ s, (p.2.2 s).val) = occupied p.1}

abbrev Row := {r : Letter w × Mask n × Mask n × (Letter w → Fin (n+2)) //
  occupied r.2.2.1 + (∑ s, (r.2.2.2 s).val) = occupied r.2.1 + 1}

abbrev State := Mask n × (Letter w → ℕ)

def act (p : Slot w) (x : State w) : Option (State w) :=
  if x.1 = p.val.1 then some (p.val.2.1,fun s => x.2 s + (p.val.2.2 s).val) else none

/-- Either skip this possible start or follow each of its incoming labels.
A collision emits a letter or moves left. Both jump choices are retained. -/
def walk (x : State w) : List (Fin n) → (Fin n → List (Phase M w)) →
    List (State w × Phase M w)
  | [], _ => []
  | i :: rest, labels =>
    let pass := walk x rest labels
    let continuations : List (State w × Phase M w) :=
      if x.1 i then
        let s : Letter w := ⟨w i,i,rfl⟩
        let emit : State w := (x.1, fun t => x.2 t + if t = s then 1 else 0)
        (emit,0) :: walk x rest (fun j => [jump M w j i,-jump M w j i])
      else [((Function.update x.1 i true,x.2),0)]
    pass ++ (labels i).flatMap fun a => continuations.map fun y => (y.1,a+y.2)

def move (s : Letter w) (x : State w) :=
  walk M w x (List.finRange n) (fun i => if w i = s.val then [0] else [])

def edges (r : Row w) (p : Slot w) : List (Phase M w) :=
  let x : State w := (r.val.2.1,0)
  let y : State w := (r.val.2.2.1,fun s => (r.val.2.2.2 s).val)
  let after := (move M w r.val.1 x).filterMap fun z =>
    if act w p z.1 = some y then some z.2 else none
  let before := match act w p x with
    | none => []
    | some x' => (move M w r.val.1 x').filterMap fun z =>
        if z.1 = y then some (z.2 + ↑(modulus M w / 2)) else none
  after ++ before

def graph : Graph (Row w) (Slot w) Empty (modulus M w) where
  Edge r p := Fin (edges M w r p).length
  phase r p e := (edges M w r p).get e
  color _ _ _ := none

end KLMasks.Moves
