module
public import SolvedProblems.KazhdanLusztigMoves
public import SolvedProblems.KazhdanLusztigKernel
public import Mathlib.Algebra.Polynomial.Basic

/-! The two-graph mask selection rule of §2, for arbitrary Coxeter groups.
The first minor may use any order of the slots. The second graph uses
the order lower, routed, bare, and lexicographic order in each block. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open scoped Classical
open Moves

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S)

def descents : {k : ℕ} → (Fin k → S) → Mask k → Mask k
  | 0, _, _ => Fin.elim0
  | _+1, v, a => Fin.cons (lastDown cs v a) (descents (v ∘ Fin.succ) (a ∘ Fin.succ))

def allPaths {L : ℕ} (jump : S → S → ZMod L) :
    {k : ℕ} → (Fin k → S) → Mask k → Mask k → List (ZMod L)
  | 0, _, _, _ => [0]
  | _+1, v, B, f =>
    let rest := allPaths jump (v ∘ Fin.succ) (B ∘ Fin.succ) (f ∘ Fin.succ)
    if B 0 then
      if f 0 then Paths.combine rest (Paths.paths jump (v ∘ Fin.succ) (f ∘ Fin.succ) (v 0))
      else []
    else rest

theorem descent_paths {L : ℕ} [NeZero L] (jump : S → S → ZMod L) (a f : Mask n) :
    allPaths jump w (descents cs w a) f = Paths.families cs jump w a f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allPaths,descents,Paths.families]
    simp [Function.comp_def,Fin.cons_succ]
    rw [ih]

variable (M) [LinearOrder (Slot w)]

/-- A largest unbalanced first minor, including the empty one at rank zero. -/
structure Choice where
  J : Set (Slot w)
  rows : J ↪ Row w
  unbalanced : let := Fintype.ofFinite J
               ((graph M w).minor J rows).Unbalanced
  maximal : ∀ T, (graph M w).Admissible T → Nat.card T ≤ Nat.card J

theorem has_choice : Nonempty (Choice M w) := by
  have h := (graph M w).basis_selected (even M w)
  obtain ⟨r,hr⟩ := h.1
  exact ⟨⟨_,r,hr,fun T ht => (h.2 T ht).1⟩⟩

variable {M} (g : Choice M w)
abbrev Color := {p : Slot w // p ∉ g.J}

def target (p : Color w g) (h : Option g.J) : Slot w :=
  match h with
  | none => p.val
  | some i => i.val

/-- In-place replacement of a pivot column. The sign in copies accounts
for moving the appended column into the position of the omitted pivot. -/
def replaced (p : Color w g) (h : Option g.J) : Square g.J Empty (modulus M w) :=
  let col := fun j : g.J => if h = some j then p.val else j.val
  { Edge := fun i j => (graph M w).Edge (g.rows i) (col j)
    finite := fun i j => (graph M w).finite (g.rows i) (col j)
    phase := fun i j => (graph M w).phase (g.rows i) (col j)
    color := fun _ _ _ => none }

def copies (p : Color w g) (h : Option g.J) : List (Phase M w) :=
  let := Fintype.ofFinite g.J
  let A := replaced w g p h
  let sign : Phase M w := if h.isSome then ↑(modulus M w / 2) else 0
  (Finset.univ : Finset A.Matching).toList.map fun m => A.total m + sign

def labels (i j : S) : Phase M w := Paths.label (modulus M w) (M i j)

def routed (a f : Mask n) : List (Phase M w × Option (Color w g)) :=
  let := Fintype.ofFinite g.J
  let := Fintype.ofFinite (Color w g)
  (Finset.univ : Finset (Color w g)).toList.flatMap fun p =>
    (Finset.univ : Finset (Option g.J)).toList.flatMap fun h =>
      let slot := (target w g p h).val
      if slot.1 = descents cs w a then
        (Paths.combine (copies w g p h) (allPaths (labels w (M := M)) w slot.2.1 f)).map
          fun j => (j,some p)
      else []

variable (u : W) (d : ℕ)

structure Col where
  block : Fin 3
  mask : Mask n
  ends : endpoint cs w mask = u
  grade : if block = 0 then degree cs w mask < d else degree cs w mask = d

def key (a : Col cs w u d) : Fin 3 ×ₗ List Bool :=
  toLex (a.block,List.ofFn (a.mask ∘ Fin.revPerm))

omit [LinearOrder (Slot w)] in
theorem key_inj : Function.Injective (key cs w u d) := by
  rintro ⟨i,a,h,e⟩ ⟨j,b,k,g'⟩ eq
  obtain ⟨rfl,hb⟩ := Prod.mk.inj (congrArg ofLex eq)
  have he := List.ofFn_injective hb
  have : a = b := funext fun i => by simpa using congrFun he (Fin.rev i)
  subst b
  rfl

instance : LinearOrder (Col cs w u d) := LinearOrder.lift' _ (key_inj cs w u d)
instance : Finite (Col cs w u d) := by
  apply Finite.of_injective (fun x : Col cs w u d => (x.block,x.mask))
  rintro ⟨i,a,h,e⟩ ⟨j,b,k,g'⟩ eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

def contributions (f : Fiber cs w u) (a : Col cs w u d) :
    List (Phase M w × Option (Color w g)) :=
  if a.block = 1 then routed cs w g a.mask f.val else
    (Paths.families cs (labels w (M := M)) w a.mask f.val).map fun j => (j,none)

def second : Graph (Fiber cs w u) (Col cs w u d) (Color w g) (modulus M w) where
  Edge f a := Fin (contributions cs w g u d f a).length
  phase f a e := ((contributions cs w g u d f a).get e).1
  color f a e := ((contributions cs w g u d f a).get e).2

def Chosen (a : Mask n) : Prop :=
  ∃ B, (second cs w g u d).Selected B ∧
    ∃ x ∈ B, x.block = 2 ∧ x.mask = a

def maskPolynomial : Polynomial ℤ :=
  ∑ a : Mask n, if Chosen cs w g u (degree cs w a) a then Polynomial.X ^ degree cs w a else 0

end KLMasks.Rule
