module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Set.Function
@[expose] public section
noncomputable section
namespace HypergraphFusion
open Set Classical
abbrev D := ℕ → Bool
abbrev Word := Σ n : ℕ,Fin n → Bool
abbrev Level (n : ℕ) := Fin n → Bool
abbrev Stage (n : ℕ) := Level n → Word
abbrev Tree := ∀ n,Stage n

def cut (x : D) (n : ℕ) : Word := ⟨n,fun i => x i⟩
def tip (w : Word) (n : ℕ) : Bool := if h : n<w.1 then w.2 ⟨n,h⟩ else false
def cylinderAt (x : D) (n : ℕ) : Set D := {z | ∀ i<n,z i=x i}
def cyl (w : Word) : Set D := cylinderAt (tip w) w.1
def child (w : Word) (b : Bool) := cut (Function.update (tip w) w.1 b) (w.1+1)
def Refines (u w : Word) := w.1 ≤ u.1 ∧ cyl u ⊆ cyl w

theorem cyl_cut (x : D) (n : ℕ) : cyl (cut x n)=cylinderAt x n := by
  ext z
  change (∀ i<n,z i=tip (cut x n) i) ↔ (∀ i<n,z i=x i)
  constructor <;> intro h i hi <;> simpa [tip,cut,hi] using h i hi

theorem child_subset (w : Word) (b : Bool) : Refines (child w b) w := by
  constructor
  · exact Nat.le_succ _
  · rw [child,cyl_cut]
    intro z h i hi
    simpa [Function.update_of_ne hi.ne] using h i (Nat.lt_succ_of_lt hi)

theorem child_bit {w : Word} {b : Bool} {z : D} (h : z ∈ cyl (child w b)) : z w.1 = b := by
  rw [child,cyl_cut] at h
  simpa using h w.1 (Nat.lt_succ_self _)

theorem refines_trans {u v w : Word} (h : Refines u v) (k : Refines v w) : Refines u w :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩

def address (x : D) (n : ℕ) : Level n := fun i => x i
def parent {n : ℕ} (s : Level (n+1)) : Level n := fun i => s i.castSucc
def GoodTree (T : Tree) := (∀ s,cyl (T 0 s) ⊆ cyl (child (cut (fun _ => false) 0) false)) ∧
  ∀ n s,Refines (T (n+1) s) (child (T n (parent s)) (s (Fin.last n)))

def body (T : Tree) := {x : D | ∀ n,∃ s,x ∈ cyl (T n s)}
def pathWord (T : Tree) (x : D) (n : ℕ) := T n (address x n)
def branch (T : Tree) (x : D) : D := fun i => tip (pathWord T x (i+1)) i

theorem nested {T : Tree} (h : GoodTree T) (x : D) {m n : ℕ} (mn : m≤n) :
    Refines (pathWord T x n) (pathWord T x m) := by
  induction n,mn using Nat.le_induction with
  | base => exact ⟨le_rfl,Subset.rfl⟩
  | succ n _ ih => exact refines_trans (refines_trans (h.2 n (address x (n+1))) (child_subset ..)) ih

theorem lengths {T : Tree} (h : GoodTree T) (x : D) (n : ℕ) : n ≤ (pathWord T x n).1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (h.2 n (address x (n+1))).1

theorem branch_in {T : Tree} (h : GoodTree T) (x : D) (n : ℕ) : branch T x ∈ cyl (pathWord T x n) := by
  intro i hi
  let k := max n (i+1)
  let z := tip (pathWord T x k)
  have hz : z∈cyl (pathWord T x k) := fun _ _ => rfl
  have hn := (nested h x (le_max_left n (i+1))).2 hz i hi
  have h' := (nested h x (le_max_right n (i+1))).2 hz i (Nat.lt_of_succ_le (lengths h x (i+1)))
  exact h'.symm.trans hn

theorem branch_mem {T : Tree} (h : GoodTree T) (x : D) : branch T x ∈ body T :=
  fun n => ⟨address x n,branch_in h x n⟩

theorem branch_injective {T : Tree} (h : GoodTree T) : Function.Injective (branch T) := by
  intro x y eq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev : address x n = address y n := funext fun i => ih i i.isLt
    have bx := child_bit ((h.2 n (address x (n+1))).2 (branch_in h x (n+1)))
    have by' := child_bit ((h.2 n (address y (n+1))).2 (branch_in h y (n+1)))
    change branch T x (T n (address x n)).1=x n at bx
    change branch T y (T n (address y n)).1=y n at by'
    rw [eq,prev] at bx
    exact bx.symm.trans by'

theorem body_rich {T : Tree} (h : GoodTree T) :
    (∃ f : D→D,Function.Injective f ∧ ∀ x,f x ∈ body T) ∧
    (∃ f : D→D,Function.Injective f ∧ ∀ x,f x ∉ body T) := by
  refine ⟨⟨branch T,branch_injective h,branch_mem h⟩,⟨fun x => Nat.rec true (fun i _ => x i),?_,?_⟩⟩
  · intro x y eq; funext i; exact congrFun eq (i+1)
  · intro x hx; obtain ⟨s,hs⟩ := hx 0
    exact Bool.noConfusion (child_bit (h.1 s hs))

theorem cell_has_point {T : Tree} (h : GoodTree T) (n : ℕ) (s : Level n) :
    ∃ z ∈ body T,z ∈ cyl (T n s) := by
  let x := tip (⟨n,s⟩ : Word)
  have ea : address x n=s := funext fun i => by simp [address,x,tip,i.isLt]
  exact ⟨branch T x,branch_mem h x,by simpa [pathWord,ea] using branch_in h x n⟩

theorem level_length {T : Tree} (h : GoodTree T) (n : ℕ) (s : Level n) : n≤(T n s).1 := by
  let x := tip (⟨n,s⟩ : Word)
  have eq : address x n=s := funext fun i => by simp [address,x,tip,i.isLt]
  simpa [pathWord,eq] using lengths h x n

theorem level_unique {T : Tree} (h : GoodTree T) (n : ℕ) {s t : Level n} {z : D}
    (hs : z ∈ cyl (T n s)) (ht : z ∈ cyl (T n t)) : s=t := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have ls := (h.2 n s).2 hs
    have lt := (h.2 n t).2 ht
    have par := ih ((child_subset ..).2 ls) ((child_subset ..).2 lt)
    have bs := child_bit ls
    have bt := child_bit lt
    rw [par] at bs
    exact funext <| Fin.lastCases (bs.symm.trans bt) (fun i => congrFun par i)

end HypergraphFusion
