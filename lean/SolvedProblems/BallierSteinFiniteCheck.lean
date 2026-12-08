module
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BallierStein.FiniteCheck
open DihedralGroup
abbrev Color := DihedralGroup 3

/-- The faithful triangle action. The reflection swaps 0 and 1 and the
rotation is the cycle (0 1 2), corresponding to (12) and (123). -/
def triangle (g : Color) (x : ZMod 3) : ZMod 3 :=
  match g with
  | r i => x+i
  | sr i => 1-(x+i)

def triangleAction : Color →* Equiv.Perm (ZMod 3) where
  toFun g :=
    { toFun := triangle g, invFun := triangle g⁻¹
      left_inv := (by decide : ∀ g : Color, ∀ j, triangle g⁻¹ (triangle g j) = j) g
      right_inv := (by decide : ∀ g : Color, ∀ j, triangle g (triangle g⁻¹ j) = j) g }
  map_one' := by ext j; exact (by decide : ∀ i,triangle 1 i=i) j
  map_mul' x y := by
    ext j
    exact (by decide : ∀ g h : Color,∀ i,triangle (g*h) i=triangle g (triangle h i)) x y j

theorem triangle_bijective : Function.Bijective triangleAction := by
  have inj : Function.Injective triangleAction := by
    intro g h e
    apply (by decide : ∀ g h : Color,(∀ j,triangle g j=triangle h j) → g=h) g h
    exact fun j=>DFunLike.congr_fun e j
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨inj,by norm_num [DihedralGroup.card,Fintype.card_perm,Nat.factorial]⟩

def legal {n : ℕ} (x : DihedralGroup n → Color) : Prop :=
  ∀ g,x (g*sr 0)=x g * sr 0 ∧ x (g*r 1)=x g * r 1

/-- Reading the root color along a normal form gives the only possible color
at that vertex. A global compatibility test can therefore enumerate six roots. -/
def propagate (n : ℕ) (b : Color) : DihedralGroup n → Color
  | r i => b*(r 1)^i.val
  | sr i => (b*sr 0)*(r 1)^i.val

theorem forced [NeZero n] {x : DihedralGroup n → Color} (h : legal x) :
    x=propagate n (x 1) := by
  have walk (g : DihedralGroup n) (m : ℕ) : x (g*(r 1)^m)= x g*(r 1)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_succ,←mul_assoc,(h _).2,ih,mul_assoc]
  funext g
  cases g with
  | r i =>
    simpa [propagate,r_one_pow] using walk 1 i.val
  | sr i =>
    simpa [propagate,r_one_pow, (show x (sr 0) = x 1*sr 0 from by simpa using (h 1).1)] using walk (sr 0) i.val

instance [NeZero n] (x : DihedralGroup n → Color) : Decidable (legal x) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Executable check of all possible root colors against both marked edges. -/
def goodRoots (n : ℕ) [NeZero n] := Finset.univ.filter fun b : Color=>legal (propagate n b)

def rootsEquiv (n : ℕ) [NeZero n] :
    {x : DihedralGroup n→Color // legal x} ≃ (goodRoots n) where
  toFun x := ⟨x.val 1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(forced x.property) ▸ x.property⟩⟩
  invFun r := ⟨propagate n r.val,(Finset.mem_filter.mp r.property).2⟩
  left_inv x := Subtype.ext (forced x.property).symm
  right_inv r := by apply Subtype.ext; change r.val*(DihedralGroup.r 1)^(0 : ZMod n).val=r.val; simp

/-- The marked diagonal image in the square and triangle groups, parametrized
by dihedral normal forms modulo 12. -/
def diagonalFun : DihedralGroup 12 → DihedralGroup 4 × Color
  | r i => (r i.val,r i.val)
  | sr i => (sr i.val,sr i.val)

def diagonal : DihedralGroup 12 →* DihedralGroup 4 × Color where
  toFun := diagonalFun
  map_one' := by decide
  map_mul' := by decide

theorem diagonal_injective : Function.Injective diagonal :=
  (by decide : ∀ a b, diagonalFun a=diagonalFun b → a=b)

theorem diagonal_marks :
    diagonal (r 1)=(r 1,r 1) ∧ diagonal (sr 0)=(sr 0,sr 0) := by decide

theorem diagonal_range :
    diagonal.range=Subgroup.closure ({(r 1,r 1),(sr 0,sr 0)} : Set (DihedralGroup 4 × Color)) := by
  let C := Subgroup.closure ({(r 1,r 1),(sr 0,sr 0)} : Set (DihedralGroup 4 × Color))
  have rt : (r 1,r 1)∈C := Subgroup.subset_closure (by simp)
  have ss : (sr 0,sr 0)∈C := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    have rot (i : ZMod 12) : diagonal (r i)∈C := by
      rw [← ZMod.natCast_zmod_val i,←r_one_pow,map_pow,diagonal_marks.1]
      exact C.pow_mem rt _
    cases g with
    | r i => exact rot i
    | sr i =>
      rw [show (sr i:DihedralGroup 12)=sr 0*r i by simp,map_mul,diagonal_marks.2]
      exact C.mul_mem ss (rot i)
  · apply (Subgroup.closure_le diagonal.range).2
    rintro z hz
    rcases (show z=(r 1,r 1) ∨ z=(sr 0,sr 0) by simpa using hz) with rfl|rfl
    · exact ⟨_,diagonal_marks.1⟩
    · exact ⟨_,diagonal_marks.2⟩

theorem three_counts :
    (goodRoots 4).card=0 ∧ (goodRoots 3).card=6 ∧ (goodRoots 12).card=6 := by decide

theorem coloring_card (n : ℕ) [NeZero n] :
    Nat.card {x : DihedralGroup n → Color // legal x} = (goodRoots n).card := by
  rw [Nat.card_congr (rootsEquiv n)]
  simp

theorem legal_coloring_counts :
    Nat.card {x : DihedralGroup 4 → Color // legal x}=0 ∧
    Nat.card {x : DihedralGroup 3 → Color // legal x}=6 ∧
    Nat.card {x : DihedralGroup 12 → Color // legal x}=6 := by
  simpa only [coloring_card] using three_counts

theorem sizes : Nat.card (DihedralGroup 4)=8 ∧ Nat.card Color=6 ∧ Nat.card diagonal.range=24 := by
  rw [←Nat.card_congr (MonoidHom.ofInjective diagonal_injective).toEquiv]
  norm_num [DihedralGroup.card,Color]

end BallierStein.FiniteCheck
