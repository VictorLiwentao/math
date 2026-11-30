module

public import SolvedProblems.RainbowLevels
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace RainbowChoice
noncomputable section
open Classical

universe u
variable {A : Type u} {H : Type u} [Group H]

/-- A support is a finite set of atoms. The symmetry group may already be
the pointwise stabilizer of the support of the original family or graph. -/
def Fixes (ρ : H →* Equiv.Perm A) (E : Finset A) (g : H) : Prop :=
  ∀ a ∈ E, ρ g a = a

def Supported (ρ : H →* Equiv.Perm A) (P : H → Prop) : Prop :=
  ∃ E : Finset A, ∀ g, Fixes ρ E g → P g

theorem fixed_zpow (ρ : H →* Equiv.Perm A) {E : Finset A} {g : H}
    (h : Fixes ρ E g) (i : ℤ) : Fixes ρ E (g^i) := by
  intro a ha
  rw [map_zpow]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (h a ha) i

/-- Finite intersections of support requirements still have finite support. -/
theorem supported_finite (ρ : H →* Equiv.Perm A) {I : Type*} [Finite I] (P : I → H → Prop)
    (h : ∀ i, Supported ρ (P i)) : Supported ρ (fun g => ∀ i, P i g) := by
  letI := Fintype.ofFinite I
  choose e he using h
  refine ⟨Finset.univ.biUnion e,fun g hg i => he i g ?_⟩
  exact fun a ha => hg a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

def Within {X : Type*} (m : ℕ) (Z : Set X) (F : Finset X) : Prop := F.card = m ∧ (F : Set X) ⊆ Z

/-- Multiplicity bounded by b, tested on actual m-subsets of the carrier. -/
def BoundOn {X C : Type*} (m b : ℕ) (Z : Set X) (c : Finset X → C) : Prop :=
  ∀ (B : Finset (Finset X)), (∀ F ∈ B, Within m Z F) →
    (∀ F ∈ B, ∀ F' ∈ B, c F = c F') → B.card ≤ b

theorem boundOn_of_two {X C : Type*} {c : Finset X → C} (h : BoundedTwo c)
    (m : ℕ) {b : ℕ} (hb : 2 ≤ b) (Z : Set X) : BoundOn m b Z c := by
  intro B _ mono
  by_contra e
  have large : 2 < B.card := lt_of_le_of_lt hb (Nat.lt_of_not_ge e)
  obtain ⟨a,b',c',ha,hb',hc',ab,ac,bc⟩ := Finset.two_lt_card_iff.mp large
  rcases h a b' c' (mono a ha b' hb') (mono a ha c' hc') with h|h|h <;> contradiction

/-- Global bounded rainbow Ramsey principle on smooth, supported carriers.
Color names can move: finite support is required only of their equality
relation on the m-element subsets of the carrier. -/
def GlobalRainbow (ρ : H →* Equiv.Perm A) (m b : ℕ) : Prop :=
  ∀ (X C : Type u) (σ : H →* Equiv.Perm X) (Z : Set X) (c : Finset X → C),
    Z.Infinite → (∀ x ∈ Z, Supported ρ (fun g => σ g x = x)) →
    Supported ρ (fun g => ∀ x ∈ Z, σ g x ∈ Z) → BoundOn m b Z c →
    Supported ρ (fun g => ∀ F F', Within m Z F → Within m Z F' → c F = c F' →
      c (F.map (σ g).toEmbedding) = c (F'.map (σ g).toEmbedding)) →
    ∃ Y ⊆ Z, Y.Infinite ∧ Supported ρ (fun g => ∀ x ∈ Y, σ g x ∈ Y) ∧
      ∀ F F', Within m Y F → Within m Y F' → c F = c F' → F = F'

/-- Countable families of finite nonempty, smooth H-sets have supported
choice functions, with one common finite support for every coordinate. -/
def FiniteChoice (ρ : H →* Equiv.Perm A) : Prop :=
  ∀ (D : ℕ → Type u) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (σ : ∀ i, H →* Equiv.Perm (D i)),
    (∀ i (x : D i), Supported ρ (fun g => σ i g x = x)) →
    ∃ f : ∀ i, D i, Supported ρ (fun g => ∀ i, σ i g (f i) = f i)

namespace Prefix
variable (D : ℕ → Type u)

abbrev K := ∀ i, Equiv.Perm (D i)

def cut (n : ℕ) : K D →* K D where
  toFun g i := if i < n then g i else 1
  map_one' := by ext i x; by_cases h : i < n <;> simp [h]
  map_mul' x y := by ext i z; by_cases h : i < n <;> simp [h]

def tower : Tower (K D) where
  cut := cut D
  restrict {l n} h g := by
    funext i
    by_cases hi : i < l
    · simp only [cut,MonoidHom.coe_mk,OneHom.coe_mk,hi,lt_of_lt_of_le hi h,ite_true]
    · simp only [cut,MonoidHom.coe_mk,OneHom.coe_mk,hi,ite_false]

def action (σ : ∀ i, H →* Equiv.Perm (D i)) : H →* K D where
  toFun g i := σ i g
  map_one' := funext (fun i => (σ i).map_one)
  map_mul' g h := funext (fun i => (σ i).map_mul g h)

def frameAction (σ : ∀ i, H →* Equiv.Perm (D i)) : H →* Equiv.Perm (Tower.Point (K D)) where
  toFun g := (tower D).move (action D σ g)
  map_one' := by
    apply Equiv.ext; rintro ⟨i,x⟩
    change (i,(cut D i (action D σ 1))*x) = (i,x)
    rw [map_one,map_one,one_mul]
  map_mul' g h := by
    apply Equiv.ext; rintro ⟨i,x⟩
    change (i,cut D i (action D σ (g*h))*x) = (i,cut D i (action D σ g)*(cut D i (action D σ h)*x))
    rw [map_mul,map_mul,mul_assoc]

def carrier : Set (Tower.Point (K D)) := {p | cut D p.1 p.2 = p.2}

theorem carrier_infinite : (carrier D).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n,(1 : K D)))
  · exact fun _ _ e => (Prod.mk.inj e).1
  · intro n; exact map_one _

theorem prefix_finite [∀ i, Finite (D i)] (N : ℕ) :
    {z ∈ carrier D | z.1 ≤ N}.Finite := by
  let extend (v : (i : Fin N) → Equiv.Perm (D i)) : K D :=
    fun i => if h : i < N then v ⟨i,h⟩ else 1
  let box := Set.range (fun p : Fin (N+1) × ((i : Fin N) → Equiv.Perm (D i)) => (p.1.val,extend p.2))
  have hf : box.Finite := Set.finite_range _
  apply hf.subset
  rintro ⟨n,x⟩ ⟨hx,hn⟩
  refine ⟨(⟨n,by omega⟩,fun i => x i),?_⟩
  apply congrArg (Prod.mk n)
  change extend (fun i => x i) = x
  funext i
  dsimp [extend]
  split
  · rfl
  · rename_i h
    have hi : ¬ i < n := by omega
    simpa [carrier,cut,hi] using congrFun hx i

theorem unbounded_levels [∀ i, Finite (D i)] {Y : Set (Tower.Point (K D))}
    (sub : Y ⊆ carrier D) (inf : Y.Infinite) : ∀ n, ∃ z ∈ Y, n < z.1 := by
  intro n
  by_contra e
  push_neg at e
  exact inf ((prefix_finite D n).subset (fun z hz => ⟨sub hz,e z hz⟩))

/-- Strong form: a common finite support fixes each element in every finite
level, not just the selected value in that level. -/
theorem fix_family (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : GlobalRainbow ρ m b) [∀ i, Finite (D i)] (σ : ∀ i, H →* Equiv.Perm (D i))
    (smooth : ∀ i (x : D i), Supported ρ (fun g => σ i g x = x)) :
    Supported ρ (fun g => ∀ i, σ i g = 1) := by
  let T := tower D
  let δ := action D σ
  let τ := frameAction D σ
  have sm (n : ℕ) : Supported ρ (fun g => ∀ i : Fin n, ∀ x : D i, σ i g x = x) :=
    supported_finite ρ _ (fun i => supported_finite ρ _ (smooth i))
  have points (z : Tower.Point (K D)) (_ : z ∈ carrier D) :
      Supported ρ (fun g => τ g z = z) := by
    obtain ⟨E,hE⟩ := sm z.1
    refine ⟨E,fun g hg => ?_⟩
    have fixed : cut D z.1 (δ g) = 1 := by
      funext i; apply Equiv.ext; intro x
      by_cases hi : i < z.1
      · exact (show (if i < z.1 then σ i g else 1) x = x by rw [if_pos hi]; exact hE g hg ⟨i,hi⟩ x)
      · simp [cut,hi]
    change (z.1,cut D z.1 (δ g)*z.2) = z
    simp [fixed]
  have inv (g : H) (z : Tower.Point (K D)) (mem : z ∈ carrier D) : τ g z ∈ carrier D := by
    change cut D z.1 (cut D z.1 (δ g)*z.2) = _
    change cut D z.1 z.2 = z.2 at mem
    rw [map_mul,mem,(show cut D z.1 (cut D z.1 (δ g)) = _ from T.restrict (le_refl _) _)]
    rfl
  obtain ⟨Y,sub,inf,⟨E,stable⟩,rain⟩ := rrt _ _ τ (carrier D) T.color (carrier_infinite D)
    points ⟨∅,fun g _ => inv g⟩ (boundOn_of_two T.color_bounded m hb _) ⟨∅,fun g _ _ _ _ _ eq =>
      T.same_after (δ g) eq⟩
  have unb := unbounded_levels D sub inf
  have rainbow : Tower.Rainbow T.color m Y := fun F F' h₁ h₂ h₃ h₄ => rain F F' ⟨h₁,h₃⟩ ⟨h₂,h₄⟩
  refine ⟨E,fun g hg i => ?_⟩
  obtain ⟨⟨l,x⟩,hx,hl⟩ := unb i
  have stab (j : ℤ) (z : Tower.Point (K D)) (hz : z ∈ Y) : T.move ((δ g)^j) z ∈ Y := by
    rw [←map_zpow]
    exact stable (g^j) (fixed_zpow ρ hg j) z hz
  have fixed := T.rainbow_fixes hm unb rainbow (δ g) stab hx
  simpa [T,tower,cut,δ,action,show i < l from hl] using congrFun fixed i

end Prefix

theorem finite_choice_of_rainbow (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : GlobalRainbow ρ m b) : FiniteChoice ρ := by
  intro D _ _ σ sm
  obtain ⟨E,h⟩ := Prefix.fix_family D ρ hm hb rrt σ sm
  refine ⟨fun i => Classical.choice (inferInstance : Nonempty (D i)),E,fun g hg i => ?_⟩
  rw [h g hg i]; rfl

end
end RainbowChoice
