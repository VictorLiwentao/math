module

public import SolvedProblems.EdgeObstructions
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EdgeAvoidance
open Set

/-- Labels on unordered pairs, always read in increasing order. -/
def edgeImage (f : Labels) (B : Set ℕ) : Set ℝ :=
  {z | ∃ i ∈ B, ∃ j ∈ B, i < j ∧ f i j = z}

theorem avoid {n : ℕ} (f : Labels) (R : Fin n → Relation) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ s : Fin n, ∀ x ∈ edgeImage f B, ∀ y ∈ edgeImage f B,
      ∀ z ∈ edgeImage f B, x ≠ y → x ≠ z → y ≠ z →
      (R s).a*x + (R s).b*y + (R s).c*z ≠ 0 := by
  obtain ⟨t,ht,eqI,inv⟩ := stabilize f R
  refine ⟨range t, infinite_range_of_injective ht.injective, ?_⟩
  intro s x hx y hy z hz xy xz yz
  rcases hx with ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,ij,rfl⟩
  rcases hy with ⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,kl,rfl⟩
  rcases hz with ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,ab,rfl⟩
  exact no_law eqI (inv s) (p:=(i,j)) (q:=(k,l)) (r:=(a,b))
    (ht.lt_iff_lt.mp ij) (ht.lt_iff_lt.mp kl) (ht.lt_iff_lt.mp ab) xy xz yz

abbrev PairIndex := {p : ℕ × ℕ // p.1 < p.2}

def vdwSmall (S : Set ℕ) :=
  ∃ k : ℕ, ∀ a d : ℕ, 0 < d → ¬ ∀ j < k, a+j*d ∈ S

def ramseySmall (E : Set PairIndex) :=
  ¬ ∃ B : Set ℕ, B.Infinite ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ h : i < j, (⟨(i,j),h⟩ : PairIndex) ∈ E

def differenceSmall (D : Set ℕ) :=
  ¬ ∃ B : Set ℕ, B.Infinite ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → j-i ∈ D

def Katetov {α β : Type*} (I : Set α → Prop) (J : Set β → Prop) :=
  ∃ g : β → α, ∀ S, I S → J (g ⁻¹' S)

theorem avoidNat (g : PairIndex → ℕ) :
    ∃ (S B : Set ℕ), vdwSmall S ∧ B.Infinite ∧
      ∀ i ∈ B, ∀ j ∈ B, ∀ h : i < j, g ⟨(i,j),h⟩ ∈ S := by
  let f : Labels := fun i j => if h : i < j then (g ⟨(i,j),h⟩ : ℝ) else 0
  let R : Relation := ⟨1,-2,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨B,inf,free⟩ := avoid f (fun _ : Fin 1 => R)
  let S := {v : ℕ | (v : ℝ) ∈ edgeImage f B}
  refine ⟨S,B,⟨3,?_⟩,inf,?_⟩
  · intro a d pos ap
    have m (i : ℕ) (h : i < 3) : ((a+i*d:ℕ):ℝ) ∈ edgeImage f B := ap i h
    have e := free 0 _ (m 0 (by decide)) _ (m 1 (by decide)) _ (m 2 (by decide))
    have h₁ : a < a + d := by omega
    have h₂ : a + d < a + 2*d := by omega
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e
    apply e (by exact_mod_cast h₁.ne) (by exact_mod_cast (h₁.trans h₂).ne) (by exact_mod_cast h₂.ne)
    dsimp [R]
    push_cast
    ring
  · intro i hi j hj h
    exact ⟨i,hi,j,hj,h,by simp [f,h]⟩

theorem not_katetov_ramsey : ¬ Katetov vdwSmall ramseySmall := by
  rintro ⟨g,w⟩
  obtain ⟨S,B,small,inf,hit⟩ := avoidNat g
  exact w S small ⟨B,inf,hit⟩

theorem not_katetov_difference : ¬ Katetov vdwSmall differenceSmall := by
  rintro ⟨g,w⟩
  obtain ⟨S,B,small,inf,hit⟩ := avoidNat (fun p => g (p.val.2-p.val.1))
  exact w S small ⟨B,inf,hit⟩

end EdgeAvoidance
