module

public import SolvedProblems.RootedEnumeratorModel
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace RootedEnumerator

open Polynomial

abbrev Alphabet := ℂ × List ℂ

/-- A polynomial function of every finite alphabet and distinguished first
variable, compatible with adjoining a final zero. The polynomial-curve
condition is enough to prove that these functions form an integral domain. -/
def Regular (f : Alphabet → ℂ) : Prop :=
  (∀ (z : ℂ) (a : List ℂ), f (z,a++[0]) = f (z,a)) ∧
  ∀ (z : ℂ[X]) (a : List ℂ[X]), ∃ p : ℂ[X], ∀ u : ℂ,
    p.eval u = f (z.eval u,a.map (fun q => q.eval u))

def alphabetRing : Subalgebra ℂ (Alphabet → ℂ) where
  carrier := {f | Regular f}
  algebraMap_mem' c := ⟨fun _ _ => rfl,fun _ _ => ⟨C c,fun _ => by simp⟩⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => ⟨0,by simp⟩⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => ⟨1,by simp⟩⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun z a => congrArg₂ (· + ·) (hf.1 z a) (hg.1 z a),?_⟩
    intro z a
    obtain ⟨p,hp⟩ := hf.2 z a
    obtain ⟨q,hq⟩ := hg.2 z a
    exact ⟨p+q,by intro u; simp [hp,hq]⟩
  mul_mem' {f g} hf hg := by
    refine ⟨fun z a => congrArg₂ (· * ·) (hf.1 z a) (hg.1 z a),?_⟩
    intro z a
    obtain ⟨p,hp⟩ := hf.2 z a
    obtain ⟨q,hq⟩ := hg.2 z a
    exact ⟨p*q,by intro u; simp [hp,hq]⟩

abbrev AlphabetRing := ↥alphabetRing

private theorem pad_regular {f : Alphabet → ℂ} (hf : Regular f) (z : ℂ) (a : List ℂ) (k : ℕ) :
    f (z,a++List.replicate k 0) = f (z,a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ',← List.append_assoc,hf.1,ih]

noncomputable def line (x y : ℂ) : ℂ[X] := C x + X * C (y-x)

private theorem interpolate (a b : List ℂ) (hn : a.length=b.length) :
    ∃ l : List ℂ[X], l.map (fun q => q.eval 0) = a ∧ l.map (fun q => q.eval 1) = b := by
  induction a generalizing b with
  | nil =>
    obtain rfl : b = [] := List.length_eq_zero_iff.mp hn.symm
    exact ⟨[],rfl,rfl⟩
  | cons x a ih =>
    obtain _ | ⟨y,b⟩ := b
    · simp at hn
    · obtain ⟨l,hl,hl'⟩ := ih b (by simpa using hn)
      exact ⟨line x y :: l, by simp [line,hl],by simp [line,hl']⟩

instance : NoZeroDivisors AlphabetRing where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    classical
    by_contra! hn
    have nonzero (F : AlphabetRing) (hF : F ≠ 0) : ∃ x, F.val x ≠ 0 := by
      by_contra! h
      exact hF (Subtype.ext (funext h))
    obtain ⟨⟨x,a⟩,hx⟩ := nonzero f hn.1
    obtain ⟨⟨y,b⟩,hy⟩ := nonzero g hn.2
    let a' := a ++ List.replicate b.length 0
    let b' := b ++ List.replicate a.length 0
    obtain ⟨l,h₀,h₁⟩ := interpolate a' b' (by simp [a',b',add_comm])
    obtain ⟨p,hp⟩ := f.property.2 (line x y) l
    obtain ⟨q,hq⟩ := g.property.2 (line x y) l
    have hp' : p ≠ 0 := by
      intro he
      have hh := hp 0
      rw [he,h₀] at hh
      apply hx
      simpa [line,a',pad_regular f.property] using hh.symm
    have hq' : q ≠ 0 := by
      intro he
      have hh := hq 1
      rw [he,h₁] at hh
      apply hy
      simpa [line,b',pad_regular g.property] using hh.symm
    apply mul_ne_zero hp' hq'
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul,hp,hq,eval_zero]
    exact congrFun (congrArg Subtype.val h) _

instance : CharZero AlphabetRing where
  cast_injective a b h := by
    have eq := congrFun (congrArg Subtype.val h) (0,[])
    exact (Nat.cast_injective (R := ℂ)) eq

instance : IsDomain AlphabetRing := NoZeroDivisors.to_isDomain _

noncomputable def branchFunction (strict : Bool) (t : Tree) : AlphabetRing := by
  let f : Alphabet → ℂ := fun ⟨z,a⟩ => t.eval (if strict then a else z :: a)
  refine ⟨f,?_,?_⟩
  · intro z a
    cases strict with
    | true => exact t.eval_append_zero a
    | false => exact t.eval_append_zero (z :: a)
  · intro z a
    refine ⟨t.eval (if strict then a else z :: a),?_⟩
    intro u
    let φ := Polynomial.evalRingHom u
    cases strict with
    | true => exact (t.eval_map φ a).symm
    | false => exact (t.eval_map φ (z :: a)).symm

theorem branch_apply (b : Bool) (t : Tree) (z : ℂ) (a : List ℂ) :
    (branchFunction b t).val (z,a) = t.eval (if b then a else z :: a) := rfl

end RootedEnumerator
