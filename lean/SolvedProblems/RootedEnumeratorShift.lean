module

public import SolvedProblems.RootedEnumeratorPositive
public import SolvedProblems.RootedEnumeratorBlocks
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

namespace RootedEnumerator

open Polynomial

noncomputable def scalar (c : ℂ) : AlphabetRing := algebraMap ℂ AlphabetRing c

theorem scalar_ne {c : ℂ} (hc : c ≠ 0) : scalar c ≠ 0 := by
  intro h
  exact hc (congrFun (congrArg Subtype.val h) (0,[]))

/-- Prepending an alphabet to the ordinary variables leaves the distinguished
variable first. This operation preserves sums and products. -/
noncomputable def insert (b : List ℂ) : AlphabetRing →+* AlphabetRing where
  toFun f := ⟨fun p => f.val (p.1,b++p.2),by
    refine ⟨fun z a => ?_,?_⟩
    · simpa only [List.append_assoc] using f.property.1 z (b++a)
    · intro z a
      obtain ⟨p,hp⟩ := f.property.2 z (b.map C ++ a)
      exact ⟨p, by simpa [List.map_map,Function.comp_def] using hp⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem insert_scalar (b : List ℂ) (c : ℂ) : insert b (scalar c) = scalar c := rfl

noncomputable def jump (ζ : ℂ) (n : ℕ) (t : Tree) : ℂ :=
  (n : ℂ) * (if t.size = n then t.numerator ζ else 0)

theorem insert_branch {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (ht : t.size ≤ n) (b : Bool) :
    insert (block ζ 0 n) (branchFunction b t) = branchFunction b t + scalar (jump ζ n t) := by
  apply Subtype.ext
  funext ⟨z,a⟩
  cases b
  · exact insert_block hz t ht [z] a
  · exact insert_block hz t ht [] a

noncomputable def many (b : List ℂ) : ℕ → AlphabetRing →+* AlphabetRing
  | 0 => RingHom.id _
  | k+1 => (insert b).comp (many b k)

theorem many_scalar (b : List ℂ) (c : ℂ) (k : ℕ) : many b k (scalar c) = scalar c := by
  induction k with
  | zero => rfl
  | succ k ih => change insert b (many b k (scalar c)) = _; rw [ih,insert_scalar]

theorem many_branch {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (ht : t.size ≤ n)
    (b : Bool) (k : ℕ) : many (block ζ 0 n) k (branchFunction b t) =
      branchFunction b t + (k : AlphabetRing) * scalar (jump ζ n t) := by
  induction k with
  | zero => simp [many]
  | succ k ih =>
    change insert _ (many _ k (branchFunction b t)) = _
    rw [ih,map_add,map_mul,map_natCast,insert_scalar,insert_branch hz t ht]
    push_cast
    ring

abbrev Branch := Bool × Tree

noncomputable def value (b : Branch) := branchFunction b.1 b.2

noncomputable def branchPoly (ζ : ℂ) (n : ℕ) (b : Branch) : AlphabetRing[X] :=
  C (value b) + X * C (scalar (jump ζ n b.2))

noncomputable def treeProduct (l : Multiset Branch) : AlphabetRing := (l.map value).prod

noncomputable def shiftedProduct (ζ : ℂ) (n : ℕ) (l : Multiset Branch) : AlphabetRing[X] :=
  (l.map (branchPoly ζ n)).prod

theorem shifted_eval {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (l : Multiset Branch)
    (hl : ∀ b ∈ l, b.2.size ≤ n) (k : ℕ) :
    (shiftedProduct ζ n l).eval (k : AlphabetRing) = many (block ζ 0 n) k (treeProduct l) := by
  induction l using Multiset.induction_on with
  | empty => simp [shiftedProduct,treeProduct]
  | cons b l ih =>
    simp only [shiftedProduct,treeProduct,Multiset.map_cons,Multiset.prod_cons,eval_mul,map_mul]
    exact congrArg₂ (·*·) (by simpa only [branchPoly,value,eval_add,eval_mul,eval_X,eval_C] using (many_branch hz b.2 (hl b (Multiset.mem_cons_self ..)) b.1 k).symm)
      (ih (fun x hx => hl x (Multiset.mem_cons_of_mem hx)))

theorem shifted_eq {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (l r : Multiset Branch)
    (hl : ∀ b ∈ l, b.2.size ≤ n) (hr : ∀ b ∈ r, b.2.size ≤ n) (s : ℂ)
    (he : treeProduct l = scalar s * treeProduct r) :
    shiftedProduct ζ n l = C (scalar s) * shiftedProduct ζ n r := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := AlphabetRing))).mono
  rintro _ ⟨k,rfl⟩
  change _ = Polynomial.eval _ _
  rw [shifted_eval hz l hl,eval_mul,eval_C,shifted_eval hz r hr,he,map_mul,many_scalar]

end RootedEnumerator
