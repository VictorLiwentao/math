module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

section

namespace RootedEnumerator

/-- A finite rooted tree with a strict/weak flag on each edge. The temporary
index of each child is forgotten by decorated isomorphism. -/
inductive Tree where
  | node (k : ℕ) (strict : Fin k → Bool) (child : Fin k → Tree)

namespace Tree

def size : Tree → ℕ
  | .node _ _ child => (∑ i, (child i).size) + 1

theorem size_pos (t : Tree) : 0 < t.size := by cases t; simp [size]

theorem child_lt (k : ℕ) (s : Fin k → Bool) (t : Fin k → Tree) (i : Fin k) :
    (t i).size < (node k s t).size := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (t j).size)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [size]
  omega

/-- Weighted sum of all increasing vertex assignments to the positions in the
alphabet. A weak child may reuse the root position. A strict child must advance. -/
def eval {R : Type*} [CommSemiring R] : Tree → List R → R
  | .node _ s t, a => ∑ i : Fin a.length, a[i.val]'i.isLt * ∏ j, (t j).eval (a.drop (i.val + (s j).toNat))

@[simp] theorem eval_nil {R : Type*} [CommSemiring R] (t : Tree) : t.eval ([] : List R) = 0 := by
  cases t
  simp [eval]

theorem eval_cons {R : Type*} [CommSemiring R] (k : ℕ) (s : Fin k → Bool) (t : Fin k → Tree) (z : R) (a : List R) :
    (node k s t).eval (z :: a) = z * (∏ j, (t j).eval (if s j then a else z :: a)) + (node k s t).eval a := by
  simp only [eval, List.length_cons, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, zero_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    cases h : s j <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    simp [Fin.val_succ,Nat.succ_add]

theorem eval_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (t : Tree) (a : List R) : t.eval (a.map φ) = φ (t.eval a) := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp
    | cons z a ha =>
      simp only [List.map_cons,eval_cons,ha,map_add,map_mul,map_prod]
      congr 2
      apply Finset.prod_congr rfl
      intro j _
      cases hj : s j with
      | true => simpa [hj] using ih j a
      | false => simpa [hj] using ih j (z :: a)

theorem eval_drop_zero {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval (0 :: a) = t.eval a := by
  cases t
  rw [eval_cons,zero_mul,zero_add]

theorem eval_append_zero {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval (a ++ [0]) = t.eval a := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp [eval_drop_zero]
    | cons x a h =>
      simp only [List.cons_append,eval_cons,h]
      congr 1
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      cases hj : s j with
      | true => simpa [hj] using ih j a
      | false => simpa [hj] using ih j (x :: a)

theorem eval_scale {R : Type*} [CommSemiring R] (t : Tree) (c : R) (a : List R) :
    t.eval (a.map (c * ·)) = c^t.size * t.eval a := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp
    | cons z a ha =>
      simp only [List.map_cons,eval_cons,ha,mul_add]
      congr 1
      have hc (j : Fin k) : (t j).eval (if s j then a.map (c * ·) else c * z :: a.map (c * ·)) =
          c ^ (t j).size * (t j).eval (if s j then a else z :: a) := by
        cases hj : s j with
        | true => simpa [hj] using ih j a
        | false => simpa [hj] using ih j (z :: a)
      simp only [hc,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,size,pow_succ]
      ac_rfl

/-- Two decorated rooted trees are isomorphic if their children can be bijected
with both the edge flags and the recursive rooted isomorphisms preserved. -/
inductive Iso : Tree → Tree → Prop where
  | node {k l s t u v} (e : Fin k ≃ Fin l) (flag : ∀ i, s i = t (e i))
      (below : ∀ i, Iso (u i) (v (e i))) : Iso (node k s u) (node l t v)

theorem Iso.eval_eq {x y : Tree} (h : Iso x y) {R : Type*} [CommSemiring R] (a : List R) :
    x.eval a = y.eval a := by
  induction h generalizing a with
  | node e flags _ ih =>
    simp only [eval]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Fintype.prod_equiv e
    intro j
    rw [flags,ih]

end Tree

end RootedEnumerator

end

section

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

end

section

namespace RootedEnumerator

/-- Assigning all alphabet variables the value one counts the feasible colorings.
One level per vertex always suffices, even when every edge is strict. -/
theorem positive_ones (t : Tree) (m : ℕ) (hm : t.size ≤ m) :
    0 < t.eval (List.replicate m (1 : ℕ)) := by
  induction t generalizing m with
  | node k s t ih =>
    cases m with
    | zero => exact False.elim ((Tree.size_pos _).not_ge hm)
    | succ m =>
      rw [List.replicate_succ,Tree.eval_cons]
      apply Nat.add_pos_left
      rw [one_mul]
      apply Nat.pos_of_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have small := (Tree.child_lt k s t j).trans_le hm
      cases h : s j
      · simpa [List.replicate_succ] using (ih j (m+1) small.le).ne'
      · simpa using (ih j m (Nat.le_of_lt_succ small)).ne'

theorem complex_ones (t : Tree) (m : ℕ) :
    t.eval (List.replicate m (1 : ℂ)) = ((t.eval (List.replicate m (1 : ℕ)) : ℕ) : ℂ) := by
  simpa using t.eval_map (Nat.castRingHom ℂ) (List.replicate m (1 : ℕ))

theorem complex_ones_ne (t : Tree) (m : ℕ) (hm : t.size ≤ m) : t.eval (List.replicate m (1 : ℂ)) ≠ 0 := by
  rw [complex_ones]
  exact Nat.cast_ne_zero.mpr (positive_ones t m hm).ne'

theorem branch_ne_zero (b : Bool) (t : Tree) : branchFunction b t ≠ 0 := by
  intro he
  have h := congrFun (congrArg Subtype.val he) (0,List.replicate t.size 1)
  change t.eval (if b then _ else 0 :: _) = 0 at h
  cases b <;> simp [Tree.eval_drop_zero,complex_ones_ne t t.size le_rfl] at h

/-- The value of a weakly attached child depends on the newly prepended variable. -/
theorem weak_varies (t : Tree) : ∃ a : List ℂ, (branchFunction false t).val (1,a) ≠
    (branchFunction false t).val (0,a) := by
  cases t with
  | node k s t =>
    let m := (Tree.node k s t).size
    let a := List.replicate m (1 : ℂ)
    refine ⟨a,?_⟩
    change (Tree.node k s t).eval (1 :: a) ≠ (Tree.node k s t).eval (0 :: a)
    rw [Tree.eval_drop_zero,Tree.eval_cons,one_mul]
    intro he
    have hz := add_eq_right.mp he
    apply (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)) hz
    have hlt := Tree.child_lt k s t i
    cases hi : s i
    · exact complex_ones_ne (t i) (m+1) (by omega)
    · exact complex_ones_ne (t i) m hlt.le

/-- The same edge flag is necessary for two branch functions to agree up to
a nonzero scalar. Setting the distinguished variable to zero recovers the
ordinary tree enumerators. -/
theorem proportional_branches (s t : Bool) (x y : Tree) (c : ℂ) (hc : c ≠ 0)
    (h : branchFunction s x = algebraMap ℂ AlphabetRing c * branchFunction t y) :
    s = t ∧ ∀ a : List ℂ, x.eval a = c * y.eval a := by
  have eq (z : ℂ) (a : List ℂ) : x.eval (if s then a else z :: a) =
      c * y.eval (if t then a else z :: a) := congrFun (congrArg Subtype.val h) (z,a)
  refine ⟨?_,?_⟩
  · cases s <;> cases t
    · rfl
    · obtain ⟨a,ha⟩ := weak_varies x
      exact False.elim (ha ((eq 1 a).trans (eq 0 a).symm))
    · obtain ⟨a,ha⟩ := weak_varies y
      exact False.elim (ha (mul_left_cancel₀ hc ((eq 1 a).symm.trans (eq 0 a))))
    · rfl
  · intro a
    cases s <;> cases t <;> simpa [Tree.eval_drop_zero] using eq 0 a

end RootedEnumerator

end

section

namespace RootedEnumerator

open Polynomial

/-- A polynomial antiderivative for the difference between a value at `x` and
at `ζx`, omitting the resonant term of degree `n`. -/
noncomputable def geometricIntegral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range n, monomial i (h.coeff i / (1-ζ^i))

theorem coefficient_integral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) (i : ℕ) :
    (geometricIntegral ζ n h).coeff i = if i < n then h.coeff i / (1-ζ^i) else 0 := by
  classical
  simp [geometricIntegral,finsetSum_coeff,coeff_monomial,eq_comm]

theorem degree_integral_le (ζ : ℂ) (n : ℕ) (h : ℂ[X]) :
    (geometricIntegral ζ n h).natDegree ≤ h.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coefficient_integral,coeff_eq_zero_of_natDegree_lt hi]

theorem eval_integral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) (u : ℂ) :
    (geometricIntegral ζ n h).eval u = ∑ i ∈ Finset.range n, (h.coeff i / (1-ζ^i)) * u^i := by
  simp [geometricIntegral,eval_finsetSum]

theorem integral_step {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (h : ℂ[X])
    (hh : h.natDegree ≤ n) (hzero : h.coeff 0 = 0) (u : ℂ) :
    (geometricIntegral ζ n h).eval u - (geometricIntegral ζ n h).eval (ζ*u) =
      h.eval u - h.coeff n * u^n := by
  rw [eval_integral,eval_integral,← Finset.sum_sub_distrib,eval_eq_sum_range' (n := n+1) (by omega) u,
    Finset.sum_range_succ,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    simp [hzero]
  · have hne : 1-ζ^i ≠ 0 := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hi₀ (Finset.mem_range.mp hi)).symm
    rw [mul_pow]
    field_simp

/-- Appending the prescribed constant fixes the polynomial's value at one. -/
noncomputable def normalize (p : ℂ[X]) (a : ℂ) : ℂ[X] := p + C (a - p.eval 1)

theorem normalize_at_one (p : ℂ[X]) (a : ℂ) : (normalize p a).eval 1 = a := by
  simp [normalize]

theorem normalize_step (p : ℂ[X]) (a u v : ℂ) :
    (normalize p a).eval u - (normalize p a).eval v = p.eval u - p.eval v := by
  simp [normalize]

theorem normalize_coeff_pos (p : ℂ[X]) (a : ℂ) {d : ℕ} (hd : d ≠ 0) :
    (normalize p a).coeff d = p.coeff d := by simp [normalize,coeff_C,hd]

theorem degree_normalize_le (p : ℂ[X]) (a : ℂ) : (normalize p a).natDegree ≤ p.natDegree := by
  exact (natDegree_add_le ..).trans (by simp)

end RootedEnumerator

end

section

namespace RootedEnumerator

open Polynomial

/-- The ordered alphabet of consecutive powers beginning at position `start`. -/
noncomputable def block (ζ : ℂ) (start : ℕ) : ℕ → List ℂ
  | 0 => []
  | m+1 => ζ^start :: block ζ (start+1) m

namespace Tree

noncomputable def leading (ζ : ℂ) (x : Tree) : ℂ :=
  x.rec (motive := fun _ => ℂ) (fun k s t child =>
    (∏ j, child j * (ζ^(s j).toNat)^(t j).size) / (1-ζ^(node k s t).size))

noncomputable def numerator (ζ : ℂ) (x : Tree) : ℂ :=
  x.casesOn (fun _ s t => ∏ j, (t j).leading ζ * (ζ^(s j).toNat)^(t j).size)

theorem leading_eq (t : Tree) (ζ : ℂ) : t.leading ζ = t.numerator ζ / (1-ζ^t.size) := by cases t; rfl

theorem leading_ne {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree)
    (ht : t.size < n) : t.leading ζ ≠ 0 := by
  induction t with
  | node k s t ih =>
    have hn := (size_pos (node k s t)).trans ht
    apply div_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact mul_ne_zero (ih j ((child_lt k s t j).trans ht)) (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne')))
    · exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (size_pos _).ne' ht).symm

theorem numerator_ne {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree)
    (ht : t.size ≤ n) : t.numerator ζ ≠ 0 := by
  cases t with
  | node k s t =>
    have hn := (size_pos (node k s t)).trans_le ht
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (leading_ne hz _ ((child_lt k s t j).trans_le ht)) (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne')))

end Tree

/-- The root weight and the child polynomials, shifted by one geometric step
on the strict edges, give the contribution of a fixed root position. -/
noncomputable def rootPoly {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) : ℂ[X] :=
  X * ∏ j, (p j).comp (C (ζ^(s j).toNat) * X)

theorem rootPoly_eval {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) (u : ℂ) :
    (rootPoly ζ s p).eval u = u * ∏ j, (p j).eval (ζ^(s j).toNat * u) := by
  simp [rootPoly,eval_prod,eval_comp]

theorem rootPoly_zero {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) :
    (rootPoly ζ s p).coeff 0 = 0 := by simp [rootPoly]

theorem rootPoly_top {k : ℕ} (ζ : ℂ) (hz : ζ ≠ 0) (s : Fin k → Bool) (t : Fin k → Tree)
    (p : Fin k → ℂ[X]) (hd : ∀ j, (p j).natDegree = (t j).size)
    (hl : ∀ j, (p j).leadingCoeff = (t j).leading ζ) :
    (rootPoly ζ s p).natDegree = (Tree.node k s t).size ∧
      (rootPoly ζ s p).leadingCoeff = (Tree.node k s t).numerator ζ := by
  let B (j : Fin k) := (p j).comp (C (ζ^(s j).toNat) * X)
  have deg (j) : (B j).natDegree = (t j).size := by
    change ((p j).comp _).natDegree = _
    rw [natDegree_comp,natDegree_C_mul_X _ (pow_ne_zero _ hz),mul_one,hd]
  have nz (j) : B j ≠ 0 := ne_zero_of_natDegree_gt ((deg j).symm ▸ (t j).size_pos)
  have top (j) : (B j).leadingCoeff = (t j).leading ζ * (ζ^(s j).toNat)^(t j).size := by
    have hdeg := natDegree_C_mul_X _ (pow_ne_zero (s j).toNat hz)
    change ((p j).comp _).leadingCoeff = _
    rw [leadingCoeff_comp (hdeg.trans_ne one_ne_zero),leadingCoeff_C_mul_X,hl,hd]
  change ((X * ∏ j, B j).natDegree = _) ∧ ((X * ∏ j, B j).leadingCoeff = _)
  constructor
  · rw [natDegree_mul X_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => nz j),natDegree_X,natDegree_prod Finset.univ B (fun j _ => nz j)]
    simp [deg,Tree.size,add_comm]
  · simp [leadingCoeff_mul,leadingCoeff_prod,top,Tree.numerator]

end RootedEnumerator

end

section

namespace RootedEnumerator

open Polynomial RootedEnumerator.Tree

/-- Evaluating on a terminal segment of the root-of-unity alphabet is polynomial
in the starting power. At the resonant degree there is also a linear term in
the number of remaining positions. -/
structure Profile (ζ : ℂ) (n : ℕ) (t : Tree) (tail : List ℂ) where
  poly : ℂ[X]
  degree : t.size < n → poly.natDegree = t.size
  leading : t.size < n → poly.leadingCoeff = t.leading ζ
  atOne : poly.eval 1 = t.eval tail
  value (a m : ℕ) (h : a+m=n) : t.eval (block ζ a m ++ tail) =
    poly.eval (ζ^a) + (m : ℂ) * (if t.size = n then t.numerator ζ else 0)

theorem response_step {ζ : ℂ} {n k : ℕ} (s : Fin k → Bool) (t : Fin k → Tree) (tail : List ℂ)
    (P : ∀ j, Profile ζ n (t j) tail) (ht : (node k s t).size ≤ n)
    (a m : ℕ) (ham : a+(m+1)=n) :
    (node k s t).eval (block ζ a (m+1) ++ tail) =
    (rootPoly ζ s (fun j => (P j).poly)).eval (ζ^a) + (node k s t).eval (block ζ (a+1) m ++ tail) := by
  rw [rootPoly_eval]
  change (node k s t).eval (ζ^a :: (block ζ (a+1) m ++ tail)) = _
  rw [eval_cons]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  have small := (child_lt k s t j).trans_le ht
  cases h : s j with
  | false =>
    simpa [h,small.ne,block] using (P j).value a (m+1) ham
  | true =>
    simpa [h,small.ne,pow_succ,mul_comm] using (P j).value (a+1) m (by omega)

noncomputable def buildProfile {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (tail : List ℂ)
    (ht : t.size ≤ n) : Profile ζ n t tail := by
  induction t with
  | node k s t ih =>
    let T := node k s t
    let P (j) := ih j ((child_lt k s t j).le.trans ht)
    let H := rootPoly ζ s (fun j => (P j).poly)
    have hsmall (j) := (child_lt k s t j).trans_le ht
    obtain ⟨hdeg,hlc⟩ := rootPoly_top ζ (hz.ne_zero ((size_pos _).trans_le ht).ne') s t
      (fun j => (P j).poly) (fun j => (P j).degree (hsmall j)) (fun j => (P j).leading (hsmall j))
    have degreeH : H.natDegree = T.size := hdeg
    have leadH : H.leadingCoeff = T.numerator ζ := hlc
    let p := normalize (geometricIntegral ζ n H) (T.eval tail)
    have hOne : p.eval 1 = T.eval tail := normalize_at_one ..
    have hcoeff (hsmall : T.size < n) : p.coeff T.size = T.leading ζ := by
      rw [Tree.leading_eq]
      change (normalize _ _).coeff _ = _
      rw [normalize_coeff_pos _ _ T.size_pos.ne',coefficient_integral,ite_eq_left hsmall,← degreeH,coeff_natDegree,leadH]
    have hd (hsmall : T.size < n) : p.natDegree = T.size := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact (degree_normalize_le ..).trans ((degree_integral_le ..).trans degreeH.le)
      · rw [hcoeff hsmall]
        exact leading_ne hz T hsmall
    refine ⟨p,hd,fun h => ?_,hOne,?_⟩
    · rw [← coeff_natDegree,hd h,hcoeff h]
    · intro a m ham
      have hn : H.coeff n = (if T.size = n then T.numerator ζ else 0) := by
        split_ifs with heq
        · rw [← heq,← degreeH,coeff_natDegree,leadH]
        · exact coeff_eq_zero_of_natDegree_lt (degreeH.trans_lt (lt_of_le_of_ne ht heq))
      induction m generalizing a with
      | zero =>
        simp only [add_zero] at ham
        subst a
        simpa [block,hz.pow_eq_one] using hOne.symm
      | succ m ih =>
        rw [response_step s t tail P ht a m ham,ih (a+1) (by omega)]
        have step := integral_step hz H (degreeH.le.trans ht) (rootPoly_zero ..) (ζ^a)
        have one : (ζ^a)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
        rw [one,mul_one,hn] at step
        have step' : p.eval (ζ^a) - p.eval (ζ^(a+1)) =
            H.eval (ζ^a) - (if T.size = n then T.numerator ζ else 0) := by
          rw [pow_succ',normalize_step]
          exact step
        change H.eval (ζ^a) + (p.eval (ζ^(a+1)) + (m : ℂ) * _) = _
        push_cast
        linear_combination -step'

/-- Inserting one full block anywhere in an alphabet fixes every smaller tree
enumerator. At exactly the block size it adds a nonzero constant. -/
theorem insert_block {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (ht : t.size ≤ n)
    (before after : List ℂ) :
    t.eval (before ++ block ζ 0 n ++ after) = t.eval (before ++ after) +
      (n : ℂ) * (if t.size = n then t.numerator ζ else 0) := by
  induction t generalizing before after with
  | node k s t ih =>
    induction before with
    | nil =>
      let P := buildProfile hz (node k s t) after ht
      simpa [P.atOne] using P.value 0 n (by simp)
    | cons x xs hxs =>
      simp only [List.cons_append,eval_cons,hxs,← add_assoc]
      congr 2
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hlt := (child_lt k s t j).trans_le ht
      cases he : s j with
      | true => simpa [he,hlt.ne] using ih j hlt.le xs after
      | false => simpa [he,hlt.ne] using ih j hlt.le (x :: xs) after

end RootedEnumerator

end

section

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

end

section

namespace RootedEnumerator

open Polynomial

def Proportional (p q : AlphabetRing) := ∃ c : ℂ, c ≠ 0 ∧ p = scalar c * q

theorem Proportional.refl (p : AlphabetRing) : Proportional p p :=
  ⟨1,one_ne_zero,by simp [scalar]⟩

theorem Proportional.symm {p q : AlphabetRing} (h : Proportional p q) : Proportional q p := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,by simp [scalar,← mul_assoc,← map_mul,hc]⟩

theorem Proportional.trans {p q r : AlphabetRing} (h : Proportional p q) (h' : Proportional q r) : Proportional p r := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := h'
  exact ⟨c*d,mul_ne_zero hc hd,by simp [scalar,mul_assoc]⟩

def projectiveSetoid : Setoid AlphabetRing := ⟨Proportional,⟨Proportional.refl,Proportional.symm,Proportional.trans⟩⟩

noncomputable def branchClass (b : Branch) : Quotient projectiveSetoid := Quotient.mk _ (value b)

theorem cancel_pair {u v p q : AlphabetRing} (hv : v ≠ 0) (h : Proportional u v)
    (h' : Proportional (u*p) (v*q)) : Proportional p q := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  have eq : scalar a * p = scalar b * q := by
    apply mul_left_cancel₀ hv
    calc
      v * (scalar a * p) = scalar a * v * p := by ring
      _ = scalar b * (v*q) := h'
      _ = v * (scalar b * q) := by ring
  refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
  calc
    p = scalar a⁻¹ * (scalar a * p) := by simp [scalar,← mul_assoc,← map_mul,ha]
    _ = scalar (a⁻¹*b) * q := by rw [eq]; simp [scalar,mul_assoc]

/-- A branch of maximal size in a proportional product has a proportional
partner on the other side. Repetition of a single geometric alphabet block
turns the maximal branches into linear factors in the repetition parameter. -/
theorem maximal_partner (l r : Multiset Branch) (b : Branch) (hb : b ∈ l)
    (hl : ∀ a ∈ l, a.2.size ≤ b.2.size) (hr : ∀ a ∈ r, a.2.size ≤ b.2.size)
    (h : Proportional (treeProduct l) (treeProduct r)) : ∃ a ∈ r, Proportional (value b) (value a) := by
  classical
  let n := b.2.size
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n b.2.size_pos.ne'
  let j := jump ζ n b.2
  have hj : j ≠ 0 := by
    change (n : ℂ) * _ ≠ 0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr b.2.size_pos.ne') (by simp [n,b.2.numerator_ne hz le_rfl])
  let u := -value b * scalar j⁻¹
  have hroot : (branchPoly ζ n b).eval u = 0 := by
    simp only [branchPoly,eval_add,eval_C,eval_mul,eval_X]
    change value b + (- value b * scalar j⁻¹) * scalar j = 0
    simp [scalar,mul_assoc,← map_mul,hj]
  obtain ⟨c,hc,he⟩ := h
  have eq := congrArg (Polynomial.eval u) (shifted_eq hz l r hl hr c he)
  rw [eval_mul,eval_C] at eq
  have lem (m : Multiset Branch) :
      (shiftedProduct ζ n m).eval u = 0 ↔ ∃ a ∈ m, (branchPoly ζ n a).eval u = 0 := by
    simp [shiftedProduct,eval_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  have zr := mul_eq_zero.mp (eq.symm.trans ((lem l).mpr ⟨b,hb,hroot⟩))
  obtain ⟨a,ha,hs⟩ := (lem r).mp (zr.resolve_left (scalar_ne hc))
  let d := jump ζ n a.2
  change (C (value a) + X*C (scalar d)).eval u = 0 at hs
  simp only [eval_add,eval_C,eval_mul,eval_X] at hs
  have hd : d ≠ 0 := by
    intro hd
    rw [hd] at hs
    exact branch_ne_zero a.1 a.2 (by simpa [scalar,value] using hs)
  refine ⟨a,ha,Proportional.symm ⟨j⁻¹*d,mul_ne_zero (inv_ne_zero hj) hd,?_⟩⟩
  change value a + (- value b * scalar j⁻¹) * scalar d = 0 at hs
  have hmul : scalar (j⁻¹*d) = scalar j⁻¹ * scalar d := map_mul ..
  rw [hmul]
  linear_combination hs

/-- Equality up to nonzero scalar recovers the multiset of projective branch
functions, with every multiplicity. -/
theorem recover_classes (l r : Multiset Branch) (h : Proportional (treeProduct l) (treeProduct r)) :
    l.map branchClass = r.map branchClass := by
  classical
  by_cases empty : l+r=0
  · obtain ⟨hl,hr⟩ : l = 0 ∧ r = 0 := by simpa using empty
    simp [hl,hr]
  obtain ⟨b,hb,maximal⟩ := Multiset.exists_max_image (fun b : Branch => b.2.size) empty
  have hl a (ha : a ∈ l) := maximal a (Multiset.mem_add.mpr (Or.inl ha))
  have hr a (ha : a ∈ r) := maximal a (Multiset.mem_add.mpr (Or.inr ha))
  have pair : ∃ x ∈ l, ∃ y ∈ r, Proportional (value x) (value y) := by
    rcases Multiset.mem_add.mp hb with hb | hb
    · obtain ⟨a,ha,hab⟩ := maximal_partner l r b hb hl hr h
      exact ⟨b,hb,a,ha,hab⟩
    · obtain ⟨a,ha,hab⟩ := maximal_partner r l b hb hr hl h.symm
      exact ⟨a,ha,b,hb,hab.symm⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := pair
  obtain ⟨l',rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨r',rfl⟩ := Multiset.exists_cons_of_mem hy
  have rest := cancel_pair (branch_ne_zero y.1 y.2) hxy (show Proportional (value x * treeProduct l')
    (value y * treeProduct r') by simpa [treeProduct] using h)
  have same : branchClass x = branchClass y := Quotient.sound hxy
  rw [Multiset.map_cons,Multiset.map_cons,same,recover_classes l' r' rest]
termination_by l.card
decreasing_by simp_all

end RootedEnumerator

end

section

namespace RootedEnumerator

open RootedEnumerator.Tree

/-- The actual partition enumerator on the first `m` formal variables. These
finite restrictions specify every coefficient of the infinite series. -/
noncomputable def enumerator (t : Tree) (m : ℕ) : MvPolynomial (Fin m) ℕ :=
  t.eval (List.ofFn fun i : Fin m => MvPolynomial.X i)

theorem specialize (t : Tree) (a : List ℂ) :
    MvPolynomial.eval₂Hom (Nat.castRingHom ℂ) a.get (enumerator t a.length) = t.eval a := by
  let φ := MvPolynomial.eval₂Hom (Nat.castRingHom ℂ) a.get
  rw [enumerator,← t.eval_map φ _]
  congr 1
  simp [φ,List.map_ofFn,Function.comp_def]

noncomputable def children {k : ℕ} (s : Fin k → Bool) (t : Fin k → Tree) : Multiset Branch :=
  Finset.univ.val.map fun i => (s i,t i)

theorem children_product {k : ℕ} (s : Fin k → Bool) (t : Fin k → Tree) :
    treeProduct (children s t) = ∏ j, branchFunction (s j) (t j) := by
  simp [children,treeProduct,Finset.prod_eq_multiset_prod,Function.comp_def,value]

def atAlphabet (p : Alphabet) : AlphabetRing →+* ℂ where
  toFun f := f.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def firstVariable : AlphabetRing :=
  ⟨Prod.fst,⟨fun _ _ => rfl,fun z _ => ⟨z,fun _ => rfl⟩⟩⟩

theorem first_ne : firstVariable ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun (congrArg Subtype.val h) (1,[]))

theorem children_proportional {k l : ℕ} (s : Fin k → Bool) (t : Fin k → Tree)
    (u : Fin l → Bool) (v : Fin l → Tree) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ a : List ℂ, (node k s t).eval a = c*(node l u v).eval a) :
    Proportional (treeProduct (children s t)) (treeProduct (children u v)) := by
  refine ⟨c,hc,?_⟩
  apply mul_left_cancel₀ first_ne
  apply Subtype.ext
  funext ⟨z,a⟩
  simp only [children_product]
  change z * atAlphabet (z,a) (∏ j, branchFunction (s j) (t j)) =
    z * (c * atAlphabet (z,a) (∏ j, branchFunction (u j) (v j)))
  simp only [map_prod]
  change z * (∏ j, (t j).eval (if s j then a else z :: a)) = z * (c * ∏ j, (v j).eval (if u j then a else z :: a))
  have hz := h (z :: a)
  rw [eval_cons,eval_cons,h a] at hz
  linear_combination hz

private theorem match_indices {k l : ℕ} {γ : Type*} (f : Fin k → γ) (g : Fin l → γ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Fin k ≃ Fin l, ∀ i, f i = g (e i) := by
  classical
  have fibers (c : γ) : Fintype.card {i // f i = c} = Fintype.card {j // g j = c} := by
    have hc := congrArg (Multiset.count c) h
    simpa only [Multiset.count_map,← Finset.filter_val,Fintype.card_subtype,Finset.card,eq_comm (a := c)] using hc
  let e (c : γ) := Fintype.equivOfCardEq (fibers c)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A nonzero proportionality already forces a rooted, edge-decoration-preserving
isomorphism. No irreducibility or factorization of quasisymmetric functions is
assumed. -/
theorem iso_of_proportional (x y : Tree) (c : ℂ) (hc : c ≠ 0) (he : ∀ a : List ℂ, x.eval a = c*y.eval a) :
    Iso x y := by
  induction x generalizing y c with
  | node k s t ih =>
    cases y with
    | node l u v =>
      have h := recover_classes _ _ (children_proportional s t u v c hc he)
      obtain ⟨e,hm⟩ := match_indices (fun i => branchClass (s i,t i)) (fun j => branchClass (u j,v j))
        (by simpa only [children,Multiset.map_map,Function.comp_def] using h)
      have pair (i : Fin k) : s i = u (e i) ∧ Iso (t i) (v (e i)) := by
        have hp : Proportional (branchFunction (s i) (t i)) (branchFunction (u (e i)) (v (e i))) := Quotient.exact (hm i)
        obtain ⟨d,hd,heq⟩ := hp
        obtain ⟨hflag,hsub⟩ := proportional_branches _ _ _ _ d hd heq
        exact ⟨hflag,ih i _ d hd hsub⟩
      exact .node e (fun i => (pair i).1) (fun i => (pair i).2)

/-- Aval--Djenabou--McNamara, Conjecture 1.3: equality of partition
enumerators is equivalent to isomorphism for arbitrary decorated rooted trees. -/
theorem reconstruction (x y : Tree) : (∀ m, enumerator x m = enumerator y m) ↔ Iso x y := by
  constructor
  · intro he
    refine iso_of_proportional x y 1 one_ne_zero fun a => ?_
    rw [one_mul,← specialize x a,← specialize y a,he]
  · exact fun h m => h.eval_eq _

end RootedEnumerator

end

section

namespace OrientationDeck

open Finset MvPolynomial

/-- A proper orientation receives one factor of t for every directed arc
whose colours increase. Its highest possible ascent coefficient enumerates
precisely the colourings increasing on every arc. -/
def Increasing {V : Type*} (D : V → V → Prop) {m : ℕ} (a : V → Fin m) :=
  ∀ v w, D v w → a v < a w

noncomputable def multiplicities {V : Type*} [Fintype V] {m : ℕ} (a : V → Fin m) : Fin m →₀ ℕ :=
  ∑ v, Finsupp.single (a v) 1

noncomputable def top {V : Type*} [Fintype V] (D : V → V → Prop) (m : ℕ) :
    MvPolynomial (Fin m) ℕ := by
  classical
  exact ∑ a : V → Fin m, if Increasing D a then monomial (multiplicities a) 1 else 0

theorem monomial_occurs {V : Type*} [Fintype V] {D : V → V → Prop} {m} {p : Fin m →₀ ℕ} :
    (top D m).coeff p ≠ 0 ↔ ∃ a : V → Fin m, Increasing D a ∧ multiplicities a = p := by
  classical
  simp only [top,coeff_sum,ne_eq,Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le _),
    Finset.mem_univ,true_implies,not_forall]
  apply exists_congr
  intro a
  by_cases h : Increasing D a <;> simp [h,coeff_monomial]

def Source {V : Type*} (D : V → V → Prop) (x : V) := ∀ y, ¬ D y x

theorem zero_count {V : Type*} [Fintype V] {m : ℕ} (a : V → Fin (m+1)) :
    multiplicities a 0 = (univ.filter fun x => a x = 0).card := by
  classical
  simp only [multiplicities,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.card_filter]

/-- Degree in the smallest colour detects the number of sources, using
every coefficient of every finite alphabet and an actual topological rank. -/
theorem degree_test {V : Type*} [Fintype V] (D : V → V → Prop)
    (rank : V → ℕ) (strict : ∀ x y, D x y → rank x < rank y) :
    (∀ m (p : Fin (m+1) →₀ ℕ), (top D (m+1)).coeff p ≠ 0 → p 0 ≤ 1) ↔
    ∀ x y, Source D x → Source D y → x = y := by
  classical
  constructor
  · intro test x y hx hy
    let M := univ.sup rank + 1
    let a (v : V) : Fin (M+1) :=
      if Source D v then 0 else ⟨rank v + 1, by
        have h := Finset.le_sup (f := rank) (Finset.mem_univ v)
        dsimp [M]; omega⟩
    have inc : Increasing D a := by
      intro v w edge
      have ns : ¬Source D w := fun h => h v edge
      by_cases hv : Source D v
      · simp [a,hv,ns]; exact Nat.zero_lt_succ _
      · simpa [a,hv,ns] using strict _ _ edge
    have bound := test M _ (monomial_occurs.mpr ⟨a,inc,rfl⟩)
    rw [zero_count,Finset.card_le_one] at bound
    exact bound x (by simp [a,hx]) y (by simp [a,hy])
  · intro uniq m p present
    obtain ⟨a,inc,rfl⟩ := monomial_occurs.mp present
    rw [zero_count,Finset.card_le_one]
    intro x hx y hy
    have zeroSource (v : V) (v0 : a v = 0) : Source D v := by
      intro u hu
      have smaller := inc u v hu
      rw [v0] at smaller
      exact (Fin.not_lt_zero _) smaller
    exact uniq _ _ (zeroSource _ (mem_filter.mp hx).2) (zeroSource _ (mem_filter.mp hy).2)

end OrientationDeck

end

section

namespace OrientationDeck
open RootedEnumerator

/-- Addresses of vertices in the usual finite rooted-tree presentation. -/
def Pos (t : Tree) : Type :=
  t.rec (motive := fun _ => Type) (fun k _ _ children => Option ((i : Fin k) × children i))

noncomputable instance finitePos (t : Tree) : Fintype (Pos t) := by
  induction t with
  | node k s t ih =>
    change Fintype (Option ((i : Fin k) × Pos (t i)))
    infer_instance

def root : (t : Tree) → Pos t
  | .node .. => none

def down (t : Tree) : Pos t → Pos t → Prop :=
  t.rec (motive := fun t => Pos t → Pos t → Prop)
    (fun _ _ child below u v => match u,v with
    | none, some ⟨i,b⟩ => b = root (child i)
    | some ⟨i,a⟩, some ⟨j,b⟩ => ∃ h : i = j, below j (h ▸ a) b
    | _,_ => False)

noncomputable def strictTree (t : Tree) : Tree :=
  t.rec (motive := fun _ => Tree) (fun k _ _ below => .node k (fun _ => true) below)

/-- An isomorphism respecting all parent-child arcs also respects the
unoriented adjacencies obtained by forgetting their directions. -/
structure RelIso {V W : Type*} (D : V → V → Prop) (E : W → W → Prop) extends V ≃ W where
  maps : ∀ x y, D x y ↔ E (toEquiv x) (toEquiv y)

def Undirected {V : Type*} (D : V → V → Prop) (x y : V) := D x y ∨ D y x

def RelIso.forget {V W : Type*} {D : V → V → Prop} {E : W → W → Prop} (e : RelIso D E) :
    RelIso (Undirected D) (Undirected E) := ⟨e.toEquiv,fun x y => or_congr (e.maps x y) (e.maps y x)⟩

theorem iso_down {a b : Tree} (h : Tree.Iso a b) :
    ∃ e : RelIso (down a) (down b), e.toEquiv (root a) = root b := by
  induction h with
  | @node k l s t u v e hs h ih =>
    choose f hf using ih
    let p := Equiv.sigmaCongr (β₁ := fun i => Pos (u i)) (β₂ := fun j => Pos (v j)) e (fun i => (f i).toEquiv)
    let g := p.optionCongr
    refine ⟨⟨g,?_⟩,rfl⟩
    rintro (_|⟨i,a⟩) (_|⟨j,b⟩)
    · exact Iff.rfl
    · change b = root _ ↔ (f j).toEquiv b = root _
      exact ⟨fun h => (congrArg (f j).toEquiv h).trans (hf j),
        fun h => (f j).toEquiv.injective (h.trans (hf j).symm)⟩
    · exact Iff.rfl
    · change (∃ h : i = j, down (u j) (h ▸ a) b) ↔
        ∃ h : e i = e j, down (v (e j)) (h ▸ (f i).toEquiv a) ((f j).toEquiv b)
      by_cases eq : i = j
      · subst j
        simpa using (f i).maps a b
      · have ne : e i ≠ e j := fun h => eq (e.injective h)
        simp [eq,ne]

end OrientationDeck

end

section

namespace OrientationDeck

abbrev Reach {V : Type*} (D : V → V → Prop) := Relation.ReflTransGen D

def LeftUnique {V : Type*} (D : V → V → Prop) :=
  ∀ ⦃u v w⦄, D u w → D v w → u = v

theorem reach_rank {V : Type*} {D : V → V → Prop} {h : V → ℕ}
    (rise : ∀ x y, D x y → h x < h y) {a b : V} (p : Reach D a b) : h a ≤ h b := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (rise _ _ e).le

theorem first_unique {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) {u v a b : V}
    (ua : D u a) (ub : D u b) (av : Reach D a v) (bv : Reach D b v) : a = b := by
  induction av with
  | refl =>
    rcases bv.cases_tail with e | ⟨t,bt,ta⟩
    · exact e
    · have eq := unique ta ua
      subst t
      exact False.elim ((rise _ _ ub).not_ge (reach_rank rise bt))
  | @tail s t path last ih =>
    rcases bv.cases_tail with e | ⟨w,bw,wt⟩
    · subst t
      have eq := unique last ub
      subst s
      exact False.elim ((rise _ _ ua).not_ge (reach_rank rise path))
    · have eq := unique last wt
      subst w
      exact ih bw

/-- A source is reached backwards after finitely many strict decreases. -/
theorem reachable_source {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (v : V) : ∃ u, Source D u ∧ Reach D u v := by
  by_cases source : Source D v
  · exact ⟨v,source,.refl⟩
  · obtain ⟨w,e⟩ := Classical.not_forall.mp source
    have wv := Classical.not_not.mp e
    obtain ⟨u,hu,uw⟩ := reachable_source h rise w
    exact ⟨u,hu,uw.tail wv⟩
termination_by h v
decreasing_by exact rise _ _ wv

end OrientationDeck

end

section

namespace OrientationDeck
open RootedEnumerator

structure Branch {V : Type*} (D : V → V → Prop) (u : V) where
  tree : Tree
  strict : ∀ (B : Tree → Prop), (∀ k s t, (∀ i, s i = true ∧ B (t i)) → B (.node k s t)) → B tree
  name : Pos tree → V
  starts : name (root tree) = u
  inj : Function.Injective name
  inside : ∀ p, Reach D u (name p)
  onto : ∀ v, Reach D u v → ∃ p, name p = v
  maps : ∀ p q, down tree p q ↔ D (name p) (name q)

def nameNode {V : Type*} {D : V → V → Prop} {k : ℕ} (u : V) (c : Fin k → V)
    (a : (i : Fin k) → Branch D (c i)) :
    Pos (.node k (fun _ => true) (fun j => (a j).tree)) → V
  | none => u
  | some ⟨i,p⟩ => (a i).name p

noncomputable def assemble {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) (u : V) {k : ℕ}
    (e : Fin k ≃ {v // D u v}) (a : (i : Fin k) → Branch D (e i).val) : Branch D u := by
  let c (i : Fin k) := (e i).val
  let f := nameNode u c a
  have above (i) (p : Pos (a i).tree) : h u < h ((a i).name p) :=
    (rise _ _ (e i).property).trans_le (reach_rank rise ((a i).inside p))
  have ci : Function.Injective c := Subtype.val_injective.comp e.injective
  refine ⟨.node k (fun _ => true) (fun i => (a i).tree),fun B step =>
    step _ _ _ (fun i => ⟨rfl,(a i).strict B step⟩),f,rfl,?_,?_,?_,?_⟩
  · rintro (_|⟨i,p⟩) (_|⟨j,q⟩) eq
    · rfl
    · exact False.elim ((above j q).ne (congrArg h eq))
    · exact False.elim ((above i p).ne (congrArg h eq.symm))
    · have ij := ci (first_unique h rise unique (e i).property (e j).property
          ((a i).inside p) (by rw [show (a i).name p = (a j).name q from eq]; exact (a j).inside q))
      subst j
      rw [(a i).inj eq]
  · rintro (_|⟨i,p⟩)
    · exact .refl
    · exact ((a i).inside p).head (e i).property
  · intro v uv
    rcases uv.cases_head with eq | ⟨w,uw,wv⟩
    · exact ⟨none,eq⟩
    · obtain ⟨i,ei⟩ := e.surjective ⟨w,uw⟩
      have ew : (e i).val = w := congrArg Subtype.val ei
      obtain ⟨p,hp⟩ := (a i).onto v (ew ▸ wv)
      exact ⟨some ⟨i,p⟩,hp⟩
  · rintro (_|⟨i,p⟩) (_|⟨j,q⟩)
    · exact ⟨False.elim,fun edge => (rise _ _ edge).false⟩
    · change q = root _ ↔ D u ((a j).name q)
      constructor
      · rintro rfl
        rw [(a j).starts]
        exact (e j).property
      · intro edge
        apply (a j).inj
        rw [(a j).starts]
        exact first_unique h rise unique edge (e j).property .refl ((a j).inside q)
    · exact ⟨False.elim,fun edge => (above i p).not_ge (rise _ _ edge).le⟩
    · change (∃ eq : i = j, down (a j).tree (eq ▸ p) q) ↔ D ((a i).name p) ((a j).name q)
      constructor
      · rintro ⟨rfl,edge⟩
        exact ((a i).maps _ _).mp edge
      · intro edge
        have ij := ci (first_unique h rise unique (e i).property (e j).property
          (((a i).inside p).tail edge) ((a j).inside q))
        subst j
        exact ⟨rfl,((a i).maps _ _).mpr edge⟩

noncomputable def build {V : Type*} [Fintype V] (D : V → V → Prop) (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) (u : V) : Branch D u := by
  classical
  let K := {v // D u v}
  let e := (Fintype.equivFin K).symm
  exact assemble h rise unique u e (fun j => build D h rise unique (e j).val)
termination_by Finset.univ.sup h - h u
decreasing_by
  have below := Finset.le_sup (f := h) (Finset.mem_univ (e j).val)
  have smaller := rise _ _ (e j).property
  change Finset.univ.sup h - h (e j).val < Finset.univ.sup h - h u
  omega

end OrientationDeck

end

noncomputable section

namespace OrientationDeck
open SimpleGraph

def Orients {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ x y, G.Adj x y ↔ D x y ∨ D y x) ∧ ∀ x y, D x y → ¬ D y x

def Arc {V : Type*} (D : V → V → Prop) := {p : V × V // D p.1 p.2}

theorem arc_count {V : Type*} {G : SimpleGraph V} {D : V → V → Prop} (ori : Orients G D) :
    Nat.card (Arc D) = Nat.card G.edgeSet := by
  let f (p : Arc D) : G.edgeSet := ⟨s(p.val.1,p.val.2),(ori.1 _ _).mpr (Or.inl p.property)⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ eq
    obtain (⟨rfl,rfl⟩|⟨rfl,rfl⟩) := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    · rfl
    · exact False.elim (ori.2 _ _ ab cd)
  · rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      rcases (ori.1 x y).mp hz with h | h
      · exact ⟨⟨(x,y),h⟩,rfl⟩
      · exact ⟨⟨(y,x),h⟩,Subtype.ext (Sym2.eq_swap ..)⟩

/-- The n−1 edges leave exactly one incoming arc at each nonsource when
there is only one source. -/
theorem unique_parent {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {D : V → V → Prop} (ori : Orients G D) {r : V} (src : Source D r)
    (only : ∀ v, Source D v → v = r) : LeftUnique D := by
  classical
  let : Fintype (Arc D) := inferInstanceAs (Fintype {p : V × V // D p.1 p.2})
  let f (z : Arc D) : {v // v ≠ r} := ⟨z.val.2,fun eq => src z.val.1 (eq ▸ z.property)⟩
  have surj : Function.Surjective f := by
    rintro ⟨v,ne⟩
    have ns : ¬Source D v := fun h => ne (only v h)
    obtain ⟨u,h⟩ := not_forall.mp ns
    exact ⟨⟨(u,v),Classical.not_not.mp h⟩,rfl⟩
  have size := (isTree_iff_connected_and_card.mp tree).2
  rw [← arc_count ori,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  have count : Fintype.card (Arc D) = Fintype.card {v : V // v ≠ r} := by
    rw [Fintype.card_subtype_compl]
    simp [size.symm]
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,count⟩).1
  intro u v w uw vw
  have e := inj (a₁ := (⟨(u,w),uw⟩ : Arc D)) (a₂ := ⟨(v,w),vw⟩) rfl
  exact congrArg (fun p : Arc D => p.val.1) e

def outward {V : Type*} (G : SimpleGraph V) (r x y : V) := G.Adj x y ∧ G.dist x r < G.dist y r

theorem outward_orients {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (r : V) :
    Orients G (outward G r) := by
  refine ⟨fun x y => ⟨fun adj => ?_,fun h => h.elim (fun h => h.1) (fun h => h.1.symm)⟩,
    fun _ _ h rev => h.2.not_gt rev.2⟩
  have ne := tree.dist_ne_of_adj r adj
  rw [G.dist_comm (u := r) (v := x),G.dist_comm (u := r) (v := y)] at ne
  rcases ne.lt_or_gt with lt | gt
  · exact Or.inl ⟨adj,lt⟩
  · exact Or.inr ⟨adj.symm,gt⟩

theorem outward_only {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (r v : V)
    (source : Source (outward G r) v) : v = r := by
  obtain ⟨w,hw⟩ := (tree.connected v r).exists_walk_length_eq_dist
  cases w with
  | nil => rfl
  | @cons x y _ xy p =>
    exact False.elim (source y ⟨xy.symm,by
      have le := G.dist_le p
      rw [← hw,SimpleGraph.Walk.length_cons]
      omega⟩)

end OrientationDeck

end

section

namespace OrientationDeck
open RootedEnumerator Finset

def assignEquiv {k : ℕ} {s : Fin k → Bool} {t : Fin k → Tree} (A : Type*) :
    (Pos (.node k s t) → A) ≃ A × ((j : Fin k) → Pos (t j) → A) where
  toFun f := (f none,fun j x => f (some ⟨j,x⟩))
  invFun z := fun p => match p with | none => z.1 | some ⟨i,x⟩ => z.2 i x
  left_inv f := by funext x; cases x <;> rfl
  right_inv _ := rfl

theorem inc_node {k m : ℕ} {s : Fin k → Bool} {t : Fin k → Tree}
    (a : Fin m) (f : (j : Fin k) → Pos (t j) → Fin m) :
    Increasing (down (.node k s t)) ((assignEquiv _).symm (a,f)) ↔
      ∀ j, a < f j (root (t j)) ∧ Increasing (down (t j)) (f j) := by
  constructor
  · intro h j
    exact ⟨h none (some ⟨j,root (t j)⟩) rfl,fun x y e => h (some ⟨j,x⟩) (some ⟨j,y⟩) ⟨rfl,e⟩⟩
  · intro h x y e
    cases x with
    | none => cases y with
      | none => exact False.elim e
      | some p => rcases p with ⟨j,y⟩; change y = root (t j) at e; subst y; exact (h j).1
    | some p => cases y with
      | none => exact False.elim e
      | some q =>
        rcases p with ⟨i,x⟩
        rcases q with ⟨j,y⟩
        obtain ⟨rfl,xy⟩ := e
        exact (h i).2 _ _ xy

noncomputable def weighted {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → R)
    (t : Tree) (b : ℕ) : R := by
  classical
  exact ∑ f : Pos t → Fin m, if b ≤ (f (root t)).val ∧ Increasing (down t) f then
    ∏ x, w (f x) else 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem weighted_node {R : Type*} [CommSemiring R] {m k : ℕ} (w : Fin m → R)
    (s : Fin k → Bool) (t : Fin k → Tree) (b : ℕ) :
    weighted w (.node k s t) b = ∑ i : Fin m, if b ≤ i.val then
      w i * ∏ j, weighted w (t j) (i.val+1) else 0 := by
  classical
  unfold weighted
  rw [← (assignEquiv (s := s) (t := t) (Fin m)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases bi : b ≤ i.val
  · rw [ite_eq_left bi,Finset.prod_univ_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [inc_node]
    change (if b ≤ i.val ∧ _ then _ else _) = _
    by_cases ok : ∀ j, i < f j (root (t j)) ∧ Increasing (down (t j)) (f j)
    · simp only [bi,ok,and_self]
      simp only [show ∀ j, i.val+1 ≤ (f j (root (t j))).val from fun j => (ok j).1,
        and_self,ite_true]
      simp only [implies_true, and_self, ite_true]
      change (∏ x : Option ((j : Fin k) × Pos (t j)), w ((assignEquiv (s := s) (t := t) _).symm (i,f) x)) = _
      rw [Fintype.prod_option,Fintype.prod_sigma]
      rfl
    · simp only [ok,and_false,ite_false]
      obtain ⟨j,hj⟩ := not_forall.mp ok
      have hj' : ¬(i.val + 1 ≤ (f j (root (t j))).val ∧ Increasing (down (t j)) (f j)) := hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj'),mul_zero]
  · rw [ite_eq_right bi]
    apply Finset.sum_eq_zero
    intro f _
    change (if b ≤ i.val ∧ _ then _ else _) = _
    simp [bi]

end OrientationDeck

end

section

namespace OrientationDeck
open RootedEnumerator Finset MvPolynomial

def AllStrict (t : Tree) : Prop :=
  t.rec (motive := fun _ => Prop) (fun _ s _ below => ∀ i, s i = true ∧ below i)

theorem insertOffset {m : ℕ} (b : ℕ) (i : Fin (m-b)) : b + i.val < m := by omega

def tailIndex {m : ℕ} (b : ℕ) (i : Fin (m-b)) : Fin m := ⟨_,insertOffset b i⟩

theorem sum_tail {R : Type*} [AddCommMonoid R] (m b : ℕ) (f : Fin m → R) :
    (∑ i : Fin m, if b ≤ i.val then f i else 0) = ∑ j : Fin (m-b), f (tailIndex b j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i h => (⟨i.val-b,by have := (mem_filter.mp h).2; omega⟩ : Fin (m-b)))
    (fun j _ => tailIndex b j) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    simp [tailIndex]
  · intro i h
    apply Fin.ext
    have := (mem_filter.mp h).2
    dsimp [tailIndex]
    omega
  · intro j _
    apply Fin.ext
    simp [tailIndex]
  · intro i h
    congr 1
    apply Fin.ext
    have := (mem_filter.mp h).2
    dsimp [tailIndex]
    omega

theorem weighted_eval {R : Type*} [CommSemiring R] (t : Tree) (st : AllStrict t)
    (a : List R) (b : ℕ) : weighted a.get t b = t.eval (a.drop b) := by
  induction t generalizing b with
  | node k s t ih =>
    rw [weighted_node,sum_tail,Tree.eval]
    let e : Fin (a.length-b) ≃ Fin (a.drop b).length := finCongr (List.length_drop ..).symm
    apply Fintype.sum_equiv e
    intro j
    congr 1
    · simp [tailIndex,List.get_eq_getElem,e]
    · apply Finset.prod_congr rfl
      intro i _
      rw [ih i (st i).2,(st i).1,List.drop_drop]
      congr 2

noncomputable def evaluate {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → R) :
    MvPolynomial (Fin m) ℕ →+* R := eval₂Hom (Nat.castRingHom R) w

theorem evaluate_weight {V R : Type*} [Fintype V] [CommSemiring R] {m : ℕ}
    (w : Fin m → R) (a : V → Fin m) :
    evaluate w (monomial (multiplicities a) 1) = ∏ v, w (a v) := by
  have mon (s : Finset V) :
      (monomial (∑ x ∈ s, Finsupp.single (a x) 1) 1 : MvPolynomial (Fin m) ℕ) =
      ∏ x ∈ s, X (a x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.prod_insert hx,← ih]
      simp [X]
  rw [show (monomial (multiplicities a) 1 : MvPolynomial (Fin m) ℕ) = ∏ x, X (a x) from mon _,
    map_prod]
  simp [evaluate]

theorem evaluate_top {R : Type*} [CommSemiring R] (t : Tree) {m : ℕ} (w : Fin m → R) :
    evaluate w (top (down t) m) = weighted w t 0 := by
  classical
  simp only [top,weighted,map_sum,Nat.zero_le,true_and]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Increasing (down t) a <;> simp [h,evaluate_weight]

end OrientationDeck

end

section

namespace OrientationDeck
open Finset MvPolynomial RootedEnumerator SimpleGraph

def RelIso.trans {V W U : Type*} {D : V → V → Prop} {E : W → W → Prop} {H : U → U → Prop}
    (f : RelIso D E) (g : RelIso E H) : RelIso D H :=
  ⟨f.toEquiv.trans g.toEquiv,fun x y => (f.maps x y).trans (g.maps _ _)⟩

def RelIso.symm {V W : Type*} {D : V → V → Prop} {E : W → W → Prop} (f : RelIso D E) :
    RelIso E D := ⟨f.toEquiv.symm,fun x y => by simpa using (f.maps (f.toEquiv.symm x) (f.toEquiv.symm y)).symm⟩

theorem RelIso.top_eq {V W : Type*} [Fintype V] [Fintype W] {D : V → V → Prop}
    {E : W → W → Prop} (f : RelIso D E) (m : ℕ) : top D m = top E m := by
  classical
  let e : (W → Fin m) ≃ (V → Fin m) := f.toEquiv.symm.arrowCongr (Equiv.refl _)
  unfold top
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  have ic : Increasing D (e c) ↔ Increasing E c := by
    constructor
    · intro a u v uv
      obtain ⟨u,rfl⟩ := f.toEquiv.surjective u
      obtain ⟨v,rfl⟩ := f.toEquiv.surjective v
      exact a _ _ ((f.maps u v).mpr uv)
    · intro a u v uv
      exact a _ _ ((f.maps u v).mp uv)
  have mu : multiplicities (e c) = multiplicities c :=
    f.toEquiv.sum_comp (fun w => Finsupp.single (c w) 1)
  simp only [ic,mu]

noncomputable def Branch.representation {V : Type*} {D : V → V → Prop} {r : V}
    (b : Branch D r) (global : ∀ v, Reach D r v) : RelIso (down b.tree) D :=
  ⟨Equiv.ofBijective b.name ⟨b.inj,fun y => b.onto _ (global y)⟩,b.maps⟩

theorem match_branches {V W : Type*} [Fintype V] [Fintype W] {D : V → V → Prop}
    {E : W → W → Prop} {r : V} {s : W} (a : Branch D r) (b : Branch E s)
    (ra : ∀ v, Reach D r v) (rb : ∀ w, Reach E s w) (eq : ∀ m, top D m = top E m) :
    Nonempty (RelIso D E) := by
  let f := a.representation ra
  let g := b.representation rb
  have sa : AllStrict a.tree := a.strict AllStrict (fun _ _ _ h => h)
  have sb : AllStrict b.tree := b.strict AllStrict (fun _ _ _ h => h)
  have matchEval (l : List ℂ) : a.tree.eval l = b.tree.eval l := by
    have e := (f.top_eq l.length).trans ((eq l.length).trans (g.top_eq l.length).symm)
    have ea := congrArg (evaluate l.get) e
    rw [evaluate_top,evaluate_top,weighted_eval _ sa,weighted_eval _ sb] at ea
    simpa using ea
  have iso := iso_of_proportional a.tree b.tree 1 one_ne_zero (by simpa using matchEval)
  obtain ⟨t,_⟩ := iso_down iso
  exact ⟨f.symm.trans (t.trans g)⟩

/-- The set of distinct highest-ascent coefficients over all orientations;
each coefficient is recorded at every finite ordered alphabet. -/
def deck {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ((m : ℕ) → MvPolynomial (Fin m) ℕ) :=
  {F | ∃ D, Orients G D ∧ F = top D}

theorem ranked_nonzero {V : Type*} [Fintype V] {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) :
    ∃ (m : ℕ) (p : Fin m →₀ ℕ), (top D m).coeff p ≠ 0 := by
  let m := univ.sup h + 1
  let c (v : V) : Fin m := ⟨h v,Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ v))⟩
  exact ⟨m,multiplicities c,monomial_occurs.mpr ⟨c,rise,rfl⟩⟩

theorem representation_of_source {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {D : V → V → Prop} (ori : Orients G D) (h : V → ℕ) (rise : ∀ x y, D x y → h x < h y)
    (r : V) (src : Source D r) (uniq : ∀ v, Source D v → v = r) :
    ∃ _b : Branch D r, ∀ v, Reach D r v := by
  refine ⟨build D h rise (unique_parent tree ori src uniq) r,fun v => ?_⟩
  obtain ⟨u,hu,reach⟩ := reachable_source h rise v
  simpa [uniq u hu] using reach

/-- The distinct top coefficients determine a nonempty finite undirected
tree; inclusion of decks already forces an isomorphism. -/
theorem reconstruction {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (gt : G.IsTree) (ht : H.IsTree) (inc : deck G ⊆ deck H) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨r⟩ := gt.connected.nonempty
  let D := outward G r
  have go := outward_orients gt r
  have rise : ∀ x y, D x y → G.dist x r < G.dist y r := fun _ _ e => e.2
  have src : Source D r := fun _ edge => by have h := edge.2; simp at h
  have uniq := outward_only gt r
  obtain ⟨a,ra⟩ := representation_of_source gt go _ rise r src uniq
  obtain ⟨E,eo,e⟩ := inc (show top D ∈ deck G from ⟨D,go,rfl⟩)
  obtain ⟨m,p,z⟩ := ranked_nonzero _ rise
  rw [congrFun e m] at z
  obtain ⟨c,ascending,_⟩ := monomial_occurs.mp z
  let rank (w : W) := (c w).val
  have rise' : ∀ x y, E x y → rank x < rank y := ascending
  have one := (degree_test D _ rise).mpr (fun x y hx hy => (uniq x hx).trans (uniq y hy).symm)
  rw [e] at one
  have only := (degree_test E rank rise').mp one
  obtain ⟨s,source,_⟩ := reachable_source rank rise' (Classical.choice ht.connected.nonempty)
  obtain ⟨b,rb⟩ := representation_of_source ht eo rank rise' s source (fun v hv => only v s hv source)
  obtain ⟨f⟩ := match_branches a b ra rb (congrFun e)
  refine ⟨⟨f.toEquiv,fun {v w} => ?_⟩⟩
  exact (go.1 v w).trans (((f.forget).maps v w).trans (eo.1 _ _).symm) |>.symm

end OrientationDeck

end

section

namespace OrientationDeck
open Finset MvPolynomial SimpleGraph

noncomputable def arcSet {V : Type*} [Fintype V] (D : V → V → Prop) : Finset (V × V) := by
  classical exact univ.filter (fun p => D p.1 p.2)

noncomputable def ascents {V : Type*} [Fintype V] (D : V → V → Prop) {m : ℕ} (c : V → Fin m) :=
  ((arcSet D).filter (fun p => c p.1 < c p.2)).card

theorem ascents_exact {V : Type*} [Fintype V] (D : V → V → Prop) {m : ℕ} (c : V → Fin m) :
    ascents D c = (arcSet D).card ↔ Increasing D c := by
  classical
  rw [ascents,card_filter_eq_iff]
  simp only [arcSet,mem_filter,mem_univ,true_and,Prod.forall,Increasing]

noncomputable def orientedFunction {V : Type*} [Fintype V] (G : SimpleGraph V) (D : V → V → Prop)
    (m : ℕ) : Polynomial (MvPolynomial (Fin m) ℕ) := by
  classical
  exact ∑ c : V → Fin m, if (∀ x y, G.Adj x y → c x ≠ c y) then
    Polynomial.monomial (ascents D c) (MvPolynomial.monomial (multiplicities c) 1) else 0

theorem size_arcs {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop} (ori : Orients G D) :
    (arcSet D).card = Nat.card G.edgeSet := by
  classical
  rw [← arc_count ori]
  change _ = Nat.card {p : V × V // D p.1 p.2}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

/-- The coefficient [t^(n-1)] in the question counts all strict colorings
because every orientation has exactly one arc per underlying edge. -/
theorem highest {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (ori : Orients G D) (m : ℕ) :
    (orientedFunction G D m).coeff (Nat.card G.edgeSet) = top D m := by
  classical
  rw [← size_arcs ori]
  simp only [orientedFunction,top,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro c _
  have proper (h : Increasing D c) : ∀ x y, G.Adj x y → c x ≠ c y := by
    intro x y e
    rcases (ori.1 x y).mp e with e | e
    · exact (h _ _ e).ne
    · exact (h _ _ e).ne.symm
  by_cases inc : Increasing D c
  · rw [ite_eq_left (proper inc),ite_eq_left inc,(ascents_exact D c).mpr inc]
    simp
  · have ne := mt (ascents_exact D c).mp inc
    rw [ite_eq_right inc]
    by_cases ok : ∀ x y, G.Adj x y → c x ≠ c y
    · rw [ite_eq_left ok,Polynomial.coeff_monomial,ite_eq_right ne]
    · rw [ite_eq_right ok,Polynomial.coeff_zero]

theorem top_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (tree : G.IsTree) (ori : Orients G D) (m : ℕ) :
    (orientedFunction G D m).coeff (Fintype.card V - 1) = top D m := by
  have card := (isTree_iff_connected_and_card.mp tree).2
  rw [@Nat.card_eq_fintype_card V _] at card
  rw [← card,Nat.add_sub_cancel,highest ori]

theorem above_vanishes {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (ori : Orients G D) (m n : ℕ) (large : Nat.card G.edgeSet < n) :
    (orientedFunction G D m).coeff n = 0 := by
  classical
  rw [← size_arcs ori] at large
  simp only [orientedFunction,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro c _
  have less : ascents D c < n := lt_of_le_of_lt (card_filter_le ..) large
  split <;> simp [Polynomial.coeff_monomial,less.ne]

def functions {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Set ((m : ℕ) → Polynomial (MvPolynomial (Fin m) ℕ)) :=
  {F | ∃ D, Orients G D ∧ F = orientedFunction G D}

theorem size_mono {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (gt : G.IsTree) (sub : functions G ⊆ functions H) : Nat.card G.edgeSet ≤ Nat.card H.edgeSet := by
  classical
  obtain ⟨r⟩ := gt.connected.nonempty
  let D := outward G r
  obtain ⟨E,eo,eq⟩ := sub (show orientedFunction G D ∈ functions G from ⟨D,outward_orients gt r,rfl⟩)
  have rise : ∀ x y, D x y → G.dist x r < G.dist y r := fun _ _ e => e.2
  obtain ⟨m,p,nz⟩ := ranked_nonzero _ rise
  by_contra! lt
  have zero := above_vanishes eo m _ lt
  rw [← congrFun eq m,highest (outward_orients gt r)] at zero
  change top D m = 0 at zero
  exact nz ((congrArg (fun F : MvPolynomial (Fin m) ℕ => F.coeff p) zero).trans (by rfl))

/-- The original deck of orientation functions determines the undirected
tree. Sets of distinct functions already suffice; multiplicities are unused. -/
theorem full_deck {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (gt : G.IsTree) (ht : H.IsTree) (eq : functions G = functions H) : Nonempty (G ≃g H) := by
  have cards := le_antisymm (size_mono G H gt eq.le) (size_mono H G ht eq.ge)
  apply reconstruction G H gt ht
  rintro F ⟨D,ori,rfl⟩
  have mem : orientedFunction G D ∈ functions H := eq ▸ ⟨D,ori,rfl⟩
  obtain ⟨E,eo,h⟩ := mem
  refine ⟨E,eo,funext fun m => ?_⟩
  rw [← highest ori,← highest eo,cards,congrFun h]

end OrientationDeck

end
