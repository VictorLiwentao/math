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
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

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

namespace RootedEnumerator

namespace Tree

/-- A placement records the position of every vertex, beginning at the root.
The child's permitted subalphabet starts at its parent's position for a weak
edge, and at the following position for a strict edge. -/
def Placement {R : Type*} (x : Tree) : List R → Type :=
  x.rec (motive := fun _ => List R → Type) (fun k s _ child a =>
    (i : Fin a.length) × ((j : Fin k) → child j (a.drop (i.val + (s j).toNat))))

noncomputable instance placementFintype {R : Type*} (t : Tree) (a : List R) : Fintype (Placement t a) := by
  induction t generalizing a with
  | node k s t ih =>
    let _ (i : Fin a.length) (j : Fin k) := ih j (a.drop (i.val + (s j).toNat))
    change Fintype ((i : Fin a.length) × ((j : Fin k) → Placement (t j) (a.drop (i.val + (s j).toNat))))
    infer_instance

noncomputable def weight {R : Type*} [CommSemiring R] (x : Tree) : (a : List R) → Placement x a → R :=
  x.rec (motive := fun t => (a : List R) → Placement t a → R) (fun _ s _ child a p =>
    a.get p.1 * ∏ j, child j (a.drop (p.1.val + (s j).toNat)) (p.2 j))

theorem sum_placements {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval a = ∑ p : Placement t a, weight t a p := by
  induction t generalizing a with
  | node k s t ih =>
    let f (i : Fin a.length) (j : Fin k) := (t j).Placement (a.drop (i.val + (s j).toNat))
    change ∑ i : Fin _, a[i] * ∏ j, (t j).eval (a.drop (i.val + (s j).toNat)) =
      ∑ p : (i : Fin a.length) × ((j : Fin k) → f i j), a[p.1] * ∏ j, weight (t j) _ (p.2 j)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ih,Fintype.prod_sum,Finset.mul_sum]
    congr 1

end Tree

noncomputable def forestEnumerator {k : ℕ} (f : Fin k → Tree) (m : ℕ) : MvPolynomial (Fin m) ℕ :=
  ∏ i, enumerator (f i) m

/-- Equality of the forest enumerators identifies all trees with multiplicity,
including the empty forest. Adjoining a common root by strict edges reduces the
claim to rooted-tree reconstruction. -/
theorem forest_reconstruction {k l : ℕ} (f : Fin k → Tree) (g : Fin l → Tree) :
    (∀ m, forestEnumerator f m = forestEnumerator g m) ↔ ∃ e : Fin k ≃ Fin l, ∀ i, Tree.Iso (f i) (g (e i)) := by
  constructor
  · intro he
    have hf (a : List ℂ) : ∏ i, (f i).eval a = ∏ j, (g j).eval a := by
      have h := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom ℂ) a.get) (he a.length)
      simpa only [forestEnumerator,map_prod,specialize] using h
    have iso : Tree.Iso (Tree.node k (fun _ => true) f) (Tree.node l (fun _ => true) g) := by
      apply iso_of_proportional _ _ 1 one_ne_zero
      intro a
      rw [one_mul]
      induction a with
      | nil => simp
      | cons z a ih => simp [Tree.eval_cons,ih,hf]
    cases iso with
    | node e _ sub => exact ⟨e,sub⟩
  · rintro ⟨e,he⟩ m
    exact Fintype.prod_equiv e _ _ fun i => (he i).eval_eq _

end RootedEnumerator
