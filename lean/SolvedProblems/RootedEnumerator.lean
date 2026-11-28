module

public import SolvedProblems.RootedEnumeratorFactors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card

@[expose] public section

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
