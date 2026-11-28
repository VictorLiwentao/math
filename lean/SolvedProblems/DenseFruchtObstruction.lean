module

public import SolvedProblems.DenseFruchtCodes
public import SolvedProblems.DenseFruchtExtension
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

noncomputable section
namespace DenseFrucht

attribute [local instance 2000] permSubmonoid

open Set Equiv

variable {A : Type u} {D : Subgroup (Perm A)} {E : Finset A} {V : Type v} (α : context D E →* Perm V)

def Preserves (G : SimpleGraph V) (f : Perm V) : Prop := ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y

/-- A permutation of the vertices has an internal graph exactly when it
commutes with the vertex action of all permutations fixing some finite support. -/
def VertexInternal (f : Perm V) : Prop := ∃ s : Finset A,
  ∀ d : context D E, Fixes s d.val → Commute (α d) f

/-- Frucht representation of the internal group of almost-constant functions
on the atoms. E is a common finite support of the graph and the isomorphism.
Only finitely supported graph automorphisms are subject to surjectivity. -/
structure GraphRealization (G : SimpleGraph V) where
  rep : codes A →* Perm V
  faithful : Function.Injective rep
  invariant : ∀ d : context D E, Preserves G (α d)
  acts : ∀ g, Preserves G (rep g)
  equivariant : ∀ (d : context D E) (c : codes A) (v : V), rep (rename d.val c) (α d v) = α d (rep c v)
  full : ∀ f : Perm V, Preserves G f → VertexInternal α f → ∃ c, rep c=f

private theorem rename_agrees {s : Finset A} {c : codes A} (fixed : ∀ g : Perm A, Fixes s g → rename g c=c)
    (d k : Perm A) (ag : ∀ i∈s,d i=k i) : rename d c=rename k c := by
  have stable := fixed (k⁻¹*d) (fun i hi => by change k.symm (d i) = i; rw [ag i hi,k.symm_apply_apply])
  have eq := congrArg (rename k) stable
  simpa only [← rename_mul,mul_inv_cancel_left] using eq

/-- Finite approximation extends graph invariance and representation
equivariance to every atom permutation fixing the finite context. -/
private theorem lift_structure (dense : Dense D) (smooth : Smooth α) (G : SimpleGraph V)
    (R : GraphRealization α G) (k : context ⊤ E) :
    Preserves G (completion α dense smooth k) ∧
    ∀ (c : codes A) (v : V), R.rep (rename k.val c) (completion α dense smooth k v) =
      completion α dense smooth k (R.rep c v) := by
  classical
  let β := completion α dense smooth
  have at_ (v : V) (s : Finset A) (hv : At α v s) (d : context D E) (agree : ∀ i∈s,d.val i=k.val i) :
      β k v=α d v := value_agrees α dense smooth k v s hv d agree
  constructor
  · intro x y
    obtain ⟨s,hs⟩ := smooth x; obtain ⟨t,ht⟩ := smooth y
    obtain ⟨d,ag⟩ := approximate dense E k (s∪t)
    change G.Adj (β k x) (β k y) ↔ _
    rw [at_ x s hs d (fun i h => ag i (Finset.mem_union_left _ h)),
        at_ y t ht d (fun i h => ag i (Finset.mem_union_right _ h))]
    exact R.invariant d x y
  · intro c v
    obtain ⟨s,hs⟩ := smooth v; obtain ⟨t,ht⟩ := smooth (R.rep c v)
    obtain ⟨u,hu⟩ := supported_code c
    obtain ⟨d,ag⟩ := approximate dense E k ((s∪t)∪u)
    have e := rename_agrees hu d.val k.val (fun i hi => ag _ (Finset.mem_union_right _ hi))
    change R.rep (rename k.val c) (β k v) = β k (R.rep c v)
    rw [← e,at_ v s hs d (fun i h => ag i (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
        at_ _ t ht d (fun i h => ag i (Finset.mem_union_left _ (Finset.mem_union_right _ h)))]
    exact R.equivariant d c v

/-- Frucht fails in every dense presentation of the basic finite-support
permutation model. The induced permutation of the graph from a transposition
of two fresh atoms is internal even if the transposition is outside D. -/
theorem frucht_obstruction [Infinite A] (dense : Dense D) (smooth : Smooth α) (G : SimpleGraph V) :
    ¬ Nonempty (GraphRealization α G) := by
  classical
  rintro ⟨R⟩
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset E
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (insert a E)
  have ba : b≠a := fun e => hb (by simp [e])
  have bE : b∉E := fun e => hb (Finset.mem_insert_of_mem e)
  let τ : context ⊤ E := ⟨Equiv.swap a b,trivial,fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun eq => ha (eq ▸ hx)) (fun eq => bE (eq ▸ hx))⟩
  let β := completion α dense smooth
  obtain ⟨graph,respects⟩ := lift_structure α dense smooth G R τ
  have inner : VertexInternal α (β τ) := by
    refine ⟨{a,b},fun d h => ?_⟩
    rw [← agrees_dense α dense smooth d]
    change β (forget d) * β τ = β τ * β (forget d)
    rw [← map_mul,← map_mul]
    apply congrArg β
    apply Subtype.ext
    change d.val * Equiv.swap a b = Equiv.swap a b * d.val
    rw [Equiv.mul_swap_eq_swap_mul,h a (by simp),h b (by simp)]
  obtain ⟨u,read⟩ := R.full (β τ) graph inner
  have comm (p : Palette) : Commute u (constant p) := by
    apply R.faithful
    rw [map_mul,map_mul,read]
    apply Equiv.ext
    intro v
    exact (respects (constant p) v).symm
  have id : β τ=1 := read.symm.trans ((congrArg R.rep (codes_centralizer u (comm left) (comm right))).trans R.rep.map_one)
  have move : R.rep (spike b) = R.rep (spike a) := by
    apply Equiv.ext
    intro v
    have e := respects (spike a) v
    rw [rename_spike,show τ.val a=b from Equiv.swap_apply_left ..] at e
    change R.rep (spike b) (β τ v) = β τ (R.rep (spike a) v) at e
    simpa only [id,Equiv.Perm.one_apply] using e
  exact ba (spike_inj (R.faithful move))

end DenseFrucht
