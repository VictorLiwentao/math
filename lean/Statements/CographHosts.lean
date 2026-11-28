module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace CographHosts
open SimpleGraph Classical

/-- Change exactly the adjacency on the unordered pair a,b. -/
def edit {V : Type*} (G : SimpleGraph V) (a b : V) (_hab : a ≠ b) : SimpleGraph V :=
  (G \ edge a b) ⊔ (edge a b \ G)

/-- Induced saturation, with each single adjacency change required to create H. -/
def Saturates {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :=
  IsEmpty (H ↪g G) ∧ ∀ (a b : V) (h : a ≠ b), Nonempty (H ↪g edit G a b h)

theorem must_use {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (free : IsEmpty (H ↪g G))
    {a b : V} {diff : a ≠ b} (e : H ↪g edit G a b diff) : ∃ x, e x = a := by
  classical
  by_contra absent
  apply free.false
  exact { toEmbedding := e.toEmbedding
          map_rel_iff' := fun {x y} => by
            have h : (edit G a b diff).Adj (e x) (e y) ↔ H.Adj x y := e.map_rel_iff
            change G.Adj (e x) (e y) ↔ H.Adj x y
            have avoid : ¬(e x=a ∧ e y=b ∨ e x=b ∧ e y=a) := by
              rintro (⟨ex,_⟩|⟨_,ey⟩)
              · exact absent ⟨x,ex⟩
              · exact absent ⟨y,ey⟩
            exact (show (edit G a b diff).Adj (e x) (e y) ↔ G.Adj (e x) (e y) by
              have absentEdge : ¬(edge a b).Adj (e x) (e y) :=
                fun hit => avoid ((edge_adj a b _ _).mp hit).1
              change (_ ∧ ¬ _ ∨ _ ∧ ¬ _) ↔ _
              exact ⟨fun hadj => hadj.elim And.left (fun p => (absentEdge p.1).elim),
                fun hadj => Or.inl ⟨hadj, absentEdge⟩⟩).symm.trans h }

theorem incompatible {U W : Type*} {H : SimpleGraph U} {K : SimpleGraph W}
    (e f : H ↪g K) (disjoint : ∀ x y, e x ≠ f y) (G : SimpleGraph ℕ) :
    ¬ (Saturates G H ∧ Saturates G K) := by
  rintro ⟨h,k⟩
  obtain ⟨r⟩ := k.2 0 1 Nat.zero_ne_one
  obtain ⟨x,hx⟩ := must_use h.1 (e.trans r)
  obtain ⟨y,hy⟩ := must_use h.1 (f.trans r)
  exact disjoint x y (r.injective (hx.trans hy.symm))

abbrev part (n : ℕ) := Fin (2^(n+1))
abbrev target (n : ℕ) := completeBipartiteGraph (part n) (part n)

def copyIndex {i j : ℕ} (h : i < j) (half : Fin 2) : part i ↪ part j where
  toFun x := ⟨2*x.val+half.val,by
    have e : 2^(i+2) ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at e
    have := x.isLt
    have := half.isLt
    omega⟩
  inj' := fun x y e => Fin.ext (by have t := congrArg Fin.val e; dsimp at t; omega)

def copy {i j : ℕ} (h : i < j) (half : Fin 2) : target i ↪g target j where
  toFun := Sum.map (copyIndex h half) (copyIndex h half)
  inj' := Sum.map_injective.mpr ⟨(copyIndex h half).injective,(copyIndex h half).injective⟩
  map_rel_iff' := by rintro (x|x) (y|y) <;> rfl

theorem exclusive {i j : ℕ} (h : i < j) (G : SimpleGraph ℕ) :
    ¬ (Saturates G (target i) ∧ Saturates G (target j)) := by
  apply incompatible (copy h 0) (copy h 1)
  rintro (x|x) (y|y) eq
  all_goals simp only [copy,RelEmbedding.coe_mk,Function.Embedding.coeFn_mk,Sum.map_inl,
    Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq
  all_goals have e := congrArg Fin.val eq; change 2*x.val+0=2*y.val+1 at e; omega

/-- Every cover of the dyadic balanced complete bipartite graphs by
single-edit induced-saturated hosts contains countably many distinct hosts. -/
theorem hosts_infinite {J : Type*} (hosts : J → SimpleGraph ℕ)
    (covers : ∀ n, ∃ j, Saturates (hosts j) (target n)) : Nonempty (ℕ ↪ J) := by
  choose pick good using covers
  refine ⟨⟨pick,fun {i j} eq => ?_⟩⟩
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (exclusive lt _ ⟨good i,eq ▸ good j⟩)
  · rfl
  · exact False.elim (exclusive gt _ ⟨good j,eq.symm ▸ good i⟩)

/-- In particular there is no single simultaneous host, the original
common-host question, even when restricted to these connected cographs. -/
theorem no_simultaneous_host : ¬ ∃ G : SimpleGraph ℕ, ∀ n, Saturates G (target n) := by
  rintro ⟨G,h⟩
  exact exclusive (i:=0) (j:=1) Nat.zero_lt_one G ⟨h 0,h 1⟩

theorem target_connected (n : ℕ) : (target n).Connected := by
  have z : part n := ⟨0,Nat.two_pow_pos _⟩
  have lr (x y : part n) : (target n).Reachable (.inl x) (.inr y) :=
    (show (target n).Adj (.inl x) (.inr y) by simp [target]).reachable
  apply (connected_iff_exists_forall_reachable (G := target n)).mpr
  refine ⟨.inl z,?_⟩
  rintro (y|y)
  · exact (lr z z).trans (lr y z).symm
  · exact lr z y

/-- The targets are cographs by the induced four-vertex path characterization. -/
theorem target_cograph (n : ℕ) : IsEmpty (pathGraph 4 ↪g target n) := by
  constructor
  intro e
  have criterion (a b : Fin 4) : (pathGraph 4).Adj a b ↔ (e a).isLeft ≠ (e b).isLeft := by
    rw [← e.map_rel_iff]
    cases e a <;> cases e b <;> simp [target]
  have h01 := (criterion 0 1).mp (by decide)
  have h12 := (criterion 1 2).mp (by decide)
  have h23 := (criterion 2 3).mp (by decide)
  have h03 : ¬ (pathGraph 4).Adj 0 3 := by decide
  apply h03 ((criterion 0 3).mpr ?_)
  cases h0 : (e 0).isLeft <;> cases h1 : (e 1).isLeft <;> cases h2 : (e 2).isLeft <;> cases h3 : (e 3).isLeft <;> simp_all

end CographHosts
