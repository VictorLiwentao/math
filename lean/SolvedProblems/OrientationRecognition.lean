module

public import SolvedProblems.OrientationGraph
public import SolvedProblems.OrientationEvaluation

@[expose] public section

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
