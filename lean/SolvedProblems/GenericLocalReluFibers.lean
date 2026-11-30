module

public import SolvedProblems.LocalFiberDetermination

@[expose] public section
open ReluStability MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LocalFiber

/-- Scalar feedforward expressions. An affine gate is formed by adding
scaled predecessors and a bias; the optional activation is the positive part.
Polynomial coefficients include constants and independent trainable weights. -/
inductive Net (p d : ℕ) where
  | leaf (a : Form p d)
  | add (f g : Net p d)
  | scale (a : Coeff p) (f : Net p d)
  | relu (f : Net p d)

def Net.eval {p d : ℕ} : Net p d → Param p → Point d → ℝ
  | .leaf a, θ, x => a.eval θ x
  | .add f g, θ, x => f.eval θ x + g.eval θ x
  | .scale a f, θ, x => MvPolynomial.eval θ a * f.eval θ x
  | .relu f, θ, x => max (f.eval θ x) 0

theorem Net.continuous_eval {p d : ℕ} (f : Net p d) : Continuous (Function.uncurry f.eval) := by
  induction f with
  | leaf a => exact a.continuous_eval
  | add f g ih jh => exact ih.add jh
  | scale a f ih => exact (a.continuous_eval.comp continuous_fst).mul ih
  | relu f ih => exact ih.max continuous_const

def addForm {p d : ℕ} (f g : Form p d) : Form p d := ⟨f.bias+g.bias,fun j => f.weight j+g.weight j⟩

def zeroForm (p d : ℕ) : Form p d := ⟨0,fun _ => 0⟩

theorem eval_addForm {p d : ℕ} (f g : Form p d) (θ : Param p) (x : Point d) :
    (addForm f g).eval θ x = f.eval θ x + g.eval θ x := by
  simp only [Form.eval,addForm,map_add,add_mul,Finset.sum_add_distrib]
  ring

/-- The finitely many affine output formulas obtained by resolving all gates. -/
def Net.pieces {p d : ℕ} : Net p d → Finset (Form p d) := by
  classical
  exact fun f => match f with
    | .leaf a => {a}
    | .add u v => (u.pieces ×ˢ v.pieces).image fun a => addForm a.1 a.2
    | .scale a u => u.pieces.image (Form.scale a)
    | .relu u => insert (zeroForm p d) u.pieces

theorem Net.selects {p d : ℕ} (f : Net p d) (θ : Param p) (x : Point d) :
    ∃ i ∈ f.pieces, f.eval θ x = i.eval θ x := by
  classical
  induction f with
  | leaf a => exact ⟨a,by simp [pieces],rfl⟩
  | add u v iu iv =>
    obtain ⟨a,ha,ea⟩ := iu
    obtain ⟨b,hb,eb⟩ := iv
    exact ⟨addForm a b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      by simp only [eval,eval_addForm,ea,eb]⟩
  | scale a u ih =>
    obtain ⟨i,hi,ei⟩ := ih
    exact ⟨i.scale a,Finset.mem_image.mpr ⟨i,hi,rfl⟩,by simp only [eval,Form.eval_scale,ei]⟩
  | relu u ih =>
    obtain ⟨i,hi,ei⟩ := ih
    rcases le_total 0 (u.eval θ x) with h | h
    · exact ⟨i,Finset.mem_insert_of_mem hi,by simpa only [eval,max_eq_left h] using ei⟩
    · exact ⟨zeroForm p d,Finset.mem_insert_self ..,by simp [eval,max_eq_right h,zeroForm,Form.eval]⟩

theorem scalar_local {p d : ℕ} (f : Net p d) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L, ∃ V : Set (Param p),
      IsOpen V ∧ θ ∈ V ∧ ∃ Z : Finset (Point d), ∀ u ∈ V, ∀ v ∈ V,
        (∀ z ∈ Z, f.eval u z = f.eval v z) ↔ f.eval u = f.eval v := by
  classical
  apply finite_selection (fun i : (↑f.pieces : Set (Form p d)) => i.val)
    Subtype.val_injective f.eval f.continuous_eval
  intro η x
  obtain ⟨i,hi,he⟩ := f.selects η x
  exact ⟨⟨i,hi⟩,he⟩

def realize {p d q : ℕ} (net : Fin q → Net p d) (θ : Param p) (x : Point d) : Fin q → ℝ :=
  fun j => (net j).eval θ x

/-- Near every parameter of an open, dense, full-measure polynomial
complement, one finite batch decides equality on the entire input space.
The two compared parameters can be any two points of the neighborhood. -/
theorem generic_local_batch {p d q : ℕ} (net : Fin q → Net p d) :
    ∃ L : List (Coeff p), IsOpen (Good L) ∧ Dense (Good L) ∧
      (∀ᵐ θ : Param p ∂volume, θ ∈ Good L) ∧
      ∀ θ ∈ Good L, ∃ V : Set (Param p), IsOpen V ∧ θ ∈ V ∧
        ∃ Z : Finset (Point d), ∀ u ∈ V, ∀ v ∈ V,
        (∀ z ∈ Z, realize net u z = realize net v z) ↔ realize net u = realize net v := by
  classical
  choose L hL using (fun j => scalar_local (net j))
  let all := (Finset.univ : Finset (Fin q)).toList.flatMap L
  refine ⟨all,(good_locus all).1,(good_locus all).2.1,(good_locus all).2.2,?_⟩
  intro θ hθ
  have hθj (j : Fin q) : θ ∈ Good (L j) :=
    fun a ha => hθ a (List.mem_flatMap.mpr ⟨j,by simp,ha⟩)
  choose V hop hm Z hZ using fun j => hL j θ (hθj j)
  refine ⟨⋂ j, V j,isOpen_iInter_of_finite hop,Set.mem_iInter.mpr hm,Finset.univ.biUnion Z,?_⟩
  intro u hu v hv
  refine ⟨fun he => ?_, fun e z _ => congrFun e z⟩
  funext x j
  apply congrFun ((hZ j u (Set.mem_iInter.mp hu j) v (Set.mem_iInter.mp hv j)).mp ?_) x
  intro z hz
  exact congrFun (he z (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩)) j

end LocalFiber
