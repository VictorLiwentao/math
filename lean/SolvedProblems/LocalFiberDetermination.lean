module

public import SolvedProblems.LocalFiberOrders

@[expose] public section
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber

theorem param_chamber {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    (s : ι → ι → Bool) {θ : Param p} {x : Point d} (h : x ∈ Chamber F Finset.univ s θ) :
    ∀ᶠ η in 𝓝 θ, x ∈ Chamber F Finset.univ s η := by
  classical
  have hc (i : ι) : Continuous fun η => (F i).eval η x :=
    parameter_cont (F i) x
  apply eventually_all.mpr; intro i
  apply Eventually.mono ?_ (fun _ h _ => h)
  apply eventually_all.mpr; intro j
  by_cases e : i=j
  · exact Eventually.of_forall fun _ _ hij => False.elim (hij e)
  · have g := h i (Finset.mem_univ i) j (Finset.mem_univ j) e
    have ee : ∀ᶠ η in 𝓝 θ, Cmp ((F i).eval η x) ((F j).eval η x) (s i j) := by
      cases hs : s i j
      · exact (isOpen_lt (hc j) (hc i)).mem_nhds (by simpa [Cmp,hs] using g)
      · exact (isOpen_lt (hc i) (hc j)).mem_nhds (by simpa [Cmp,hs] using g)
    exact ee.mono fun _ h _ _ => h

theorem fixed_index {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    {f : Param p → Point d → ℝ} (hf : Continuous (Function.uncurry f))
    (sel : ∀ η x, ∃ i, f η x = (F i).eval η x) {θ : Param p} {x : Point d} {k : ι}
    (h : f θ x = (F k).eval θ x) (sep : ∀ j, j ≠ k → (F k).eval θ x ≠ (F j).eval θ x) :
    ∀ᶠ η in 𝓝 θ, f η x = (F k).eval η x := by
  have ex : ∀ᶠ η in 𝓝 θ, ∀ j, j ≠ k → f η x ≠ (F j).eval η x := by
    apply eventually_all.mpr
    intro j
    by_cases e : j=k
    · exact Eventually.of_forall fun _ h => (h e).elim
    · have op : IsOpen {η | f η x ≠ (F j).eval η x} :=
        isOpen_ne_fun (hf.comp (f := fun η : Param p => (η,x)) (continuous_id.prodMk continuous_const))
          (parameter_cont (F j) x)
      have ev : ∀ᶠ η in 𝓝 θ, f η x ≠ (F j).eval η x :=
        op.mem_nhds (show f θ x ≠ (F j).eval θ x by rw [h]; exact sep j e)
      exact ev.mono fun _ hh _ => hh
  filter_upwards [ex] with η he
  obtain ⟨i,hi⟩ := sel η x
  by_cases e : i=k
  · simpa [e] using hi
  · exact (he i e hi).elim

/-- A continuous selection of finitely many polynomial-parameter affine pieces
is locally identified, at generic parameters, from finitely many fixed inputs. -/
theorem finite_selection {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    (hi : Function.Injective F) (f : Param p → Point d → ℝ) (hf : Continuous (Function.uncurry f))
    (sel : ∀ η x, ∃ i, f η x = (F i).eval η x) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L,
      ∃ V : Set (Param p), IsOpen V ∧ θ ∈ V ∧ ∃ Z : Finset (Point d),
        ∀ u ∈ V, ∀ v ∈ V, (∀ z ∈ Z, f u z = f v z) ↔ f u = f v := by
  classical
  obtain ⟨L,hL⟩ := stable_orders F hi
  refine ⟨L,?_⟩
  intro θ hθ
  let D := {s : ι → ι → Bool // (Chamber F Finset.univ s θ).Nonempty}
  haveI : Fintype D := Fintype.ofFinite D
  choose z hz using (fun t : D => t.property)
  choose Z hzZ hZ rec using (fun t : D => interpolation (chamber_open F _ t.val θ) (hz t))
  choose k hk using (fun t : D => sel θ (z t))
  let A := Finset.univ.image k
  let B := Finset.univ.biUnion Z
  have hkA (t : D) : k t ∈ A := Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have near : ∀ᶠ η in 𝓝 θ, ∀ t : D,
      (∀ x ∈ Z t, x ∈ Chamber F Finset.univ t.val η) ∧
      f η (z t) = (F (k t)).eval η (z t) := by
    apply eventually_all.mpr
    intro t
    apply Eventually.and
    · exact (Z t).finite_toSet.eventually_all.mpr fun x hx => param_chamber F t.val (hZ t hx)
    · exact fixed_index F hf sel (hk t) fun j hjk =>
        cmp_ne (hz t (k t) (Finset.mem_univ _) j (Finset.mem_univ _) hjk.symm)
  obtain ⟨V,hV,hop,hm⟩ := mem_nhds_iff.mp ((hL θ hθ).and near)
  let member (η) (hη : η ∈ V) {s} (hs : (Chamber F Finset.univ s η).Nonempty) : D :=
    ⟨s,(hV hη).1.2 s hs⟩
  have cF (i : ι) (η : Param p) : Continuous ((F i).eval η) :=
    input_cont (F i) η
  have cf (η : Param p) : Continuous (f η) := hf.comp (f := fun x : Point d => (η,x)) (continuous_const.prodMk continuous_id)
  have atCell (η) (hη : η ∈ V) (t : D) :
      ∀ x ∈ Chamber F Finset.univ t.val η, f η x = (F (k t)).eval η x := by
    apply one_branch Finset.univ _ _ (cf η) (fun i => cF i η)
      (fun x => (sel η x).elim fun i hi => ⟨i,Finset.mem_univ _,hi⟩)
      (chamber_convex F _ _ _).isPreconnected
      (fun x hx i hi j hj hij => cmp_ne (hx i hi j hj hij))
      ((hV hη).2 t |>.1 _ (hzZ t)) (Finset.mem_univ _) ((hV hη).2 t |>.2)
  have allSel (η) (hη : η ∈ V) : ∀ x, ∃ i ∈ A, f η x = (F i).eval η x := by
    let W := ⋃ i ∈ A, {x | f η x = (F i).eval η x}
    have hw : IsClosed W := isClosed_biUnion_finset fun i _ => isClosed_eq (cf η) (cF i η)
    have hs : Strict F η ⊆ W := by
      intro x hx
      have hcell := mem_order F hx
      let t := member η hη ⟨x,hcell⟩
      exact Set.mem_iUnion.mpr ⟨k t,Set.mem_iUnion.mpr ⟨hkA t,atCell η hη t x hcell⟩⟩
    intro x
    have he := closure_minimal hs hw ((hV hη).1.1 x)
    simpa [W] using he
  refine ⟨V,hop,hm,B,?_⟩
  intro u hu v hv
  refine ⟨fun htest => ?_,fun e z _ => congrFun e z⟩
  have agree (t : D) : ∀ y, (F (k t)).eval u y = (F (k t)).eval v y := by
    apply rec t (MvPolynomial.eval u (F (k t)).bias) (MvPolynomial.eval v (F (k t)).bias)
      (fun j => MvPolynomial.eval u ((F (k t)).weight j)) (fun j => MvPolynomial.eval v ((F (k t)).weight j))
    intro x hx
    exact (atCell u hu t x ((hV hu).2 t |>.1 x hx)).symm.trans <|
      (htest x (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩)).trans <|
        atCell v hv t x ((hV hv).2 t |>.1 x hx)
  have agreeA (i) (hi : i ∈ A) (y) : (F i).eval u y = (F i).eval v y := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact agree t y
  have sub (s) (x) (hx : x ∈ Chamber F Finset.univ s u) : x ∈ Chamber F A s v := by
    intro i hi j hj hij
    rw [←agreeA i hi,←agreeA j hj]
    exact hx i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hstrict : Strict F u ⊆ {x | f u x = f v x} := by
    intro x hx
    have hcell := mem_order F hx
    let t := member u hu ⟨x,hcell⟩
    have hvx : f v x = (F (k t)).eval v x := by
      apply one_branch A _ _ (cf v) (fun i => cF i v) (allSel v hv)
        (chamber_convex F A t.val v).isPreconnected (fun y hy i hi j hj hij => cmp_ne (hy i hi j hj hij))
        (sub t.val (z t) (((hV hu).2 t).1 _ (hzZ t))) (hkA t) (((hV hv).2 t).2)
        x (sub t.val x hcell)
    exact (atCell u hu t x hcell).trans ((agree t x).trans hvx.symm)
  exact funext fun x => closure_minimal hstrict (isClosed_eq (cf u) (cf v)) ((hV hu).1.1 x)

end LocalFiber
