module

public import SolvedProblems.LocalFiberChambers

@[expose] public section
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber

theorem distinct_coeff {p d : ℕ} {f g : Form p d} (h : f ≠ g) :
    ∃ q : Coeff p, q ≠ 0 ∧ (q = f.bias-g.bias ∨ ∃ j,q=f.weight j-g.weight j) := by
  classical
  by_cases hb : f.bias = g.bias
  · by_cases hw : f.weight = g.weight
    · exact False.elim (h (by cases f; cases g; congr))
    · obtain ⟨j,hj⟩ : ∃ j, f.weight j ≠ g.weight j := by
        by_contra! he
        exact hw (funext he)
      exact ⟨_,sub_ne_zero.mpr hj,Or.inr ⟨j,rfl⟩⟩
  · exact ⟨_,sub_ne_zero.mpr hb,Or.inl rfl⟩

def chosenCoeff {p d : ℕ} (f g : Form p d) : Coeff p := by
  classical
  exact if h : f ≠ g then (distinct_coeff h).choose else 0

theorem separated {p d : ℕ} {f g : Form p d} {θ : Param p} (hf : f ≠ g)
    (hq : MvPolynomial.eval θ (chosenCoeff f g) ≠ 0) : ∃ x, f.eval θ x ≠ g.eval θ x := by
  classical
  by_contra! h
  have hb : MvPolynomial.eval θ f.bias = MvPolynomial.eval θ g.bias := by simpa [Form.eval] using h 0
  have hw (j : Fin d) : MvPolynomial.eval θ (f.weight j) = MvPolynomial.eval θ (g.weight j) := by
    have he := h ((0 : Point d) + Pi.single j 1)
    change affine _ _ _ = affine _ _ _ at he
    rw [affine_shift,affine_shift] at he
    simpa [affine,hb] using he
  unfold chosenCoeff at hq
  rw [dif_pos hf] at hq
  obtain e | ⟨j,e⟩ := (distinct_coeff hf).choose_spec.2
  · exact hq (by simp [e,hb])
  · exact hq (by simp [e,hw])

theorem dense_pair {p d : ℕ} {f g : Form p d} {θ : Param p}
    (hne : ∃ y, f.eval θ y ≠ g.eval θ y) : Dense {x | f.eval θ x ≠ g.eval θ x} := by
  apply dense_iff_inter_open.mpr
  intro U hu ⟨x,hx⟩
  by_contra hempty
  obtain ⟨Z,_,hZ,rec⟩ := interpolation hu hx
  have hall : ∀ y, f.eval θ y = g.eval θ y := rec (MvPolynomial.eval θ f.bias) (MvPolynomial.eval θ g.bias)
      (fun j => MvPolynomial.eval θ (f.weight j)) (fun j => MvPolynomial.eval θ (g.weight j)) (fun z hz => by
    by_contra ne
    exact hempty ⟨z,hZ hz,ne⟩)
  exact hne.elim fun y hy => hy (hall y)

def Strict {ι : Type*} {p d : ℕ} (F : ι → Form p d) (θ : Param p) : Set (Point d) :=
  {x | ∀ i j, i ≠ j → (F i).eval θ x ≠ (F j).eval θ x}

theorem dense_strict {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) (θ : Param p)
    (hd : ∀ i j, i ≠ j → ∃ x, (F i).eval θ x ≠ (F j).eval θ x) : Dense (Strict F θ) := by
  classical
  let u (ij : ι×ι) : Set (Point d) := {x | ij.1 ≠ ij.2 → (F ij.1).eval θ x ≠ (F ij.2).eval θ x}
  have eq : Strict F θ = ⋂ ij, u ij := by ext x; simp [Strict,u]
  have hu (i j : ι) (h : i ≠ j) : u (i,j) = {x | (F i).eval θ x ≠ (F j).eval θ x} := by
    ext x
    exact ⟨fun hh => hh h,fun hh _ => hh⟩
  rw [eq]
  apply dense_iInter_of_isOpen
  · rintro ⟨i,j⟩
    by_cases h : i=j
    · simp [u,h]
    · rw [hu i j h]
      exact isOpen_ne_fun (input_cont (F i) θ) (input_cont (F j) θ)
  · rintro ⟨i,j⟩
    by_cases h : i=j
    · simp [u,h]
    · rw [hu i j h]
      exact dense_pair (hd i j h)

def orderAt {ι : Type*} {p d : ℕ} (F : ι → Form p d) (θ : Param p) (x : Point d) (i j : ι) :
    Bool := decide ((F i).eval θ x < (F j).eval θ x)

theorem mem_order {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) {θ : Param p}
    {x : Point d} (hx : x ∈ Strict F θ) : x ∈ Chamber F Finset.univ (orderAt F θ x) θ := by
  intro i _ j _ hij
  have h := hx i j hij
  by_cases e : (F i).eval θ x < (F j).eval θ x
  · simp [Cmp,orderAt,e]
  · simp [Cmp,orderAt,e,lt_of_le_of_ne (le_of_not_gt e) h.symm]

theorem transport_chamber {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    {θ η : Param p} {x y : Point d} (h : ∀ i j, SignType.sign (((F i).sub (F j)).eval θ x) =
     SignType.sign (((F i).sub (F j)).eval η y)) (s : ι → ι → Bool) :
    x ∈ Chamber F Finset.univ s θ ↔ y ∈ Chamber F Finset.univ s η := by
  have same (i j) : ((F i).eval θ x < (F j).eval θ x) ↔ ((F i).eval η y < (F j).eval η y) := by
    have he := h i j
    rw [Form.eval_sub,Form.eval_sub] at he
    exact (sign_sub_iff ..).mp he |>.1
  constructor <;> intro hx i hi j hj hij <;> have e := hx i hi j hj hij <;>
    cases he : s i j <;> simp only [Cmp,he,Bool.false_eq_true,↓reduceIte] at e ⊢
  · exact (same j i).mp e
  · exact (same i j).mp e
  · exact (same j i).mpr e
  · exact (same i j).mpr e

/-- Sign patterns of the entire candidate list persist locally, and distinct
symbolic affine forms remain different as functions of the input. -/
theorem stable_orders {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) (hi : Function.Injective F) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L, ∀ᶠ η in 𝓝 θ, Dense (Strict F η) ∧
      ∀ s : ι → ι → Bool, (Chamber F Finset.univ s η).Nonempty → (Chamber F Finset.univ s θ).Nonempty := by
  classical
  let pairs := (Finset.univ : Finset (ι×ι)).toList
  let tests := pairs.map (fun ij => (F ij.1).sub (F ij.2))
  let cs := pairs.map fun ij => chosenCoeff (F ij.1) (F ij.2)
  let L := discriminants d tests ++ cs
  refine ⟨L,?_⟩
  intro θ hθ
  have disc : θ ∈ Good (discriminants d tests) := fun q hq => hθ q (List.mem_append_left _ hq)
  obtain ⟨V,hV,hθV,H,hal,_⟩ := (arrangement_stable tests).2.2.2 θ disc
  filter_upwards [hV.mem_nhds hθV,(good_locus L).1.mem_nhds hθ] with η hη hgood
  constructor
  · apply dense_strict F
    intro i j hij
    have ne := hi.ne hij
    apply separated ne
    apply hgood
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨(i,j),by simp [pairs],rfl⟩
    · simp [chosenCoeff,dif_pos ne,(distinct_coeff ne).choose_spec.1]
  · rintro s ⟨y,hy⟩
    let u : V := ⟨η,hη⟩
    obtain ⟨x,hx⟩ := (H.map u).surjective y
    refine ⟨x,(transport_chamber F (fun i j => ?_) s).mpr hy⟩
    simpa only [←hx] using hal u ((F i).sub (F j)) (List.mem_map.mpr ⟨(i,j),by simp [pairs],rfl⟩) x

end LocalFiber
