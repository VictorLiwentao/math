module

public import SolvedProblems.ReluStabilitySweep
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber

abbrev Point := ReluStability.Input
abbrev Param := ReluStability.Params

def affine {d : ℕ} (b : ℝ) (w x : Point d) : ℝ := b + ∑ j, w j * x j

theorem affine_shift {d : ℕ} (b : ℝ) (w x : Point d) (j : Fin d) (r : ℝ) :
    affine b w (x + Pi.single j r) = affine b w x + w j * r := by
  classical
  simp only [affine, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Every open region contains a finite affine interpolation batch. -/
theorem interpolation {d : ℕ} {U : Set (Point d)} (ho : IsOpen U) {x : Point d} (hx : x ∈ U) :
    ∃ Z : Finset (Point d), x ∈ Z ∧ (↑Z : Set (Point d)) ⊆ U ∧
    ∀ b c w v, (∀ z ∈ Z, affine b w z = affine c v z) → ∀ y, affine b w y = affine c v y := by
  classical
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho x hx
  let shift (j : Fin d) : Point d := x + Pi.single j (r/2)
  let Z := insert x (Finset.univ.image shift)
  have hxZ : x ∈ Z := Finset.mem_insert_self ..
  refine ⟨Z,hxZ,?_,?_⟩
  · intro y hy
    obtain rfl | hy := Finset.mem_insert.mp hy
    · exact hx
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      apply hin
      simpa [shift,Metric.mem_ball,dist_eq_norm,Pi.norm_single,Real.norm_eq_abs,abs_of_pos hr] using half_lt_self hr
  · intro b c w v he y
    have hw : w = v := by
      ext j
      have eq := he (shift j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      dsimp [shift] at eq
      rw [affine_shift,affine_shift,he x hxZ] at eq
      exact (mul_right_cancel₀ (half_pos hr).ne' (add_left_cancel eq))
    subst v
    have hb := he x hxZ
    simpa [affine] using congrArg (fun t => t + ∑ j, w j*y j) (add_right_cancel (show b + _ = c + _ from hb))

def Cmp (a b : ℝ) (s : Bool) : Prop := if s then a < b else b < a

theorem cmp_ne {a b : ℝ} {s : Bool} (h : Cmp a b s) : a ≠ b := by
  cases s <;> simp [Cmp] at h <;> grind

def Chamber {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι) (s : ι → ι → Bool)
    (θ : Param p) : Set (Point d) := {x | ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      Cmp ((F i).eval θ x) ((F j).eval θ x) (s i j)}

theorem input_cont {p d : ℕ} (f : Form p d) (θ : Param p) : Continuous (f.eval θ) :=
  f.continuous_eval.comp (f := fun x : Point d => (θ,x)) (continuous_const.prodMk continuous_id)

theorem parameter_cont {p d : ℕ} (f : Form p d) (x : Point d) :
    Continuous (fun θ => f.eval θ x) :=
  f.continuous_eval.comp (f := fun θ : Param p => (θ,x)) (continuous_id.prodMk continuous_const)

theorem chamber_open {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι)
    (s : ι → ι → Bool) (θ : Param p) : IsOpen (Chamber F A s θ) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have c (i : ι) : Continuous ((F i).eval θ) :=
    input_cont (F i) θ
  apply A.finite_toSet.eventually_all.mpr
  intro i hi
  apply A.finite_toSet.eventually_all.mpr
  intro j hj
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hij => (hij h).elim
  have base := hx i hi j hj h
  have he : ∀ᶠ y in 𝓝 x, Cmp ((F i).eval θ y) ((F j).eval θ y) (s i j) := by
    cases b : s i j
    · exact (isOpen_lt (c j) (c i)).mem_nhds (by simpa [Cmp,b] using base)
    · exact (isOpen_lt (c i) (c j)).mem_nhds (by simpa [Cmp,b] using base)
  exact he.mono fun _ e _ => e

theorem eval_mix {p d : ℕ} (f : Form p d) (θ : Param p) (x y : Point d) {a b : ℝ} (hab : a+b=1) :
    f.eval θ (a • x + b • y) = a*f.eval θ x + b*f.eval θ y := by
  simp only [Form.eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [show (∑ i, (MvPolynomial.eval θ) (f.weight i) * (a * x i)) =
    ∑ i, a * ((MvPolynomial.eval θ) (f.weight i) * x i) by apply Finset.sum_congr rfl; intros; ring]
  rw [show (∑ i, (MvPolynomial.eval θ) (f.weight i) * (b * y i)) =
    ∑ i, b * ((MvPolynomial.eval θ) (f.weight i) * y i) by apply Finset.sum_congr rfl; intros; ring]
  nlinarith only [congrArg (fun t : ℝ => t * (MvPolynomial.eval θ) f.bias) hab]

theorem chamber_convex {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι)
    (s : ι → ι → Bool) (θ : Param p) : Convex ℝ (Chamber F A s θ) := by
  intro x hx y hy a b ha hb hab i hi j hj hij
  rw [eval_mix _ _ _ _ hab,eval_mix _ _ _ _ hab]
  have combine {u v w z : ℝ} (hu : u < v) (hw : w < z) : a*u+b*w < a*v+b*z := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp_all
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha') (mul_le_mul_of_nonneg_left hw.le hb)
  have e := hx i hi j hj hij
  have g := hy i hi j hj hij
  cases hs : s i j <;> simp [Cmp,hs] at e g ⊢ <;> exact combine e g

/-- A continuous selection of finitely many functions uses the same branch
throughout a connected region where their values are distinct. -/
theorem one_branch {X ι : Type*} [TopologicalSpace X] (A : Finset ι) (f : X → ℝ)
    (g : ι → X → ℝ) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (sel : ∀ x, ∃ i ∈ A, f x = g i x) {S : Set X} (conn : IsPreconnected S)
    (sep : ∀ x ∈ S, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → g i x ≠ g j x)
    {z : X} (hz : z ∈ S) {k : ι} (hk : k ∈ A) (base : f z = g k z) :
    ∀ x ∈ S, f x = g k x := by
  classical
  let U : Set X := ⋂ j ∈ A.erase k, {x | f x ≠ g j x}
  let V : Set X := {x | f x ≠ g k x}
  have hop : IsOpen U := isOpen_biInter_finset fun j _ => isOpen_ne_fun hf (hg j)
  have hvop : IsOpen V := isOpen_ne_fun hf (hg k)
  have test (x) : x ∈ U ↔ ∀ j ∈ A, j ≠ k → f x ≠ g j x := by simp [U]; grind
  have hzU : z ∈ U := (test z).mpr fun j hj hjk => base ▸ sep z hz k hk j hj (Ne.symm hjk)
  intro x hx
  by_contra h
  obtain ⟨w,hw,hu,hv⟩ := conn U V hop hvop (by
    intro y hy
    by_cases he : f y = g k y
    · exact Or.inl ((test y).mpr fun j hj hjk => he ▸ sep y hy k hk j hj (Ne.symm hjk))
    · exact Or.inr he) ⟨z,hz,hzU⟩ ⟨x,hx,h⟩
  obtain ⟨j,hj,he⟩ := sel w
  by_cases hjk : j=k
  · exact hv (hjk ▸ he)
  · exact (test w).mp hu j hj hjk he

end LocalFiber
