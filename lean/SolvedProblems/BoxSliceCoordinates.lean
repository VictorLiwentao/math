module

public import SolvedProblems.BoxSobolevEnergy
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace BoxSlice
open scoped ContDiff
open MeasureTheory Set BoxSobolev Finset
abbrev Axis := Fin 5
abbrev V := Euclid 5
abbrev Base := Fin 4→ℝ
def box (a b : Axis→ℝ) : Set V := {x|∀k,x k∈Icc (a k) (b k)}
def erodeLow (a : Axis→ℝ) (δ : ℝ) := fun k=>a k+δ
def erodeHigh (b : Axis→ℝ) (δ : ℝ) := fun k=>b k-δ

theorem subtract_ball {a b : Axis→ℝ} {x y : V} {δ : ℝ}
    (hx : x∈box (erodeLow a δ) (erodeHigh b δ)) (hy : ‖y‖≤δ) : x-y∈box a b := by
  intro i
  have h : |y i|≤δ := (PiLp.norm_apply_le y i).trans hy
  obtain ⟨lo,hi⟩:=abs_le.mp h
  obtain ⟨l,r⟩:=hx i
  change a i+δ≤x i at l
  change x i≤b i-δ at r
  change a i≤x i-y i ∧ x i-y i≤b i
  constructor <;> linarith

theorem mollified_plateau {𝕜 : Type*} [RCLike 𝕜] {a b : Axis→ℝ} {δ : ℝ}
    {η p : V→𝕜} (mass : (∫y,η y)=1) (supp : ∀ y,η y≠0→‖y‖≤δ)
    (hu : ∀ z∈box a b,p z=1) {x : V} (hx : x∈box (erodeLow a δ) (erodeHigh b δ)) :
    (∫ y,η y*p (x-y))=1 := by
  rw [←mass];apply integral_congr_ae
  filter_upwards with y
  by_cases hy : η y=0
  · simp [hy]
  · simp [hu _ (subtract_ball hx (supp y hy))]

def insert (k : Axis) (y : Base) (s : ℝ) : V := WithLp.toLp 2 (k.insertNth s y)

theorem insert_linear (k : Axis) (y : Base) (s : ℝ) :
    insert k y s=insert k y 0+s • unit 5 k := by
  ext i
  refine Fin.succAboveCases k ?_ (fun r=>?_) i <;> simp [insert,unit,PiLp.single_apply]

theorem plane_integral (k : Axis) {g : V→ℝ} (hg : Integrable g) :
    (∫x,g x)=∫y : Base,∫s : ℝ,g (insert k y s) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have h:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  let f:=fun x : Axis→ℝ=>g (WithLp.toLp 2 x)
  have hf : Integrable f := (p.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg
  rw [show (∫ x,g x)=∫x,f x from p.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f]
  change (∫ x,f x ∂Measure.pi (fun _=>volume))=_
  rw [←h.integral_comp']
  have ht:Integrable (fun z : ℝ×Base=>f (q.symm z)) (volume.prod volume):=(h.integrable_comp_emb q.symm.measurableEmbedding).mpr hf
  exact integral_prod_symm _ ht

theorem slice_integrable (k : Axis) {g : V→ℝ} (hg : Integrable g) :
    ∀ᵐ y : Base,Integrable (fun s=>g (insert k y s)) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have h:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  let f:=fun x : Axis→ℝ=>g (WithLp.toLp 2 x)
  have hf : Integrable f := (p.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg
  have ht:Integrable (fun z : ℝ×Base=>f (q.symm z)) (volume.prod volume):=(h.integrable_comp_emb q.symm.measurableEmbedding).mpr hf
  exact ht.prod_left_ae

def pureD (u : V→ℝ) (k : Axis) (j : ℕ) := coordinateDerivative u (fun _ : Fin j=>k)

theorem pure_cont {u : V→ℝ} (hu : ContDiff ℝ ∞ u) (k : Axis) (j : ℕ) : Continuous (pureD u k j) := by
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ : Fin j=>unit 5 k)).continuous.comp
    (hu.continuous_iteratedFDeriv (mod_cast (le_top : (j:ℕ∞)≤⊤)))

theorem pure_deriv {u : V→ℝ} (hu : ContDiff ℝ ∞ u) (k : Axis) (j : ℕ) (y : Base) (s : ℝ) :
    HasDerivAt (fun t=>pureD u k j (insert k y t)) (pureD u k (j+1) (insert k y s)) s := by
  rw [show (fun t=>pureD u k j (insert k y t))=(fun t=>pureD u k j (insert k y 0+t • unit 5 k)) by funext t;rw [←insert_linear],insert_linear k y s]
  let F:=fun x : V=>iteratedFDeriv ℝ j u x (fun _=>unit 5 k)
  have diff : Differentiable ℝ F := fun x=>
    (hu.differentiable_iteratedFDeriv (m:=j) (mod_cast ENat.natCast_lt_top j) x).continuousMultilinear_apply_const _
  have dl : DifferentiableAt ℝ (fun t : ℝ=>F (insert k y 0+t • unit 5 k)) s :=
    diff.differentiableAt.comp s (by fun_prop)
  exact dl.hasDerivAt.congr_deriv ((hu.of_le (show ((j:WithTop ℕ∞)+1)≤∞ by exact_mod_cast (le_top : (j:ℕ∞)+1≤⊤))).contDiffAt.deriv_fderiv_add_smul)
end BoxSlice
