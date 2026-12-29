module

public import SolvedProblems.MadimanSlope
public import SolvedProblems.MadimanFiniteNorm
public import SolvedProblems.MadimanNormKernel

/-! Theorem B for every strictly convex plane. Only finitely many values
of the norm are used in each test. The deficit depends on the norm and
the two axes but is uniform over the number, sites and signs of the weights. -/

@[expose] public section
noncomputable section
namespace RectangleMagnitude
namespace Windows
open FirstMagnitude Finset Project
variable {n : ℕ}

def kink (f : ℝ → ℝ) (s : ℝ) := f (s-width)+f (s+width)-2*f s
def total (m : Mixture) (v : ℂ) := (m.map (fun t => t.1 * |v.im - t.2*v.re|)).sum

theorem combine (z : Fin n → ℂ) (w : Fin n → ℝ) {s : ℝ}
    (rate : ∀ v, along z w v + toll*loss s v ≤ 1+|v|) (m : Mixture)
    (hm : ∀ t ∈ m, 0 ≤ t.1) :
    energy (fun i j => total m (z i-z j)) w + toll*kink (projected m) s ≤
      mass m + projected m 0 := by
  induction m with
  | nil => simp [total,energy,projected,kink,mass]
  | cons p m ih =>
    have rec' := ih fun t ht => hm t (List.mem_cons_of_mem _ ht)
    have h := mul_le_mul_of_nonneg_left (rate p.2) (hm p (by simp))
    have step : energy (fun i j => total (p::m) (z i-z j)) w =
        p.1*along z w p.2 + energy (fun i j => total m (z i-z j)) w := by
      simpa [total,along,ray] using energy_linear w
        (fun i j=> |ray p.2 (z i-z j)|) (fun i j=>total m (z i-z j)) p.1 1
    have kp : kink (projected (p::m)) s = p.1*loss s p.2 + kink (projected m) s := by
      simp [kink,projected,loss]
      ring
    have eq : projected (p::m) 0 = p.1*|p.2| + projected m 0 := by simp [projected]
    rw [step,kp,eq,show mass (p::m)=p.1+mass m by simp [mass]]
    linarith only [rec',h]

theorem real_bound (z : Fin n → ℂ) (w : Fin n → ℝ)
    (hz : ∀ i,z i∈rect 1 1) (hw : ∑ i,w i = 1) :
    energy (fun i j => |(z i-z j).re|) w ≤ 1 := by
  simpa only [Complex.sub_re,zero_mul,add_zero,abs_zero,hw,one_pow,mul_one] using
    linear_form_bound w (fun i => (z i).re) (fun i => (z i).im)
      (r:=0) (fun i => (hz i).1) (fun i => (hz i).2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

theorem norm_gap (e f : E) (he : ‖e‖=1) (hf : ‖f‖=1) (hi : LinearIndependent ℝ ![e,f]) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (z : Fin n → ℂ) (w : Fin n → ℝ),
      (∀ i, z i ∈ rect 1 1) → (∑ i,w i) = 1 →
      energy (fun i j => planeNorm e f (z i-z j)) w ≤ 2-δ := by
  classical
  let H := norm_profile e f
  obtain ⟨_,_,_,strict,hzero⟩ := norm_properties e f he hf hi
  have ne : anchors.Nonempty := ⟨1,by simp [anchors]⟩
  obtain ⟨a,_,ha⟩ := exists_min_image anchors (kink H) ne
  have kp : 0 < kink H a := by
    have h := strict (a-width) (a+width) (by unfold width;linarith)
    rw [show (a-width+(a+width))/2=a by ring] at h
    exact sub_pos.mpr h
  refine ⟨toll*kink H a,mul_pos (by unfold toll;norm_num) kp,?_⟩
  intro k z w hz hw
  obtain ⟨s,hs,rate⟩ := priced z w hz hw
  let F := (univ : Finset (Fin k × Fin k)).image fun i=>z i.1-z i.2
  obtain ⟨c,m,hc,hm,hmass,p,h⟩ := plane_projection e f he hf hi F {0,s,s-width,s+width}
  have p0 : c + projected m 0 = 1 := (p 0 (by simp)).symm.trans hzero
  have ps : kink (projected m) s = kink H s := by
    unfold kink H
    rw [p (s-width) (by simp),p (s+width) (by simp),p s (by simp)]
    ring
  have bound := combine z w rate m hm
  rw [ps,show mass m = 1 from hmass] at bound
  have link : energy (fun i j => planeNorm e f (z i-z j)) w =
      c*energy (fun i j=>|(z i-z j).re|) w + energy (fun i j=>total m (z i-z j)) w := by
    have val (i j : Fin k) : planeNorm e f (z i-z j) =
        c*|(z i-z j).re| + 1*total m (z i-z j) := by
      rw [one_mul]
      exact h _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    simp_rw [val]
    rw [energy_linear,one_mul]
  rw [link]
  linarith only [bound,p0,mul_le_mul_of_nonneg_left (real_bound z w hz hw) hc,
    mul_le_mul_of_nonneg_left (ha s hs) (show 0≤toll by unfold toll;norm_num)]
end Windows
open FirstMagnitude
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coords (u v : E) : ℂ →ₗ[ℝ] E where
  toFun z := z.re • u + z.im • v
  map_add' := by intro x y; simp [add_smul];abel
  map_smul' := by intro r z; simp [smul_add,smul_smul]

/-- The second assertion of Theorem B in the ambient norm.
The two sides can be in any independent unit directions. -/
theorem strictly_convex_rectangles [StrictConvexSpace ℝ E]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) (hi : LinearIndependent ℝ ![u,v]) :
    ∃ e t : ℝ, 0 < e ∧ e < 1 ∧ 0 < t ∧
      boxMidpoints (coords u v '' rect (2-e) e) (coords u v '' rect e (2-e)) =
        coords u v '' rect 1 1 ∧
      ∀ F ∈ ({FirstMagnitude.magnitude,maximumDiversity} : Set (Set E → ℝ → ℝ)),
        F (coords u v '' rect 1 1) t <
          min (F (coords u v '' rect (2-e) e) t) (F (coords u v '' rect e (2-e)) t) :=
  image_rectangles_of_gap (coords u v) (plane_one u v hu) (plane_I u v hv)
    (Windows.norm_gap u v hu hv hi)
end RectangleMagnitude
