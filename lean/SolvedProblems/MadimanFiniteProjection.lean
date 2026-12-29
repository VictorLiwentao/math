module

public import SolvedProblems.MadimanExplicit
public import Mathlib.Analysis.Convex.Slope

/-! Exact finite interpolation by positive mixtures of the functions |r-v|. -/

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open Finset Real

namespace Project

/-- Sum of shifted positive parts, with the affine term retained. -/
def hinge (w : Mixture) (x : ℝ) := (w.map (fun t => t.1 * (2 * max x t.2))).sum
def projected (w : Mixture) (x : ℝ) := (w.map (fun t => t.1 * |x - t.2|)).sum
def between (w : Mixture) (l u : ℝ) := ∀ t ∈ w, 0 ≤ t.1 ∧ l ≤ t.2 ∧ t.2 ≤ u

theorem hinge_end {l u : ℝ} {w : Mixture} (hw : between w l u) :
    hinge w u = mass w * (2*u) := by
  induction w with
  | nil => simp [hinge,mass]
  | cons t w ih =>
    have ht := hw t (List.mem_cons_self ..)
    have h := ih (fun z hz => hw z (List.mem_cons_of_mem t hz))
    change t.1*(2*max u t.2)+hinge w u = (t.1+mass w)*(2*u)
    rw [max_eq_left ht.2.2,h,add_mul]

theorem hinge_formula {l u : ℝ} {w : Mixture} (hw : between w l u) (x : ℝ) :
    hinge w x = mass w*x + hinge w l / 2 + projected w x := by
  induction w with
  | nil => simp [hinge,mass,projected]
  | cons t w ih =>
    have ht := hw t (List.mem_cons_self ..)
    have h := ih (fun z hz => hw z (List.mem_cons_of_mem t hz))
    change t.1*(2*max x t.2)+hinge w x =
      (t.1+mass w)*x+(t.1*(2*max l t.2)+hinge w l)/2 + (t.1*|x-t.2|+projected w x)
    rw [h,max_eq_right ht.2.1]
    rcases le_total t.2 x with hx|hx
    · rw [max_eq_left hx,abs_of_nonneg (sub_nonneg.mpr hx)]; ring
    · rw [max_eq_right hx,abs_of_nonpos (sub_nonpos.mpr hx)]; ring

/-- Insert sites in increasing order. The weight at each site is half of
the change in the right-hand slope. -/
theorem interpolate {g : ℝ → ℝ} (cv : ConvexOn ℝ Set.univ g) (mono : Monotone g)
    (T : Finset ℝ) {l u L : ℝ} (hlu : l≤u) (hL : 0≤L)
    (dom : ∀ x ∈ T, l≤x ∧ x<u)
    (bound : ∀ x ∈ T, (g u-g x)/(u-x) ≤ L) :
    ∃ w : Mixture, between w l u ∧ mass w = L/2 ∧
      ∀ x ∈ insert u T, g x = g u - L*u + hinge w x := by
  classical
  induction T using Finset.induction_on_max generalizing u L with
  | empty =>
    refine ⟨[(L/2,l)],?_,by simp [mass],?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨by dsimp; positivity,le_rfl,hlu⟩
    · intro x hx
      simp at hx
      subst x
      simp [hinge,max_eq_left hlu]
      ring
  | insert v T order ih =>
    have hv := dom v (mem_insert_self ..)
    let k := (g u-g v)/(u-v)
    have hk : 0≤k := div_nonneg (sub_nonneg.mpr (mono hv.2.le)) (sub_nonneg.mpr hv.2.le)
    have hk' : k≤L := bound v (mem_insert_self ..)
    have eq : g u - g v = k*(u-v) := (div_mul_cancel₀ _ (sub_pos.mpr hv.2).ne').symm
    obtain ⟨w,hw,hm,hv'⟩ := ih hv.1 hk (fun x hx => ⟨(dom x (mem_insert_of_mem hx)).1,order x hx⟩)
      (fun x hx => cv.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (order x hx) hv.2)
    let z : Mixture := ((L-k)/2,u)::w
    have hz : between z l u := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨div_nonneg (sub_nonneg.mpr hk') (by norm_num),hlu,le_rfl⟩
      · exact ⟨(hw t ht).1,(hw t ht).2.1,(hw t ht).2.2.trans hv.2.le⟩
    have hm' : mass z = L/2 := by
      change (L-k)/2+mass w=L/2
      rw [hm]
      ring
    refine ⟨z,hz,hm',?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [hinge_end hz,hm']; ring
    · change _ = _+((L-k)/2*(2*max x u)+hinge w x)
      rw [max_eq_right (dom x hx).2.le]
      linarith only [eq,hv' x hx]

end Project

open Project

/-- The support is finite even for a norm that has no finite projection
formula on the entire plane. The auxiliary endpoints determine the constant. -/
theorem finite_projection (H : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ H)
    (lip : ∀ x y : ℝ, |H x - H y| ≤ |x-y|)
    (sym : ∀ R : ℝ, 0 ≤ R → 2*R ≤ H R + H (-R)) (F : Finset ℝ) :
    ∃ (c : ℝ) (w : List (ℝ × ℝ)), 0 ≤ c ∧ (∀ t ∈ w, 0 ≤ t.1) ∧
      (w.map Prod.fst).sum = 1 ∧ ∀ r ∈ F, H r = c + (w.map (fun t => t.1 * |r - t.2|)).sum := by
  classical
  let g (x : ℝ) := H x + x
  have cg : ConvexOn ℝ Set.univ g := cv.add (convexOn_id (convex_univ ..))
  have diff {x y : ℝ} (h : x≤y) : 0≤g y-g x ∧ g y-g x≤2*(y-x) := by
    have D := lip y x
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at D
    unfold g
    constructor <;> linarith only [(abs_le.mp D).1,(abs_le.mp D).2]
  have mono : Monotone g := fun _ _ h => sub_nonneg.mp (diff h).1
  obtain ⟨M,hM⟩ := (F.image abs).bddAbove
  let R := |M|+1
  have hR : 0<R := by unfold R; positivity
  have dom (x : ℝ) (hx : x ∈ insert (-R) F) : -R ≤ x ∧ x<R := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨le_rfl,by linarith⟩
    · have h : |x|≤M := hM (mem_image_of_mem _ hx)
      have h' : |x|<R := lt_of_le_of_lt (h.trans (le_abs_self M)) (by unfold R; linarith)
      exact ⟨(abs_lt.mp h').1.le,(abs_lt.mp h').2⟩
  have slope (x : ℝ) (hx : x ∈ insert (-R) F) : (g R-g x)/(R-x)≤2 :=
    (div_le_iff₀ (sub_pos.mpr (dom x hx).2)).mpr (diff (dom x hx).2.le).2
  obtain ⟨w,hw,hm,hg⟩ := interpolate cg mono _ (show -R≤R by linarith) (show (0:ℝ)≤2 by norm_num) dom slope
  norm_num at hm
  have left := hg (-R) (mem_insert_of_mem (mem_insert_self ..))
  refine ⟨(H R + H (-R))/2-R,w,by linarith [sym R hR.le],fun t ht => (hw t ht).1,hm,?_⟩
  intro r hr
  have right := hg r (mem_insert_of_mem (mem_insert_of_mem hr))
  rw [hinge_formula hw r,hm] at right
  unfold g at right left
  change _ = _ + projected w r
  linarith only [right,left]

end RectangleMagnitude
