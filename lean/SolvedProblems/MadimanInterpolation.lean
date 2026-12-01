module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace RectangleMagnitude
open Set Finset
abbrev Mixture := List (ℝ×ℝ)
def mass (w : Mixture) := (w.map Prod.fst).sum
def mix (w : Mixture) (r : ℝ) := (w.map (fun t => t.1*(1+max r t.2))).sum
def supported (w : Mixture) (u : ℝ) := ∀ t∈w, 0≤t.1 ∧ t.2∈Set.Icc 0 u

theorem mix_right {w : Mixture} {a u : ℝ} (supported : supported w u) (h : u≤a) :
    mix w a=mass w*(1+a) := by
  induction w with
  | nil => simp [mix,mass]
  | cons t l ih =>
    have ht := supported t (List.mem_cons_self ..)
    have hl := ih (fun v hv => supported v (List.mem_cons_of_mem _ hv))
    simpa [mix,mass,max_eq_left (ht.2.2.trans h),add_mul] using congrArg (fun z : ℝ => t.1*(1+a)+z) hl

/-- Exact interpolation on finitely many abscissas by a positive mixture of the symmetric
piecewise-linear profiles. The total mass is fixed by the terminal supporting slope. -/
theorem finite_mix {f : ℝ→ℝ} (conv : ConvexOn ℝ (Set.Icc 0 1) f) (mono : MonotoneOn f (Set.Icc 0 1))
    (T : Finset ℝ) {u L : ℝ} (hu : u∈Set.Icc 0 1) (hL : 0≤L)
    (domain : ∀ x∈T, x∈Set.Ico 0 u)
    (slopeBound : ∀ x∈T, (f u-f x)/(u-x)≤L) :
    ∃ w : Mixture, supported w u ∧ mass w=L ∧
      ∀ x∈insert u T, f x=f u-L*(1+u)+mix w x := by
  classical
  induction T using Finset.induction_on_max generalizing u L with
  | empty =>
    refine ⟨[(L,0)],?_,by simp [mass],?_⟩
    · rintro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact ⟨hL,le_rfl,hu.1⟩
    · intro x hx
      simp at hx
      subst x
      simp [mix,max_eq_left hu.1]
  | insert v T order ih =>
    have hv := domain v (mem_insert_self ..)
    have hv' : v∈Set.Icc 0 1 := ⟨hv.1,hv.2.le.trans hu.2⟩
    let k := (f u-f v)/(u-v)
    have hk : 0≤k := div_nonneg (sub_nonneg.mpr (mono hv' hu hv.2.le)) (sub_nonneg.mpr hv.2.le)
    have hk' : k≤L := slopeBound v (mem_insert_self ..)
    have equation : f u-f v=k*(u-v) := by dsimp [k];field_simp [ne_of_gt (sub_pos.mpr hv.2)]
    obtain ⟨w,hw,hm,values⟩ := ih hv' hk (fun x hx => ⟨(domain x (mem_insert_of_mem hx)).1,order x hx⟩)
      (fun x hx => conv.slope_mono_adjacent ⟨(domain x (mem_insert_of_mem hx)).1,(order x hx).le.trans hv'.2⟩ hu (order x hx) hv.2)
    let z : Mixture := (L-k,u)::w
    have hz : supported z u := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨sub_nonneg.mpr hk',hu.1,le_rfl⟩
      · exact ⟨(hw t ht).1,(hw t ht).2.1,(hw t ht).2.2.trans hv.2.le⟩
    have hmass : mass z=L := by
      change L-k+mass w=L
      rw [hm];ring
    refine ⟨z,hz,hmass,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [mix_right hz le_rfl,hmass];ring
    · have hxv : x≤u := (domain x hx).2.le
      have val := values x hx
      change _=_+((L-k)*(1+max x u)+mix w x)
      rw [max_eq_right hxv]
      linarith only [equation,val]

end RectangleMagnitude
