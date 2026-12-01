module
public import SolvedProblems.CubeMagnitudeDomain
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section
noncomputable section
namespace CubeMagnitude
open Set MeasureTheory Real Finset
open scoped SchwartzMap ContDiff
theorem cube_compact (a b : ℝ) : IsCompact (cube a b) := by
  rw [cube_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).isCompact_preimage).2 isCompact_Icc

/-- Smooth tests equal to one on the unit cube and supported in its coordinatewise enlargement. -/
theorem cutoff {δ : ℝ} (hδ : 0<δ) : ∃ f : SchwartzMap V ℂ,
    (∀ x∈unitCube,f x=1) ∧ (∫ x,‖f x‖^2)≤(1+2*δ)^4 := by
  classical
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2,1/2+δ,by norm_num,by linarith⟩
  let p (x : V) : ℝ := ∏ i : Fin 4,b (x i)
  let f (x : V) : ℂ := p x
  let A := cube (-δ) (1+δ)
  have sup : Function.support f⊆A := by
    intro x hx i
    have h : b (x i) ≠ 0 := by
      intro hz
      have zero : p x=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact hx (by simp [f,zero])
    have hi := lt_of_not_ge (mt (fun q => b.zero_of_le_dist q) h)
    change dist (x i) (1/2:ℝ)<1/2+δ at hi
    rw [Real.dist_eq,abs_lt] at hi
    constructor <;> linarith [hi.1,hi.2]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (cube_compact _ _) sup
  have smooth : ContDiff ℝ ∞ f := by
    apply Complex.ofRealCLM.contDiff.comp
    exact contDiff_prod (t := Finset.univ) (f := fun (i : Fin 4) (x : V) => b (x i))
      (fun i _ => b.contDiff.comp (contDiff_piLp_apply 2 (i := i)))
  refine ⟨hc.toSchwartzMap smooth,?_,?_⟩
  · intro x hx
    change ((p x : ℝ):ℂ)=1
    have one (i : Fin 4) : b (x i)=1 := by
      apply b.one_of_mem_closedBall
      change dist (x i) (1/2:ℝ)≤1/2
      rw [Real.dist_eq,abs_le];exact ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
    simp [p,one]
  · change (∫ x,‖f x‖^2)≤_
    have ha : MeasurableSet A := (cube_closed _ _).measurableSet
    have ma : volume A≠⊤ := (cube_compact _ _).measure_ne_top
    have q := integral_mono_of_nonneg (μ := (volume : Measure V)) (f := fun x => ‖f x‖^2)
      (g := A.indicator (fun _ => (1:ℝ))) (ae_of_all _ (fun _ => sq_nonneg _))
      (integrable_indicator_iff ha |>.mpr (integrableOn_const ma))
      (ae_of_all _ (fun x => by
        by_cases h : x∈A
        · rw [Set.indicator_of_mem h]
          have non : 0≤p x := Finset.prod_nonneg (fun _ _ => b.nonneg)
          have le1 : p x≤1 := Finset.prod_le_one₀ (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
          simpa [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non] using
            (show (p x)^2≤1 by nlinarith [mul_nonneg non (sub_nonneg.mpr le1)])
        · have zero : f x=0 := Function.notMem_support.mp (fun h' => h (sup h'))
          simp [Set.indicator_of_notMem h,zero]))
    rw [integral_indicator_const (1:ℝ) ha,smul_eq_mul,mul_one,measureReal_def,cube_volume] at q
    simpa [ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0≤1+2*δ by linarith),
      show 1+δ-(-δ)=1+2*δ by ring] using q
end CubeMagnitude
