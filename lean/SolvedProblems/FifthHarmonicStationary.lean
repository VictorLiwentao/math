module
public import SolvedProblems.FifthHarmonicDepthBounds
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
namespace FifthDisk
open MeasureTheory Set Real Filter Complex
open scoped ENNReal Topology
def root : ℂ := Complex.exp (2*π*Complex.I/5)
theorem root_prim : IsPrimitiveRoot root 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
theorem root_unit : ‖root‖=1 := by
  have hp := congrArg norm root_prim.pow_eq_one
  rw [norm_pow,norm_one] at hp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : (5:ℕ)≠0)).mp (by simpa using hp)
theorem orbit_pow (i : ℕ) : (root^i)^5=1 := by rw [←pow_mul,mul_comm,pow_mul,root_prim.pow_eq_one,one_pow]
theorem orbit_unit (i : ℕ) : ‖root^i‖=1 := by rw [norm_pow,root_unit,one_pow]
theorem orbit_sum (v : ℂ) : (∑ i∈Finset.range 5,root^i*v)=0 := by
  rw [←Finset.sum_mul,root_prim.geom_sum_eq_zero (by norm_num),zero_mul]
theorem density_invariant {a : ℂ} (hU : ‖a‖=1) (h5 : a^5=1) (z : ℂ) : density (a*z)=density z := by
  unfold density gaussian h;simp only [Complex.normSq_eq_norm_sq,norm_mul,hU,one_mul,mul_pow,h5]
theorem disk_rotate {a : ℂ} (hU : ‖a‖=1) (p : ℂ × ℂ) : (a*p.1,a*p.2)∈diskSet 0 ↔ p∈diskSet 0 := by
  have ha : a.re^2+a.im^2=1 := by
    have e := Complex.normSq_eq_norm_sq a
    rw [hU,one_pow] at e
    simpa [Complex.normSq_apply,pow_two] using e
  simp only [diskSet,mem_setOf_eq,Complex.zero_re,Complex.zero_im,sub_zero,Complex.mul_re,Complex.mul_im]
  rw [show (a.re*p.1.re-a.im*p.1.im)*(a.re*p.2.re-a.im*p.2.im)+(a.re*p.1.im+a.im*p.1.re)*(a.re*p.2.im+a.im*p.2.re)
    =(a.re^2+a.im^2)*(p.1.re*p.2.re+p.1.im*p.2.im) by ring,ha,one_mul]
theorem depth_rotate {a : ℂ} (hU : ‖a‖=1) (h5 : a^5=1) (x : ℂ) : depth law (a*x)=depth law x := by
  let C : Circle := ⟨a,by change a ∈ Metric.sphere (0:ℂ) 1;simpa using hU⟩
  let e := (rotation C).toHomeomorph.toMeasurableEquiv
  let E := e.prodCongr e
  have hpres : MeasurePreserving E (volume : Measure (ℂ × ℂ)) volume := by
    rw [Measure.volume_eq_prod ℂ ℂ];exact (rotation C).measurePreserving.prod (rotation C).measurePreserving
  simp only [density_B,B,←integral_indicator (disk_meas 0)]
  rw [←hpres.integral_comp E.measurableEmbedding]
  apply integral_congr_ae;apply ae_of_all;intro p
  change (diskSet 0).indicator (fun q : ℂ × ℂ => density (q.1+a*x)*density (q.2+a*x)) (a*p.1,a*p.2)=_
  by_cases hp : p∈diskSet 0
  · rw [Set.indicator_of_mem ((disk_rotate hU p).mpr hp),Set.indicator_of_mem hp]
    simp only [←mul_add,density_invariant hU h5]
  · rw [Set.indicator_of_notMem (fun h => hp ((disk_rotate hU p).mp h)),Set.indicator_of_notMem hp]
theorem f₁_sum (v w : ℂ) : (∑ i∈Finset.range 5,f₁ w (root^i*v))=0 := by
  let v₀ := root^0*v
  let v₁ := root^1*v
  let v₂ := root^2*v
  let v₃ := root^3*v
  let v₄ := root^4*v
  have hsum : v₀ + v₁ + v₂ + v₃ + v₄ = 0 := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using orbit_sum v
  have zero (a : ℂ) : (a*v₀).re+(a*v₁).re+(a*v₂).re+(a*v₃).re+(a*v₄).re=0 := by
    simp only [←Complex.add_re,←mul_add,hsum,mul_zero,Complex.zero_re]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change f₁ w v₀+f₁ w v₁+f₁ w v₂+f₁ w v₃+f₁ w v₄=0
  unfold f₁ g₁ psi₁ q₁ p₁
  linear_combination (norm:=ring_nf) ((-gaussian w)-3*eps*(w^5).re*kernel (3/2) w)*(zero (star w))+
    eps*kernel (3/2) w*(zero (5*w^4))
theorem sum_slopes (v : ℂ) (hv : ‖v‖=1) :
    (∑ i∈Finset.range 5,firstB density (f₁ · (root^i*v)) 0)=0 := by
  obtain ⟨hc,_,_⟩ := density_controls v hv
  have hd (i : ℕ) : Controlled (f₁ · (root^i*v)) :=
    (density_controls _ (by rw [norm_mul,orbit_unit,hv,one_mul])).2.1
  unfold firstB B
  rw [Finset.sum_add_distrib,←integral_finsetSum _ (fun i _ => B_integrable (controlled_integrable (hd i)) (controlled_integrable hc) 0),
    ←integral_finsetSum _ (fun i _ => B_integrable (controlled_integrable hc) (controlled_integrable (hd i)) 0)]
  simp only [←Finset.sum_mul,←Finset.mul_sum,f₁_sum,zero_mul,mul_zero,integral_zero,zero_add]
theorem stationary {v : ℂ} (hv : ‖v‖=1) : firstB density (f₁ · v) 0=0 := by
  have der (d : ℂ) (hu : ‖d‖=1) : HasDerivAt (fun t : ℝ => depth law ((t:ℂ)*d)) (firstB density (f₁ · d) 0) (0:ℝ) := by
    obtain ⟨a,b,c⟩ := density_controls d hu
    simpa only [line,zero_add,Complex.ofReal_zero,zero_mul,density_B] using
      (B_jet a b c (density_deriv · d ·) (f₁_deriv · d ·) 0 0).1
  have h (i : ℕ) : firstB density (f₁ · (root^i*v)) 0=firstB density (f₁ · v) 0 := by
    have dr := der (root^i*v) (by rw [norm_mul,orbit_unit,hv,one_mul])
    have same : (fun t : ℝ => depth law ((t:ℂ)*(root^i*v)))=(fun t : ℝ => depth law ((t:ℂ)*v)) := by
      funext t;rw [mul_left_comm,depth_rotate (orbit_unit i) (orbit_pow i)]
    rw [same] at dr;exact dr.unique (der v hv)
  have s := sum_slopes v hv
  simp_rw [h] at s
  simpa using s
end FifthDisk
