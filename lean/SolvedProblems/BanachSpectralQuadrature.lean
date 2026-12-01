module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped RealInnerProductSpace

theorem integral_simple_quadrature {X : Type*} [MeasurableSpace X] {B : Type*}
    (μ : Measure X) (s : SimpleFunc X B) (A : B → ℝ) (g : X → ℝ) (hg : Integrable g μ) :
    (∫ x, g x * A (s x) ∂μ) =
    ∑ i : s.range, (∫ x in s ⁻¹' {i.val},g x ∂μ) * A i.val := by
  classical
  let G (i : s.range) := (s ⁻¹' {i.val}).indicator (fun x => g x * A i.val)
  have eq (x : X) : g x * A (s x) = ∑ i : s.range, G i x := by
    rw [Finset.sum_eq_single ⟨s x,s.mem_range_self x⟩]
    · simp [G]
    · intro i _ h
      have ne : s x ≠ i.val := by intro he; apply h; exact Subtype.ext he.symm
      simp [G, ne]
    · simp
  have hG (i : s.range) : Integrable (G i) μ :=
    (hg.mul_const (A i.val)).indicator (s.measurableSet_fiber i.val)
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => hG i)]
  apply sum_congr rfl
  intro i _
  simp [G,integral_indicator,s.measurableSet_fiber,integral_mul_const]

theorem integral_quadratic_positive {d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (hq : Continuous q) (bound : ∀ x, |q x| ≤ 1)
    (pd : ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*q (p i-p j))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Integrable g) :
    0 ≤ ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (g z.1*g z.2)*q (z.1-z.2) ∂volume.prod volume := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  let s := (stronglyMeasurable_id : StronglyMeasurable (id : V → V)).approx
  let A (n : ℕ) (z : V × V) := (g z.1*g z.2)*q (s n z.1-s n z.2)
  have meas (n : ℕ) : AEStronglyMeasurable (A n) (volume.prod volume) := by
    apply (hg.mul_prod hg).1.mul
    exact (hq.measurable.comp ((s n).measurable.comp measurable_fst |>.sub
      ((s n).measurable.comp measurable_snd))).aestronglyMeasurable
  have major (n : ℕ) (z : V×V) : ‖A n z‖ ≤ |g z.1*g z.2| := by
    simpa [A,Real.norm_eq_abs,abs_mul] using
      mul_le_mul_of_nonneg_left (bound (s n z.1-s n z.2)) (abs_nonneg (g z.1*g z.2))
  have integr (n : ℕ) : Integrable (A n) (volume.prod volume) :=
    (hg.mul_prod hg).abs.mono' (meas n) (.of_forall (major n))
  have pos (n : ℕ) : 0 ≤ ∫ z, A n z ∂volume.prod volume := by
    rw [integral_prod _ (integr n)]
    let w (i : (s n).range) := ∫ x in s n ⁻¹' {i.val},g x
    have inner (x : V) : (∫ y, A n (x,y)) =
        g x * ∑ j : (s n).range, w j * q (s n x-j.val) := by
      calc
        _ = g x * ∫ y, g y*q (s n x-s n y) := by
          rw [←integral_const_mul]; congr 1; funext y; dsimp [A]; ring
        _ = _ := by rw [integral_simple_quadrature volume (s n) (fun j => q (s n x-j)) g hg]
    simp_rw [inner]
    rw [integral_simple_quadrature volume (s n) (fun i => ∑ j : (s n).range, w j*q (i-j.val)) g hg]
    let e := (Fintype.equivFin (s n).range).symm
    have H := pd _ (fun k => (e k).val) (fun k => w (e k))
    let K (i j : (s n).range) := w i * w j * q (i.val-j.val)
    change 0 ≤ ∑ i,∑ j,K (e i) (e j) at H
    have row (i) : (∑ j,K (e i) (e j))=∑ j,K (e i) j := e.sum_comp (K (e i))
    simp_rw [row] at H
    rw [e.sum_comp (fun i => ∑ j,K i j)] at H
    simpa only [K,w,Finset.mul_sum,mul_assoc] using H
  have H := tendsto_integral_of_dominated_convergence
    (μ:=volume.prod volume) (F:=A) (f:=fun z : V×V => (g z.1*g z.2)*q (z.1-z.2))
    (bound:=fun z : V×V => |g z.1*g z.2|) meas (hg.mul_prod hg).abs
    (fun n => .of_forall (major n)) (Filter.Eventually.of_forall fun z => by
      have L (x : V) := (stronglyMeasurable_id : StronglyMeasurable (id : V → V)).tendsto_approx x
      exact tendsto_const_nhds.mul ((hq.tendsto _).comp ((L z.1).sub (L z.2))))
  exact ge_of_tendsto' H pos

end BanachMagnitude
