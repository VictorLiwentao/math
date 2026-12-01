module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section
noncomputable section

section
namespace WidthDirections
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
abbrev Sphere (ι : Type*) [Fintype ι] := Metric.sphere (0 : Space ι) 1
abbrev area (ι : Type*) [Fintype ι] : Measure (Sphere ι) := (volume : Measure (Space ι)).toSphere

def rotate (R : Space ι ≃ₗᵢ[ℝ] Space ι) : Sphere ι ≃ₜ Sphere ι :=
  R.toHomeomorph.subtype (p:=fun x => x∈Sphere ι) (q:=fun x => x∈Sphere ι) fun x => by
    change dist x 0=1 ↔ dist (R x) 0=1
    simp

theorem area_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (area ι) (area ι) := by
  have mr := (rotate R).continuous.measurable
  refine ⟨mr,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply mr hs,Measure.toSphere_apply' _ (mr hs),Measure.toSphere_apply' _ hs]
  congr 1
  let U := Set.Ioo (0:ℝ) 1
  have cone : U • ((↑) '' ((rotate R) ⁻¹' s)) = R ⁻¹' (U • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotate R y,hy,rfl⟩,(R.map_smul r (y:Space ι)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨(rotate R).symm y,?_,rfl⟩,?_⟩
      · simpa using hy
      · change r • R.symm (y:Space ι)=x
        change r • (y:Space ι) = R x at he
        rw [←R.symm.map_smul,he,R.symm_apply_apply]
  rw [cone]
  exact R.measurePreserving.measure_preimage_emb R.toMeasurableEquiv.measurableEmbedding _

/-- Unit mass with respect to the usual Euclidean surface area measure. -/
def uniformArea (ι : Type*) [Fintype ι] : Measure (Sphere ι) := ((area ι) univ)⁻¹ • area ι

instance : IsProbabilityMeasure (uniformArea ι) := by
  constructor
  simp only [uniformArea,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel ((Measure.measure_univ_ne_zero).mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

theorem uniform_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (uniformArea ι) (uniformArea ι) := by
  have h := area_invariant R
  refine ⟨h.measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply h.measurable hs]
  simp only [uniformArea,Measure.smul_apply]
  rw [h.measure_preimage hs.nullMeasurableSet]

def potential (μ : Measure (Sphere ι)) (x : Sphere ι) := ∫ y,dist (x:Space ι) (y:Space ι) ∂μ

/-- Normalized area on each round Euclidean sphere is a positive chordal
distance equilibrium with mass one. -/
theorem sphere_equilibrium (x z : Sphere ι) :
    potential (uniformArea ι) x=potential (uniformArea ι) z := by
  let R := (ℝ ∙ ((x:Space ι)-(z:Space ι)))ᗮ.reflection
  have eq : R (x:Space ι)=z := Submodule.reflection_sub (by
    obtain hx := x.property
    obtain hz := z.property
    simp only [Metric.mem_sphere,dist_zero_right] at hx hz
    exact hx.trans hz.symm)
  have h := (uniform_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun y : Sphere ι => dist (z:Space ι) (y:Space ι))
  unfold potential
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by change dist _ _=dist _ (R _);rw [←eq,R.dist_map])

end WidthDirections
end

section
namespace WidthDirections
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def projectionMean (z : Space ι) := ∫ u : Sphere ι,|⟪(u:Space ι),z⟫| ∂area ι

theorem mean_radial : Function.IsRadial (projectionMean (ι:=ι)) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro R
  funext z
  have eq := (area_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun u : Sphere ι => |⟪(u:Space ι),R z⟫|)
  change (∫ u : Sphere ι,|⟪(u:Space ι),R z⟫| ∂area ι)=_
  rw [←eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by change |⟪R _,R _⟫|=_;rw [R.inner_map_map]

theorem projectionMean_smul (c : ℝ) (z : Space ι) :
    projectionMean (c • z)=|c| *projectionMean z := by
  simp [projectionMean,real_inner_smul_right,abs_mul,integral_const_mul]

theorem projectionMean_pos (e : Sphere ι) : 0<projectionMean (e:Space ι) := by
  unfold projectionMean
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=e) (by fun_prop)
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _)
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  simp [real_inner_self_eq_norm_sq,hn]

/-- Euclidean norm as an average of one-dimensional projected distances
over the rotation-invariant Euclidean area measure. -/
theorem projectionMean_eq (e : Sphere ι) (z : Space ι) :
    projectionMean z=‖z‖*projectionMean (e:Space ι) := by
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  have eq := (mean_radial (ι:=ι)) (a:=z) (b:=‖z‖ • (e:Space ι)) (by simp [norm_smul,hn])
  simpa [projectionMean_smul] using eq

end WidthDirections
end

section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schur_exponential (H : Matrix ι ι ℝ) (hH : H.PosSemidef) :
    (Matrix.of fun i j => Real.exp (H i j)-1).PosSemidef := by
  let P (r : ℝ) (k : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (1+r*H i j)^k-1
  have powers (r : ℝ) (hr : 0≤r) (k : ℕ) : (P r k).PosSemidef := by
    induction k with
    | zero =>
      have eq : P r 0=0 := by ext;simp [P]
      rw [eq]
      exact .zero
    | succ k ih =>
      have step : P r (k+1)=P r k+r • H+(P r k ⊙ (r • H)) := by
        ext i j
        simp [P,pow_succ,Matrix.hadamard_apply]
        ring
      rw [step]
      exact (ih.add (hH.smul hr)).add (ih.hadamard (hH.smul hr))
  apply Matrix.posSemidef_is_closed.mem_of_tendsto (f:=fun n : ℕ => P (n:ℝ)⁻¹ n) (b:=atTop) _ (.of_forall fun n => powers _ (by positivity) n)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [P,div_eq_mul_inv,mul_comm] using (Real.tendsto_one_add_div_pow_exp (H i j)).sub_const 1

variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def energyBound (S : Set X) (C : ℝ) := ∀ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) →
    energy (fun i j => dist (p i) (p j)) a≤C*(∑ i,a i)^2
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)

theorem energy_quad (M : Matrix ι ι ℝ) (a : ι→ℝ) : energy M a=a ⬝ᵥ (M *ᵥ a) := by
  simp only [energy,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_constant (c : ℝ) (a : ι→ℝ) : energy (fun _ _ => c) a=c*(∑ i,a i)^2 := by
  unfold energy
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_scale_sub (K L : ι→ι→ℝ) (r : ℝ) (a : ι→ℝ) :
    energy (fun i j => r*K i j-L i j) a=r*energy K a-energy L a := by
  simp only [energy,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem exponential_bound {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t)
    {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hS : ∀ i,p i∈S) :
    (∑ i,a i)^2 ≤ Real.exp (t*C)*energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C-dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,dist_comm]
    · intro w
      rw [star_trivial,←energy_quad]
      have eq := energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) (fun i j => dist (p i) (p j)) C w
      simp only [energy_constant,one_mul,mul_one] at eq
      change 0 ≤ energy (fun i j => C-dist (p i) (p j)) w
      rw [eq]
      linarith only [hC n p w hS]
  have h := (schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j => Real.exp (t*(C-dist (p i) (p j)))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,Real.exp_add] at h
  have eq := energy_scale_sub (fun i j => Real.exp (-(t*dist (p i) (p j)))) (fun _ _ => 1) (Real.exp (t*C)) a
  simp only [energy_constant,one_mul] at eq
  simp only [←sub_eq_add_neg] at h
  linarith only [eq,h]

theorem magnitude_upper {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t) :
    magnitude S t ≤ Real.exp (t*C) := by
  apply csSup_le (s:=ratios S t) ⟨0,Or.inl rfl⟩
  rintro x (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (Real.exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div,div_le_iff₀ he]

end FirstMagnitude
end

section
namespace FirstMagnitude
open Finset Set Filter Topology
variable {X : Type*} [PseudoMetricSpace X]
def energies (S : Set X) : Set ℝ := {r | ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ r=energy (fun i j => dist (p i) (p j)) a}
def maxEnergy (S : Set X) := sSup (energies S)

theorem zero_mem_energies {S : Set X} (hn : S.Nonempty) : 0∈energies S := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨1,fun _ => x,fun _ => 1,fun _ => hx,by simp,by simp [energy]⟩

theorem maximal_bound {S : Set X} {C : ℝ} (hC : energyBound S C) (hn : S.Nonempty) :
    energyBound S (maxEnergy S) := by
  have bd : BddAbove (energies S) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,p,a,hp,hm,rfl⟩
    simpa [hm] using hC n p a hp
  intro n p a hp
  let m := ∑ i,a i
  by_cases zero : m=0
  · have b := hC n p a hp
    change energy _ _≤C*m^2 at b
    change _≤maxEnergy S*m^2
    simpa [zero] using b
  · let b (i : Fin n) := a i/m
    have mass : ∑ i,b i=1 := by dsimp [b];rw [←Finset.sum_div];exact div_self zero
    let K (i j : Fin n) := dist (p i) (p j)
    have mem : energy K b∈energies S := ⟨n,p,b,hp,mass,rfl⟩
    have le : energy K b≤maxEnergy S := le_csSup bd mem
    have scale : energy K b=energy K a/m^2 := by
      simp only [energy,b,←Finset.sum_div]
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intros
      ring
    rw [scale,div_le_iff₀ (sq_pos_of_ne_zero zero)] at le
    exact le

theorem fixed_derivative {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hm : ∑ i,a i=1) :
    HasDerivAt (fun t : ℝ => (energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹)
      (energy (fun i j => dist (p i) (p j)) a) 0 := by
  let d (i j : Fin n) := dist (p i) (p j)
  let f (t : ℝ) := energy (fun i j => Real.exp (-(t*d i j))) a
  have der (i j : Fin n) : HasDerivAt (fun t : ℝ => a i*a j*Real.exp (-(t*d i j))) (-(a i*a j*d i j)) 0 := by
    simpa [mul_assoc] using (((hasDerivAt_id (0:ℝ)).mul_const (d i j)).neg.exp.const_mul (a i*a j))
  have df := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => der i j))
  have f0 : f 0=1 := by simp [f,energy_constant,hm]
  change HasDerivAt f _ 0 at df
  simp only [Finset.sum_neg_distrib] at df
  have di := df.inv (by rw [f0];norm_num)
  change HasDerivAt (fun t => (f t)⁻¹) _ 0
  simpa only [Pi.inv_def,f0,one_pow,div_one,neg_neg,d,energy] using di

/-- On any nonempty metric space admitting a uniform signed distance-energy
bound, the one-sided magnitude derivative equals maximal signed energy. -/
theorem derivative_eq_energy {S : Set X} (hn : S.Nonempty) {C : ℝ} (hC : energyBound S C) :
    Tendsto (fun t => (magnitude S t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy S)) := by
  let M := maxEnergy S
  have hM := maximal_bound hC hn
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨_,⟨n,p,a,hp,hm,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup ⟨0,zero_mem_energies hn⟩ hl
    let f (t : ℝ) := energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a
    have f0 : f 0=1 := by simp [f,energy_constant,hm]
    have slope := (fixed_derivative p a hm).tendsto_slope_zero_right
    have sl : Tendsto (fun t => ((f t)⁻¹-1)/t) (𝓝[>] 0) (𝓝 (energy (fun i j => dist (p i) (p j)) a)) := by
      change Tendsto (fun t : ℝ => t⁻¹ • ((f (0+t))⁻¹-(f 0)⁻¹)) _ _ at slope
      simpa [f0,div_eq_mul_inv,mul_comm] using slope
    filter_upwards [sl.eventually_const_lt hlt,self_mem_nhdsWithin] with t hlt ht
    have e := exponential_bound hM (le_of_lt ht) p a hp
    rw [hm,one_pow] at e
    have ef : 0<f t := by
      have pos : 0 < Real.exp (t*M)*f t := zero_lt_one.trans_le e
      exact pos_of_mul_pos_right pos (Real.exp_pos _).le
    have bd : BddAbove (ratios S t) := by
      refine ⟨Real.exp (t*M),?_⟩
      rintro x (rfl|⟨k,q,b,hq,hb,he,rfl⟩)
      · exact (Real.exp_pos _).le
      · have eq := exponential_bound hM (le_of_lt ht) q b hq
        rw [hb,one_pow] at eq
        rwa [inv_eq_one_div,div_le_iff₀ he]
    have low : (f t)⁻¹≤magnitude S t := le_csSup bd (Or.inr ⟨n,p,a,hp,hm,ef,rfl⟩)
    exact hlt.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right low 1) (le_of_lt ht))
  · intro u hu
    have sl := (((hasDerivAt_id (0:ℝ)).mul_const M).exp).tendsto_slope_zero_right
    have lim : Tendsto (fun t : ℝ => (Real.exp (t*M)-1)/t) (𝓝[>] 0) (𝓝 M) := by
      simpa [div_eq_mul_inv,mul_comm] using sl
    filter_upwards [lim.eventually_lt_const hu,self_mem_nhdsWithin] with t h ht
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_right (magnitude_upper hM (le_of_lt ht)) _) (le_of_lt ht)) h

end FirstMagnitude
end

section
namespace FirstMagnitude
open MeasureTheory Finset Set
variable {ι : Type*} [Fintype ι]
abbrev interval (a b : ℝ) := volume.restrict (Ioc a b)

def cut (x s : ℝ) : ℝ := if x<s then 1 else 0
def cumulative (w x : ι→ℝ) (s : ℝ) := ∑ i,w i*cut (x i) s

theorem cut_integrable (a b x : ℝ) : Integrable (cut x) (interval a b) := by
  exact (integrable_const (1:ℝ)).indicator measurableSet_Ioi

theorem separation {a b x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
    (∫ s,(cut x s-cut y s)^2 ∂interval a b)=|x-y| := by
  have ordered {x y : ℝ} (ax : a≤x) (yb : y≤b) (xy : x≤y) :
      (∫ s,(cut x s-cut y s)^2 ∂interval a b)=y-x := by
    have eq : (fun s => (cut x s-cut y s)^2)=(Ioc x y).indicator (fun _ => (1:ℝ)) := by
      funext s
      by_cases l : x<s <;> by_cases r : y<s <;> simp [cut,Set.indicator,l,r,Set.mem_Ioc] <;> grind
    rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc ax yb),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr xy)]
  rcases le_total x y with h|h
  · rw [ordered hx.1 hy.2 h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · simp_rw [sub_sq_comm (cut x _) (cut y _)]
    rw [ordered hy.1 hx.2 h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem cut_integral {a b x : ℝ} (hx : x∈Icc a b) :
    (∫ s,cut x s ∂interval a b)=b-x := by
  change (∫ s,(Ioi x).indicator (fun _ => (1:ℝ)) s ∂interval a b)=_
  rw [integral_indicator measurableSet_Ioi,setIntegral_const]
  have eq : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc]; grind
  simp [Measure.real,Measure.restrict_apply measurableSet_Ioi,eq,Real.volume_Ioc,sub_nonneg.mpr hx.2]

theorem cumulative_integrable (a b : ℝ) (w x : ι→ℝ) : Integrable (cumulative w x) (interval a b) :=
  integrable_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _

theorem cumulative_integral {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    (∫ s,cumulative w x s ∂interval a b)=b*(∑ i,w i)-∑ i,w i*x i := by
  unfold cumulative
  rw [integral_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _]
  simp_rw [integral_const_mul,cut_integral (hx _),mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm]

theorem cumulative_sq_integrable (a b : ℝ) (w x : ι→ℝ) :
    Integrable (fun s => (cumulative w x s)^2) (interval a b) := by
  have h := cumulative_integrable a b w x
  simp_rw [pow_two]
  apply h.bdd_mul h.aestronglyMeasurable
  apply Filter.Eventually.of_forall (p:= fun s => ‖cumulative w x s‖ ≤ ∑ i,‖w i‖)
  intro s
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases e : x i<s <;> simp [cut,e]

theorem energy_cuts (w x : ι→ℝ) (s : ℝ) :
    energy (fun i j => (cut (x i) s-cut (x j) s)^2) w =
    2*((∑ i,w i)*cumulative w x s-(cumulative w x s)^2) := by
  have power (i : ι) : (cut (x i) s)^2=cut (x i) s := by by_cases h : x i<s <;> simp [cut,h]
  have term (i j : ι) : w i*w j*(cut (x i) s-cut (x j) s)^2 =
      (w i*cut (x i) s)*w j+w i*(w j*cut (x j) s)-2*(w i*cut (x i) s)*(w j*cut (x j) s) := by
    nlinarith only [congrArg (fun z : ℝ => w i*w j*z) (power i),congrArg (fun z : ℝ => w i*w j*z) (power j)]
  unfold energy cumulative
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem line_energy {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    energy (fun i j => |x i-x j|) w =
    2*((∑ i,w i)*(∫ s,cumulative w x s ∂interval a b)-
      ∫ s,(cumulative w x s)^2 ∂interval a b) := by
  let m := interval a b
  have hsep (i j : ι) : Integrable (fun s => (cut (x i) s-cut (x j) s)^2) m := by
    let f (s : ℝ) := cut (x i) s-cut (x j) s
    have hf : Integrable f m := (cut_integrable _ _ _).sub (cut_integrable _ _ _)
    simp only [pow_two]
    apply hf.bdd_mul hf.aestronglyMeasurable
    apply Filter.Eventually.of_forall (p:=fun s => ‖f s‖≤1)
    intro s
    by_cases l : x i<s <;> by_cases r : x j<s <;> simp [f,cut,l,r]
  have h (i j : ι) : Integrable (fun s => w i*w j*(cut (x i) s-cut (x j) s)^2) m := (hsep i j).const_mul _
  have swap :
      (∫ s, energy (fun i j => (cut (x i) s-cut (x j) s)^2) w ∂m) = energy (fun i j => |x i-x j|) w := by
    unfold energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => h i j]
    dsimp only [m]
    simp_rw [integral_const_mul,separation (hx _) (hx _)]
  rw [←swap]
  simp_rw [energy_cuts]
  rw [integral_const_mul,integral_sub ((cumulative_integrable _ _ _ _).const_mul _) (cumulative_sq_integrable _ _ _ _),integral_const_mul]

/-- A projected signed finite mass loses energy at least in proportion to
the squared discrepancy between its first moment and the interval midpoint. -/
theorem first_moment_deficit {a b : ℝ} (hab : a<b) (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    2*((∑ i,w i*x i)-(∑ i,w i)*((a+b)/2))^2 ≤
      (b-a)*((b-a)/2*(∑ i,w i)^2 - energy (fun i j => |x i-x j|) w) := by
  let f := cumulative w x
  let μ := interval a b
  let c := (∫ s,f s ∂μ)/(b-a)
  have hf := cumulative_integrable a b w x
  have hf2 := cumulative_sq_integrable a b w x
  have nn := integral_nonneg (μ:=μ) (fun s => sq_nonneg (f s-c))
  have e (s : ℝ) : (f s-c)^2=(f s)^2-(2*c)*f s+c^2 := by ring
  simp_rw [e] at nn
  change Integrable f μ at hf
  change Integrable (fun s => (f s)^2) μ at hf2
  have hlin : Integrable (fun s => (2*c)*f s) μ := hf.const_mul _
  have hsub : Integrable (fun s => (f s)^2-(2*c)*f s) μ := hf2.sub hlin
  rw [integral_add hsub (integrable_const _),integral_sub hf2 hlin,
    integral_const_mul,integral_const] at nn
  have mu : μ.real univ=b-a := by simp [μ,interval,Measure.real,Real.volume_Ioc,hab.le]
  rw [mu,smul_eq_mul] at nn
  dsimp [c,f,μ] at nn
  rw [cumulative_integral w x hx] at nn
  rw [line_energy w x hx,cumulative_integral w x hx]
  field_simp [sub_ne_zero.mpr hab.ne'] at nn
  nlinarith only [nn,sub_pos.mpr hab]

end FirstMagnitude
end

section
namespace FirstMagnitude
open WidthDirections MeasureTheory Finset Set Filter Topology
open scoped RealInnerProductSpace NNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def supportValue (K : Set (Space ι)) (u : Space ι) := sSup ((fun x => ⟪u,x⟫) '' K)
def breadth (K : Set (Space ι)) (u : Sphere ι) := supportValue K u.val +supportValue K (-u.val)
def intrinsicOne (K : Set (Space ι)) (e : Sphere ι) := (∫ u,breadth K u ∂area ι)/projectionMean e.val

theorem support_mem {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (u : Space ι) :
    ∃ x∈K,⟪u,x⟫=supportValue K u :=
  (hc.image (continuous_const.inner continuous_id)).sSup_mem (hn.image _)

theorem le_support {K : Set (Space ι)} (hc : IsCompact K) {x : Space ι} (hx : x∈K) (u : Space ι) :
    ⟪u,x⟫≤supportValue K u := le_csSup (hc.image (continuous_const.inner continuous_id)).bddAbove ⟨x,hx,rfl⟩

theorem continuous_support {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) :
    Continuous (supportValue K) := by
  obtain ⟨r,hr⟩ := (hc.image continuous_norm).bddAbove
  have ub (x : Space ι) (hx : x∈K) : ‖x‖≤r := hr ⟨x,hx,rfl⟩
  obtain ⟨x,hx⟩ := hn
  let R : ℝ≥0 := ⟨r,(norm_nonneg _).trans (ub x hx)⟩
  apply LipschitzWith.continuous (K:=R)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have upper (u v : Space ι) : supportValue K u-supportValue K v ≤ r*‖u-v‖ := by
    obtain ⟨y,hy,ey⟩ := support_mem hc ⟨x,hx⟩ u
    rw [←ey]
    have b := le_support hc hy v
    have i := real_inner_le_norm (u-v) y
    rw [inner_sub_left] at i
    linarith only [b,i,mul_le_mul_of_nonneg_left (ub y hy) (norm_nonneg (u-v))] 
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have b := upper v u
  rw [norm_sub_rev] at b
  exact ⟨by change -(r*_)≤_;linarith only [b],upper u v⟩

theorem general_width_bound {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    energyBound K (intrinsicOne K e/2) := by
  intro n x w hx
  let μ := area ι
  let q (u : Sphere ι) := energy (fun i j => |⟪u.val,x i⟫-⟪u.val,x j⟫|) w
  have cont : Continuous q := by dsimp [q,energy];fun_prop
  have c := continuous_support hc hn
  have wd : Continuous (breadth K) := (c.comp continuous_subtype_val).add (c.comp continuous_subtype_val.neg)
  have point (u : Sphere ι) : q u ≤ breadth K u/2*(∑ i,w i)^2 := by
    let a := -(supportValue K (-u.val))
    let b := supportValue K u.val
    have inK (y : Space ι) (hy : y∈K) : ⟪u.val,y⟫∈Icc a b := by
      have h := le_support hc hy (-u.val)
      rw [inner_neg_left] at h
      exact ⟨neg_le.mp (by simpa using h),le_support hc hy _⟩
    obtain ⟨y,hy⟩ := hn
    have range : a≤b := (inK y hy).1.trans (inK y hy).2
    have eq : breadth K u=b-a := by dsimp [breadth,a,b];ring
    rw [eq]
    rcases range.eq_or_lt with same|lt
    · have all (i : Fin n) : ⟪u.val,x i⟫=b := le_antisymm (inK _ (hx i)).2 (same ▸ (inK _ (hx i)).1)
      simp [same,q,energy,all]
    · have h := first_moment_deficit lt w (fun i => ⟪u.val,x i⟫) (fun i => inK _ (hx i))
      change 2*_ ^2≤(b-a)*((b-a)/2*(∑ i,w i)^2-q u) at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((by positivity : 0≤2*((∑ i,w i*⟪u.val,x i⟫)-(∑ i,w i)*((a+b)/2))^2).trans h) (sub_pos.mpr lt))
  have fi {f : Sphere ι→ℝ} (cf : Continuous f) : Integrable f μ := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (fi cont) (fi ((wd.div_const 2).mul continuous_const)) point
  have m (i j : Fin n) : Integrable (fun u : Sphere ι => w i*w j*|⟪u.val,x i⟫-⟪u.val,x j⟫|) μ := fi (by fun_prop)
  have en : (∫ u,q u ∂μ) = projectionMean e.val * energy (fun i j => dist (x i) (x j)) w := by
    unfold q energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    simp_rw [←inner_sub_right]
    change _*projectionMean (x i-x j)=_
    rw [projectionMean_eq e,dist_eq_norm]
    ring
  change (∫ u,q u ∂μ) ≤ ∫ u,(breadth K u/2)*(∑ i,w i)^2 ∂μ at h
  rw [en,integral_mul_const,integral_div] at h
  unfold intrinsicOne
  calc
    _ ≤ ((∫ u,breadth K u ∂area ι)/2*(∑ i,w i)^2)/projectionMean e.val := by
      apply (le_div_iff₀ (projectionMean_pos e)).mpr
      dsimp [μ] at h
      linarith only [h]
    _ = _ := by ring

/-- The right magnitude derivative of every nonempty compact Euclidean set exists
and is at most half the first intrinsic volume given by the mean-width formula. -/
theorem euclidean_upper {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    Tendsto (fun t : ℝ => (magnitude K t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy K)) ∧
      maxEnergy K≤ intrinsicOne K e/2 := by
  have b := general_width_bound hc hn e
  refine ⟨derivative_eq_energy hn b,?_⟩
  apply csSup_le (s:=energies K) ⟨0,zero_mem_energies hn⟩
  rintro _ ⟨n,p,w,hp,hm,rfl⟩
  simpa [hm] using b n p w hp

end FirstMagnitude
end

section
namespace FirstMagnitude
open WidthDirections MeasureTheory Finset Set
open scoped RealInnerProductSpace
abbrev PlaneModel := Space (Fin 3)
abbrev Directions := Sphere (Fin 3)

def triangle : Set PlaneModel := {x | (fun i => x i)∈stdSimplex ℝ (Fin 3)}
def vertex (i : Fin 3) : PlaneModel := EuclideanSpace.single i 1

theorem triangle_hull : triangle=convexHull ℝ (Set.range vertex) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3→ℝ)
  have eq : triangle=e.symm '' stdSimplex ℝ (Fin 3) := by
    ext x
    constructor
    · intro h
      exact ⟨e x,h,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [eq,←convexHull_rangle_single_eq_stdSimplex]
  change e.symm.toLinearMap '' _ = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

def lo (u : PlaneModel) := min (u 0) (min (u 1) (u 2))
def hi (u : PlaneModel) := max (u 0) (max (u 1) (u 2))
def width (u : PlaneModel) := hi u-lo u
def middle (u : PlaneModel) := (lo u+hi u)/2
def average (u : PlaneModel) := (u 0+u 1+u 2)/3

theorem within {x : PlaneModel} (hx : x∈triangle) (u : PlaneModel) : ⟪u,x⟫∈Icc (lo u) (hi u) := by
  have hx' : (∀ i,0≤x i) ∧ ∑ i,x i=1 := hx
  have l (i : Fin 3) : lo u≤u i := by fin_cases i <;> simp [lo,min_le_iff]
  have h (i : Fin 3) : u i≤hi u := by fin_cases i <;> simp [hi,le_max_iff]
  have id : ⟪u,x⟫=∑ i,x i*u i := by simp [PiLp.inner_apply,real_inner_comm,Real.inner_apply]
  rw [id]
  constructor
  · calc
      _=(∑ i,x i)*lo u := by rw [hx'.2,one_mul]
      _≤_ := by rw [Finset.sum_mul];exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (hx'.1 i)
  · calc
      _≤(∑ i,x i)*hi u := by rw [Finset.sum_mul];exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx'.1 i)
      _ = _ := by rw [hx'.2,one_mul]

def cycle : Fin 3 ≃ Fin 3 := Equiv.swap 0 1 |>.trans (Equiv.swap 1 2)
def rotation : PlaneModel ≃ₗᵢ[ℝ] PlaneModel := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cycle
def once : Directions ≃ₜ Directions := rotate rotation

theorem cycle_coordinates (u : Directions) :
    (once u).val 0=u.val 1 ∧ (once u).val 1=u.val 2 ∧ (once u).val 2=u.val 0 := by
  constructor
  · rfl
  · constructor <;> rfl

theorem rot_bounds (u : Directions) : lo (once u).val=lo u.val ∧ hi (once u).val=hi u.val := by
  obtain ⟨e,f,g⟩ := cycle_coordinates u
  simp only [lo,hi,e,f,g]
  grind

theorem width_nonneg (u : PlaneModel) : 0≤width u := by
  unfold width lo hi
  grind

theorem width_le (u : Directions) : width u.val≤2 := by
  have b (i : Fin 3) := (PiLp.norm_apply_le (p:=2) u.val i).trans_eq
    (show ‖u.val‖=1 by simpa [Metric.mem_sphere] using u.property)
  simp only [Real.norm_eq_abs,abs_le] at b
  unfold width lo hi
  have := b 0
  have := b 1
  have := b 2
  grind

theorem widths_sum (u : PlaneModel) : 2*width u=|u 0-u 1|+|u 1-u 2|+|u 2-u 0| := by
  unfold width lo hi
  simp only [abs_eq_max_neg]
  grind [max_def,min_def]

theorem projection_cycle {x : PlaneModel} (hx : x∈triangle) (u : Directions) :
    ⟪u.val,x⟫+⟪(once u).val,x⟫+⟪(once (once u)).val,x⟫=3*average u.val := by
  obtain ⟨a,b,c⟩ := cycle_coordinates u
  obtain ⟨d,e,f⟩ := cycle_coordinates (once u)
  have xsum : x 0+x 1+x 2=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hx.2
  simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,average] 
  rw [d,e,f,a,b,c]
  nlinarith only [congrArg (fun h : ℝ => (u.val 0+u.val 1+u.val 2)*h) xsum]

end FirstMagnitude
end

section
namespace FirstMagnitude
open WidthDirections MeasureTheory Finset Set Filter Topology
open scoped RealInnerProductSpace
abbrev du := area (Fin 3)
def axis : Directions := ⟨vertex 0,by simp [vertex,Metric.mem_sphere,PiLp.norm_single]⟩
def meanScale := projectionMean (axis:PlaneModel)
def offset (u : Directions) := average u.val-middle u.val
def gap := (∫ u:Directions,(offset u)^2 ∂du)/meanScale

theorem width_cont : Continuous (fun u : Directions => width u.val) := by unfold width lo hi;fun_prop
theorem offset_cont : Continuous offset := by unfold offset average middle lo hi;fun_prop

theorem gap_pos : 0<gap := by
  apply div_pos _ (projectionMean_pos axis)
  apply (offset_cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x:=axis) (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
  norm_num [offset,average,middle,lo,hi,axis,vertex,PiLp.single_apply,Pi.single_apply]

variable {n : ℕ} (w : Fin n→ℝ) (x : Fin n→PlaneModel)
def projected (u : Directions) := energy (fun i j => |⟪u.val,x i⟫ - ⟪u.val,x j⟫|) w
def first (u : Directions) := ∑ i,w i*⟪u.val,x i⟫

theorem projected_cont : Continuous (projected w x) := by unfold projected energy;fun_prop

theorem directional (hx : ∀ i,x i∈triangle) (u : Directions) :
    projected w x u ≤ width u.val/2*(∑ i,w i)^2-(first w x u-(∑ i,w i)*middle u.val)^2 := by
  have inc := fun i => within (hx i) u.val
  have nneg := width_nonneg u.val
  by_cases hp : lo u.val<hi u.val
  · have b := first_moment_deficit hp w (fun i => ⟪u.val,x i⟫) inc
    change 2*(first w x u-(∑ i,w i)*middle u.val)^2≤width u.val*(width u.val/2*(∑ i,w i)^2-projected w x u) at b
    have nn : 0≤width u.val/2*(∑ i,w i)^2-projected w x u :=
      nonneg_of_mul_nonneg_right ((by positivity : 0≤2*(first w x u-(∑ i,w i)*middle u.val)^2).trans b) (sub_pos.mpr hp)
    nlinarith only [b,mul_le_mul_of_nonneg_right (width_le u) nn]
  · have eq : hi u.val=lo u.val := le_antisymm (le_of_not_gt hp) (sub_nonneg.mp nneg)
    have all (i : Fin n) : ⟪u.val,x i⟫=lo u.val := le_antisymm ((inc i).2.trans_eq eq) (inc i).1
    simp [projected,energy,first,middle,width,eq,all,←Finset.sum_mul]

theorem integrated_directions (hx : ∀ i,x i∈triangle) (u : Directions) :
    projected w x u + projected w x (once u) + projected w x (once (once u)) ≤
    3*(width u.val/2-(offset u)^2)*(∑ i,w i)^2 := by
  let v := once u
  let z := once v
  let m := ∑ i,w i
  have row : first w x u + first w x v+first w x z=3*average u.val*m := by
    unfold first
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := projection_cycle (hx i) u
    dsimp [z,v]
    linear_combination w i*h
  have b0 := directional w x hx u
  have b1 := directional w x hx v
  have b2 := directional w x hx z
  have same (a : Directions) : width (once a).val=width a.val ∧ middle (once a).val=middle a.val := by
    simp [width,middle,(rot_bounds a).1,(rot_bounds a).2]
  simp only [z,v,(same _).1,(same _).2] at b1 b2
  let f := first w x
  have sq1 := sq_nonneg (f u-f v)
  have sq2 := sq_nonneg (f v-f z)
  have sq3 := sq_nonneg (f z-f u)
  change f u+f v+f z=3*average u.val*m at row
  have sumsq := congrArg (fun a : ℝ => (a-3*m*middle u.val)^2) row
  dsimp only at sumsq
  dsimp only [z,v,f,m] at sq1 sq2 sq3 sumsq
  unfold offset
  nlinarith only [b0,b1,b2,sumsq,sq1,sq2,sq3]

theorem averaged_energy :
    (∫ u,projected w x u ∂du)=meanScale*energy (fun i j => dist (x i) (x j)) w := by
  unfold projected energy
  have h (i j : Fin n) : Integrable (fun u : Directions => w i*w j*|⟪u.val,x i⟫-⟪u.val,x j⟫|) du :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  simp_rw [←inner_sub_right]
  change _*projectionMean (x i-x j)=_
  rw [projectionMean_eq axis,dist_eq_norm]
  unfold meanScale
  ring

theorem triangle_energy_bound : energyBound triangle
    (((∫ u : Directions,width u.val/2 ∂du)/meanScale)-gap) := by
  intro n x w hx
  have h := integral_mono (μ:=du) (f:=fun u => projected w x u + projected w x (once u) + projected w x (once (once u)))
    (g:=fun u => 3*(width u.val/2-(offset u)^2)*(∑ i,w i)^2)
  have fint {f : Directions→ℝ} (h : Continuous f) : Integrable f du :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cf := projected_cont w x
  have ca := once.continuous
  have cb : Continuous (fun u => once (once u)) := ca.comp ca
  have h1 : Integrable (fun u => projected w x (once u)) du := fint (cf.comp ca)
  have h2 : Integrable (fun u => projected w x (once (once u))) du := fint (cf.comp cb)
  have h01 : Integrable (fun u => projected w x u+projected w x (once u)) du := (fint cf).add h1
  have rhs : Continuous (fun u => 3*(width u.val/2-(offset u)^2)*(∑ i,w i)^2) :=
    (continuous_const.mul ((width_cont.div_const _).sub (offset_cont.pow 2))).mul continuous_const
  have E := h (h01.add h2) (fint rhs) (integrated_directions w x hx)
  have rot (f : Directions→ℝ) : (∫ u,f (once u) ∂du)=∫ u,f u ∂du :=
    (area_invariant rotation).integral_comp once.toMeasurableEquiv.measurableEmbedding f
  have hiw : Integrable (fun u : Directions => width u.val/2) du := fint (width_cont.div_const 2)
  have hio : Integrable (fun u : Directions => (offset u)^2) du := fint (offset_cont.pow 2)
  rw [integral_add h01 h2,integral_add (fint cf) h1,
    rot (fun u => projected w x (once u)),rot,averaged_energy,integral_mul_const,integral_const_mul,
    integral_sub hiw hio] at E
  have sc : 0<meanScale := projectionMean_pos axis
  unfold gap
  rw [←sub_div,div_mul_eq_mul_div,le_div_iff₀ sc]
  nlinarith only [E]
end FirstMagnitude
end

section
namespace FirstMagnitude
open WidthDirections MeasureTheory Set Filter Topology Finset
open scoped RealInnerProductSpace

theorem edge_length {i j : Fin 3} (ne : i≠j) : dist (vertex i) (vertex j)=Real.sqrt 2 := by
  have nn : ‖vertex i-vertex j‖^2=2 := by
    rw [←real_inner_self_eq_norm_sq]
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    norm_num [vertex,EuclideanSpace.inner_single_left,PiLp.single_apply,ne,Ne.symm ne]
  rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg (vertex i-vertex j)),nn]

theorem projected_edge {i j : Fin 3} (ne : i≠j) :
    (∫ u : Directions,|u.val i-u.val j| ∂du)=Real.sqrt 2*meanScale := by
  have h := projectionMean_eq axis (vertex i-vertex j)
  rw [←dist_eq_norm,edge_length ne] at h
  simpa [projectionMean,inner_sub_right,vertex,EuclideanSpace.inner_single_right,meanScale] using h

/-- The mean width formula gives perimeter divided by four for this triangle. -/
theorem triangle_width : (∫ u : Directions,width u.val/2 ∂du)/meanScale = 3*Real.sqrt 2/4 := by
  have e := congrArg (fun f : Directions→ℝ => ∫ u,f u ∂du)
    (show (fun u : Directions => 2*width u.val)=(fun u => |u.val 0-u.val 1|+|u.val 1-u.val 2|+|u.val 2-u.val 0|) from funext fun u => widths_sum _)
  have h (i j : Fin 3) : Integrable (fun u : Directions => |u.val i-u.val j|) du :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only at e
  have h01 : Integrable (fun u : Directions => |u.val 0-u.val 1|+|u.val 1-u.val 2|) du := (h 0 1).add (h 1 2)
  rw [integral_const_mul,integral_add h01 (h 2 0),integral_add (h 0 1) (h 1 2),
    projected_edge (by decide : (0:Fin 3)≠1),projected_edge (by decide : (1:Fin 3)≠2),projected_edge (by decide : (2:Fin 3)≠0)] at e
  rw [integral_div,div_eq_iff (show meanScale≠0 from (projectionMean_pos axis).ne')]
  linarith

def perimeter := dist (vertex 0) (vertex 1)+dist (vertex 1) (vertex 2)+dist (vertex 2) (vertex 0)

theorem perimeter_eq : perimeter=3*Real.sqrt 2 := by
  unfold perimeter
  rw [edge_length (by decide : (0:Fin 3)≠1),edge_length (by decide : (1:Fin 3)≠2),edge_length (by decide : (2:Fin 3)≠0)]
  ring

/-- The full filled equilateral triangle has a strictly smaller right
magnitude derivative than one quarter of its perimeter. Its vertices span
a two-dimensional Euclidean affine plane, so this disproves universal equality. -/
theorem triangle_counterexample :
    Tendsto (fun t : ℝ => (magnitude triangle t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy triangle)) ∧
    maxEnergy triangle ≤ perimeter/4-gap ∧ 0<gap := by
  have zero : triangle.Nonempty := ⟨vertex 0,single_mem_stdSimplex ℝ 0⟩
  have bound := triangle_energy_bound
  rw [triangle_width,←perimeter_eq] at bound
  refine ⟨derivative_eq_energy zero bound,?_,gap_pos⟩
  apply csSup_le ⟨0,zero_mem_energies zero⟩
  rintro _ ⟨n,p,a,hp,hm,rfl⟩
  simpa [hm] using bound n p a hp

end FirstMagnitude
end
