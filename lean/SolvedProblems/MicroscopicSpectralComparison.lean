module
public import SolvedProblems.MicroscopicAtomicForms
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Finset Set Filter Real
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

theorem transform_integrable {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0<t) (p : ι→V d) (a : ι→ℝ) :
    Integrable (fun ξ => density t ξ*‖transform p a ξ‖^2) := by
  let M := ∑ i, |a i|
  have bound (ξ : V d) : ‖transform p a ξ‖ ≤ M := by
    simpa [transform,M,norm_mul,phase_norm,Real.norm_eq_abs] using
      norm_sum_le (univ : Finset ι) (fun i => (a i : ℂ)*phase (p i) ξ)
  apply ((density_integrable ht).mul_const (M^2)).mono' (by unfold density transform;fun_prop)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_pos ht _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound ξ) 2) (density_pos ht ξ).le

theorem scale_bounds {t : ℝ} (ht : 0<t) (ht1 : t≤1) (c : Atom K) :
    t*‖field K 1 c‖^2 ≤ ‖field K t c‖^2 ∧
      ‖field K t c‖^2 ≤ (t^d)⁻¹*‖field K 1 c‖^2 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  have eq {s : ℝ} (hs : 0<s) : ‖field K s (bundle p a)‖^2=
      ∫ ξ,density s ξ*‖transform (fun i=> (p i).val) a ξ‖^2 := by
    rw [←real_inner_self_eq_norm_sq,field_pair hs.le,exponentialForm,form_bundle,
      fourier_atomic hs]
  rw [eq ht,eq zero_lt_one,←integral_const_mul,←integral_const_mul]
  constructor
  · apply integral_mono ((transform_integrable zero_lt_one _ _).const_mul _) (transform_integrable ht _ _)
    intro ξ
    dsimp only
    rw [←mul_assoc,density_one]
    exact mul_le_mul_of_nonneg_right (density_ge ht ht1 ξ) (sq_nonneg _)
  · apply integral_mono (transform_integrable ht _ _) ((transform_integrable zero_lt_one _ _).const_mul _)
    intro ξ
    dsimp only
    rw [←mul_assoc,density_one]
    exact mul_le_mul_of_nonneg_right (density_le ht ht1 ξ) (sq_nonneg _)

theorem infinitesimal_coercive (c : Atom K) (hm : mass K c=0) :
    ‖field K 1 c‖^2 ≤ -distanceForm K c c := by
  have h := (exponential_derivative c).tendsto_slope_zero_right
  have h0 : exponentialForm K 0 c c=0 := by rw [exponential_zero,hm]; norm_num
  have limit : Tendsto (fun t : ℝ => exponentialForm K t c c/t) (𝓝[>] 0) (𝓝 (-(distanceForm K c c))) := by
    simpa [h0,div_eq_mul_inv,mul_comm] using h
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
    with t (ht : 0<t) (small : t<1)
  apply (le_div_iff₀ ht).2
  rw [←field_pair ht.le,real_inner_self_eq_norm_sq,mul_comm]
  exact (scale_bounds ht small.le c).1

theorem energies_atomic :
    FirstMagnitude.energies K = {q | ∃ c : Atom K,mass K c=1 ∧ q=distanceForm K c c} := by
  ext q
  constructor
  · rintro ⟨n,p,a,hp,ha,rfl⟩
    let P (i : Fin n) : K := ⟨p i,hp i⟩
    exact ⟨bundle P a,(mass_bundle P a).trans ha,(form_bundle (fun x y : K => dist x.val y.val) P a P a).symm⟩
  · rintro ⟨c,hm,rfl⟩
    obtain ⟨n,p,a,rfl⟩ := bundle_exists c
    exact ⟨n,fun i => (p i).val,a,fun i => (p i).property,(mass_bundle p a).symm.trans hm,form_bundle (fun x y : K => dist x.val y.val) p a p a⟩

theorem compact_energy_bound (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ C,FirstMagnitude.energyBound K C := by
  cases d with
  | zero =>
    refine ⟨0,fun n p a _ => ?_⟩
    have eq (i j : Fin n) : dist (p i) (p j)=0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
    simp [FirstMagnitude.energy,eq]
  | succ n =>
    let e : ChordalEquilibrium.Sphere (Fin (n+1)) :=
      ⟨EuclideanSpace.single 0 1,by simp [Metric.mem_sphere,EuclideanSpace.single,PiLp.norm_single]⟩
    exact ⟨_,FirstMagnitude.general_width_bound hc hn e⟩

theorem compact_energy_bdd (hc : IsCompact K) (hn : K.Nonempty) : BddAbove (FirstMagnitude.energies K) := by
  obtain ⟨C,b⟩ := compact_energy_bound hc hn
  refine ⟨C,?_⟩
  rintro _ ⟨n,p,a,hp,ha,rfl⟩
  simpa [ha] using b n p a hp

theorem distance_le_max (hc : IsCompact K) (hn : K.Nonempty) {c : Atom K} (hm : mass K c=1) :
    distanceForm K c c ≤ FirstMagnitude.maxEnergy K :=
  le_csSup (compact_energy_bdd hc hn) (energies_atomic.symm ▸ ⟨c,hm,rfl⟩)

theorem atomic_distance_bound (hc : IsCompact K) (hn : K.Nonempty)
    (c b : Atom K) (mc : mass K c=1) (mb : mass K b=1) :
    dist (field K 1 c) (field K 1 b)^2 ≤
      4*FirstMagnitude.maxEnergy K-2*distanceForm K c c-2*distanceForm K b b := by
  have z := infinitesimal_coercive (c-b) (by simp [mc,mb])
  have l := distance_le_max hc hn (c:=(1/2:ℝ) • (c+b)) (by simp [mc,mb];norm_num)
  rw [dist_eq_norm]
  simp only [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at l
  simp only [map_sub,LinearMap.sub_apply] at z
  linarith

end MicroscopicWeight
