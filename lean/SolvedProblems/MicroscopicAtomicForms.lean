module
public import SolvedProblems.MicroscopicEuclideanKernel
public import SolvedProblems.FirstVariationGeneralUpper
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Finset Filter
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {K : Set (V d)}
abbrev Atom (K : Set (V d)) := K →₀ ℝ
def mass (K : Set (V d)) : Atom K →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)
def field (K : Set (V d)) (t : ℝ) : Atom K →ₗ[ℝ] H d :=
  Finsupp.linearCombination ℝ (fun x : K => feature (t • x.val))
def form (B : K → K → ℝ) : Atom K →ₗ[ℝ] Atom K →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => Finsupp.linearCombination ℝ (B x))
def distanceForm (K : Set (V d)) := form (fun x y : K => dist x.val y.val)
def exponentialForm (K : Set (V d)) (t : ℝ) := form (fun x y : K => exp (-(t*dist x.val y.val)))
def bundle {ι : Type*} [Fintype ι] (p : ι → K) (a : ι → ℝ) : Atom K :=
  ∑ i, Finsupp.single (p i) (a i)
theorem mass_bundle {ι : Type*} [Fintype ι] (p : ι→K) (a : ι→ℝ) :
    mass K (bundle p a)=∑ i,a i := by simp [mass,bundle]
theorem form_bundle {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (B : K→K→ℝ) (p : ι→K) (a : ι→ℝ) (q : κ→K) (b : κ→ℝ) :
    form B (bundle p a) (bundle q b)=∑ i,∑ j,a i*b j*B (p i) (q j) := by
  simp only [form,bundle,map_sum,Finsupp.linearCombination_single,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [Finset.sum_comm]
theorem bundle_exists (c : Atom K) :
    ∃ (n : ℕ) (p : Fin n→K) (a : Fin n→ℝ),c=bundle p a := by
  classical
  let e := (Fintype.equivFin c.support).symm
  refine ⟨_,fun i => (e i).val,fun i => c (e i).val,?_⟩
  unfold bundle
  rw [e.sum_comp (fun i : c.support => Finsupp.single i.val (c i.val))]
  rw [←Finset.attach_eq_univ,c.support.sum_attach (fun i => Finsupp.single i (c i))]
  exact (Finsupp.sum_single c).symm

theorem field_bundle {ι : Type*} [Fintype ι] (t : ℝ) (p : ι→K) (a : ι→ℝ) :
    field K t (bundle p a)=∑ i,a i • feature (t • (p i).val) := by simp [field,bundle]
theorem field_pair {t : ℝ} (ht : 0≤t) (c b : Atom K) :
    inner ℝ (field K t c) (field K t b)=exponentialForm K t c b := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  obtain ⟨m,q,s,rfl⟩ := bundle_exists b
  rw [field_bundle,field_bundle,exponentialForm,form_bundle]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,feature_inner,
    dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht,mul_assoc]
  rw [Finset.sum_comm];simp_rw [mul_left_comm]

theorem exponential_zero (c : Atom K) : exponentialForm K 0 c c=(mass K c)^2 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [exponentialForm,form_bundle,mass_bundle]
  simp [pow_two,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]

theorem exponential_derivative (c : Atom K) : HasDerivAt (fun t => exponentialForm K t c c)
    (-(distanceForm K c c)) 0 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  simp only [exponentialForm,distanceForm,form_bundle]
  have L (i j : Fin n) := (((hasDerivAt_id (0:ℝ)).mul_const (dist (p i).val (p j).val)).neg.exp).const_mul (a i*a j)
  simpa only [Pi.neg_apply,Pi.mul_apply,id_eq,zero_mul,neg_zero,Real.exp_zero,one_mul,
    mul_one,mul_neg,Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum (u:=univ) (fun i _ => HasDerivAt.fun_sum (u:=univ) (fun j _ => L i j))

def transform {ι : Type*} [Fintype ι] (p : ι→V d) (a : ι→ℝ) (ξ : V d) :=
  ∑ i,(a i : ℂ)*phase (p i) ξ

theorem fourier_atomic {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0<t) (p : ι→V d) (a : ι→ℝ) :
    (∫ ξ, density t ξ*‖transform p a ξ‖^2)=∑ i,∑ j,a i*a j*exp (-(t*dist (p i) (p j))) := by
  let g (i j : ι) (ξ : V d) := ((a i*a j:ℝ):ℂ)*((density t ξ:ℂ)*phase (p i-p j) ξ)
  have gi (i j : ι) : Integrable (g i j) := by
    apply Integrable.const_mul
    apply (density_integrable ht).norm.mono' (by unfold density;fun_prop)
    filter_upwards with ξ
    simp [norm_mul,phase_norm]
  have expansion (ξ : V d) : ((density t ξ*‖transform p a ξ‖^2:ℝ):ℂ) =
      ∑ i, ∑ j,g i j ξ := by
    simp only [Complex.ofReal_mul,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,transform,map_sum,map_mul,Complex.conj_ofReal,
      Finset.sum_mul,Finset.mul_sum,g,phase_sub]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    push_cast;ring
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => gi _ j)]
  simp only [g,integral_const_mul,density_kernel ht,dist_eq_norm]
  push_cast
  rfl
end MicroscopicWeight
