module
public import SolvedProblems.MeromorphicFiniteContinuation
public import SolvedProblems.MicroscopicFixedWeight
@[expose] public section
noncomputable section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem positive_interpolation (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0<t) :
    realKernel p t *ᵥ realWeights p o t=fun _=>1 :=
  (positive_system_rows p o ht _ 1).1 (real_rows p hp o ht.le)

theorem positive_data (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0<t) :
    massFunction p o t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧
      isWeighting (Set.range p) t (weightingFunction p o t) := by
  let K := Set.range p
  let w := realWeights p o t
  let c : Atom K := bundle (sites p) w
  let v := field K t c
  let M := ∑ i,w i
  have evaluate (x : K) : inner ℝ v (feature (t • x.val))=1 := by
    obtain ⟨i,eq⟩ := x.property
    have h := congrFun (positive_interpolation p hp o ht) i
    change inner ℝ (field K t (bundle (sites p) w)) (feature _) = _
    rw [field_bundle,←eq]
    simp only [sum_inner,real_inner_smul_left,feature_inner,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,sites]
    simpa [realKernel,Matrix.mulVec,dotProduct,dist_comm (p i),mul_comm (w _),w] using h
  have any (b : Atom K) : inner ℝ v (field K t b)=mass K b := by
    obtain ⟨n,q,a,rfl⟩ := bundle_exists b
    rw [field_bundle,mass_bundle]
    simp only [inner_sum,real_inner_smul_right,evaluate,mul_one]
  have en : ‖v‖^2=M := (real_inner_self_eq_norm_sq v).symm.trans ((any c).trans (mass_bundle _ _))
  have vp : v≠0 := by intro eq;have e := evaluate (sites p o);simp [eq] at e
  have mp : 0<M := en ▸ sq_pos_of_pos (norm_pos_iff.mpr vp)
  have compact : IsCompact K := (Set.finite_range p).isCompact
  have ne : K.Nonempty := ⟨_,⟨o,rfl⟩⟩
  have upper : ∀ r∈FirstMagnitude.ratios K t,r≤M := by
    rintro r (rfl|⟨n,q,a,hq,hm,he,rfl⟩)
    · exact mp.le
    · let P (i : Fin n) : K := ⟨q i,hq i⟩
      let b := bundle P a
      have one : inner ℝ v (field K t b)=1 := (any _).trans ((mass_bundle _ _).trans hm)
      have cs := real_inner_le_norm v (field K t b)
      rw [one] at cs
      have sq := mul_self_le_mul_self zero_le_one cs
      have eb : ‖field K t b‖^2 = FirstMagnitude.energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a := by
        rw [←real_inner_self_eq_norm_sq,field_pair ht.le,exponentialForm,form_bundle];rfl
      rw [inv_le_iff_one_le_mul₀ he]
      nlinarith only [show (‖v‖*‖field K t b‖)*(‖v‖*‖field K t b‖)=M*FirstMagnitude.energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a by rw [←en,←eb];ring,sq]
  have actual : FirstMagnitude.magnitude K t=M := by
    apply le_antisymm (csSup_le (s:=FirstMagnitude.ratios K t) ⟨0,Or.inl rfl⟩ upper)
    let b := M⁻¹ • c
    have mb : mass K b=1 := by simp [b,c,mass_bundle,M,mp.ne']
    have h := reciprocal_test compact ne ht.le b mb
    have eb : exponentialForm K t b b=M⁻¹ := by
      rw [←field_pair ht.le,real_inner_self_eq_norm_sq]
      simp only [b,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      change (M⁻¹)^2*‖v‖^2=_
      rw [en];field_simp
    apply le_csSup ⟨M,upper⟩
    simpa [eb] using h
  constructor
  · rw [actual]
    simp only [massFunction,real_weights_eq,←Complex.ofReal_sum,w,M]
  · have field_eq : weightingFunction p o t=field K 1 c := by
      change (∑ i,weights p o t i • feature (p i))=field K 1 (bundle (sites p) w)
      rw [field_bundle]; apply Finset.sum_congr rfl; intro i _
      rw [real_weights_eq,one_smul]
      exact Complex.coe_smul ..
    rw [field_eq]
    exact ⟨v,graph_atom t c,evaluate⟩

/-- Every finite nonempty Euclidean configuration has meromorphic fixed-coordinate weighting
and magnitude, with a removable zero-scale singularity in both and unit mass at zero. -/
theorem finite_support (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    ∃ (M : ℂ→ℂ) (W : ℂ→H d), Meromorphic M ∧ Meromorphic W ∧ AnalyticAt ℂ M 0 ∧
      AnalyticAt ℂ W 0 ∧ M 0=1 ∧ ∀ t : ℝ,0<t→
      M t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧ isWeighting (Set.range p) t (W t) := by
  obtain ⟨m,w,am,aw⟩ := continuation p hp o
  exact ⟨_,_,m,w,am,aw,mass_zero p hp o,fun _ ht=>positive_data p hp o ht⟩

end EuclideanMeromorphic
