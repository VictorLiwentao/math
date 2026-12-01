module

public import SolvedProblems.SharpRadiusDensity
public import SolvedProblems.SharpSectionBrunn
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set
open scoped RealInnerProductSpace Pointwise

theorem euclidean_bm {k : ℕ} {A B C : Set (Space k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C) {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (combine : Combine u v A B C) : (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k=>ℝ)
  have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have eq (S : Set (Space k)) : volume.real (e '' S)=volume.real S := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) S
  rw [←eq A,←eq B,←eq C]
  apply brunn k _ _ _ (ca.image e.continuous) (cb.image e.continuous) (cc.image e.continuous)
    (va.linear_image e.toLinearMap) (vb.linear_image e.toLinearMap) (vc.linear_image e.toLinearMap) u v hu hv sum
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,combine _ hx _ hy,by simp⟩

section BodyData

theorem finite_space {k : ℕ} : FiniteDimensional ℝ (Space k) := inferInstance
theorem borel_space {k : ℕ} : BorelSpace (Space k) := inferInstance
attribute [local instance 2000] finite_space borel_space

def normalizedSection {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) (x : Space d) :=
  L^d*sectionVolume K (L • x)

def BodyIsotropy {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) :=
  ∀ (u : Space d) (v : Space k), (∫ p in K,((∑ i,p.1 i*u i)+(∑ i,p.2 i*v i))^2)=L^2*(‖u‖^2+‖v‖^2)

end BodyData

theorem section_density {d k : ℕ} {K : Set (Space d×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L) :
    IsotropicDensity d (normalizedSection K L) := by
  let g:=sectionVolume K
  have cn := section_usc ck
  obtain ⟨intg,mass⟩:=mass_projection ck
  have pos : 0<L^d := pow_pos hL _
  have Dusc : UpperSemicontinuous (normalizedSection K L) := by
    have cs : UpperSemicontinuous (fun x : Space d=>g (L • x)) := cn.comp (show Continuous (fun x : Space d=>L • x) by fun_prop)
    intro x b hb
    change L^d*g (L • x)<b at hb
    have neigh:=cs x (b/(L^d)) ((lt_div_iff₀ pos).mpr (by simpa [mul_comm] using hb))
    filter_upwards [neigh] with y hy
    change L^d*g (L • y)<b
    simpa [mul_comm] using (lt_div_iff₀ pos).mp hy
  have moments (u : Space d) : Integrable (fun x=>⟪u,x⟫^2*g x) ∧ (∫ x,⟪u,x⟫^2*g x)=L^2*‖u‖^2 := by
    have pr:=projection_integral ck (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
    exact ⟨pr.1,pr.2.trans (by simpa [PiLp.inner_apply,real_inner_comm] using isot u 0)⟩
  have scale (u x : Space d) : ⟪u,x⟫^2*normalizedSection K L x=(L^d/L^2)*(⟪u,L • x⟫^2*g (L • x)) := by
    simp only [normalizedSection,g,real_inner_smul_right];field_simp [hL.ne']
  refine ⟨fun x=>mul_nonneg pos.le ENNReal.toReal_nonneg,Dusc.measurable,Dusc,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have negS (y : Space d) : vertical K (-y)= -vertical K y := by
      ext z;change (-y,z)∈K ↔ (y,-z)∈K
      constructor <;> intro p <;> simpa using sym _ p
    simp [normalizedSection,sectionVolume,smul_neg,negS,Measure.real]
  · intro x y u v hu hv hab
    have c:=euclidean_bm (vertical_compact ck (L • x)) (vertical_compact ck (L • y)) (vertical_compact ck (L • (u • x+v • y)))
      (vertical_convex cv _) (vertical_convex cv _) (vertical_convex cv _) hu hv hab (by
        intro p hp q hq
        have m:=cv (x:=(L • x,p)) hp (y:=(L • y,q)) hq hu.le hv.le hab
        change (u • (L • x)+v • (L • y),u • p+v • q)∈K at m
        change (L • (u • x+v • y),u • p+v • q)∈K
        simpa only [smul_add,smul_comm L u,smul_comm L v] using m)
    unfold normalizedSection
    rw [Real.mul_rpow pos.le (show 0≤sectionVolume K (L • x) from ENNReal.toReal_nonneg),Real.mul_rpow pos.le (show 0≤sectionVolume K (L • y) from ENNReal.toReal_nonneg),mul_mul_mul_comm,←Real.rpow_add pos,hab,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left c pos.le
  · exact (intg.comp_smul hL.ne').const_mul _
  · unfold normalizedSection
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ L (hR:=hL.le),finrank_euclideanSpace_fin,
      smul_eq_mul,mass,vol,mul_one,mul_inv_cancel₀ pos.ne']
  · intro u;simp_rw [scale];exact ((moments u).1.comp_smul hL.ne').const_mul _
  · intro u;simp_rw [scale]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (fun y=>⟪u,y⟫^2*g y) L (hR:=hL.le),
      finrank_euclideanSpace_fin,smul_eq_mul,(moments u).2]
    field_simp [hL.ne']

/-- The noncentral section estimate in orthogonal coordinates. The first factor is the plane
of translations, and each fiber carries Lebesgue measure on its actual complementary plane. -/
theorem section_lower {n k : ℕ} {K : Set (Space (n+1)×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L)
    (y : Space (n+1)) (hy : ‖y‖≤√3*L) :
    exp (-√6)/(L*√(2*π*exp 1)) ≤ (volume.real {z : Space k | (y,z)∈K})^(1/((n+1:ℕ):ℝ)) := by
  let x:=L⁻¹ • y
  have norm : ‖x‖≤√3 := by
    rw [show ‖x‖=‖y‖/L by simp [x,norm_smul,abs_of_pos hL,div_eq_mul_inv,mul_comm]]
    exact (div_le_iff₀ hL).mpr hy
  have lb:=absolute_bound (section_density ck cv sym vol hL isot) x norm
  have eq : L • x=y := by simp [x,smul_smul,hL.ne']
  rw [normalizedSection,eq,Real.mul_rpow (pow_nonneg hL.le _) (show 0≤sectionVolume K y from ENNReal.toReal_nonneg),
    ←Real.rpow_natCast,←Real.rpow_mul hL.le,mul_one_div_cancel (show ((n+1:ℕ):ℝ)≠0 by positivity),Real.rpow_one] at lb
  change _≤(sectionVolume K y)^_
  rw [show exp (-√6)/(L*√(2*π*exp 1))=(exp (-√6)/√(2*π*exp 1))/L by ring]
  apply (div_le_iff₀ hL).mpr;simpa [mul_comm] using lb

end RadiusSections
