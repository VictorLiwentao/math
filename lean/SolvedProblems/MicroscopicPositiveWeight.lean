module
public import SolvedProblems.MicroscopicEquilibrium
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

def zeroDirections (K : Set (V d)) (t : ℝ) : Submodule ℝ (H d) :=
  ((mass K).ker.map (field K t)).topologicalClosure
def unitAtom (a : K) : Atom K := Finsupp.single a 1
@[simp] theorem mass_unit (x : K) : mass K (unitAtom x)=1 := by simp [mass,unitAtom]
@[simp] theorem field_unit (x : K) (t : ℝ) : field K t (unitAtom x)=feature (t • x.val) := by simp [field,unitAtom]
theorem direction_mem {c : Atom K} (hm : mass K c=0) (t : ℝ) : field K t c∈zeroDirections K t :=
  Submodule.le_topologicalClosure _ ⟨c,hm,rfl⟩

theorem normalized_minimizer (a : K) (t : ℝ) :
    ∃ q : H d, q∈closure (unitFields K t) ∧
      ∀ c : Atom K, mass K c=1 →
        inner ℝ q (field K t c)=‖q‖^2 ∧
        ‖field K t c-q‖^2=‖field K t c‖^2-‖q‖^2 := by
  let P := (mass K).ker.map (field K t)
  let Z := P.topologicalClosure
  have : CompleteSpace Z := P.isClosed_topologicalClosure.completeSpace_coe
  let p := field K t (unitAtom a)
  let z := Z.starProjection p
  let q := p-z
  have mz : z∈Z := Z.starProjection_apply_mem _
  have perp : q∈Zᗮ := Z.sub_starProjection_mem_orthogonal p
  have mem : q∈closure (unitFields K t) := by
    obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp (show z∈closure (P : Set (H d)) from mz)
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => p-s n,fun n => ?_,tendsto_const_nhds.sub ls⟩
    obtain ⟨c,mc,eq⟩ := ms n
    refine ⟨unitAtom a-c,?_,?_⟩
    · have h : mass K c=0 := mc
      simp [h]
    · simp only [map_sub,eq,p]
  refine ⟨q,mem,fun c mc => ?_⟩
  have mc' := direction_mem (K:=K) (c:=c-unitAtom a) (by simp [mc]) t
  change _∈Z at mc'
  have diff : field K t c-q ∈ Z := by
    convert Z.add_mem mc' mz using 1
    simp only [map_sub,p,q]; abel
  have orth := perp _ diff
  rw [real_inner_comm,inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at orth
  refine ⟨orth,?_⟩
  rw [norm_sub_sq_real,real_inner_comm,orth];ring

theorem ratios_bdd (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t) :
    BddAbove (FirstMagnitude.ratios K t) := by
  obtain ⟨C,hC⟩ := compact_energy_bound hc hn
  refine ⟨exp (t*C),?_⟩
  rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (exp_pos _).le
  · have h := FirstMagnitude.exponential_bound hC ht p a hp
    rw [hm,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ he]

theorem atomic_exp_pos (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    (c : Atom K) (mc : mass K c=1) : 0<exponentialForm K t c c := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  have ⟨C,hC⟩ := compact_energy_bound hc hn
  have eq := FirstMagnitude.exponential_bound hC ht (fun i=> (p i).val) a (fun i=>(p i).property)
  rw [mass_bundle] at mc
  rw [mc,one_pow] at eq
  rw [exponentialForm,form_bundle]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le eq) (exp_pos _).le

theorem reciprocal_test (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    (c : Atom K) (mc : mass K c=1) : (exponentialForm K t c c)⁻¹ ∈ FirstMagnitude.ratios K t := by
  have pos := atomic_exp_pos hc hn ht c mc
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [mass_bundle] at mc
  simp only [exponentialForm,form_bundle] at pos ⊢
  exact Or.inr ⟨n,fun i => (p i).val,a,fun i => (p i).property,mc,pos,rfl⟩

theorem minimized_magnitude (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    {q : H d} (mem : q∈closure (unitFields K t))
    (opt : ∀ c : Atom K,mass K c=1 →
      inner ℝ q (field K t c)=‖q‖^2 ∧ ‖field K t c-q‖^2=‖field K t c‖^2-‖q‖^2) :
    0<‖q‖^2 ∧ FirstMagnitude.magnitude K t=(‖q‖^2)⁻¹ := by
  obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp mem
  choose c mc eq using ms
  have hE (n : ℕ) : exponentialForm K t (c n) (c n)=‖s n‖^2 := by
    rw [←field_pair ht,real_inner_self_eq_norm_sq,eq]
  have upperBound := ratios_bdd hc hn ht
  obtain ⟨B,hB⟩ := upperBound
  have low (n : ℕ) : 1≤B*‖s n‖^2 := by
    have h := hB (reciprocal_test hc hn ht _ (mc n))
    rw [←one_div,hE] at h
    exact (div_le_iff₀ ((hE n).symm ▸ atomic_exp_pos hc hn ht _ (mc n))).1 h
  have l := ge_of_tendsto' ((ls.norm.pow 2).const_mul B) low
  have qp : 0<‖q‖^2 := by by_contra! h;have eq0 := le_antisymm h (sq_nonneg ‖q‖);rw [eq0,mul_zero] at l;norm_num at l
  refine ⟨qp,le_antisymm ?_ ?_⟩
  · apply csSup_le (s:=FirstMagnitude.ratios K t) ⟨0,Or.inl rfl⟩
    rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
    · exact (inv_pos.mpr qp).le
    · let P (i : Fin n) : K := ⟨p i,hp i⟩
      let b := bundle P a
      have D := (opt b ((mass_bundle P a).trans hm)).2
      have lower : ‖q‖^2≤‖field K t b‖^2 := by linarith [sq_nonneg ‖field K t b-q‖]
      rw [←real_inner_self_eq_norm_sq (x:=field K t b),field_pair ht,exponentialForm,form_bundle] at lower
      exact inv_anti₀ qp lower
  · apply le_of_tendsto' ((ls.norm.pow 2).inv₀ qp.ne')
    intro n
    rw [←hE]
    exact le_csSup ⟨B,hB⟩ (reciprocal_test hc hn ht _ (mc n))

end MicroscopicWeight
