module
public import SolvedProblems.FiniteMomentDepthCube

@[expose] public section
noncomputable section
namespace FiniteMomentLaw
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

/-- A change of coordinates preserving area and affine functions in both directions. -/
structure Change where
  T : Plane ≃ₜ Plane
  mp : MeasurePreserving T volume volume
  fwd : ∀ u, ∃ v c, ∀ x, linear u (T x) = linear v x + c
  bwd : ∀ u, ∃ v c, ∀ x, linear u (T.symm x) = linear v x + c

namespace Change

variable (A B : Change)

def symm : Change :=
  ⟨A.T.symm,A.mp.symm A.T.toMeasurableEquiv,A.bwd,A.fwd⟩

def trans : Change where
  T := A.T.trans B.T
  mp := B.mp.comp A.mp
  fwd := by
    intro u
    obtain ⟨v,c,h⟩ := B.fwd u
    obtain ⟨w,d,g⟩ := A.fwd v
    exact ⟨w,d+c,fun x => by rw [Homeomorph.trans_apply,h,g,add_assoc]⟩
  bwd := by
    intro u
    obtain ⟨v,c,h⟩ := A.bwd u
    obtain ⟨w,d,g⟩ := B.bwd v
    refine ⟨w,d+c,fun x => ?_⟩
    change linear u (A.T.symm (B.T.symm x)) = _
    rw [h,g,add_assoc]

def swap : Change where
  T := Homeomorph.prodComm ℝ ℝ
  mp := Measure.measurePreserving_swap
  fwd := fun u => ⟨u.swap,0,fun x => by
    change u.1*x.2 + u.2*x.1 = u.2*x.1 + u.1*x.2 + 0
    ring⟩
  bwd := fun u => ⟨u.swap,0,fun x => by
    change u.1*x.2 + u.2*x.1 = u.2*x.1 + u.1*x.2 + 0
    ring⟩

def shiftShear (t s : ℝ) : Change where
  T := (shear t).trans (Homeomorph.addRight (s,0))
  mp := ((measurePreserving_add_right volume s).prod (measurePreserving_add_right volume (0:ℝ))).comp (shear_preserving t)
  fwd := fun u => ⟨(u.1,u.2+u.1*t),u.1*s,fun x => by
    change u.1*(x.1+t*x.2+s)+u.2*(x.2+0) = u.1*x.1+(u.2+u.1*t)*x.2+u.1*s
    ring⟩
  bwd := fun u => ⟨(u.1,u.2-u.1*t),-(u.1*s),fun x => by
    change u.1*(x.1+ -s-t*(x.2+ -0))+u.2*(x.2+ -0) = u.1*x.1+(u.2-u.1*t)*x.2+ -(u.1*s)
    ring⟩

lemma smooth : ContDiff ℝ ∞ A.T := by
  obtain ⟨u,c,h⟩ := A.fwd (1,0)
  obtain ⟨v,d,g⟩ := A.fwd (0,1)
  have eq : (A.T : Plane → Plane) = fun x => (linear u x + c, linear v x + d) := by
    funext x
    exact Prod.ext (by simpa [linear] using h x) (by simpa [linear] using g x)
  rw [eq]; unfold linear; fun_prop

lemma half_preimage (u : Plane) (hu : u ≠ 0) (p : Plane) :
    ∃ v : Plane, v ≠ 0 ∧ A.T ⁻¹' half u (A.T p) = half v p := by
  obtain ⟨v,c,h⟩ := A.fwd u
  refine ⟨v,?_,?_⟩
  · intro hv
    have eq (x : Plane) : linear u x = c := by
      simpa [hv,linear] using h (A.T.symm x)
    have a := eq (1,0)
    have b := eq (0,1)
    have z := eq (0,0)
    simp [linear] at a b z
    exact hu (Prod.ext (a.trans z.symm) (b.trans z.symm))
  · ext x
    change linear u (A.T x) ≤ linear u (A.T p) ↔ _
    rw [h,h,add_le_add_iff_right]; rfl

lemma depth_le_push {P Q : Measure Plane} (hp : MeasurePreserving A.T P Q) (x : Plane) :
    depth P x ≤ depth Q (A.T x) := by
  have : Nonempty (sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  apply le_ciInf
  intro u
  have hu : u.val ≠ 0 := by intro hz; have a := u.property; simp [hz] at a
  obtain ⟨v,hv,h⟩ := A.half_preimage u hu x
  have hm : MeasurableSet (half u (A.T x)) :=
    measurableSet_le (by unfold linear; fun_prop) measurable_const
  rw [← hp.measureReal_preimage hm.nullMeasurableSet,h]
  exact depth_le P x v hv

lemma depth_push {P Q : Measure Plane} (hp : MeasurePreserving A.T P Q) (x : Plane) :
    depth Q x = depth P (A.T.symm x) := by
  refine le_antisymm (A.symm.depth_le_push (hp.symm A.T.toMeasurableEquiv) x) ?_
  simpa using A.depth_le_push hp (A.T.symm x)

lemma law_push {f : Plane → ℝ} (hf : Continuous f) :
    MeasurePreserving A.T (densityLaw f) (densityLaw (f ∘ A.T.symm)) := by
  refine ⟨A.T.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply A.T.measurable hS,densityLaw,densityLaw,withDensity_apply _ (A.T.measurable hS),
    withDensity_apply _ hS]
  have h := setLIntegral_map (μ:=volume) (g:=A.T)
    (f:=fun y => ENNReal.ofReal (f (A.T.symm y))) hS
    (hf.comp A.T.symm.continuous).measurable.ennreal_ofReal A.T.measurable
  rw [A.mp.map_eq] at h
  simpa only [Homeomorph.symm_apply_apply,Function.comp_apply] using h.symm

/-- Matching moments of all monomials of total degree ≤ k is invariant under affine maps. -/
def Match (P Q : Measure Plane) (a : Plane → ℝ) :=
  Integrable a P ∧ Integrable a Q ∧ (∫ x, a x ∂P) = ∫ x, a x ∂Q

variable {P Q : Measure Plane} {a b : Plane → ℝ}

lemma Match.add (ha : Match P Q a) (hb : Match P Q b) : Match P Q (fun x => a x + b x) := by
  refine ⟨ha.1.add hb.1,ha.2.1.add hb.2.1,?_⟩
  rw [integral_add ha.1 hb.1,integral_add ha.2.1 hb.2.1,ha.2.2,hb.2.2]

lemma Match.scale (ha : Match P Q a) (c : ℝ) : Match P Q (fun x => c * a x) := by
  refine ⟨ha.1.const_mul _,ha.2.1.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,ha.2.2]

lemma match_linear (u : Plane) (ha : Match P Q a)
    (hx : Match P Q (fun x => x.1 * a x)) (hy : Match P Q (fun x => x.2 * a x)) :
    Match P Q (fun x => linear u (A.T x) * a x) := by
  obtain ⟨v,c,h⟩ := A.fwd u
  simp_rw [h,linear,add_mul,mul_assoc]
  exact ((hx.scale v.1).add (hy.scale v.2)).add (ha.scale c)

lemma match_affine_aux {k : ℕ} (h : ∀ i j, i+j ≤ k → Match P Q (monomial i j))
    (i j l m : ℕ) (hm : i+j+l+m ≤ k) :
    Match P Q (fun x => monomial i j (A.T x) * monomial l m x) := by
  induction i generalizing l m with
  | zero =>
    induction j generalizing l m with
    | zero => simp only [monomial,pow_zero,one_mul]; exact h l m (by omega)
    | succ j ih =>
      have hx := ih (l+1) m (by omega)
      have hy := ih l (m+1) (by omega)
      have hp := A.match_linear (P:=P) (Q:=Q) (0,1) (ih l m (by omega))
        (by convert hx using 1; funext; unfold monomial; ring)
        (by convert hy using 1; funext; unfold monomial; ring)
      convert hp using 1; funext; unfold monomial linear; simp; ring
  | succ i ih =>
    have hx := ih (l+1) m (by omega)
    have hy := ih l (m+1) (by omega)
    have hp := A.match_linear (P:=P) (Q:=Q) (1,0) (ih l m (by omega))
      (by convert hx using 1; funext; unfold monomial; ring)
      (by convert hy using 1; funext; unfold monomial; ring)
    convert hp using 1; funext; unfold monomial linear; simp; ring

lemma match_affine {k : ℕ} (h : ∀ i j, i+j ≤ k → Match P Q (monomial i j))
    (i j : ℕ) (hm : i+j ≤ k) : Match P Q (monomial i j ∘ A.T) := by
  simpa only [monomial,pow_zero,one_mul,mul_one,Function.comp_def] using
    A.match_affine_aux h i j 0 0 (by omega)

end Change

variable {k : ℕ} {ε : ℝ} {H S : Set Plane}

lemma CubeLaw.transport (C : CubeLaw k ε H) (A : Change) (hS : MeasurableSet S)
    (h : A.T ⁻¹' S = H) : Nonempty (CubeLaw k ε S) := by
  let G := fun z => C.F z ∘ A.T.symm
  have hg (z) : Integrable (G z) := A.symm.mp.integrable_comp_of_integrable (C.integrable z)
  have mp (z) : MeasurePreserving A.T (densityLaw (C.F z)) (densityLaw (G z)) :=
    A.law_push (C.smooth z).continuous
  refine ⟨⟨G,C.gain,C.gain_pos,fun z => (C.smooth z).comp A.symm.smooth,
    fun z x => C.positive z (A.T.symm x),hg,?_,?_,fun z x => C.relative z (A.T.symm x),
    ?_,?_,fun z w v r h' x => C.affine z w v r h' (A.T.symm x),?_,?_⟩⟩
  · intro z
    have := C.probability z
    constructor
    rw [← (mp z).map_eq,Measure.map_apply A.T.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  · intro z x
    rw [A.depth_push (mp z),A.depth_push (mp origin)]
    exact C.depth_eq z _
  · intro z i j hij
    have hm := A.match_affine (P:=densityLaw (C.F z)) (Q:=densityLaw (C.F origin))
      (k:=k) (fun l m hl => ⟨(C.moments z l m hl).1, (C.moments origin l m hl).1,
        (C.moments z l m hl).2⟩) i j hij
    refine ⟨((mp z).integrable_comp_emb A.T.measurableEmbedding).mp hm.1,?_⟩
    rw [← (mp z).integral_comp A.T.measurableEmbedding,← (mp origin).integral_comp A.T.measurableEmbedding]
    exact hm.2.2
  · intro z
    rw [← (mp z).measureReal_preimage hS.nullMeasurableSet,h,C.readout]
  · intro z w hw
    apply C.law_injective
    apply A.T.measurableEmbedding.map_injective
    exact (mp z).map_eq.trans (hw.trans (mp w).map_eq.symm)
  · let U := Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=1) ℝ _ A.symm.mp
    have eq : inL1 G hg = U ∘ inL1 C.F C.integrable := by
      funext z
      apply Lp.ext
      have eq₁ := (hg z).coeFn_toL1
      have eq₂ := Lp.coeFn_compMeasurePreserving (inL1 C.F C.integrable z) A.symm.mp
      have eq₃ := (C.integrable z).coeFn_toL1.comp_tendsto A.symm.mp.quasiMeasurePreserving.tendsto_ae
      exact (eq₁.trans eq₃.symm).trans eq₂.symm
    rw [eq]
    exact U.isometry.isEmbedding.comp C.embedding

def planeCut (u : Plane) (s : ℝ) := {x : Plane | linear u x ≤ s}

open Change in
lemma cut_change_aux (u : Plane) (s : ℝ) (hu : u.1 ≠ 0) :
    ∃ A : Change, A.T ⁻¹' planeCut u s = lowerCut (-1,0) := by
  let B := shiftShear (-1-u.2/u.1) (s/u.1)
  have h (x : Plane) : linear u (B.T x) = s + u.1*(x.1-x.2) := by
    change u.1*(x.1+(-1-u.2/u.1)*x.2+s/u.1)+u.2*(x.2+0) = _
    field_simp; ring
  rcases lt_or_gt_of_ne hu with hn | hp
  · refine ⟨swap.trans B,?_⟩
    ext x
    change linear u (B.T x.swap) ≤ s ↔ x.1+ -1*x.2 ≤ 0
    rw [h]
    change s + u.1*(x.2-x.1) ≤ s ↔ _
    rw [add_le_iff_nonpos_right,mul_nonpos_iff]
    constructor
    · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> linarith
    · intro hf; exact Or.inr ⟨hn.le,by linarith⟩
  · refine ⟨B,?_⟩
    ext x
    change linear u (B.T x) ≤ s ↔ x.1+ -1*x.2 ≤ 0
    rw [h,add_le_iff_nonpos_right,mul_nonpos_iff]
    constructor
    · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> linarith
    · intro hf; exact Or.inl ⟨hp.le,by linarith⟩

lemma cut_change (u : Plane) (s : ℝ) (hu : u ≠ 0) :
    ∃ A : Change, A.T ⁻¹' planeCut u s = lowerCut (-1,0) := by
  by_cases h : u.1 = 0
  · have hn : u.swap.1 ≠ 0 := fun hh => hu (Prod.ext h hh)
    obtain ⟨B,hb⟩ := cut_change_aux _ s hn
    refine ⟨B.trans Change.swap,?_⟩
    rw [←hb]
    ext x
    change u.1*(B.T x).2 + u.2*(B.T x).1 ≤ s ↔ u.2*(B.T x).1 + u.1*(B.T x).2 ≤ s
    rw [add_comm]
  · exact cut_change_aux _ s h

/-- The planar case of Theorem B, for any nonzero normal and any offset. -/
theorem planar_cube (k : ℕ) {ε : ℝ} (he : 0 < ε) (u : Plane) (s : ℝ) (hu : u ≠ 0) :
    Nonempty (CubeLaw k ε (planeCut u s)) := by
  obtain ⟨C⟩ := planar_cube_bisector k he
  obtain ⟨A,h⟩ := cut_change u s hu
  exact C.transport A (measurableSet_le (by unfold linear; fun_prop) measurable_const) h
end FiniteMomentLaw
