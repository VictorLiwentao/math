module
public import SolvedProblems.FiniteMomentCylinder

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

variable {n k : ℕ} {e r : ℝ}

/-- Depth expressed as the infimum over cuts through x.
The equivalence with the formulation using all containing cuts is proved in
Family.tukey_eq. -/
def D (f : X n → ℝ) (x : X n) := ⨅ u : {u : U n // u ≠ 0}, mass f u (u.val x)

lemma D_le (f : X n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X n) (u : U n) (hu : u ≠ 0) :
    D f x ≤ mass f u (u x) :=
  ciInf_le (f:=fun v : {u : U n // u ≠ 0} => mass f v (v.val x))
    ⟨0, by rintro _ ⟨v,rfl⟩; exact integral_nonneg hf⟩ ⟨u,hu⟩

def fromPlane (v : Plane) : U n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => linear v x.1
    map_add' := by intro x y; simp [linear]; ring
    map_smul' := by intro a x; simp [linear]; ring }

lemma fp_nonzero (v : Plane) (hv : v ≠ 0) : fromPlane (n:=n) v ≠ 0 := by
  intro h
  have a : linear v (1,0) = 0 := congrArg (fun f : U n => f ex) h
  have b : linear v (0,1) = 0 := congrArg (fun f : U n => f ey) h
  exact hv (Prod.ext (by simpa [linear] using a) (by simpa [linear] using b))

lemma cylinder_int (f : Plane → ℝ) (g : Y n → ℝ) (S : Set Plane) (hs : MeasurableSet S) :
    (∫ x : X n in {x | x.1 ∈ S}, f x.1 * g x.2) = (∫ p in S, f p) * ∫ y, g y := by
  rw [← integral_indicator (show MeasurableSet {x : X n | x.1 ∈ S} from measurable_fst hs), ← integral_indicator hs,Measure.volume_eq_prod,
    ←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x.1 ∈ S <;> simp [Set.indicator,h]

lemma base_bound (k : ℕ) (x : X n) : D (base k) x ≤ 5/12 := by
  have : Nonempty (sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  refine le_trans ?_ (baseline_depth k x.1)
  apply le_ciInf
  intro v
  have hv : v.val ≠ 0 := by intro hz; have a := v.property; simp [hz] at a
  refine (D_le _ (fun y => (base_pos k y).le) x _ (fp_nonzero v hv)).trans ?_
  have hm : MeasurableSet (half v x.1) :=
    measurableSet_le (by unfold linear; fun_prop) measurable_const
  rw [mass_density (baseline_integrable k) (fun y => (positive_baseline k y).le) hm]
  change (∫ z : X n in {z | z.1 ∈ half v x.1}, baseline k z.1 * aux k z.2) ≤ _
  rw [cylinder_int _ _ _ hm,aux_one,mul_one]

lemma normalize (u : U n) (hu : u ≠ 0) (x : X n) :
    ∃ v : U n, ‖v‖ = 1 ∧ ∀ f : X n → ℝ, mass f u (u x) = mass f v (v x) := by
  have hp := norm_pos_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'],?_⟩
  intro f
  unfold mass cut
  simp only [smul_apply,smul_eq_mul,mul_le_mul_iff_right₀ (inv_pos.mpr hp)]

def joint (P : Profiles k e) (b : Y n → ℝ) (z : Parameter) (x : X n) := P.delta z x.1 * b x.2

lemma joint_i (P : Profiles k e) {b : Y n → ℝ} (hb : Integrable b) (z : Parameter) :
    Integrable (joint P b z) := (P.delta_integrable z).mul_prod hb

/-- Fubini reduces every changing cut to a planar slice with nonzero contribution.
The compact support of the extra factor bounds the shift in the offset by r/2.
The planar support condition supplies the remaining r/2. -/
lemma joint_control (P : Profiles k e) (hp : ∀ i, Controlled (r/2) (P.g i))
    {b : Y n → ℝ} (hb : Integrable b) (hr : ∀ y, b y ≠ 0 → ‖y‖ ≤ r/2)
    (z : Parameter) (u : U n) (hu : ‖u‖ = 1) (s : ℝ)
    (nz : mass (joint P b z) u s ≠ 0) : |u ex + u ey| ≤ r ∧ |s| ≤ r := by
  have ax (x) : |u x| ≤ ‖x‖ := by simpa [hu] using u.le_opNorm x
  have ha : |u ex| ≤ 1 := (ax _).trans (by simp [ex,Prod.norm_def])
  by_contra h
  apply nz
  rw [mass,←integral_indicator (cut_meas _ _),Measure.volume_eq_prod,
    integral_prod_symm _ ((joint_i P hb z).indicator (cut_meas u s))]
  have eq (y : Y n) : (∫ p : Plane, (cut u s).indicator (joint P b z) (p,y)) = 0 := by
    let S := {p : Plane | u ex*p.1+u ey*p.2 ≤ s-u (0,y)}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have eq (p : Plane) : (cut u s).indicator (joint P b z) (p,y) =
        S.indicator (P.delta z) p * b y := by
      have iff : (p,y) ∈ cut u s ↔ p ∈ S := by
        change u (p,y) ≤ s ↔ _
        rw [linear_split,← le_sub_iff_add_le]; rfl
      by_cases hh : p ∈ S
      · rw [indicator_of_mem (iff.mpr hh),indicator_of_mem hh]; rfl
      · rw [indicator_of_notMem (mt iff.mp hh),indicator_of_notMem hh,zero_mul]
    simp_rw [eq]
    rw [integral_mul_const,integral_indicator hm]
    by_cases hy : b y = 0
    · rw [hy,mul_zero]
    have hh : |u (0,y)| ≤ r/2 := (ax _).trans (by simpa [Prod.norm_def] using hr y hy)
    have zero (i) : (∫ p in S, P.g i p) = 0 := by
      by_contra hn
      obtain ⟨a,c⟩ := hp i _ (u ey) (s-u (0,y)) ha hn
      apply h
      constructor
      · linarith [abs_nonneg (u ex+u ey)]
      · rw [abs_le] at hh c ⊢
        constructor <;> linarith
    rw [P.delta_setIntegral]
    simp only [zero,mul_zero,tsum_zero,zero_mul]
  simp only [eq,integral_zero]

def liftF (P : Profiles k e) (b : Y n → ℝ) (z : Parameter) (x : X n) :=
  base k x + joint P b z x

lemma lift_origin (P : Profiles k e) (b : Y n → ℝ) : liftF P b origin = base k := by
  funext x
  simp [liftF,joint,Profiles.delta,origin]

lemma lift_i (P : Profiles k e) {b : Y n → ℝ} (hb : Integrable b) (z : Parameter) :
    Integrable (liftF P b z) := (base_i k).add (joint_i P hb z)

/-- Comparing the two infima needs no attainment assumption. -/
lemma equal_depth_of_cuts {ι : Type} [Nonempty ι] (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (bound : iInf f ≤ 5/12)
    (cuts : ∀ i, f i = g i ∨ 5/12+1/48 ≤ f i ∧ 5/12+1/48 ≤ g i) : iInf g = iInf f := by
  have hf' : BddBelow (range f) := ⟨0, by rintro _ ⟨i,rfl⟩; exact hf i⟩
  have hg' : BddBelow (range g) := ⟨0, by rintro _ ⟨i,rfl⟩; exact hg i⟩
  symm
  apply le_antisymm
  · apply le_ciInf
    intro i
    rcases cuts i with he | h
    · rw [←he]; exact ciInf_le hf' i
    · linarith [h.2]
  · by_contra! h
    have low : iInf f < min (iInf g) (5/12+1/48) := lt_min h (by linarith)
    obtain ⟨i,d⟩ : ∃ i, f i < min (iInf g) (5/12+1/48) := exists_lt_of_ciInf_lt low
    rcases cuts i with he | both
    · rw [he] at d
      exact (not_lt_of_ge (ciInf_le hg' i)) (lt_min_iff.mp d).1
    · exact (not_lt_of_ge both.1) (lt_min_iff.mp d).2

lemma joint_bound (P : Profiles k e) {b : Y n → ℝ} (hb : Integrable b)
    (hrel : ∀ z x, |joint P b z x| ≤ 1/48*base k x)
    (z : Parameter) (u : U n) (s : ℝ) : |mass (joint P b z) u s| ≤ 1/48 := by
    rw [mass,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := (joint_i P hb z).norm
    refine (setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
    refine (integral_mono hi ((base_i k).const_mul (1/48 : ℝ))
      (fun a => by simpa only [Real.norm_eq_abs] using hrel z a)).trans ?_
    rw [integral_const_mul,base_one,mul_one]

lemma cut_numeric {a b : ℝ} (ha : 5/12 + 2*(1/48) ≤ a) (hb : |b| ≤ 1/48) :
    5/12+1/48 ≤ a ∧ 5/12+1/48 ≤ a+b :=
  ⟨by linarith,by linarith [(abs_le.mp hb).1]⟩

lemma lift_cuts (P : Profiles k e) {b : Y n → ℝ} (hb : Integrable b)
    (hrel : ∀ z x, |joint P b z x| ≤ 1/48*base k x)
    (hinactive : ∀ z (u : U n) (s : ℝ), ‖u‖ = 1 → mass (joint P b z) u s ≠ 0 →
      5/12 + 2*(1/48) ≤ mass (base k) u s)
    (z : Parameter) (x : X n) (u : U n) (hu : u ≠ 0) :
      mass (base k) u (u x) = mass (liftF P b z) u (u x) ∨
      5/12+1/48 ≤ mass (base k) u (u x) ∧ 5/12+1/48 ≤ mass (liftF P b z) u (u x) := by
    have eq : mass (liftF P b z) u (u x) = mass (base k) u (u x) + mass (joint P b z) u (u x) :=
      integral_add (base_i k).integrableOn (joint_i P hb z).integrableOn
    by_cases h : mass (joint P b z) u (u x) = 0
    · left; rw [eq,h,add_zero]
    obtain ⟨v,hv,hn⟩ := normalize u hu x
    rw [hn] at h
    have nz := hinactive z v (v x) hv h
    have hm := hn (base k)
    right; rw [eq,hm]
    exact cut_numeric nz (joint_bound P hb hrel z u (u x))

lemma mass_nonneg {f : X n → ℝ} (hf : ∀ y, 0 ≤ f y) (u : U n) (s : ℝ) :
    0 ≤ mass f u s := integral_nonneg hf

lemma transfer (f g : X n → ℝ) (x : X n) (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hb : D f x ≤ 5/12) (hc : ∀ u : U n, u ≠ 0 →
      mass f u (u x) = mass g u (u x) ∨
      5/12+1/48 ≤ mass f u (u x) ∧ 5/12+1/48 ≤ mass g u (u x)) : D g x = D f x := by
  have : Nonempty {u : U n // u ≠ 0} := ⟨⟨fromPlane (1,0),fp_nonzero (1,0) (by norm_num)⟩⟩
  unfold D at hb ⊢
  apply equal_depth_of_cuts
  · intro u; exact mass_nonneg hf u (u.val x)
  · intro u; exact mass_nonneg hg u (u.val x)
  · exact hb
  · intro u; exact hc u u.property

lemma lift_depth (P : Profiles k e) {b : Y n → ℝ} (hb : Integrable b)
    (hrel : ∀ z x, |joint P b z x| ≤ 1/48*base k x)
    (hinactive : ∀ z (u : U n) (s : ℝ), ‖u‖ = 1 → mass (joint P b z) u s ≠ 0 →
      5/12 + 2*(1/48) ≤ mass (base k) u s)
    (z : Parameter) (x : X n) : D (liftF P b z) x = D (base k) x := by
  refine transfer _ _ _ (fun y => (base_pos k y).le) ?_ (base_bound k x) (lift_cuts P hb hrel hinactive z x)
  intro a
  unfold liftF
  linarith only [base_pos k a,(abs_le.mp (hrel z a)).1]

end FiniteMomentLaw.Higher
