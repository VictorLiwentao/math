module
public import SolvedProblems.LensExchangeability
public import SolvedProblems.LensRemoteSpace
@[expose] public section
noncomputable section
namespace LensMedian.Remote
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
abbrev U : Measure Circle := volume
instance prob_U : IsProbabilityMeasure U := by
  rw [show U=(AddCircle.haarAddCircle : Measure Circle) by simpa [U] using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))]
  infer_instance
instance diffuse_U : NullSingletonClass U := by
  constructor;intro x
  let E := AddCircle.equivIoc (1:ℝ) 0
  have h := (AddCircle.measurePreserving_equivIoc 1 (a:=0)).measure_preimage (s:={E x}) (measurableSet_singleton _).nullMeasurableSet
  change U (E ⁻¹' {E x})=_ at h
  rw [show E ⁻¹' {E x}={x} by ext y;simp] at h
  rw [h,MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Ioc)]
  simp
theorem rep (x : Circle) : ∃ t:ℝ,(t:Circle)=x ∧ |t|=‖x‖ := by
  obtain ⟨a,rfl⟩ := (QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples (1:ℝ)) x)
  refine ⟨a-(round a:ℤ),?_,?_⟩
  · rw [AddCircle.coe_sub,show ((↑(round a):ℝ):Circle)=0 by exact (AddCircle.coe_eq_zero_iff _).mpr ⟨round a,by simp⟩,sub_zero]
  · simpa using (AddCircle.norm_eq 1 (x:=a)).symm
theorem level_finite (x : Circle) (r : ℝ) : {y | dist x y=r}.Finite := by
  apply ((Set.finite_singleton (x-(r:Circle))).insert (x+(r:Circle))).subset
  intro y hy
  obtain ⟨a,eq,hn⟩:=rep (y-x)
  change dist x y=r at hy;rw [dist_comm,dist_eq_norm] at hy
  rw [hy] at hn;rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha] at hn;subst r;left;rw [eq];abel
  · rw [abs_of_neg ha] at hn;subst r;right;rw [Set.mem_singleton_iff,AddCircle.coe_neg,eq];abel
theorem no_level (x : Circle) (r : ℝ) : ∀ᵐ y ∂U, dist x y≠r := by
  rw [ae_iff];simpa using (level_finite x r).measure_zero U
theorem edges : ∀ᵐ x ∂U,∀ᵐ a ∂U,∀ᵐ b ∂U,
    dist x a≠dist x b ∧ dist x a≠dist a b ∧ dist x b≠dist a b := by
  apply ae_of_all;intro x
  have h : ∀ᵐ a ∂U,∀ᵐ b ∂U,dist x b≠dist a b := by
    apply (Measure.ae_ae_comm (p:=fun a b : Circle=>dist x b≠dist a b) ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)).mpr
    exact ae_of_all _ fun b=>(no_level b (dist x b)).mono fun a ha=>by simpa only [dist_comm a b,ne_comm] using ha
  filter_upwards [h] with a ha
  filter_upwards [no_level x (dist x a),no_level a (dist x a),ha] with b h₁ h₂ h₃
  exact ⟨h₁.symm,h₂.symm,h₃⟩
theorem circle_no_tie : NoLongestTie U := by
  filter_upwards [edges] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb
  simp only [covers,Bool.false_eq_true,ite_false,max_lt_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  rcases hb with ⟨h₁,h₂,h₃⟩;grind
theorem score_translation (c : Bool) (x a b z : Circle) : score c (x+z) (a+z) (b+z)=score c x a b := by
  have e : covers c (x+z) (a+z) (b+z) ↔ covers c x a b := by simp [covers,dist_add_right]
  by_cases h:covers c x a b <;> first | simp [score,h,e.mpr h] | simp [score,h,e.not.mpr h]
theorem constant_depth (c : Bool) (x : Circle) : depth c U x=depth c U 0 := by
  unfold depth pair
  rw [←integral_add_right_eq_self (μ:=U) (fun a=>∫ b,score c x a b ∂U) x]
  apply integral_congr_ae;filter_upwards with a
  rw [←integral_add_right_eq_self (μ:=U) (fun b=>score c x (a+x) b) x]
  simpa using integral_congr_ae (μ:=U) (ae_of_all _ fun b=>score_translation c 0 a b x)
theorem unique_partition (c : Bool) :
    ∀ᵐ x ∂U,∀ᵐ a ∂U,∀ᵐ b ∂U,score c x a b+score c a x b+score c b x a=1 := by
  filter_upwards [edges] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb
  rcases hb with ⟨h₁,h₂,h₃⟩
  cases c <;> simp only [score,covers,Bool.false_eq_true,ite_false,ite_true,max_lt_iff,max_le_iff,dist_comm a x,dist_comm b x,dist_comm b a] <;>
    split_ifs <;> grind
theorem circle_depth (c : Bool) (x : Circle) : depth c U x=1/3 := by
  let F := frame (X:=Circle) c
  let G := F.comp (fun p : (Circle×Circle)×Circle=>((p.1.2,p.1.1),p.2)) (by fun_prop)
  let H := F.comp (fun p : (Circle×Circle)×Circle=>((p.2,p.1.1),p.1.2)) (by fun_prop)
  have h := tri_mono U U U ((F.plus G).plus H) (constB 1) (by
    filter_upwards [unique_partition c] with a ha;filter_upwards [ha] with b hb;filter_upwards [hb] with z hz;exact hz.le)
  rw [tri_plus U U U (F.plus G) H,tri_plus U U U F G] at h
  change tri U U U (score c)+tri U U U (fun x a b=>score c a x b)+tri U U U (fun x a b=>score c b x a)≤tri U U U (fun _ _ _=>1) at h
  rw [(clean_perm c U).1,(clean_perm c U).2] at h
  have unit : tri U U U (fun _ _ _=>1)=1 := by simp [tri]
  have i : (∫ x,depth c U x ∂U)=depth c U 0 := by simp_rw [constant_depth c];simp
  have j : tri U U U (score c)=depth c U 0 := i
  rw [unit,j] at h
  have lb:=clean_lower c U (fun _=>circle_no_tie);rw [i] at lb
  rw [constant_depth];linarith
end LensMedian.Remote
