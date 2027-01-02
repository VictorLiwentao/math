import DMM.AnalyticBarrier
import Mathlib.Data.Finsupp.Encodable

/-! For any countable coefficient field in ℂ, the potential on the
diagonal conic fails to be harmonic at some transcendental argument. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace Metric

theorem preperfect_contacts {f : ℂ → ℝ} (hf : Continuous f) : Preperfect (contacts f) := by
  apply preperfect_iff_nhds.mpr
  rintro x ⟨h,d,hh,hd,hm⟩ U hU
  obtain ⟨R,hr,hb⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp
    ((hh.eventually.and hm).and (show ∀ᶠ z in 𝓝 x, z ∈ U from hU))
  let F (z : ℂ) := f z - h z - (d/2)*‖z-x‖^2
  have hc : ∀ z ∈ closedBall x R, ContinuousAt F z := by
    intro z hz
    have ch := (hb hz).1.1.1.continuousAt
    unfold F
    fun_prop
  have lo : ∀ z ∈ closedBall x R, F x + (d/2)*‖z-x‖^2 ≤ F z := by
    intro z hz
    simp only [F,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sub_zero]
    linarith [(hb hz).1.2]
  have low : ∀ z ∈ closedBall x R, F x ≤ F z := by
    intro z hz
    exact (le_add_of_nonneg_right (by positivity)).trans (lo z hz)
  have hi : ∀ z ∈ sphere x R, F x + (d/2)*R^2 ≤ F z := by
    intro z hz
    have e : ‖z-x‖ = R := by rwa [mem_sphere,dist_eq_norm] at hz
    simpa only [e] using lo z (sphere_subset_closedBall hz)
  obtain ⟨y,e,hy,yn,he⟩ := punctured_minimum hr (by positivity) hc low hi
  have h := hb (ball_subset_closedBall hy)
  refine ⟨y,⟨h.2,?_⟩,yn⟩
  have ha : AnalyticAt ℂ (fun z => z-x) y := by fun_prop
  apply contact_of_min (x := x) (h.1.1.add
    ((ha.harmonicAt_log_norm (sub_ne_zero.mpr yn)).const_smul (c := e))) (half_pos hd)
  filter_upwards [he] with z hz
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [F] at hz
  linarith

theorem conic_contacts : (contacts (conicValue .W)).Nonempty := by
  obtain ⟨R,hR,hb⟩ := conic_large_circle_W
  let f := conicValue .W
  have hf : Continuous f := conic_continuous (basefree_zero ℂ) _
  let d := 1/(2*R^2)
  have hd : 0 < d := by unfold d; positivity
  have ed : d*R^2=1/2 := by unfold d; field_simp
  let g (z : ℂ) := f z - 0 - d*‖z-0‖^2
  have h0 : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨y,hy,he⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn ⟨0,h0⟩ cg.continuousOn
  have h : y ∈ ball (0:ℂ) R := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro e
    have b : f 0 + 1 ≤ f y := hb y (by rw [mem_sphere,abs_of_pos hR]; exact e)
    have c : g y ≤ g 0 := he h0
    rw [dist_eq_norm] at e
    simp [g,ed,show ‖y‖ = R by simpa using e] at c
    linarith
  refine ⟨y,contact_of_min (x := 0) (harmonicAt_const 0) hd ?_⟩
  filter_upwards [isOpen_ball.eventually_mem h] with z hz
  exact he (ball_subset_closedBall hz)

theorem conic_contact_avoiding (S : Set ℂ) (hs : S.Countable) :
    ∃ z : ℂ, z ∉ S ∧ z ∈ closure (contacts (conicValue .W)) := by
  classical
  let M := contacts (conicValue .W)
  have hp : Preperfect M := preperfect_contacts (conic_continuous (basefree_zero ℂ) _)
  have hn : (closure M).Nonempty := conic_contacts.mono subset_closure
  obtain ⟨f,hf,_,hi⟩ := hp.perfect_closure.exists_nat_bool_injection hn
  by_contra! bad
  have count : (range f).Countable := hs.mono (fun z hz => by
    by_contra h
    exact bad z h (hf hz))
  let : Countable (range f) := count.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (range f)
  let g (s : Set ℕ) := fun n => decide (n ∈ s)
  have hg : Injective g := by
    intro s t h
    ext n
    simpa [g] using congrFun h n
  exact cantor_injective (fun s => e ⟨f (g s),mem_range_self _⟩)
    (fun _ _ h => hg (hi (congrArg Subtype.val (he h))))

theorem conic_nonharmonic_avoiding (S : Set ℂ) (hs : S.Countable) :
    ∃ z : ℂ, z ∉ S ∧ ¬ HarmonicAt (conicValue .W) z := by
  obtain ⟨z,hz,h⟩ := conic_contact_avoiding S hs
  have hm : closure (contacts (conicValue .W)) ⊆ {z | HarmonicAt (conicValue .W) z}ᶜ :=
    closure_minimal (fun _ hx => not_harmonic_contact hx)
      (isOpen_setOfPred_harmonicAt _).isClosed_compl
  exact ⟨z,hz,hm h⟩

end DMM
