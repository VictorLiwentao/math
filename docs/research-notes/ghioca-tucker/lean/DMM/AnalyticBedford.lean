import DMM.AnalyticWeak
import DMM.LineWeakUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The actual distributional square on a complex surface patch.
The order-zero action on continuous weights is constructed, then shown
to be independent of all extension choices on the test domain. The
square is the distribution ddᶜ(G ddᶜG), with the usual fixed normalization
of ddᶜ suppressed. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set Metric
open scoped ContDiff
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

/-- Each entry is an order-zero action controlled by the compact set K.
On smooth compact tests supported in the open set U it is precisely
the distributional second derivative of G. -/
structure HessianCurrent (G : Test) (K U : Set Patch) (T : MatrixTest) : Prop where
  order_zero : ∀ a b, EntryAction K (T a b)
  derivative : ∀ a b ψ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    T a b ψ = ∫ y, G y * hess ψ a b y

lemma current_exists {χ : Patch → ℝ} {U : Set Patch}
    (hp : ∀ y ∈ tsupport χ, PositiveAt t p y)
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) (hn : ∀ y, 0 ≤ χ y)
    (hu : U ⊆ tsupport χ) (he : ∀ y ∈ U, χ y = 1) :
    HessianCurrent (green t p) (tsupport χ) U (current t p χ) := by
  constructor
  · intro a b
    obtain ⟨M,hM⟩ := mass_bound hp hχ hs hn a b
    exact weak_action hs (entry_integrable hp hχ hs a b) (entry_off t p χ a b) hM
  · intro a b ψ hψ hc hsub
    exact weak_derivative hp hχ hs hn a b ψ hψ hc (hsub.trans hu) (fun y hy => he y (hsub hy))

lemma unique_square {K U : Set Patch} (hk : IsCompact K) (ho : IsOpen U) (hu : U ⊆ K)
    {T S : MatrixTest} {G φ : Test} (ht : HessianCurrent G K U T)
    (hs : HessianCurrent G K U S) (hg : onK U G)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U)
    (a b : Patch) : square T G φ a b = square S G φ a b := by
  have e (i j k l : Patch) : T i j (weight G φ k l) = S i j (weight G φ k l) := by
    have sub : tsupport (weight G φ k l) ⊆ tsupport φ := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro y hy
      by_contra h
      exact hy (by simp [weight,hess_zero h])
    have hw : Continuous (weight G φ k l) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      by_cases h : y ∈ tsupport φ
      · exact (hg y (hsub h)).mul (hess_cont hφ.contDiffAt k l)
      · exact (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp (fun hy => h (sub hy)))
    exact EntryAction.unique hk ho hu (ht.order_zero i j) (hs.order_zero i j)
      (fun ψ hψ hψc hψu => (ht.derivative i j ψ hψ hψc hψu).trans
        (hs.derivative i j ψ hψ hψc hψu).symm) _ hw
      (HasCompactSupport.of_support_subset_isCompact hc ((subset_tsupport _).trans sub))
      (sub.trans hsub)
  rw [square,square,e,e,e,e]

lemma cutoff {V : Set Patch} (h : V ∈ 𝓝 x) :
    ∃ χ : Patch → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧
      tsupport χ ⊆ V ∧ ∃ U : Set Patch, IsOpen U ∧ x ∈ U ∧ U ⊆ tsupport χ ∧
        ∀ y ∈ U, χ y = 1 := by
  obtain ⟨r,hr,hrv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨χ,hχ,hb,he,hc⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (show IsOpen (ball x r) from isOpen_ball) isClosed_closedBall
    (closedBall_subset_ball (half_lt_self hr))
  have sub : tsupport χ ⊆ closedBall x r := closure_minimal
    (he.subset.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨χ,hχ,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
    ((subset_tsupport _).trans sub),fun y => (hb (mem_range_self y)).1,sub.trans hrv,
    ball x (r/2),isOpen_ball,mem_ball_self (half_pos hr),?_,?_⟩
  · exact (ball_subset_ball (half_le_self hr.le)).trans (he.symm.subset.trans (subset_tsupport _))
  · exact fun y hy => (hc y).mp (ball_subset_closedBall hy)

/-- The local Bedford–Taylor square of the actual Green potential is zero.
Existence, distributional identification and vanishing for *every*
order-zero realization on the chosen compact neighborhood are included. -/
theorem local_green_square (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∃ U K : Set Patch, IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ U ⊆ K ∧
      onK K (green t p) ∧ (∃ T, HessianCurrent (green t p) K U T) ∧
      ∀ T, HessianCurrent (green t p) K U T →
      ∀ φ : Patch → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        square T (green t p) (Complex.ofReal ∘ φ) firstVec secondVec = 0 := by
  obtain ⟨V,hV,hx,hzero⟩ := mixed_test_zero h ht hp
  have hcut : {y | PositiveAt t p y ∧ y ∈ V} ∈ 𝓝 x :=
    (positive_eventually h ht hp).and (hV.eventually_mem hx)
  obtain ⟨χ,hχ,hs,hn,hsub,U,ho,hu,hk,he⟩ := cutoff hcut
  have pos : ∀ y ∈ tsupport χ, PositiveAt t p y := fun y hy => (hsub hy).1
  have hg : onK (tsupport χ) (green t p) := fun y hy => green_cont (pos y hy).sm.germ
  have ex := current_exists pos hχ hs hn hk he
  refine ⟨U,tsupport χ,ho,hu,hs,hk,hg,⟨_,ex⟩,?_⟩
  intro T hT φ hφ hc hi
  have incl := (cs_sub φ).trans hi
  rw [unique_square (φ := Complex.ofReal ∘ φ) hs ho hk hT ex (fun y hy => hg y (hk hy))
    (Complex.ofRealCLM.contDiff.comp hφ) (cs_compact hc) incl]
  exact weak_square (φ := Complex.ofReal ∘ φ) pos hχ hs hn (Complex.ofRealCLM.contDiff.comp hφ)
    (fun y hy => he y (incl hy)) firstVec secondVec
    (fun n => ((hzero φ hφ hc (fun y hy => (hsub (hk (hi hy))).2)).1 n).2)

end DMM.BT
