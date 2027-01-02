import DMM.AnalyticSurfaceTest
import DMM.AnalyticProjective

/-! Rank detected on parametrized surfaces. Both powers are tested
on the same class of complex two-dimensional domains. We quantify over
all order-zero realizations, including ones using unrelated cutoffs.
This is a local formulation, separate from a theory of currents on the
ambient projective manifold. -/
noncomputable section
namespace DMM.BT
open Complex Set Filter Topology MeasureTheory
open scoped ContDiff

lemma same_square {K L U V : Set Patch} {G : Test} {T R : MatrixTest}
    (ht : HessianCurrent G K U T) (hr : HessianCurrent G L V R)
    (hg : onK (U ∩ V) G) {φ : Test}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U ∩ V)
    (a b : Patch) : square T G φ a b = square R G φ a b := by
  have gauge (x : Patch) (_ : x ∈ U ∩ V) : GaugeAt G G x :=
    ⟨fun _ => 0,contDiffAt_const,Eventually.of_forall (fun _ => by simp)⟩
  have e (i j k l : Patch) : T i j (weight G φ k l) = R i j (weight G φ k l) := by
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
    exact ht.descent hr hg gauge i j _ hw
      (HasCompactSupport.of_support_subset_isCompact hc ((subset_tsupport _).trans sub))
      (sub.trans hsub)
  rw [square,square,e,e,e,e]

def FirstGerm (T : MatrixTest) (x : Patch) : Prop :=
  ∃ a b : Patch, ∀ W ∈ 𝓝 x, ∃ φ : Test, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ W ∧ T a b φ ≠ 0

def SecondGerm (T : MatrixTest) (G : Test) (x : Patch) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ φ : Patch → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ W ∧ square T G (Complex.ofReal ∘ φ) firstVec secondVec ≠ 0

/-- A positive power is detected by a nonzero germ on some holomorphic
surface probe into the given family. Two is the largest possible
bidegree on a surface. -/
def detectedPowers (S : Set ℂ) : Set ℕ :=
  {k | (k = 0 ∧ S.Nonempty) ∨
    ∃ (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch),
      (∀ᶠ y in 𝓝 x, t y ∈ S ∧ onCurve (t y) (p y)) ∧ vector (p x) ≠ 0 ∧
      ContDiffAt ℂ 2 t x ∧ ContDiffAt ℂ 2 (fun y => vector (p y)) x ∧
      ∃ (U K : Set Patch) (T : MatrixTest), IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ U ⊆ K ∧
        onK K (green t p) ∧ HessianCurrent (green t p) K U T ∧
        ((k = 1 ∧ FirstGerm T x) ∨ (k = 2 ∧ SecondGerm T (green t p) x))}

theorem detected_rank_one {S : Set ℂ} (hs : S.Nonempty) (h : ∀ s ∈ S, BaseFree s) :
    IsGreatest (detectedPowers S) 1 := by
  obtain ⟨hl,hu⟩ := local_rank_tests h
  constructor
  · obtain ⟨s,hS⟩ := hs
    obtain ⟨p,x,hp,hn,dp,nz⟩ := product_nonzero (hl s hS)
    have good := hp.mono (fun _ hy => And.intro hS hy)
    obtain ⟨U,K,ho,hx,hk,sub,hg,⟨T,ht⟩,_⟩ :=
      hu (fun _ => s) p x good hn contDiffAt_const dp
    refine Or.inr ⟨fun _ => s,p,x,good,hn,contDiffAt_const,dp,
      U,K,T,ho,hx,hk,sub,hg,ht,.inl ⟨rfl,firstVec,firstVec,?_⟩⟩
    intro W hw
    obtain ⟨φ,hφ,hc,hi,he⟩ := nz.realized ht (ho.mem_nhds hx) W hw
    exact ⟨φ,hφ,hc,hi.trans inter_subset_left,he⟩
  · rintro k (⟨rfl,_⟩|⟨t,p,x,good,hn,dt,dp,U,K,T,ho,hx,_,_,_,ht,hh⟩)
    · exact Nat.zero_le _
    rcases hh with ⟨rfl,_⟩|⟨rfl,h2⟩
    · exact le_rfl
    obtain ⟨V,L,hv,hy,_,hs',hg,⟨R,hr⟩,zero⟩ := hu t p x good hn dt dp
    obtain ⟨φ,hφ,hc,hi,ne⟩ := h2 _ (inter_mem (ho.mem_nhds hx) (hv.mem_nhds hy))
    exfalso
    apply ne
    rw [same_square (φ := Complex.ofReal ∘ φ) ht hr (fun y h => hg y (hs' h.2)) (ofRealCLM.contDiff.comp hφ)
      (cs_compact hc) ((cs_sub φ).trans hi)]
    exact zero R hr _ hφ hc (hi.trans inter_subset_right)

end DMM.BT
