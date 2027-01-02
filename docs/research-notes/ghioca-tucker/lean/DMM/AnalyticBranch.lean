import DMM.AnalyticPoint
import DMM.GermLift

/-! A local holomorphic section of the projection to the diagonal conic
over every argument transcendental over the field of definition. -/
noncomputable section
namespace DMM
open Set Function Filter Topology IntermediateField

lemma branch_germ_equations {t u : ℂ} (f : Fin 4 → ℂ → ℂ)
    (hg : ∀ j, branchEquations (↑(fun _ : ℂ => t) : Germ (𝓝 u) ℂ)
      (↑(id : ℂ → ℂ)) (fun i => ↑(f i)) j = 0) :
    ∀ᶠ z in 𝓝 u, ∀ j, branchEquations t z (fun i => f i z) j = 0 := by
  apply eventually_all.mpr
  intro j
  let v := branchEquations (fun _ : ℂ => t) id f j
  have g : (↑v : Germ (𝓝 u) ℂ) = ↑(0 : ℂ → ℂ) := by
    change Germ.coeRingHom (𝓝 u) (branchEquations _ _ _ _) = 0
    rw [branchEquations_map]
    exact hg j
  filter_upwards [Germ.coe_eq.mp g] with z hz
  have e : Pi.evalRingHom (fun _ : ℂ => ℂ) z (branchEquations (fun _ : ℂ => t) id f j) = 0 := hz
  rw [branchEquations_map] at e
  exact e

set_option maxHeartbeats 1400000 in
theorem transcendental_branch_equations (K : Type) [Field K] [Algebra K ℂ]
    (t : K) {u : ℂ} (hu : Transcendental K u) :
    ∃ f : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (f i) u) ∧ (fun i => f i u) ≠ 0 ∧
      ∀ᶠ z in 𝓝 u, ∀ j, branchEquations (algebraMap K ℂ t) z (fun i => f i z) j = 0 := by
  obtain ⟨L,hL,v,hv,he⟩ := branch_finite_extension K⟮u⟯
    (algebraMap K K⟮u⟯ t) (AdjoinSimple.gen K u)
  obtain ⟨ι,hi,ha,hu',ht⟩ := algebraic_germ_lift K u hu L
  choose f hf hf' using fun i => ha (v i)
  refine ⟨f,hf',?_,branch_germ_equations f ?_⟩
  · intro bad
    apply hv
    funext i
    have e : f i u = (v i : ℂ) := (congrArg (germAt u) (hf i)).trans (hi (v i))
    exact Subtype.ext (e.symm.trans (congrFun bad i))
  · intro j
    have e := congrArg ι (he j)
    rw [branchEquations_map,map_zero,← IsScalarTower.algebraMap_apply,ht,hu'] at e
    rw [show (fun i => (↑(f i) : Germ (𝓝 u) ℂ)) = ι ∘ v from funext hf]
    exact e

theorem diagonal_local_section {t u : ℂ} (ht : BaseFree t) (hu : Transcendental ℚ⟮t⟯ u) :
    ∃ p : ℂ → Point ℂ, ∀ᶠ z in 𝓝 u, DiffLift p z ∧ vector (p z) ≠ 0 ∧
      onCurve t (p z) ∧ pivot .W (F t (p z)) ≠ 0 ∧ coord .W (F t (p z)) = z := by
  obtain ⟨f,hf,hv,he⟩ := transcendental_branch_equations ℚ⟮t⟯ (AdjoinSimple.gen ℚ t) hu
  let v (z : ℂ) := fun i => f i z
  have hd : ∀ᶠ z in 𝓝 u, ∀ i, DifferentiableAt ℂ (f i) z :=
    eventually_all.mpr (fun i => Complex.analyticAt_iff_eventually_differentiableAt.mp (hf i))
  have hne := (show ContinuousAt v u from continuousAt_pi.mpr
    (fun i => (hf i).continuousAt)).eventually_ne hv
  refine ⟨fun z => point (v z),?_⟩
  filter_upwards [hd,hne,he] with z hz hn h
  obtain ⟨hc,hy,hx⟩ := (branchEquations_iff t z (v z)).mp h
  have nz : (F t (point (v z))).w ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at hy hx
    apply ht _ hn
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact (into_diagonal t hc).2
    · exact bad
  have e : vector (point (v z)) = v z := by funext i; fin_cases i <;> rfl
  exact ⟨⟨hz 0,hz 1,hz 2,hz 3⟩,e.symm ▸ hn,hc,nz,(div_eq_iff nz).mpr hy⟩

end DMM
