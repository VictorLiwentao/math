module

public import SolvedProblems.MagnitudeFirstVariation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section
namespace MovingMagnitude
open FirstMagnitude Filter Topology Set Metric
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

/-- The signed finite-test definition, with an extended value for unbounded
suprema. It agrees with the real-valued magnitude whenever that is finite. -/
def extended (K : Set X) (t : ℝ) : ℝ≥0∞ := ⨆r : ratios K t,ENNReal.ofReal r.val

theorem extended_agrees (K : Set X) (t : ℝ) (bd : BddAbove (ratios K t)) :
    extended K t=ENNReal.ofReal (magnitude K t) := by
  have ne : (ratios K t).Nonempty:=⟨0,Or.inl rfl⟩
  apply le_antisymm
  · apply iSup_le;intro r; exact ENNReal.ofReal_le_ofReal (le_csSup bd r.property)
  · rcases eq_or_ne (extended K t) ⊤ with e|fin
    · simp [e]
    rw [←ENNReal.ofReal_toReal fin]
    apply ENNReal.ofReal_le_ofReal
    apply csSup_le ne
    intro r hr
    by_cases rn : 0≤r
    · have h:=ENNReal.toReal_mono fin (le_iSup (fun r : ratios K t=>ENNReal.ofReal r.val) ⟨r,hr⟩)
      simpa [ENNReal.toReal_ofReal rn,extended] using h
    · exact (le_of_not_ge rn).trans ENNReal.toReal_nonneg

theorem approximate {S : ℕ→Set X} {K : Set X} (hK : IsCompact K) (ne : K.Nonempty)
    (hc : ∀j,IsCompact (S j)) (hn : ∀j,(S j).Nonempty)
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) {x : X} (hx : x∈K) :
    ∃y:ℕ→X,(∀j,y j∈S j) ∧ Tendsto y atTop (𝓝 x) := by
  choose y mem eq using fun j=>(hc j).exists_infDist_eq_dist (hn j) x
  refine ⟨y,mem,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _=>dist_nonneg) _ lim
  intro j;rw [dist_comm,←eq j,hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded ne (hn j) hK.isBounded (hc j).isBounded)

/-- Lower semicontinuity under simultaneous Hausdorff convergence of sets
and convergence of scales. Each finite signed test is approximated point by point. -/
theorem hausdorff_lower {S : ℕ→Set X} {K : Set X} (hK : IsCompact K) (ne : K.Nonempty)
    (hc : ∀j,IsCompact (S j)) (hn : ∀j,(S j).Nonempty)
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0))
    {t : ℝ} {scale : ℕ→ℝ} (st : Tendsto scale atTop (𝓝 t)) :
    extended K t≤liminf (fun j=>extended (S j) (scale j)) atTop := by
  classical
  apply iSup_le;intro r
  obtain ⟨r,eq|⟨n,p,a,hp,ha,pos,eq⟩⟩:=r
  · simp [eq]
  subst r
  choose y mem conv using (fun i=>approximate hK ne hc hn lim (hp i))
  let E (k : ℕ) := energy (fun i j=>Real.exp (-(scale k*dist (y i k) (y j k)))) a
  let F := energy (fun i j=>Real.exp (-(t*dist (p i) (p j)))) a
  have e : Tendsto E atTop (𝓝 F) := by
    dsimp [E,F,energy]
    apply tendsto_finsetSum;intro i _
    apply tendsto_finsetSum;intro j _
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ((st.mul ((conv i).dist (conv j))).neg))
  have limit : Tendsto (fun k=>ENNReal.ofReal (E k)⁻¹) atTop (𝓝 (ENNReal.ofReal F⁻¹)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (e.inv₀ pos.ne')
  have each : ∀ᶠ k in atTop,ENNReal.ofReal (E k)⁻¹≤extended (S k) (scale k) := by
    filter_upwards [e.eventually_const_lt pos] with k positive
    exact le_iSup (fun r : ratios (S k) (scale k)=>ENNReal.ofReal r.val)
      ⟨(E k)⁻¹,Or.inr ⟨n,fun i=>y i k,a,fun i=>mem i k,ha,positive,rfl⟩⟩
  exact limit.liminf_eq.symm.le.trans (liminf_le_liminf each)

end MovingMagnitude
