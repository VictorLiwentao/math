module
public import SolvedProblems.BallBorellCompact
public import SolvedProblems.BallBorellTensor
public import SolvedProblems.BallBorellRegularity
public import SolvedProblems.BallProbabilityNormalization
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology

theorem plane_local_box (k : ℕ) {B u v : ℝ} (hb : (k+2:ℝ)≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1)
    (K : Set (Coordinates k)) (ck : IsCompact K) : ∃ Q : Set (Coordinates k),IsCompact Q ∧ K⊆Q ∧
      boxIntegralBound Q B (B-(k+2)) u v := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0
  have ce : Continuous e := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply ((0:Fin (k+2)).succAbove j))
  have back (z : Coordinates k) : e.symm z=Fin.cons z.1 z.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have cb : Continuous e.symm := by
    rw [show (e.symm : Coordinates k→Grid (k+2))=(fun z => Fin.cons z.1 z.2) from funext back]
    exact (continuous_cons _).comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨R,rp,reach⟩ := (ck.image cb).isBounded.exists_pos_norm_le
  let S := gridBox (k+2) R
  refine ⟨e '' S,(grid_compact _ _).image ce,?_,?_⟩
  · intro z hz
    refine ⟨e.symm z,grid_mem.mpr (fun i => ?_),e.apply_symm_apply z⟩
    have normB := (norm_le_pi_norm (e.symm z) i).trans (reach _ ⟨z,hz,rfl⟩)
    exact abs_le.mp normB
  · intro f g h cf cg ch fp gp hp cross
    have val (q : Coordinates k→ℝ) : (∫z in e '' S,q z)=∫x in S,q (e x) :=
      mp.setIntegral_image_emb e.measurableEmbedding q S
    rw [val,val,val]
    rw [show B-((k:ℝ)+2)=B-((k+2:ℕ):ℝ) by push_cast;ring]
    apply borell_grid (k+2) (B:=B) (by exact_mod_cast hb) hu hv uv rp _ _ _ (cf.comp ce) (cg.comp ce) (ch.comp ce) (fun _ => fp _) (fun _ => gp _) (fun _ => hp _)
    intro x hx y hy
    exact cross (e x) ⟨x,hx,rfl⟩ (e y) ⟨y,hy,rfl⟩

theorem power_mean_cross {k : ℕ} {B : ℝ} (bp : 0<B) {w : Coordinates k→ℝ} (wp : ∀ z,0<w z)
    (hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/B)))) {u v : ℝ} (hu : 0<u) (hv : 0<v) (uv : u+v=1)
    (x y : Coordinates k) : negativeMean B u v (w x) (w y) ≤ w (u • x+v • y) := by
  rw [negativeMean,if_neg bp.ne']
  have c := hw.2 (mem_univ x) (mem_univ y) hu.le hv.le uv
  have b := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (wp _) (-(1/B))) c (neg_nonpos.mpr bp.le)
  simpa only [smul_eq_mul,←Real.rpow_mul (wp _).le,show (-(1/B))*(-B)=1 by field_simp,Real.rpow_one] using b

theorem law_integral_on {k : ℕ} {w : Coordinates k→ℝ} {K : Set (Coordinates k)} (hk : MeasurableSet K)
    (hi : IntegrableOn w K) (nn : ∀ z,0≤w z) : (lawOf w).real K=∫x in K,w x := by
  rw [lawOf,withDensity_real_apply _ hk,←ofReal_integral_eq_lintegral_ofReal hi (.of_forall nn),ENNReal.toReal_ofReal (integral_nonneg nn)]

/-- Borell's density-to-measure implication for these explicit densities, proved by
one-dimensional quantile transport, tensorization and approximation of compact sets. -/
theorem convex_power_law {k : ℕ} {B : ℝ} (hb : (k+2:ℝ)≤B) {w : Coordinates k→ℝ}
    (cw : Continuous w) (wp : ∀ z,0<w z) (hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/B))))
    {S : Set (Coordinates k)} (cs : IsClosed S) (vs : Convex ℝ S) :
    setwiseConcave (B-(k+2)) (lawOf (S.indicator w)) := by
  intro A D C ca cd cc ma md u v hu hv uv mix
  have bp : 0<B := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have val {K : Set (Coordinates k)} (comp : IsCompact K) :
      (lawOf (S.indicator w)).real K=∫x in K∩S,w x := by
    have qi := cw.continuousOn.integrableOn_compact (μ:=volume) (comp.inter_right cs)
    have qi' : IntegrableOn (S.indicator w) K := by rw [integrableOn_indicator_iff cs.measurableSet.nullMeasurableSet];simpa only [inter_comm S K] using qi
    rw [law_integral_on comp.measurableSet qi' (fun z => Set.indicator_nonneg (fun a _ => (wp a).le) z),setIntegral_indicator cs.measurableSet]
  rw [val ca] at ma
  rw [val cd] at md
  rw [val ca,val cd,val cc]
  obtain ⟨Q,cq,inside,bbl⟩ := plane_local_box k hb hu hv uv ((A∪D)∪C) ((ca.union cd).union cc)
  apply compact_weighted_mean cq (ca.inter_right cs) (cd.inter_right cs) (cc.inter_right cs)
    (fun _ h => inside (Or.inl (Or.inl h.1))) (fun _ h => inside (Or.inl (Or.inr h.1)))
    (fun _ h => inside (Or.inr h.1)) bp (sub_nonneg.mpr hb) hu hv uv bbl w cw wp
    (power_mean_cross bp wp hw hu hv uv) ma md
  exact fun x hx y hy => ⟨mix x hx.1 y hy.1,vs hx.2 hy.2 hu.le hv.le uv⟩
end SharpBallBody
