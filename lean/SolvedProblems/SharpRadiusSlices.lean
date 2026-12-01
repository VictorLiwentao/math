module

public import SolvedProblems.SharpRadiusSteiner
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Function Real

variable {n : ℕ}
abbrev insertCoord (i : Fin (n+1)) (s : ℝ) (x : Coords n) : Coords (n+1) := i.insertNth s x

theorem slice_integral {K : Set (Coords (n+1))} (compact : IsCompact K) (i : Fin (n+1))
    {g : Coords (n+1)→ℝ} (cont : Continuous g) :
    (∫ x in K,g x)=∫ y : Coords n,∫ s in fiber i K (insertCoord i 0 y), g (insertCoord i s y) := by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) i).symm
  have hK := compact.isClosed.measurableSet
  have ht : Integrable (K.indicator g) := (integrable_indicator_iff hK).mpr (cont.continuousOn.integrableOn_compact compact)
  rw [←integral_indicator hK]
  change (∫ x,K.indicator g x ∂Measure.pi fun _=>volume)=_
  rw [←hp.integral_comp']
  let h := fun z : ℝ×Coords n=>K.indicator g (E.symm z)
  have hi : Integrable h (volume.prod volume) := (hp.integrable_comp_emb E.symm.measurableEmbedding).mpr ht
  change (∫ z,h z ∂volume.prod volume)=_
  rw [integral_prod_symm h hi]
  apply integral_congr_ae;filter_upwards with y
  rw [←integral_indicator (fiber_compact compact _).isClosed.measurableSet]
  apply integral_congr_ae;filter_upwards with s
  change K.indicator g (insertCoord i s y)=_
  by_cases hs:insertCoord i s y∈K
  · have hf:s∈fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]
  · have hf:s∉fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]

theorem slice_const_coord {K : Set (Coords (n+1))} (compact : IsCompact K) {i j : Fin (n+1)} (hne : j≠i)
    {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in K,g (x j))=∫ y : Coords n, (volume.real (fiber i K (insertCoord i 0 y)))*g ((insertCoord i 0 y) j) := by
  rw [slice_integral compact i (g:=fun x=>g (x j)) (cont.comp (continuous_apply j))]
  apply integral_congr_ae;filter_upwards with y
  have same (s : ℝ) : insertCoord i s y j=insertCoord i 0 y j := by
    rw [show insertCoord i s y=update (insertCoord i 0 y) i s by exact (Fin.update_insertNth ..).symm,update_of_ne hne]
  simp_rw [same]
  simp [Measure.real,smul_eq_mul]

theorem steiner_integral_coord {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K) {i j : Fin (n+1)}
    (hne : j≠i) {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in steiner i K,g (x j))=∫ x in K,g (x j) := by
  rw [slice_const_coord (steiner_compact compact) hne cont,slice_const_coord compact hne cont]
  simp only [Measure.real,fiber_volume compact conv]

theorem centered_moment {a h : ℝ} (ha : 0≤a) (hh : a≤h) :
    (∫ s in Icc (-a) a,s^2) ≤ h^2/3 * volume.real (Icc (-a) a) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),integral_pow]
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤a+a)]
  nlinarith only [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hh) ha]

theorem directional_fiber {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K)
    (i : Fin (n+1)) (sym : ∀ x∈K,update x i (-x i)∈K) {h : ℝ} (bound : ∀ x∈K, |x i|≤h) (y : Coords n) :
    (∫ s in fiber i K (insertCoord i 0 y), s^2)≤h^2/3*volume.real (fiber i K (insertCoord i 0 y)) := by
  let F:=fiber i K (insertCoord i 0 y)
  rcases F.eq_empty_or_nonempty with empty|ne
  · change (∫ s in F,s^2)≤h^2/3*volume.real F
    simp [empty]
  · have fI : F=Icc (sInf F) (sSup F) := eq_Icc_of_connected_compact ⟨ne,(fiber_convex conv _).isPreconnected⟩ (fiber_compact compact _)
    have finf : sInf F∈F := (fiber_compact compact _).sInf_mem ne
    have fsup : sSup F∈F := (fiber_compact compact _).sSup_mem ne
    have negClosed (s : ℝ) (hs : s∈F) : -s∈F := by
      have v:=sym (update (insertCoord i 0 y) i s) hs
      change update (insertCoord i 0 y) i (-s)∈K
      simpa only [update_self,update_idem] using v
    have a:=negClosed _ finf
    have b:=negClosed _ fsup
    have ha:=(Set.ext_iff.mp fI _).mp a
    have hb:=(Set.ext_iff.mp fI _).mp b
    have hi:=(Set.ext_iff.mp fI _).mp finf
    have ends : sInf F= -sSup F := by linarith [ha.2,hb.1]
    have pos : 0≤sSup F := by linarith [hi.2]
    have inK : update (insertCoord i 0 y) i (sSup F)∈K := (fiber_compact compact _).sSup_mem ne
    have hb:=bound _ inK
    simp only [update_self,abs_of_nonneg pos] at hb
    change (∫ s in F,s^2)≤h^2/3*volume.real F
    rw [fI,ends]
    exact centered_moment pos hb

end IsotropicRadius
