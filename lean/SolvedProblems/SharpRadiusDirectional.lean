module

public import SolvedProblems.SharpRadiusSlices

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {n : ℕ}
def partialReflection (J : Finset (Fin (n+1))) (x : Coords (n+1)) : Coords (n+1) :=
  fun j=>if j∈J then x j else -x j

theorem steiner_diagonal {i : Fin (n+1)} {K : Set (Coords (n+1))} (c : Coords (n+1))
    (sym : ∀ x∈K,(fun j=>c j*x j)∈K) :
    ∀ x∈steiner i K,(fun j=>c j*x j)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  have eq (s : ℝ) : update (fun j=>c j*x j) i (c i*s)=(fun j=>c j*update x i s j) := by
    ext j;by_cases h:j=i <;> simp [h,update_of_ne]
  refine ⟨c i*a,?_,c i*b,?_,?_⟩
  · change update _ _ _∈K;rw [eq];exact sym _ ha
  · change update _ _ _∈K;rw [eq];exact sym _ hb
  · change c i*x i=_
    rw [hi];ring

theorem steiner_mirror {i : Fin (n+1)} {K : Set (Coords (n+1))} :
    ∀ x∈steiner i K,update x i (-x i)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  refine ⟨b,?_,a,?_,?_⟩
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using hb
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using ha
  · rw [update_self,hi];ring

theorem preserved_reflection {i : Fin (n+1)} {K : Set (Coords (n+1))} {J : Finset (Fin (n+1))}
    (sym : ∀ x∈K,partialReflection J x∈K) : ∀ x∈steiner i K,partialReflection J x∈steiner i K := by
  let c : Coords (n+1) := fun j=>if j∈J then 1 else -1
  have eq (x : Coords (n+1)) : (fun j=>c j*x j)=partialReflection J x := by
    ext j;by_cases h:j∈J <;> simp [partialReflection,c,h]
  simpa only [eq] using steiner_diagonal (i:=i) (K:=K) c (fun x hx=> (eq x).symm ▸ sym x hx)

theorem complete_axes {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) (J : Finset (Fin (n+1))) (hj : j∉J) :
    ∃ L : Set (Coords (n+1)), IsCompact L ∧ Convex ℝ L ∧ (∀ x∈L,partialReflection J x∈L) ∧
      (∀ x∈L, |x j|≤h) ∧ ∀ (f : ℝ→ℝ), Continuous f → (∫ x in L,f (x j))=∫ x in K,f (x j) := by
  classical
  induction J using Finset.induction with
  | empty =>
    refine ⟨K,ck,cv,?_,bound,fun _ _ => rfl⟩
    intro x hx
    rw [show partialReflection ∅ x= -x by ext k;simp [partialReflection]]
    exact sym _ hx
  | insert i J hi ih =>
    have ji : j≠i := fun e=>hj (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨L,hL,cL,sL,bL,gL⟩:=ih (fun hm=>hj (Finset.mem_insert_of_mem hm))
    refine ⟨steiner i L,steiner_compact hL,steiner_convex cL,?_,?_,?_⟩
    · intro x hx
      have hs:=preserved_reflection (i:=i) sL x hx
      have newSym:=steiner_mirror _ hs
      convert newSym using 1
      ext k;by_cases hki:k=i
      · subst k;simp [partialReflection,hi]
      · simp [partialReflection,Finset.mem_insert,update_of_ne hki,hki]
    · rintro x ⟨a,ha,b,hb,_⟩
      simpa [update_of_ne ji] using bL _ ha
    · intro f hf
      exact (steiner_integral_coord hL cL ji hf).trans (gL f hf)

theorem coordinate_moment {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) :
    (∫ x in K,(x j)^2)≤h^2/3 * volume.real K := by
  classical
  obtain ⟨L,hL,cL,sL,bL,gL⟩:=complete_axes ck cv sym j bound (Finset.univ.erase j) (by simp)
  have reflection (x) : partialReflection (Finset.univ.erase j) x=update x j (-x j) := by
    ext k;by_cases hkj : k=j <;> simp [partialReflection,hkj,update_of_ne]
  have mirror : ∀ x∈L,update x j (-x j)∈L := fun x hx=> (reflection x) ▸ sL x hx
  have volumeEq:=gL (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at volumeEq
  rw [←gL (fun s=>s^2) (continuous_id.pow 2),←volumeEq]
  rw [slice_integral hL j (g:=fun x=>(x j)^2) ((continuous_apply j).pow 2)]
  simp only [insertCoord,Fin.insertNth_apply_same]
  let F:=fun y : Coords n=>fiber j L (insertCoord j 0 y)
  have measL:=hL.isClosed.measurableSet
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) j
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) j).symm
  have hreal (y : Coords n) : volume.real (F y)=∫ s : ℝ,L.indicator (fun _=> (1:ℝ)) (E.symm (s,y)) := by
    rw [show volume.real (F y)=(∫ _ in F y,(1:ℝ)) by simp]
    · rw [←integral_indicator (fiber_compact hL _).isClosed.measurableSet]
      apply integral_congr_ae;filter_upwards with s
      change (F y).indicator _ s=L.indicator _ (insertCoord j s y)
      have mem : s∈F y ↔ insertCoord j s y∈L := by simp [F,fiber,insertCoord,Fin.update_insertNth]
      by_cases hx:s∈F y
      · simp [hx,mem.mp hx]
      · have hy : insertCoord j s y∉L := fun h=>hx (mem.mpr h)
        rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have sliceInt (g : Coords (n+1)→ℝ) (cont : Continuous g) :
      Integrable (fun y : Coords n=>∫ s : ℝ,L.indicator g (E.symm (s,y))) := by
    have hG : Integrable (L.indicator g) := (integrable_indicator_iff measL).mpr (cont.continuousOn.integrableOn_compact hL)
    exact ((hp.integrable_comp_emb E.symm.measurableEmbedding).mpr hG).integral_prod_right
  have volInt : Integrable (fun y=>volume.real (F y)) := by simp_rw [hreal];exact sliceInt _ continuous_const
  have mass:=slice_integral hL j (g:=fun _=> (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at mass
  rw [mass,←integral_const_mul]
  change (∫ y : Coords n,∫ s in F y,s^2)≤∫ y : Coords n,h^2/3*volume.real (F y)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>sq_nonneg _))) (volInt.const_mul _)
  exact Filter.Eventually.of_forall (directional_fiber hL cL j mirror bL)

end IsotropicRadius
