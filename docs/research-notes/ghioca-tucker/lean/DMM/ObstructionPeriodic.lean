import DMM.ObstructionIncidence

/-! Extract a periodic dominant component meeting infinitely many
paired curves. The return period is found by iteration of the component
itself, not by a recurrence assumption on the original incidence. -/
namespace DMM
noncomputable section
open Set Function

variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] {A : T →+ T}
    {F : Set (Set (T × T))} {L : ℕ → Set T} {W : Set (T × T)}

theorem dominant_periodic_component (D : IncidenceGeometry F A L)
    (hw : W ∈ F) (sa : Surjective A) (fw : MapsTo (torus A A) W W)
    (step : ∀ i, A '' L i = L (i+1)) (matchAll : ∀ i, PairedLine W (L i)) :
    ∃ V ⊆ W, V ∈ F ∧ Indivisible F V ∧ Dominates V ∧
      (∃ m : ℕ, 0 < m ∧ (torus A A)^[m] '' V = V) ∧
      {i | PairedLine V (L i)}.Infinite := by
  classical
  obtain ⟨C,hc,cf,ci,eu⟩ := finite_decomposition D.toClosedFamily hw
  have pick : ∃ c ∈ C, {i | PairedLine c (L i)}.Infinite := by
    by_contra! e
    apply (infinite_univ (α := ℕ))
    apply (hc.biUnion (t := fun c => {i | PairedLine c (L i)}) e).subset
    intro i _
    obtain ⟨u,hu,he⟩ := one_paired_line D hc cf i (by rw [eu]; exact matchAll i)
    exact mem_iUnion₂.mpr ⟨u,hu,he⟩
  obtain ⟨c,hc',hi⟩ := pick
  let U := Set.image (torus A A)
  have many (n : ℕ) : {i | PairedLine (U^[n] c) (L i)}.Infinite := by
    intro e
    apply hi
    exact Set.Finite.of_injOn (f := fun i => i+n)
      (fun _ h => paired_line_iterate step h n)
      (fun _ _ _ _ h => Nat.add_right_cancel h) e
  have incl (S : Set (T × T)) (hs : S ∈ C) : S ⊆ W := by
    rw [← eu]
    exact subset_sUnion_of_mem hs
  have dom : Dominates c := by
    by_contra h
    apply hi
    apply (D.few c (cf hc') h).subset
    intro i h x hx
    obtain ⟨y,_,hy⟩ := h x hx
    exact ⟨_,hy,rfl⟩
  have orbit (n : ℕ) : U^[n] c ∈ C ∧ Dominates (U^[n] c) := by
    induction n with
    | zero => exact ⟨hc',dom⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      let S := U^[n] c
      have d : Dominates (U S) := by
        intro x
        obtain ⟨x,rfl⟩ := sa x
        obtain ⟨y,hy⟩ := ih.2 x
        exact ⟨A y,mem_image_of_mem _ hy⟩
      have sub : U S ⊆ ⋃₀ C := by
        rw [eu]
        exact image_subset_iff.mpr ((incl S ih.1).trans fw)
      have ne : (U S).Nonempty := by
        obtain ⟨y,h⟩ := d 0
        exact ⟨_,h⟩
      obtain ⟨b,hb,e⟩ := into_component D.toClosedFamily hc cf
        (irreducible_image D.pull (cf ih.1) (ci _ ih.1)) ne sub
      have eq : U S = b := by
        apply Set.Subset.antisymm e
        by_contra h
        exact D.dim _ (D.push S (cf ih.1)) _ (cf hb) (ci _ hb) ⟨e,h⟩ d
      exact ⟨eq.symm ▸ hb,d⟩
  obtain ⟨i,j,lt,e⟩ := return_in_finite_set hc (u := fun n => U^[n] c)
    (fun n => (orbit n).1)
  have h := (orbit i).1
  refine ⟨_,incl _ h,cf h,ci _ h,(orbit i).2,⟨j-i,Nat.sub_pos_of_lt lt,?_⟩,many i⟩
  rw [image_iterate_eq]
  change U^[j-i] (U^[i] c) = U^[i] c
  rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,e]

def iterHom (A : T →+ T) (n : ℕ) : T →+ T where
  toFun := A^[n]
  map_zero' := iterate_zero _ _
  map_add' x y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply' _ n x,
        iterate_succ_apply' _ n y]

theorem periodic_correspondence (D : IncidenceGeometry F A L)
    (hw : W ∈ F) (sa : Surjective A) (fw : MapsTo (torus A A) W W)
    (step : ∀ i, A '' L i = L (i+1)) (matchAll : ∀ i, PairedLine W (L i))
    (finite : ∀ z, {y | (z,y) ∈ W}.Finite) {M : ℕ}
    (bound : ∀ z, {y | (z,y) ∈ W}.ncard ≤ M) :
    ∃ V ⊆ W, V ∈ F ∧ Indivisible F V ∧ ∃ m : ℕ, 0 < m ∧ FiniteCorrespondence V (iterHom A m) M ∧
      (∀ y, ∃ x, (x,y) ∈ V) ∧ {i | PairedLine V (L i)}.Infinite := by
  obtain ⟨V,sub,hv,irr,dom,⟨m,hm,eq⟩,hi⟩ := dominant_periodic_component D hw sa fw step matchAll
  have s (z : T) : {y | (z,y) ∈ V} ⊆ {y | (z,y) ∈ W} := fun _ h => sub h
  refine ⟨V,sub,hv,irr,m,hm,⟨D.closed _ hv,dom,fun z => (finite z).subset (s z),
    fun z => (ncard_le_ncard (s z) (finite z)).trans (bound z),?_,
    dominant_overlap D hv irr⟩,D.swap V hv dom,hi⟩
  have he : (⇑(torus (iterHom A m) (iterHom A m))) =
      (torus A A)^[m] := by
    funext p
    exact (torus_iterate A A p.1 p.2 m).symm
  rw [he,eq]

end
end DMM
