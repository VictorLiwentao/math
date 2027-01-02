import DMM.ObstructionPeriods

/-! Lift the first projection through the translation stabilizer. A
uniform factorial removes all choices of the second coordinate. -/
namespace DMM
open Set Function
noncomputable section

variable {T : Type*} [AddCommGroup T]

lemma period_forward {S : Set T} {A : T →+ T} (hs : A '' S = S)
    {x : T} (hx : x ∈ periods S) : A x ∈ periods S := by
  intro y
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := hs.symm.subset h
    rw [← map_add]
    exact hs.subset (mem_image_of_mem _ ((hx p).mp hp))
  · intro h
    obtain ⟨p,hp,he⟩ := hs.symm.subset h
    have hm : p-x ∈ S := (hx _).mpr (by rwa [sub_add_cancel])
    have eq : A (p-x) = y := by rw [map_sub,he,add_sub_cancel_right]
    exact hs.subset ⟨_,hm,eq⟩

variable [TopologicalSpace T] [IsTopologicalAddGroup T]

lemma periods_closed {S : Set T} (hs : IsClosed S) : IsClosed (periods S) := by
  have e : periods S = ⋂ z ∈ S, ((fun x => z+x) ⁻¹' S ∩ (fun x => z-x) ⁻¹' S) := by
    ext x
    simp only [mem_iInter,mem_inter_iff,mem_preimage]
    constructor
    · intro hx z hz
      exact ⟨(hx z).mp hz,(hx _).mpr (by rwa [sub_add_cancel])⟩
    · intro h z
      exact ⟨fun hz => (h z hz).1,fun hz => by simpa using (h _ hz).2⟩
  rw [e]
  exact isClosed_biInter (fun z _ =>
    (hs.preimage (continuous_const.add continuous_id)).inter
      (hs.preimage (continuous_const.sub continuous_id)))

variable [CompactSpace T] [T2Space T] {V : Set (T × T)} {A : T →+ T} {M : ℕ}

theorem period_dominance (D : FiniteCorrespondence V A M)
    (finite : ∀ n : ℕ, {y | A^[n] y = 0}.Finite)
    (dense : Dense {x | ∃ n : ℕ, A^[n] x = 0})
    (div : Surjective (fun x : T => M.factorial • x)) :
    ∀ x : T, ∃ y : T, (x,y) ∈ periods V := by
  have closed : IsClosed (Prod.fst '' periods V) :=
    continuous_fst.isClosedMap _ (periods_closed D.closed)
  have sub : {x | ∃ n : ℕ, A^[n] x = 0} ⊆
      (fun x : T => M.factorial • x) ⁻¹' (Prod.fst '' periods V) := by
    rintro x ⟨n,hn⟩
    obtain ⟨w,hw⟩ := kernel_period D n (finite n) hn
    exact ⟨_,hw,rfl⟩
  intro x
  obtain ⟨z,rfl⟩ := div x
  obtain ⟨⟨w,y⟩,hp,he⟩ := closure_minimal sub
    (closed.preimage (continuous_nsmul _)) (dense z)
  exact ⟨y,show (M.factorial • z,y) ∈ periods V from (show w = M.factorial • z from he) ▸ hp⟩

omit [TopologicalSpace T] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
lemma period_annihilator {S : Set T} (hf : S.Finite) {v : T} (hv : v ∈ periods S) :
    S.ncard • v = 0 := by
  let s := hf.toFinset
  have mem (z : T) : z ∈ s ↔ z ∈ S := hf.mem_toFinset
  have h : (∑ x ∈ s, (x + v)) = ∑ x ∈ s, x := by
    refine Finset.sum_bij (fun x _ => x + v) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun x hx => (mem _).mpr ((hv x).mp ((mem _).mp hx))
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro y hy
      refine ⟨y-v,(mem _).mpr ((hv _).mpr ?_),sub_add_cancel _ _⟩
      rw [sub_add_cancel]
      exact (mem _).mp hy
  rw [Finset.sum_add_distrib,Finset.sum_const] at h
  rw [ncard_eq_toFinset_card S hf]
  exact add_left_cancel (h.trans (add_zero _).symm)

omit [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
theorem periodic_zero_fiber (D : FiniteCorrespondence V A M) :
    ∃ y₀ : T, (0,y₀) ∈ V ∧ ∃ j : ℕ, 0 < j ∧ A^[j] y₀ = y₀ := by
  obtain ⟨y,hy⟩ := D.covers 0
  have all (i : ℕ) : (0,A^[i] y) ∈ V := by
    have h := (mapsTo_iff_image_subset.mpr D.forward.subset).iterate i hy
    rwa [torus_iterate,iterate_zero] at h
  obtain ⟨i,j,hij,he⟩ := return_in_finite_set (D.fibers 0)
    (u := fun n => A^[n] y) all
  refine ⟨_,all i,j-i,Nat.sub_pos_of_lt hij,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,he]

omit [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
theorem correspondence_differences (D : FiniteCorrespondence V A M)
    (sur : ∀ x : T, ∃ y : T, (x,y) ∈ periods V)
    {p q : T × T} (hp : p ∈ V) (hq : q ∈ V) : p-q ∈ periods V := by
  by_contra hn
  obtain ⟨x,hx⟩ := (D.proper _ hn).nonempty
  obtain ⟨y,hy⟩ := sur (x - q.1)
  apply hx
  refine ⟨q + (x-q.1,y),⟨(hy q).mp hq,?_⟩,?_⟩
  · change q + (x-q.1,y) + (p-q) ∈ V
    rw [add_right_comm,add_sub_cancel]
    exact (hy p).mp hp
  · simp

/-- No quotient by a possibly disconnected subgroup is needed. The
integer is exactly the size of one geometric fiber. -/
theorem correspondence_linear (D : FiniteCorrespondence V A M)
    (finite : ∀ n : ℕ, {y | A^[n] y = 0}.Finite)
    (dense : Dense {x | ∃ n : ℕ, A^[n] x = 0})
    (div : Surjective (fun x : T => M.factorial • x)) :
    ∃ N : ℕ, 0 < N ∧ ∃ ψ : T →+ T, Continuous ψ ∧ Function.Commute ψ A ∧
      (∀ x : T, (N • x, ψ x) ∈ periods V) ∧
      ∀ x y x' y', (x,y) ∈ V → (x',y') ∈ V → ψ (x-x') = N • (y-y') := by
  choose f hf using period_dominance D finite dense div
  let N := {y | (0,y) ∈ V}.ncard
  have pos : 0 < N := (ncard_pos (D.fibers 0)).mpr (D.covers 0)
  have kill (x y z : T) (hy : (x,y) ∈ periods V) (hz : (x,z) ∈ periods V) :
      N • y = N • z := by
    have h : (0,y-z) ∈ periods V := by
      simpa only [Prod.mk_sub_mk,sub_self] using period_sub hy hz
    have per : y-z ∈ periods {w | (0,w) ∈ V} := by
      intro w
      change (0,w) ∈ V ↔ (0,w+(y-z)) ∈ V
      simpa only [Prod.mk_add_mk,zero_add] using h (0,w)
    exact sub_eq_zero.mp ((nsmul_sub y z N).symm.trans (period_annihilator (D.fibers 0) per))
  let ψ : T →+ T := {
    toFun := fun x => N • f x
    map_zero' := (kill 0 _ 0 (hf 0) (period_zero V)).trans (smul_zero _)
    map_add' := fun x y => (kill (x+y) _ (f x+f y) (hf _) (period_add (hf x) (hf y))).trans
      (smul_add _ _ _) }
  refine ⟨N,pos,ψ,?_,?_,fun x => period_nsmul (hf x) N,?_⟩
  · rw [continuous_iff_isClosed]
    intro s hs
    have e : ψ ⁻¹' s = Prod.fst '' (periods V ∩
        (fun z : T × T => N • z.2) ⁻¹' s) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,f x),⟨hf x,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hy,hm⟩,rfl⟩
        change N • f x ∈ s
        rw [kill _ _ y (hf _) hy]
        exact hm
    rw [e]
    exact continuous_fst.isClosedMap _ ((periods_closed D.closed).inter
      (hs.preimage ((continuous_nsmul N).comp continuous_snd)))
  · intro x
    change N • f (A x) = A (N • f x)
    rw [map_nsmul]
    exact kill _ _ _ (hf _) (period_forward D.forward (hf x))
  · intro x y x' y' p q
    exact kill _ _ _ (hf _) (correspondence_differences D
      (period_dominance D finite dense div) p q)
end
end DMM
