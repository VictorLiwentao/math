import DMM.Obstruction

/-! A set-theoretic version of the transverse argument. Vanishing at
points suffices: we use neither divisors nor multiplicities nor étale
transport of orders. We only need that the residual sections have a
finite list of component curves. -/
namespace DMM
open Set Function

variable {E : Type*} [AddCommGroup E] {α β : E →+ E}
  {u v : ScalarCover α β} {m : ℕ} {C : Set (E × E)}

def Sparse (g : AxisModel u v C m) (R : Set (E × E)) :=
  {p : g.curves.carrier | (p.val ∩ R).Infinite}.Finite

lemma finite_fibers {D : Type*} [AddCommGroup D] (A : D →+ D) {k : ℕ}
    (hf : {z | A^[k] z = 0}.Finite) {S : Set D} (hs : S.Finite) :
    (A^[k] ⁻¹' S).Finite := by
  have add (x y : D) (i : ℕ) : A^[i] (x-y) = A^[i] x - A^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',ih,map_sub,iterate_succ_apply' _ i x,iterate_succ_apply' _ i y]
  have fibers (x : D) : {z | A^[k] z = x}.Finite := by
    by_cases he : ∃ y, A^[k] y = x
    · obtain ⟨y,rfl⟩ := he
      apply (hf.preimage (f := fun z => z-y) (fun _ _ _ _ h => sub_left_inj.mp h)).subset
      intro z hz
      change A^[k] z = A^[k] y at hz
      change A^[k] (z-y) = 0
      rw [add,hz,sub_self]
    · exact finite_empty.subset (fun z hz => (he ⟨z,hz⟩).elim)
  exact (hs.biUnion (t := fun x => {z | A^[k] z = x}) (fun x _ => fibers x)).subset
    (fun z hz => mem_iUnion₂.mpr ⟨_,hz,rfl⟩)

lemma right_exceptional (g : AxisModel u v C m) (p : g.curves.carrier)
    (avoid : ∀ i, p.val ≠ sheets v C i) :
    (p.val ∩ {z | ∃ i < m, (torus α β)^[i] (coverMap v z) ∈ C}).Finite := by
  apply ((finite_lt_nat m).biUnion (t := fun i => p.val ∩ sheets v C i)
    (fun i _ => g.curves.meet _ p.property _ (g.pullV i) (avoid i))).subset
  rintro z ⟨hz,i,hi,he⟩
  exact mem_iUnion₂.mpr ⟨i,hi,hz,he⟩

/-- Here R and S are the two residual zero sets, and L is the common
pullback of the target zero set. A hit on L forces all subsequent
curves into S away from the exceptional set. If there is no hit, the
backward orbit of the initial curve is trapped in R. -/
theorem sparse_contradiction (g : AxisModel u v C m) (R S L : Set (E × E))
    (hr : Sparse g R) (hs : Sparse g S)
    (left : ∀ z, coverMap u z ∈ C ∨ (torus α β)^[m] z ∈ R → z ∈ R ∨ z ∈ L)
    (right : ∀ z, z ∈ L ∨ z ∈ S →
      (∃ i < m, (torus α β)^[i] (coverMap v z) ∈ C) ∨ (torus α β)^[m] z ∈ S) :
    False := by
  let P (n : ℕ) := curveAt g (m*n)
  let Q (n : ℕ) := (pushCurve g)^[n] (curveAt g 0)
  have eq : Q 0 = P 0 := by simp [P,Q]
  have go (p : g.curves.carrier) (avoid : ∀ i, p.val ≠ sheets v C i)
      (next : ((pushCurve g p).val ∩ S).Finite) : (p.val ∩ (L ∪ S)).Finite := by
    apply ((right_exceptional g p avoid).union (finite_fibers _ (g.finite m) next)).subset
    rintro z ⟨hz,hz'⟩
    rcases right z hz' with h|h
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨mem_image_of_mem _ hz,h⟩
  have forward (n : ℕ) (i : ℕ) : (Q n).val ≠ sheets v C i := by
    intro e
    have incl : sheets u C 0 ⊆ sheets v C (i+m*n) := by
      rw [← sheet_return g.vfix]
      apply image_subset_iff.mp
      rw [← e]
      exact (push_apply g (curveAt g 0) n).ge
    exact left_right_ne g _ _ (singleton_cover (curves := g.curves) (g.pullU _) (g.pullV _) incl)
  have step (n : ℕ) (h : ((Q (n+1)).val ∩ S).Finite) : ((Q n).val ∩ (L ∪ S)).Finite := by
    apply go _ (forward n)
    simpa only [Q,iterate_succ_apply'] using h
  have init : ((P 0).val ∩ (L ∪ S)).Finite := by
    rw [← eq]
    by_contra hn
    have all (n : ℕ) : ((Q (n+1)).val ∩ S).Infinite := by
      induction n with
      | zero => exact fun h => hn (step 0 h)
      | succ n ih =>
        exact fun h => ih ((step (n+1) h).subset
          (inter_subset_inter_right _ subset_union_right))
    exact Set.infinite_range_of_injective (f := fun n => Q (n+1))
      (fun _ _ h => Nat.succ.inj (orbit_inj g h)) (hs.subset (by
        rintro _ ⟨n,rfl⟩
        exact all n))
  have small (n : ℕ) : ((P n).val ∩ (L ∪ S)).Finite := by
    induction n with
    | zero => exact init
    | succ n ih =>
      apply go _ (fun i => left_right_ne g _ i)
      rw [show pushCurve g (P (n+1)) = P n from backprime g n]
      exact ih.subset (inter_subset_inter_right _ subset_union_right)
  have large (n : ℕ) : ((P n).val ∩ R).Infinite := by
    induction n with
    | zero =>
      intro bad
      apply g.curves.infinite _ (P 0).property
      apply (bad.union (small 0)).subset
      intro z hz
      change z ∈ sheets u C (m*0) at hz
      rw [Nat.mul_zero] at hz
      rcases left z (Or.inl hz) with h|h
      · exact Or.inl ⟨by simpa [P,curveAt] using hz,h⟩
      · exact Or.inr ⟨by simpa [P,curveAt] using hz,Or.inl h⟩
    | succ n ih =>
      intro bad
      apply ih
      apply ((bad.union (small (n+1))).image ((torus α β)^[m])).subset
      rintro z ⟨hz,hz'⟩
      rw [← show pushCurve g (P (n+1)) = P n from backprime g n] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      refine ⟨y,?_,rfl⟩
      rcases left y (Or.inr hz') with h|h
      · exact Or.inl ⟨hy,h⟩
      · exact Or.inr ⟨hy,Or.inl h⟩
  have inj : Injective P := by
    have e := cm_kernel_point g.imaginary α β g.square g.plus g.minus g.point
    intro i j h
    have eq' : sheets u C (m*i) = sheets u C (m*j) := congrArg Subtype.val h
    rcases lt_trichotomy i j with h|h|h
    · exact (time_separation _ _ g.sections g.first g.second e
        (Nat.mul_lt_mul_of_pos_left h g.positive) eq').elim
    · exact h
    · exact (time_separation _ _ g.sections g.first g.second e
        (Nat.mul_lt_mul_of_pos_left h g.positive) eq'.symm).elim
  exact Set.infinite_range_of_injective inj (hr.subset (by
    rintro _ ⟨n,rfl⟩
    exact large n))

end DMM
