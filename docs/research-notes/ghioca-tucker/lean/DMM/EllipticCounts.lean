import DMM.EllipticComplex

/-! Exact and upper fibre counts on the affine chart of the x-map. -/
noncomputable section
namespace DMM.CM
open Set Function WeierstrassCurve.Affine

lemma xPair_lifts (x : ℂ) : ∃ P : EP ℂ, xPair P = (x,1) := by
  obtain ⟨y,h⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
  exact ⟨.some x y ((eqn _ _).mpr h),rfl⟩

def xLift (x : ℂ) := (xPair_lifts x).choose

lemma xPair_xLift (x : ℂ) : xPair (xLift x) = (x,1) :=
  (xPair_lifts x).choose_spec

lemma xPair_neg (P : EP ℂ) : xPair (-P) = xPair P := by cases P <;> rfl

lemma xLift_inj : Injective xLift := by
  intro x y h
  have e := congrArg xPair h
  rw [xPair_xLift,xPair_xLift] at e
  exact congrArg Prod.fst e

lemma xPair_preimage (S : Set ℂ) :
    {P : EP ℂ | ∃ x ∈ S, xPair P = (x,1)} = xLift '' S ∪ (fun x => -xLift x) '' S := by
  ext P
  constructor
  · rintro ⟨x,hx,e⟩
    have h := (xPair_fibres P (xLift x)).mp ⟨1,one_ne_zero,by rw [one_smul,xPair_xLift,e]⟩
    exact h.imp (fun h' => ⟨x,hx,h'.symm⟩) (fun h' => ⟨x,hx,h'.symm⟩)
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨x,hx,xPair_xLift x⟩
    · exact ⟨x,hx,(xPair_neg _).trans (xPair_xLift x)⟩

lemma xPair_disj (S : Set ℂ) (reg : ∀ x ∈ S, x^3-x ≠ 0) :
    Disjoint (xLift '' S) ((fun x => -xLift x) '' S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,_,e⟩
  change -xLift y = xLift x at e
  have he := congrArg xPair e
  rw [xPair_neg,xPair_xLift,xPair_xLift] at he
  have hy : y = x := congrArg Prod.fst he
  subst y
  have eq := xPair_xLift x
  generalize xLift x = P at eq e
  cases P with
  | zero => simp [xPair] at eq
  | some s t h =>
    have es : s = x := congrArg Prod.fst eq
    subst s
    have ht := (Point.some.inj e).2
    rw [negY_E] at ht
    have tz : t = 0 := by linear_combination -ht/2
    apply reg x hx
    rw [← (eqn _ _).mp h,tz]
    norm_num

theorem xPair_count (S : Set ℂ) (hs : S.Finite) (reg : ∀ x ∈ S, x^3-x ≠ 0) :
    {P : EP ℂ | ∃ x ∈ S, xPair P = (x,1)}.ncard = 2 * S.ncard := by
  have inj : Injective (fun x => -xLift x) := fun _ _ h => xLift_inj (neg_inj.mp h)
  rw [xPair_preimage,ncard_union_eq (xPair_disj S reg) (hs.image _) (hs.image _),
    ncard_image_of_injective S xLift_inj,ncard_image_of_injective S inj,two_mul]

theorem xPair_bound (S : Set ℂ) (hs : S.Finite) :
    {P : EP ℂ | ∃ x ∈ S, xPair P = (x,1)}.Finite ∧
    {P : EP ℂ | ∃ x ∈ S, xPair P = (x,1)}.ncard ≤ 2 * S.ncard := by
  rw [xPair_preimage,two_mul]
  exact ⟨(hs.image _).union (hs.image _),
    (ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le hs) (ncard_image_le hs))⟩
end DMM.CM
