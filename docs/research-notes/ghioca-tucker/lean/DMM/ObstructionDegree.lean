import DMM.Obstruction

/-! Compare degrees by counting geometric fibers of the common map.
This is an alternative to pulling back the polarization classes and
comparing the two area forms. -/
namespace DMM
open Set Function
variable {E : Type*} [AddCommGroup E] {α β : E →+ E}

lemma cover_ncard (u : ScalarCover α β) (W : Set (E × E)) :
    (coverMap u ⁻¹' W).ncard = W.ncard * (linDegree u * linDegree u) := by
  let Z := (fun p => p + u.shift) ⁻¹' W
  have size : Z.ncard = W.ncard := by
    refine ncard_congr (fun p _ => p + u.shift) (fun _ h => h)
      (fun _ _ _ _ e => add_right_cancel e) ?_
    intro p hp
    refine ⟨p-u.shift,?_,sub_add_cancel _ _⟩
    change p - u.shift + u.shift ∈ W
    rwa [sub_add_cancel]
  have pair : {x | torus u.lin u.lin x = 0} =
      {x | u.lin x = 0} ×ˢ {x | u.lin x = 0} := by
    ext p
    change (u.lin p.1,u.lin p.2) = (0,0) ↔ u.lin p.1 = 0 ∧ u.lin p.2 = 0
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  change (torus u.lin u.lin ⁻¹' Z).ncard = _
  rw [pull_ncard _ (torus_surj u.onto u.onto),size,pair,ncard_prod]
  rfl

/-- In the intended application ψ = g^a ∘ η and h = g^(b-a) on the
common image. Take an unbranched y and two distinct predecessors x,z,
with the geometric fibers of ψ at x,y of the same finite cardinality.
The proper inclusion below gives the strict degree inequality. -/
theorem unequal_degree {Y : Type*} (u v : ScalarCover α β)
    (ψ : E × E → Y) (h : Y → Y)
    (equal : ∀ p, ψ (coverMap u p) = h (ψ (coverMap v p)))
    {x y z : Y} (hx : h x = y) (hz : h z = y) (hne : x ≠ z)
    (exists_z : ∃ p, ψ p = z)
    (regular : {p | ψ p = x}.ncard = {p | ψ p = y}.ncard)
    (live : 0 < {p | ψ p = y}.ncard)
    (du : 0 < linDegree u) :
    linDegree u ≠ linDegree v := by
  let S := coverMap v ⁻¹' {p | ψ p = x}
  let T := coverMap u ⁻¹' {p | ψ p = y}
  have proper : S ⊂ T := by
    constructor
    · intro p hp
      change ψ (coverMap v p) = x at hp
      change ψ (coverMap u p) = y
      rw [equal,hp,hx]
    · intro sub
      obtain ⟨q,hq⟩ := exists_z
      obtain ⟨p,hp⟩ := cover_surj v q
      have pt : p ∈ T := by
        change ψ (coverMap u p) = y
        rw [equal,hp,hq,hz]
      have ps : ψ (coverMap v p) = x := sub pt
      rw [hp,hq] at ps
      exact hne ps.symm
  have ft : T.Finite := by
    apply finite_of_ncard_ne_zero
    unfold T
    rw [cover_ncard]
    exact (Nat.mul_pos live (Nat.mul_pos du du)).ne'
  have lt := ncard_lt_ncard proper ft
  unfold S T at lt
  intro eq
  rw [cover_ncard,cover_ncard,regular,eq] at lt
  exact lt_irrefl _ lt
end DMM
