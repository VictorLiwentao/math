module
public import Mathlib.Data.FinEnum
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace BallierStein.Growth

/-- Close an enumerated subset under multiplication and inversion, adding
new elements until a full pass discovers none. The cardinality bound is only
used by the termination proof and is erased at runtime. -/
def enumerateClosureAux {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (gens : List G) (xs : List G) (hn : xs.Nodup) (one : 1∈xs)
    (includes : gens ⊆ xs)
    (sound : ∀ x∈xs, x∈Subgroup.closure { g | g∈gens }) :
    {ys : List G // ∀ x, x∈ys ↔ x∈Subgroup.closure {g | g∈gens}} := by
  let candidates := xs.map (·⁻¹) ++ xs.flatMap (fun a => xs.map (a*·))
  let fresh := candidates.filter (fun x=>decide (x ∉ xs))
  if done : fresh=[] then
    have closed (x) (hx : x∈candidates) : x∈xs := by
      by_contra h
      have : x ∈ fresh := List.mem_filter.mpr ⟨hx,decide_eq_true h⟩
      simp [done] at this
    let S : Subgroup G :=
      { carrier := {g | g∈xs}
        one_mem' := one
        inv_mem' := fun hx=>closed _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hx,rfl⟩))
        mul_mem' := fun hx hy=>closed _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩)) }
    have sub : Subgroup.closure {g | g∈gens} ≤ S := (Subgroup.closure_le _).mpr includes
    exact ⟨xs,fun x=>⟨sound x,fun h=>sub h⟩⟩
  else
    let y := fresh.head done
    have hy := List.mem_filter.mp (List.head_mem (l := fresh) done)
    have new : y∉xs := of_decide_eq_true hy.2
    have legal : y∈Subgroup.closure {g | g∈gens} := by
      rcases List.mem_append.mp hy.1 with inv|mul
      · obtain ⟨a,ha,eq⟩ := List.mem_map.mp inv
        change fresh.head done ∈ _
        rw [←eq]
        exact Subgroup.inv_mem _ (sound a ha)
      · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp mul
        obtain ⟨b,hb,eq⟩ := List.mem_map.mp hm
        change fresh.head done ∈ _
        rw [←eq]
        exact Subgroup.mul_mem _ (sound a ha) (sound b hb)
    exact enumerateClosureAux gens (y::xs) (List.nodup_cons.mpr ⟨new,hn⟩)
      (.tail _ one) (fun _ h=>.tail _ (includes h)) (fun x hx=>by
        rcases List.mem_cons.mp hx with rfl|h
        · exact legal
        · exact sound _ h)
termination_by Fintype.card G - xs.length
decreasing_by
  have l := (List.nodup_cons.mpr ⟨new,hn⟩).length_le_card
  simp only [List.length_cons] at l ⊢
  omega

def enumerateClosure {G : Type*} [Group G] [DecidableEq G] [Fintype G] (gens : List G) :
    {ys : List G // ∀ x, x∈ys ↔ x∈Subgroup.closure {g | g∈gens}} :=
  enumerateClosureAux gens ((1::gens).dedup) (List.nodup_dedup _) (by simp)
    (fun _ h => List.mem_dedup.mpr (.tail _ h)) (fun _ hx=>by
      rcases List.mem_cons.mp (List.mem_dedup.mp hx) with rfl|h
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure h)

@[instance_reducible] def enumGenerated {G : Type*} [Group G] [DecidableEq G] [Fintype G] (gens : List G)
    (S : Subgroup G) (eq : Subgroup.closure {g | g∈gens} = S) : FinEnum S :=
  let ys := enumerateClosure gens
  let l := ys.val.attach.map fun g => (⟨g.val,eq ▸ (ys.property g.val).mp g.property⟩ : S)
  FinEnum.ofList l (by
    intro x; apply List.mem_map.mpr
    have hx := (ys.property x.val).mpr (eq ▸ x.property)
    exact ⟨⟨x.val,hx⟩,List.mem_attach ..,Subtype.ext rfl⟩)

end BallierStein.Growth
