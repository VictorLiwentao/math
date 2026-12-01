module

public import SolvedProblems.AffineCompactCharge

@[expose] public section
namespace AffineCompact
variable {A : Type u} [DecidableEq A] {P : A → A → Prop} {S T U : Finset A}

namespace Word

/-- The induced order on any smaller support, obtained by retaining its letters. -/
def restrict (w : Word P S) (h : T ⊆ S) : Word P T where
  letters := w.letters.filter (fun x => decide (x ∈ T))
  nodup := w.nodup.filter _
  support x := ⟨fun hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    fun hx => List.mem_filter.mpr ⟨(w.support x).mpr (h hx), decide_eq_true hx⟩⟩
  respects := w.respects.sublist (List.filter_sublist ..)

@[simp] theorem restrict_self (w : Word P S) : w.restrict (Finset.Subset.refl S) = w := by
  apply Word.ext
  exact List.filter_eq_self.mpr (fun x h => decide_eq_true ((w.support x).mp h))

theorem restrict_restrict (w : Word P S) (h : T ⊆ S) (g : U ⊆ T) :
    (w.restrict h).restrict g = w.restrict (g.trans h) := by
  apply Word.ext
  simp only [restrict, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : x ∈ U <;> simp [hx, fun h' : x ∈ U => g h']

theorem drop_restrict (w : Word P S) (a : A) : w.drop a = w.restrict (Finset.erase_subset a S) := by
  apply Word.ext
  apply List.filter_congr
  intro x hx
  have hs := (w.support x).mp hx
  by_cases ne : x = a <;> simp [ne,hs]

end Word

/-- The integer weights are natural under every finite ordered-poset
isomorphism and project to the prescribed vector under every induced restriction. -/
theorem coherent_integral_weights {A : Type u} [LinearOrder A] (P : A → A → Prop)
    (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a) :
    ∃ c : (S : Finset A) → Word P S → ℤ,
      (∀ S, ∑ w, c S w = 1) ∧
      (∀ {S T : Finset A} (h : T ⊆ S) w, marginal (fun z => z.restrict h) (c S) w = c T w) ∧
      ∀ {S T : Finset A} (e : Relabel P S T) w, c T (e.move w) = c S w := by
  classical
  obtain ⟨c, mass, drop, iso⟩ := natural_integral_weights P tr ir
  refine ⟨c, mass, ?_, iso⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T h w
    by_cases eq : S = T
    · subst T
      simp [Word.restrict_self, marginal]
    obtain ⟨a,ha,hT⟩ : ∃ a ∈ S, a ∉ T := by
      by_contra! hs
      exact eq (Finset.Subset.antisymm hs h)
    have tail : T ⊆ S.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun e => hT (e ▸ hx),h hx⟩
    have compose : (fun z : Word P S => z.restrict h) =
        (fun z : Word P (S.erase a) => z.restrict tail) ∘ (fun z => z.drop a) := by
      funext z
      exact (Word.drop_restrict z a ▸ Word.restrict_restrict z (Finset.erase_subset a S) tail).symm
    rw [compose, marginal_comp, show marginal (fun z => z.drop a) (c S) = c (S.erase a) from
      funext (drop S ⟨a,ha⟩)]
    exact ih _ (Finset.erase_ssubset ha) tail w

end AffineCompact
