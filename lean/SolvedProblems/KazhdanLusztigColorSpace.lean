module
public import SolvedProblems.KazhdanLusztigGeneric

/-! The bottom-killing space of the first graph is closed under composition.
For a summand projection the scalar corner condition implies vanishing on
the top summand for every element of this space. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule Projection
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}
    [LinearOrder (Slot w)] (g : Choice M w)

def colorMap : (Color w g → ℂ) →ₗ[ℂ] Module.End ℂ (Free w) where
  toFun x := operator (slotMap g x)
  map_add' x y := by
    simp only [operator,slotMap,Pi.add_apply,add_smul,Finset.sum_add_distrib,
      Function.comp_apply]
  map_smul' k x := by
    simp only [operator,slotMap,Pi.smul_apply,smul_eq_mul,mul_smul,←Finset.smul_sum,
      Function.comp_apply,RingHom.id_apply]

def Preserves (M : CoxeterMatrix S) (T : Module.End ℂ (Free w)) : Prop :=
  (∀ d, ∀ u ∈ grade w d, T u ∈ grade w d) ∧
  (∀ μ, Commute T (translate μ)) ∧ ∀ s : Letter w, Commute T (letter M s)

theorem mem_colors (T : Module.End ℂ (Free w)) :
    T ∈ (colorMap g).range ↔ Preserves M T ∧ T (atom (unitState w)) = 0 := by
  change (∃ x, operator (slotMap g x) = T) ↔ _
  rw [colored_range]
  exact ⟨fun h => ⟨⟨h.1.graded,h.1.linear,h.2⟩,h.1.bottom⟩,
    fun h => ⟨⟨h.1.1,h.1.2.1,h.2⟩,h.1.2.2⟩⟩

theorem colors_closed {T U : Module.End ℂ (Free w)} (ht : T ∈ (colorMap g).range)
    (hu : U ∈ (colorMap g).range) : T*U ∈ (colorMap g).range := by
  obtain ⟨⟨at',bt,ct⟩,_⟩ := (mem_colors g _).mp ht
  obtain ⟨⟨au,bu,cu⟩,hu'⟩ := (mem_colors g _).mp hu
  exact (mem_colors g _).mpr ⟨⟨fun d _ h => at' d _ (au d _ h),
    fun μ => (bt μ).mul_left (bu μ),fun s => (ct s).mul_left (cu s)⟩,
    by rw [Module.End.mul_apply,hu',map_zero]⟩

/-- Degree-zero endomorphisms of the complementary summand are scalar.
These are written as endomorphisms of the full space by extending by
zero on the image of p. -/
def ScalarTop (M : CoxeterMatrix S) (p : Module.End ℂ (Free w)) : Prop :=
  ∀ T : Module.End ℂ (Free w), Preserves M T → p*T = 0 → T*p = 0 →
    ∃ c : ℂ, T = c • (1-p)

theorem top_vanishes {p : Module.End ℂ (Free w)} (s : Summand (colorMap g) p)
    (hs : ScalarTop M p) : TopVanishes (colorMap g) p := by
  intro k hk
  obtain ⟨he,hp,hq⟩ := s.sandwich hk
  obtain ⟨hm,ht⟩ := (mem_colors g _).mp he
  obtain ⟨c,hc⟩ := hs _ hm hp hq
  have hn : atom (unitState w) ≠ 0 := by simp [atom]
  rw [hc,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
    ((mem_colors g _).mp s.mem).2,sub_zero] at ht
  have hc' := (smul_eq_zero.mp ht).resolve_right hn
  exact hc.trans (by rw [hc',zero_smul])

end KLMasks.Moves
