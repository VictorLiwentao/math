import DMM.ObstructionComponents

/-! Finite incidence with a sequence of paired curves. A proper
closed subset of an irreducible component cannot dominate the base.
Only its ordinary topological and set-theoretic consequences are used. -/
namespace DMM
noncomputable section
open Set Function

variable {T : Type*} [AddCommGroup T]

def Dominates (V : Set (T × T)) : Prop := ∀ x, ∃ y, (x,y) ∈ V

def pairedPart (V : Set (T × T)) (L : Set T) : Set T :=
  {x | x ∈ L ∧ ∃ y ∈ L, (x,y) ∈ V}

def PairedLine (V : Set (T × T)) (L : Set T) : Prop :=
  ∀ x ∈ L, ∃ y ∈ L, (x,y) ∈ V

variable [TopologicalSpace T] {A : T →+ T} {F : Set (Set (T × T))}
    {L : ℕ → Set T}

/-- The family F consists of the Zariski closed subsets of the
incidence. The line test is the finite-or-everywhere dichotomy on
an irreducible curve. A proper projected closed set misses an open
dense set and contains only finitely many of the distinct lines. -/
structure IncidenceGeometry (F : Set (Set (T × T))) (A : T →+ T) (L : ℕ → Set T)
    : Prop extends ClosedFamily F where
  closed : ∀ V ∈ F, IsClosed V
  push : ∀ V ∈ F, (torus A A) '' V ∈ F
  pull : ∀ U ∈ F, ∀ V ∈ F, U ∩ (torus A A) ⁻¹' V ∈ F
  shift : ∀ V ∈ F, ∀ p : T × T, V ∩ (fun z => z+p) ⁻¹' V ∈ F
  lines : ∀ i, (L i).Infinite
  line_test : ∀ V ∈ F, ∀ i, (pairedPart V (L i)).Infinite → PairedLine V (L i)
  few : ∀ V ∈ F, ¬ Dominates V → {i | L i ⊆ Prod.fst '' V}.Finite
  thin : ∀ V ∈ F, ¬ Dominates V → Dense (Prod.fst '' V)ᶜ
  dim : ∀ U ∈ F, ∀ V ∈ F, Indivisible F V → U ⊂ V → ¬ Dominates U
  swap : ∀ V ∈ F, Dominates V → ∀ y, ∃ x, (x,y) ∈ V

lemma dominant_overlap (D : IncidenceGeometry F A L)
    {V : Set (T × T)} (hv : V ∈ F) (irr : Indivisible F V)
    (p : T × T) (hn : p ∉ periods V) : Dense (overlap V p)ᶜ := by
  apply D.thin _ (D.shift _ hv p)
  intro h
  have incl (q : T × T) (d : Dominates (V ∩ (fun z => z + q) ⁻¹' V)) :
      ∀ z ∈ V, z + q ∈ V := by
    have sub : V ⊆ V ∩ (fun z => z + q) ⁻¹' V := by
      by_contra e
      exact D.dim _ (D.shift _ hv q) _ hv irr ⟨inter_subset_left,e⟩ d
    exact fun _ hz => (sub hz).2
  apply hn
  intro z
  refine ⟨incl p h z,fun hz => ?_⟩
  have dn : Dominates (V ∩ (fun z => z + -p) ⁻¹' V) := by
    intro x
    obtain ⟨y,hy,he⟩ := h (x - p.1)
    refine ⟨y+p.2,?_⟩
    have eq : (x-p.1,y) + p = (x,y+p.2) := Prod.ext (sub_add_cancel _ _) rfl
    rw [← eq]
    exact ⟨he,by change (x-p.1,y) + p + -p ∈ V; simpa using hy⟩
  simpa using incl (-p) dn _ hz

lemma one_paired_line (D : IncidenceGeometry F A L)
    {C : Set (Set (T × T))} (hc : C.Finite) (cf : C ⊆ F)
    (i : ℕ) (hit : PairedLine (⋃₀ C) (L i)) :
    ∃ c ∈ C, PairedLine c (L i) := by
  by_contra! bad
  apply D.lines i
  have small (c : Set (T × T)) (h : c ∈ C) : (pairedPart c (L i)).Finite := by
    by_contra e
    exact bad c h (D.line_test _ (cf h) i e)
  apply (hc.biUnion small).subset
  intro x hx
  obtain ⟨y,hy,he⟩ := hit x hx
  obtain ⟨c,hc,hm⟩ := mem_sUnion.mp he
  exact mem_iUnion₂.mpr ⟨c,hc,hx,y,hy,hm⟩

omit [TopologicalSpace T] in
lemma paired_line_iterate {V : Set (T × T)} (step : ∀ i, A '' L i = L (i+1))
    {i : ℕ} (hit : PairedLine V (L i)) (n : ℕ) :
    PairedLine ((Set.image (torus A A))^[n] V) (L (i+n)) := by
  induction n with
  | zero => exact hit
  | succ n ih =>
    rw [iterate_succ_apply',← Nat.add_assoc,← step]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,h⟩ := ih x hx
    exact ⟨A y,mem_image_of_mem _ hy,mem_image_of_mem _ h⟩

end
end DMM
