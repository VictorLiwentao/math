module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Ultralimits and reflexivity

All filters in the stability argument are arbitrary ultrafilters on the
naturals. Reflexivity is surjectivity of the canonical map to the bidual.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UF := Ultrafilter ℕ

def ul (U : UF) (f : ℕ → ℝ) : ℝ := limUnder U.toFilter f

def Bnd {X : Type*} [Norm X] (x : ℕ → X) : Prop := ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R

lemma bnd_const {X : Type*} [Norm X] (x : X) : Bnd (fun _ => x) :=
  ⟨‖x‖, fun _ => le_rfl⟩

omit [NormedSpace ℝ E] in
lemma Bnd.sub {x y : ℕ → E} (hx : Bnd x) (hy : Bnd y) : Bnd (fun i => x i - y i) := by
  obtain ⟨A, ha⟩ := hx
  obtain ⟨B, hb⟩ := hy
  exact ⟨A+B, fun i => (norm_sub_le _ _).trans (add_le_add (ha i) (hb i))⟩

omit [NormedSpace ℝ E] in
lemma Bnd.norm {x : ℕ → E} (hx : Bnd x) : Bnd (fun i => ‖x i‖) := by
  obtain ⟨A, ha⟩ := hx
  exact ⟨A, by simpa using ha⟩

lemma bnd_between {f : ℕ → ℝ} {M : ℝ} (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ M) :
    Bnd f :=
  ⟨M, fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (h i)]; exact h' i⟩

lemma ulim (U : UF) {f : ℕ → ℝ} (hf : Bnd f) :
    Tendsto f U.toFilter (𝓝 (ul U f)) := by
  obtain ⟨R, hR⟩ := hf
  have h : Set.Icc (-R) R ∈ U.map f := by
    apply Ultrafilter.mem_coe.mp
    rw [Ultrafilter.coe_map, mem_map]
    exact Eventually.of_forall fun i => abs_le.mp (by simpa using hR i : |f i| ≤ R)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma ul_eq {U : UF} {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f U.toFilter (𝓝 a)) :
    ul U f = a := h.limUnder_eq

@[simp] lemma ul_const (U : UF) (c : ℝ) : ul U (fun _ => c) = c :=
  ul_eq tendsto_const_nhds

lemma ul_mono (U : UF) {f g : ℕ → ℝ} (hf : Bnd f) (hg : Bnd g)
    (h : ∀ i, f i ≤ g i) : ul U f ≤ ul U g :=
  le_of_tendsto_of_tendsto' (ulim U hf) (ulim U hg) h

lemma ul_mem (U : UF) {f : ℕ → ℝ} {m M : ℝ} (h : ∀ i, m ≤ f i) (h' : ∀ i, f i ≤ M) :
    m ≤ ul U f ∧ ul U f ≤ M := by
  have hb : Bnd f := by
    refine ⟨max (-m) M, fun i => ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-m) M, h i], (h' i).trans (le_max_right _ _)⟩
  exact ⟨ge_of_tendsto (ulim U hb) (.of_forall h), le_of_tendsto (ulim U hb) (.of_forall h')⟩

lemma finite_choice {α : Type*} (U : UF) {s : Set α} (hs : s.Finite) (P : α → ℕ → Prop)
    (hp : ∀ i, ∃ a ∈ s, P a i) : ∃ a ∈ s, ∀ᶠ i in U.toFilter, P a i := by
  by_contra! h
  have he : ∀ᶠ i in U.toFilter, ∀ a ∈ s, ¬ P a i := by
    rw [eventually_all_finite hs]
    intro a ha
    exact h a ha
  obtain ⟨i, hi⟩ := he.exists
  obtain ⟨a, ha, hp'⟩ := hp i
  exact hi a ha hp'

/-- Real dual, with the operator norm. -/
abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := StrongDual ℝ X

def Reflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (inclusionInDoubleDual ℝ X)

def WeakLim (U : UF) (x : ℕ → E) (a : E) : Prop :=
  ∀ h : Dual E, Tendsto (fun i => h (x i)) U.toFilter (𝓝 (h a))

def WeakStarLim (U : UF) (f : ℕ → Dual E) (g : Dual E) : Prop :=
  ∀ x : E, Tendsto (fun i => f i x) U.toFilter (𝓝 (g x))

lemma normer (x : E) : ∃ f : Dual E, ‖f‖ ≤ 1 ∧ f x = ‖x‖ :=
  exists_dual_vector'' ℝ x

lemma unit_bound {f : Dual E} (hf : ‖f‖ ≤ 1) (x : E) : |f x| ≤ ‖x‖ := by
  simpa using f.le_of_opNorm_le hf x

lemma dual_limit (U : UF) {f : ℕ → Dual E} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M) :
    ∃ g : Dual E, ‖g‖ ≤ M ∧ WeakStarLim U f g := by
  have ht : ∀ x, Tendsto (fun i => f i x) U.toFilter (𝓝 (ul U (fun i => f i x))) :=
    fun x => ulim U ⟨M * ‖x‖, fun i => (f i).le_of_opNorm_le (h i) x⟩
  let L : E →ₗ[ℝ] ℝ := {
    toFun := fun x => ul U (fun i => f i x)
    map_add' := by
      intro x y
      exact ul_eq (by simpa only [map_add] using (ht x).add (ht y))
    map_smul' := by
      intro r x
      exact ul_eq (by simpa only [map_smul, RingHom.id_apply] using (ht x).const_smul r) }
  have hL : ∀ x, ‖L x‖ ≤ M * ‖x‖ := fun x =>
    le_of_tendsto (ht x).norm (.of_forall fun i => (f i).le_of_opNorm_le (h i) x)
  exact ⟨L.mkContinuous M hL, L.mkContinuous_norm_le ((norm_nonneg _).trans (h 0)) hL, ht⟩

lemma Reflexive.weak_limit (r : Reflexive E) (U : UF) {x : ℕ → E} (hx : Bnd x) :
    ∃ a, WeakLim U x a := by
  obtain ⟨R, hR⟩ := hx
  obtain ⟨g, _, hg⟩ := dual_limit U (f := fun i => inclusionInDoubleDual ℝ E (x i))
    (fun i => (double_dual_bound _ _ _).trans (hR i))
  obtain ⟨a, rfl⟩ := r g
  exact ⟨a, hg⟩

lemma WeakLim.sub_const {U : UF} {x : ℕ → E} {a : E} (h : WeakLim U x a) (b : E) :
    WeakLim U (fun i => x i - b) (a-b) := by
  intro f
  simp only [map_sub]
  exact (h f).sub_const _

lemma WeakLim.norm_le {U : UF} {x : ℕ → E} {a : E} (h : WeakLim U x a) (hx : Bnd x) :
    ‖a‖ ≤ ul U (fun i => ‖x i‖) := by
  obtain ⟨f, hf, he⟩ := normer a
  rw [← he]
  exact le_of_tendsto_of_tendsto' (h f) (ulim U hx.norm) fun i =>
    (le_abs_self _).trans (unit_bound hf _)

/-- A countable norming family has norm-dense linear span by reflexivity. -/
lemma Reflexive.separable [SeparableSpace E] (r : Reflexive E) : SeparableSpace (Dual E) := by
  let z := denseSeq E
  choose f hf he using fun i => normer (z i)
  let S := Submodule.span ℝ (Set.range f)
  apply isSeparable_univ_iff.mp
  refine (show IsSeparable (closure (S : Set (Dual E))) from
    (Set.countable_range f).isSeparable.span.closure).mono ?_
  intro g _
  by_contra hn
  obtain ⟨G, c, hS, hG⟩ := geometric_hahn_banach_closed_point S.convex.closure
    isClosed_closure hn
  obtain ⟨x, rfl⟩ := r G
  simp only [dual_def] at hS hG
  have hc : 0 < c := by simpa using hS 0 (subset_closure S.zero_mem)
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hG
    linarith
  obtain ⟨i, hi⟩ := (denseRange_denseSeq E).exists_dist_lt x
    (show 0 < ‖x‖ / 3 from by exact div_pos (norm_pos_iff.mpr hx) (by norm_num))
  rw [dist_eq_norm] at hi
  change ‖x - z i‖ < _ at hi
  have hfx : 0 < f i x := by
    have ha := (abs_le.mp (unit_bound (hf i) (x - z i))).1
    rw [map_sub, he] at ha
    linarith [norm_le_norm_add_norm_sub (z i) x, norm_sub_rev (z i) x, norm_pos_iff.mpr hx]
  have hfi : f i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have ht := hS ((c / f i x) • f i) (subset_closure (S.smul_mem _ hfi))
  change c / f i x * f i x < c at ht
  rw [div_mul_cancel₀ c hfx.ne'] at ht
  exact lt_irrefl _ ht

end Kalton
