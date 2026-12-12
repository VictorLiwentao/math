module
public import SolvedProblems.WitsenhausenDecisions

/-! Executable selection, stopping and correctness on compact intervals. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set MeasureTheory Filter
attribute [local irreducible] retained candidate

variable {B : ℕ} {lam σ : ℝ} (box : ParameterBox lam σ B) (r : Inputs lam σ B)

theorem accurateQ :
    Accurate lam σ B (32*(B:ℝ)^4) (listsQ box r) (fun n i => (candidate B n i).read) := by
  rw [listsQ_eq]
  exact (catalogueQ box).accurate box (scores_accurate box r (catalogueQ box))

theorem coveredQ {f g b : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ)
    (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) :
    Covered lam σ B (listsQ box r) (fun n i => (candidate B n i).read) b := by
  rw [listsQ_eq]
  exact (catalogueQ box).covers box hf hg opt hu

theorem one_coverQ : ∃ b, Covered lam σ B (listsQ box r)
    (fun n i => (candidate B n i).read) b := by
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal box.lam_pos box.sigma
  obtain ⟨b,_,_,_,hu⟩ := optimal_representation box.lam_pos box.sigma hf.measurable hg ho
  exact ⟨b,coveredQ box r hf.measurable hg ho hu⟩

theorem selectedQ_converges :
    ∃ b, Converges lam σ B (fun n => (selectedQ B (listsQ box r) n).read) b := by
  obtain ⟨b,hb⟩ := one_coverQ box r
  have h := accurateQ box r
  simp only [selectedQ_eq B (listsQ box r) (h.alive hb)]
  exact h.selected hb

/-- The first search uses only the box and the requested window and error. -/
def fitsQ (B : ℕ) (K ε : ℚ) (j : ℕ) : Bool :=
  decide (K ≤ (rNat B j:ℚ) ∧ 4*tauQ B j^48 + 2*tauQ B j^48 < ε)

theorem fitsQ_iff (B : ℕ) (K ε : ℚ) (j : ℕ) :
    fitsQ B K ε j = true ↔ (K:ℝ) ≤ radius B j ∧ 4*tau B j^48 + 2*tau B j^48 < (ε:ℝ) := by
  rw [fitsQ,decide_eq_true_eq,←rNat_eq,tau]
  norm_cast

variable (K ε : ℚ) (hε : 0 < ε)
include box hε in
theorem fitsQ_exists : ∃ j, fitsQ B K ε j = true := by
  have hp : 0 < B := by exact_mod_cast box.pos
  obtain ⟨j,hj,he⟩ := (((radius_top hp).eventually (eventually_ge_atTop (K:ℝ))).and
    ((tau_pow_zero B 48 (by decide)).eventually (gt_mem_nhds
      (show 0 < (ε:ℝ)/6 by positivity)))).exists
  exact ⟨j,(fitsQ_iff _ _ _ _).mpr ⟨hj,by linarith⟩⟩

def windowLevel (box : ParameterBox lam σ B) (K ε : ℚ) (hε : 0 < ε) :=
  Nat.find (fitsQ_exists box K ε hε)

/-- At depth m, retain only level-j entries of paths that reach m. -/
def passes (B : ℕ) (L : Lists) (j m : ℕ) : Bool :=
  decide (j ≤ m ∧ ((L.tree B).survivors j m).Nonempty) &&
    diameterQ B L j m (4*tauQ B j^48)

theorem passes_iff (B : ℕ) (L : Lists) (j m : ℕ) :
    passes B L j m = true ↔
      (j ≤ m ∧ ((L.tree B).survivors j m).Nonempty) ∧
      Diameter L (fun n i => (candidate B n i).read) B j m (4*tau B j^48) := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,diameterQ_iff,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat,tau]

variable (hu : UniqueEncoder lam σ)
include hu in
theorem passes_exists (j : ℕ) : ∃ m, passes B (listsQ box r) j m = true := by
  obtain ⟨b,hb⟩ := one_coverQ box r
  have h := accurateQ box r
  obtain ⟨m,hj,hm⟩ := ((eventually_ge_atTop j).and
    (h.eventual_diameter box.lam_pos box.sigma hu j)).exists
  exact ⟨m,(passes_iff _ _ _ _).mpr ⟨⟨hj,(h.alive hb m).image _⟩,hm⟩⟩

def chooseSurvivor (B : ℕ) (L : Lists) (j m : ℕ) : Pieces :=
  let S := (L.tree B).survivors j m
  if h : S.Nonempty then candidate B j (S.min' h) else .leaf []

/-- Soundness of the finite test holds even without uniqueness. -/
theorem passes_sound {j m : ℕ} (hj : fitsQ B K ε j = true)
    (hm : passes B (listsQ box r) j m = true)
    {f g b : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (ho : cost lam σ f g = value lam σ)
    (hb : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) :
    ∀ t ∈ Icc (-(K:ℝ)) K, dist ((chooseSurvivor B (listsQ box r) j m).read t) (b t) < ε := by
  obtain ⟨hk,he⟩ := (fitsQ_iff _ _ _ _).mp hj
  obtain ⟨⟨hjm,hs⟩,hd⟩ := (passes_iff _ _ _ _).mp hm
  intro t ht
  simp only [chooseSurvivor,dite_eq_left hs]
  exact ((accurateQ box r).test_sound hjm hd (Finset.min'_mem _ hs)
    (coveredQ box r hf hg ho hb) ⟨(neg_le_neg hk).trans ht.1,ht.2.trans hk⟩).trans_lt he

/-- Both Nat.find searches execute with rational comparisons. The proof of
uniqueness is used only to justify termination of the depth search. -/
def stopQ (box : ParameterBox lam σ B) (r : Inputs lam σ B) (hu : UniqueEncoder lam σ)
    (K ε : ℚ) (hε : 0 < ε) : Pieces :=
  let j := windowLevel box K ε hε
  chooseSurvivor B (listsQ box r) j (Nat.find (passes_exists box r hu j))

theorem stopQ_correct {f g b : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ho : cost lam σ f g = value lam σ)
    (hb : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) :
    ∀ t ∈ Icc (-(K:ℝ)) K, dist ((stopQ box r hu K ε hε).read t) (b t) < ε := by
  exact passes_sound box r K ε (Nat.find_spec (fitsQ_exists box K ε hε))
    (Nat.find_spec (passes_exists box r hu (windowLevel box K ε hε))) hf hg ho hb

end Witsenhausen.Score.Exact
