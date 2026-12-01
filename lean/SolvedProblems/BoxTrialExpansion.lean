module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BoxTrial
open Finset Filter

abbrev Axis := Fin 5

def multiplicity {j : ℕ} (w : Fin j→Axis) (k : Axis) := (univ.filter (fun r=>w r=k)).card

/-- The ordered derivative word contributes on a stratum only if every differentiating
coordinate belongs to its exterior axes. -/
def coefficient (a : ℕ→ℝ) (l : Axis→ℝ) (s : Finset Axis) :=
  ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,
    if ∀ r,w r∈s then (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0

def expansion (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) :=
  ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,
    ∏ k, ((if multiplicity w k=0 then t*l k else 0)+2*a (multiplicity w k))

theorem word_expansion (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) {j : ℕ} (w : Fin j→Axis) :
    (∏ k,((if multiplicity w k=0 then t*l k else 0)+2*a (multiplicity w k)))=
    ∑ s : Finset Axis, t^(5-s.card) * (if ∀ r,w r∈s then
      (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0) := by
  classical
  simp_rw [add_comm (ite _ _ _),Fintype.prod_add]
  apply sum_congr rfl
  intro s _
  have countZero (k : Axis) : multiplicity w k=0 ↔ ∀ r,w r≠k := by simp [multiplicity]
  by_cases hw : ∀ r,w r∈s
  · rw [if_pos hw]
    have eq : (∏ k∈sᶜ, if multiplicity w k=0 then t*l k else 0)=∏ k∈sᶜ,t*l k := by
      apply prod_congr rfl;intro k hk
      rw [if_pos ((countZero k).mpr (fun r e=>mem_compl.mp hk (e ▸ hw r)))]
    rw [eq,prod_mul_distrib (f:=fun _=>t) (g:=l),prod_const,card_compl]
    simp [Fintype.card_fin];ring
  · rw [if_neg hw,mul_zero]
    obtain ⟨r,hr⟩:=not_forall.mp hw
    rw [prod_eq_zero (mem_compl.mpr hr) (if_neg (fun h=>((countZero _).mp h r) rfl)),mul_zero]

theorem expansion_eq (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) :
    expansion a l t=∑ s : Finset Axis,t^(5-s.card)*coefficient a l s := by
  classical
  unfold expansion coefficient
  simp_rw [word_expansion,Finset.mul_sum]
  calc
    _ = ∑ j ∈ range 4, ∑ s : Finset Axis, ∑ w : Fin j→Axis,
        ((3:ℕ).choose j:ℝ)*(t^(5-s.card)*(if ∀r,w r∈s then
          (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0)) := by
        apply sum_congr rfl;intro j _;rw [sum_comm]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro s _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro w _
      ring

theorem coefficient_empty (a : ℕ→ℝ) (l : Axis→ℝ) : coefficient a l ∅=∏k,l k := by
  classical
  simp [coefficient,sum_range_succ]

theorem coefficient_singleton (a : ℕ→ℝ) (l : Axis→ℝ) (k : Axis) :
    coefficient a l {k} = 2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j)*(∏ m∈({k}:Finset Axis)ᶜ,l m) := by
  classical
  have eq (j : ℕ) : (∑ w : Fin j→Axis, if ∀r,w r∈({k}:Finset Axis) then
      (∏ m∈({k}:Finset Axis),2*a (multiplicity w m))*(∏m∈({k}:Finset Axis)ᶜ,l m) else 0)=
      2*a j * (∏m∈({k}:Finset Axis)ᶜ,l m) := by
    let w0 : Fin j→Axis := fun _=>k
    rw [sum_eq_single w0]
    · simp [w0,multiplicity]
    · intro w _ ne
      apply if_neg
      intro h;exact ne (funext (fun r=>mem_singleton.mp (h r)))
    · simp
  unfold coefficient;simp_rw [eq]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl;intro j _;ring

/-- The contribution of all strata with at least two exterior coordinates is bounded by a
constant times t³ for every t ≥ 1. -/
theorem edges_bounded (a : ℕ→ℝ) (l : Axis→ℝ) {t : ℝ} (ht : 1≤t) :
    |∑ s∈(univ : Finset (Finset Axis)).filter (fun s=>2≤s.card),t^(5-s.card)*coefficient a l s| ≤
      (∑s : Finset Axis, |coefficient a l s|)*t^3 := by
  classical
  let big:Finset (Finset Axis):=univ.filter (fun s=>2≤s.card)
  calc
    _ ≤ ∑s∈big, |t^(5-s.card)*coefficient a l s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑s∈big, |coefficient a l s| *t^3 := by
      apply sum_le_sum;intro s hs
      have hc : 2≤s.card := (mem_filter.mp hs).2
      rw [abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _),mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>abs_nonneg _)) (by positivity)
theorem expansion_remainder (a : ℕ→ℝ) (l : Axis→ℝ) {t : ℝ} (ht : 1≤t) :
    |expansion a l t - t^5*(∏ k,l k) -
      t^4*(2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j))*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,l m)| ≤
        (∑ s : Finset Axis, |coefficient a l s|)*t^3 := by
  classical
  let term (s : Finset Axis) := t^(5-s.card)*coefficient a l s
  let edges:Finset (Finset Axis):=univ.filter (fun s=>2≤s.card)
  let faces:Finset (Finset Axis):=(univ : Finset Axis).image (fun k=>{k})
  have ff : Disjoint faces edges := by
    apply disjoint_left.mpr;intro s hs he
    obtain ⟨k,_,rfl⟩:=mem_image.mp hs
    simpa [edges] using he
  have ef : ∅∉faces∪edges := by simp [faces,edges]
  have split : (univ : Finset (Finset Axis))=insert ∅ (faces∪edges) := by
    ext s
    simp only [mem_univ,true_iff,mem_insert,mem_union]
    by_cases zero : s.card=0
    · exact Or.inl (card_eq_zero.mp zero)
    · by_cases one : s.card=1
      · obtain ⟨k,rfl⟩:=card_eq_one.mp one
        exact Or.inr (Or.inl (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have f : (∑ s∈faces,term s) =
      t^4*(2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j))*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,l m) := by
    unfold faces
    rw [sum_image (fun i _ j _ e=>singleton_inj.mp e),mul_sum]
    apply sum_congr rfl;intro k _
    simp [term,coefficient_singleton];ring
  have z : term ∅=t^5*(∏ k,l k) := by simp [term,coefficient_empty]
  have eq : expansion a l t=term ∅+((∑s∈faces,term s)+∑s∈edges,term s) := by
    rw [expansion_eq];change (∑ s : Finset Axis,term s)=_
    rw [split,sum_insert ef,sum_union ff]
  rw [eq,z,f]
  convert edges_bounded a l ht using 2
  ring
end BoxTrial
