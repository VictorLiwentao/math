module
public import SolvedProblems.KazhdanLusztigSeparation

/-! The squarefree evaluation matrix on all masks is invertible at the graph specialization. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

include cs in
theorem sites_support (v : Fin m → S) (hv : ∀ i, v i ∈ Set.range w) (f : Mask m) (i : Fin m) :
    sites (labels w (M := M)) v f i ≠ 0 ↔ f i = true := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      rw [site_zero,path_root cs w (v ∘ Fin.succ) (fun i => hv i.succ) (f ∘ Fin.succ) (v 0) (hv 0)]
      simp [rootValue_ne cs]
    | succ i =>
      rw [site_succ]
      exact ih (v ∘ Fin.succ) (fun j => hv j.succ) (f ∘ Fin.succ) i

def readRow (M : CoxeterMatrix S) (w : Fin n → S) (f a : Mask n) :=
  readAt M w f (atom (a,0))

include cs in
theorem readRow_ne (f a : Mask n) :
    readRow M w f a ≠ 0 ↔ ∀ i, a i = true → f i = true := by
  simp only [readRow,readAt,evaluate_atom,Pi.zero_apply,pow_zero,Finset.prod_const_one,
    mul_one,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]
  apply forall_congr'
  intro i
  by_cases e : a i = true
  · rw [ite_eq_left e]
    simpa only [sample,e,forall_true_left] using sites_support cs w w (fun j => ⟨j,rfl⟩) f i
  simp [e]

theorem mask_eq_of_le {f a : Mask n} (h : ∀ i, a i = true → f i = true)
    (hc : occupied f ≤ occupied a) : f = a := by
  have he : (Finset.univ.filter (fun i => a i = true)) =
      Finset.univ.filter (fun i => f i = true) :=
    Finset.eq_of_subset_of_card_le (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩) hc
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa using (Finset.ext_iff.mp he i).symm

include cs in
theorem readRow_independent : LinearIndependent ℂ (readRow M w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let A := Finset.univ.filter (fun a => c a ≠ 0)
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image A occupied
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have e := congrFun hc a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  rw [Finset.sum_eq_single a] at e
  · exact mul_ne_zero (Finset.mem_filter.mp ha).2
      ((readRow_ne cs w a a).mpr fun _ => id) e
  · intro f _ hfa
    by_cases hf : c f = 0
    · exact mul_eq_zero_of_left hf _
    by_contra hh
    have hv := (readRow_ne cs w f a).mp (right_ne_zero_of_mul hh)
    exact hfa (mask_eq_of_le hv (hm f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)))
  simp

include cs in
theorem readRow_span (v : Mask n → ℂ) : ∃ c : Mask n → ℂ, ∀ a, v a =
    ∑ f, c f * readRow M w f a := by
  let b := basisOfLinearIndependentOfCardEqFinrank (readRow_independent cs w)
    (by rw [Module.finrank_pi])
  refine ⟨fun f => b.repr v f,fun a => ?_⟩
  have e := congrFun (b.sum_repr v) a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank] using e.symm

theorem read_translate (f : Mask n) (μ : Letter w → ℕ) (v : Free w) :
    readAt M w f (translate μ v) = readAt M w f v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | single x c =>
    rw [show Finsupp.single x c = c • atom x by simp [atom],map_smul,map_smul,
      map_smul,translate_atom,read_atom,read_atom]
    rfl

variable {w} {T : Module.End ℂ (Free w)}

include cs in
theorem read_expansion (ht : ∀ μ, Commute T (translate μ)) (f : Mask n) :
    ∃ c : Mask n → ℂ, ∀ v, readAt M w f (T v) = ∑ g, c g * readAt M w g v := by
  obtain ⟨c,hc⟩ := readRow_span cs w (fun a => readAt M w f (T (atom (a,0))))
  refine ⟨c,fun v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih jh => simp only [map_add,ih,jh,mul_add,Finset.sum_add_distrib]
  | single x d =>
    have h : T (atom x) = translate x.2 (T (atom (x.1,0))) := by
      have e := LinearMap.congr_fun (ht x.2).eq (atom (x.1,0))
      simpa [Module.End.mul_apply,translate_atom,shift] using e
    rw [show Finsupp.single x d = d • atom x by simp [atom],map_smul,map_smul,h,
      read_translate,hc,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul,smul_eq_mul,readRow,read_atom,read_atom]
    exact mul_left_comm _ _ _

end KLMasks.Moves
