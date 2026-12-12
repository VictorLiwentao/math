module
public import SolvedProblems.KazhdanLusztigLocalization

/-! The filtration by down columns is the degree filtration of the evaluated restriction space. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule
theorem occupied_succ (a : Mask (n+1)) :
    occupied a = occupied (a ∘ Fin.succ) + (a 0).toNat := by
  simp only [occupied,Finset.card_filter,Fin.sum_univ_succ,Function.comp_apply]
  cases e : a 0 <;> simp [add_comm]

theorem descents_card (a : Mask n) :
    occupied (descents cs w a) = degree cs w a := by
  induction n with
  | zero => simp [occupied,degree]
  | succ n ih =>
    rw [occupied_succ,degree,descents,Fin.cons_zero]
    simp only [Function.comp_def,Fin.cons_succ]
    exact congrArg (· + _) (ih _ _)

theorem atom_homogeneous (a f : Mask n) :
    (monomial cs (rootPolynomial cs id) w a f).IsHomogeneous (occupied a) := by
  induction n with
  | zero =>
    have he : occupied a = 0 := by simp [occupied]
    rw [he]
    exact MvPolynomial.isHomogeneous_one S ℝ
  | succ n ih =>
    rw [monomial,occupied_succ]
    apply (ih _ _ _).mul
    cases hd : a 0
    · exact MvPolynomial.isHomogeneous_one S ℝ
    cases e : f 0
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    exact rootPolynomial_homogeneous cs id _ _

theorem atom_eval (v : Fin m → S) (hv : ∀ i, v i ∈ Set.range w) (a f : Mask m) :
    (MvPolynomial.eval (fun _ => (1:ℝ)) (monomial cs (rootPolynomial cs id) v a f) : ℂ) =
      ∏ i, if a i then sites (labels w (M := M)) v f i else 1 := by
  induction m with
  | zero => simp [monomial]
  | succ m ih =>
    rw [monomial,map_mul,Complex.ofReal_mul,Fin.prod_univ_succ,site_zero,
      path_root cs w (v ∘ Fin.succ) (fun i => hv i.succ) _ _ (hv 0),
      ih (v ∘ Fin.succ) (fun i => hv i.succ)]
    cases e : a 0 <;> cases h : f 0 <;> simp [site_succ,eval_root,mul_comm]

variable (u : W)

def columnAt (a : Fiber cs w u) :=
  restrictAt cs w u (downAtom cs w a.val)

def filtration (d : ℕ) :=
  span ℂ (columnAt cs w u '' {a | degree cs w a < d})

theorem lower_cast {d : ℕ} {v : Fiber cs w u → ℝ} (h : v ∈ Stalk.lower cs id w u d) :
    (fun f => (v f:ℂ)) ∈ filtration cs w u d := by
  unfold Stalk.lower at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,rfl⟩ := hv
    apply subset_span
    refine ⟨a,ha,?_⟩
    funext f
    rw [Stalk.specialized,Module.Basis.mk_apply]
    exact down_specialization cs w id a f
  | zero => simp only [Pi.zero_apply,Complex.ofReal_zero]; exact (filtration cs w u d).zero_mem
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,Complex.ofReal_add]
    exact (filtration cs w u d).add_mem hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    exact (filtration cs w u d).smul_mem (c:ℂ) hx

theorem atom_filtered (x : State w) {d : ℕ} (hd : deg x < d) :
    restrictAt cs w u (atom x) ∈ filtration cs w u d := by
  let P := monomial cs (rootPolynomial cs id) w x.1
  let F : Stalk.stalk cs id w u :=
    ⟨Stalk.restriction cs w u P,P,subset_span (Set.mem_range_self _),rfl⟩
  have hm := Stalk.filtered cs id w u Function.injective_id F (occupied x.1)
    (fun f => atom_homogeneous cs w x.1 f)
  have he : restrictAt cs w u (atom x) =
      fun f => (Stalk.atOnes cs id w u F f : ℂ) := by
    funext f
    change readAt M w f.val (atom x) = (MvPolynomial.eval (fun _ => (1:ℝ)) (P f.val) : ℂ)
    simp [readAt,evaluate_atom,P,atom_eval cs w w (fun i => ⟨i,rfl⟩),sample]
  rw [he]
  apply lower_cast
  refine (span_mono (Set.image_mono ?_)) hm
  intro a ha
  change degree cs w a < occupied x.1 + 1 at ha
  change degree cs w a < d
  unfold deg at hd
  omega

theorem grade_filtered {k d : ℕ} (hkd : k < d) {v : Free w} (h : v ∈ grade w k) :
    restrictAt cs w u v ∈ filtration cs w u d := by
  have he : v = ∑ x ∈ v.support, v x • atom x := by
    simp [atom]
    exact (Finsupp.sum_single v).symm
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro x hx
  have e : deg x = k := by_contra fun he => (Finsupp.mem_support_iff.mp hx) (h x he)
  rw [map_smul]
  exact (filtration cs w u d).smul_mem _ (atom_filtered cs w u x (by omega))

theorem down_grade (a : Mask n) : downAtom cs w a ∈ grade w (degree cs w a) := by
  simpa [downAtom,deg,descents_card] using atom_grade (w := w) (descents cs w a,0)

end KLMasks.Moves
