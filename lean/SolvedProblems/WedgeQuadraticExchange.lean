module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace WedgeQuadratic
open Finset

def mix (θ a b : ℝ) := θ*a+(1-θ)*b

/-- Interpolate the shared branches so that their two new total charges are
at least as balanced as the original union and intersection charges. -/
theorem exchange_parameter (A B C D : ℝ) (ha : 0≤A) (hb : 0≤B) :
    ∃ θ∈Set.Icc (0:ℝ) 1, (A+mix θ C D)^2+(B+mix (1-θ) C D)^2 ≤ (A+B+C)^2+D^2 := by
  by_cases lo : D≤A+C
  · refine ⟨1,by norm_num,?_⟩
    simp [mix]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr lo)]
  · have strict : A+C<D := lt_of_not_ge lo
    have dc : 0<D-C := by linarith
    let θ := A/(D-C)
    have hθ : θ∈Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha dc.le,(div_le_one dc).mpr (by linarith)⟩
    refine ⟨θ,hθ,?_⟩
    have product : θ*(D-C)=A := div_mul_cancel₀ A dc.ne'
    have first : A+mix θ C D=D := by unfold mix; nlinarith [product]
    have second : B+mix (1-θ) C D=A+B+C := by unfold mix; nlinarith [product]
    rw [first,second,add_comm]

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
abbrev Weights (X : ι → Type*) := (i : ι) → X i → ℝ
def branchMass {Y : Type*} [Fintype Y] (u : Y→ℝ) := ∑ x,u x
def branchCharge {Y : Type*} [Fintype Y] (k u : Y→ℝ) := ∑ x,k x*u x
def quadratic {Y : Type*} [Fintype Y] (H : Y→Y→ℝ) (u : Y→ℝ) := ∑ x,∑ y,H x y*u x*u y
def reward {Y : Type*} [Fintype Y] (H : Y→Y→ℝ) (u : Y→ℝ) := 2*branchMass u-quadratic H u

theorem charge_mix {Y : Type*} [Fintype Y] (k u v : Y→ℝ) (t : ℝ) :
    branchCharge k (fun x => mix t (u x) (v x))=mix t (branchCharge k u) (branchCharge k v) := by
  unfold branchCharge mix
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

theorem mass_mix {Y : Type*} [Fintype Y] (u v : Y→ℝ) (t : ℝ) :
    branchMass (fun x => mix t (u x) (v x))=mix t (branchMass u) (branchMass v) := by
  unfold branchMass mix
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_add_distrib]

theorem quadratic_identity {Y : Type*} [Fintype Y] (H : Y→Y→ℝ) (u v : Y→ℝ) (t : ℝ) :
    quadratic H (fun x => mix t (u x) (v x)) + quadratic H (fun x => mix (1-t) (u x) (v x)) =
    quadratic H u+quadratic H v - 2*t*(1-t)*quadratic H (fun x => u x-v x) := by
  unfold quadratic mix
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

theorem reward_mix {Y : Type*} [Fintype Y] (H : Y→Y→ℝ) (u v : Y→ℝ) {t : ℝ} (ht : t∈Set.Icc 0 1)
    (psd : ∀ w, 0≤quadratic H w) :
    reward H u+reward H v ≤ reward H (fun x => mix t (u x) (v x)) +
      reward H (fun x => mix (1-t) (u x) (v x)) := by
  have id := quadratic_identity H u v t
  unfold reward
  rw [mass_mix,mass_mix]
  unfold mix at id ⊢
  have sign := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ht.1) (sub_nonneg.mpr ht.2))
    (psd (fun x => u x-v x))
  nlinarith [id]

def score (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) (b : ℝ) (u : Weights X) :=
  2*b + (∑ i∈S,reward (H i) (u i)) - (b+∑ i∈S,branchCharge (k i) (u i))^2

def scoreSet (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) : Set ℝ :=
  {v | ∃ b : ℝ, ∃ u : Weights X, 0≤b ∧ (∀ i x,0≤u i x) ∧ v=score k H S b u}

theorem nonempty_scores (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) :
    (scoreSet k H S).Nonempty := ⟨_,0,fun _ _=>0,le_rfl,fun _ _ => le_rfl,rfl⟩

private theorem shared_sum {C E : Finset ι} (dis : Disjoint E C)
    (u v : ι→ℝ) :
    (∑ i ∈ E∪C, if i∈C then v i else u i) = (∑ i∈E,u i)+(∑ i∈C,v i) := by
  rw [Finset.sum_union dis]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    exact if_neg (Finset.disjoint_left.mp dis hi)
  · apply Finset.sum_congr rfl; intro i hi; exact if_pos hi

/-- The allocation proof compares arbitrary feasible weights, which also covers
suprema without assuming uniqueness or existence of a maximizing witness. -/
theorem allocations (k : Weights X) (H : (i : ι) → X i → X i → ℝ)
    (kn : ∀ i x,0≤k i x) (psd : ∀ i w,0≤quadratic (H i) w)
    (S T : Finset ι) {u0 v0 : ℝ} (hu : u0∈scoreSet k H (S∪T)) (hv : v0∈scoreSet k H (S∩T)) :
    ∃ s∈scoreSet k H S, ∃ t∈scoreSet k H T, u0+v0≤s+t := by
  obtain ⟨b,u,bn,un,rfl⟩ := hu
  obtain ⟨c,v,cn,vn,rfl⟩ := hv
  let A := S \ T
  let B := T \ S
  let C := S ∩ T
  have ac : Disjoint A C := Finset.disjoint_sdiff_inter _ _
  have bc : Disjoint B C := by simpa [B,C,Finset.inter_comm] using Finset.disjoint_sdiff_inter T S
  have ab : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)
  have sx : A∪C=S := Finset.sdiff_union_inter _ _
  have tx : B∪C=T := by simpa [B,C,Finset.inter_comm] using Finset.sdiff_union_inter T S
  have ux : A∪(B∪C)=S∪T := by rw [tx]; exact Finset.sdiff_union_self_eq_union
  have au : Disjoint A (B∪C) := Finset.disjoint_union_right.mpr ⟨ab,ac⟩
  let U := fun i => branchCharge (k i) (u i)
  let V := fun i => branchCharge (k i) (v i)
  have un' : ∀ i,0≤U i := fun i => Finset.sum_nonneg (fun x _ => mul_nonneg (kn i x) (un i x))
  obtain ⟨θ,hθ,exchange⟩ := exchange_parameter (∑ i∈A,U i) (∑ i∈B,U i) (b+∑ i∈C,U i) (c+∑ i∈C,V i)
    (Finset.sum_nonneg (fun i _ => un' i)) (Finset.sum_nonneg (fun i _ => un' i))
  let w (t : ℝ) (i : ι) (x : X i) := if i∈C then mix t (u i x) (v i x) else u i x
  have den {t : ℝ} (p : t∈Set.Icc 0 1) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
      0≤mix t x y := add_nonneg (mul_nonneg p.1 hx) (mul_nonneg (sub_nonneg.mpr p.2) hy)
  have nw {t : ℝ} (p : t∈Set.Icc 0 1) (i) (x) : 0≤w t i x := by
    dsimp [w]; split_ifs; exact den p (un i x) (vn i x); exact un i x
  have hθ' : 1-θ∈Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  refine ⟨_,⟨mix θ b c,w θ,den hθ bn cn,nw hθ,rfl⟩,_,⟨mix (1-θ) b c,w (1-θ),den hθ' bn cn,nw hθ',rfl⟩,?_⟩
  have sumC (t : ℝ) (E : Finset ι) (dis : Disjoint E C) :
      mix t b c + (∑ i∈E∪C,branchCharge (k i) (w t i)) =
      (∑ i∈E,U i)+mix t (b+∑ i∈C,U i) (c+∑ i∈C,V i) := by
    have f i : branchCharge (k i) (w t i) = if i∈C then mix t (U i) (V i) else U i := by
      by_cases hi : i∈C
      · simpa [w,hi,U,V] using charge_mix (k i) (u i) (v i) t
      · simp [w,hi,U]
    simp_rw [f]
    rw [shared_sum dis]
    simp only [mix,Finset.sum_add_distrib,←Finset.mul_sum]; ring
  let R (t : ℝ) (i : ι) := reward (H i) (fun x => mix t (u i x) (v i x))
  let U' i := reward (H i) (u i)
  let V' i := reward (H i) (v i)
  have sumR (t : ℝ) (E : Finset ι) (dis : Disjoint E C) :
      (∑ i∈E∪C,reward (H i) (w t i)) = (∑ i∈E,U' i)+(∑ i∈C,R t i) := by
    have f i : reward (H i) (w t i) = if i∈C then R t i else U' i := by
      by_cases hi : i∈C <;> simp [w,hi,R,U']
    simp_rw [f]; exact shared_sum dis _ _
  have increase : (∑ i∈C,U' i) + (∑ i∈C,V' i) ≤ (∑ i∈C,R θ i)+(∑ i∈C,R (1-θ) i) := by
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => reward_mix (H i) (u i) (v i) hθ (psd i))
  change score k H (S ∪ T) b u + score k H C c v ≤ _
  conv_lhs => lhs; rw [←ux]
  conv_rhs => lhs; rw [←sx]
  conv_rhs => rhs; rw [←tx]
  unfold score
  change 2*b+(∑ i∈A∪(B∪C),U' i)-(b+∑ i∈A∪(B∪C),U i)^2+
    (2*c+(∑ i∈C,V' i)-(c+∑ i∈C,V i)^2) ≤ _
  rw [Finset.sum_union au,Finset.sum_union bc,Finset.sum_union au,Finset.sum_union bc,
    sumC θ A ac,sumC (1-θ) B bc,sumR θ A ac,sumR (1-θ) B bc]
  unfold mix at *
  nlinarith

theorem submodular_of_psd (k : Weights X) (H : (i : ι) → X i → X i → ℝ)
    (kn : ∀ i x,0≤k i x) (psd : ∀ i w,0≤quadratic (H i) w)
    (bounded : ∀ S, BddAbove (scoreSet k H S)) (S T : Finset ι) :
    sSup (scoreSet k H (S∪T)) + sSup (scoreSet k H (S∩T)) ≤ sSup (scoreSet k H S) + sSup (scoreSet k H T) := by
  apply (le_sub_iff_add_le).mp
  apply csSup_le (nonempty_scores ..)
  intro a ha
  apply le_sub_iff_add_le.mpr
  apply (le_sub_iff_add_le' ).mp
  apply csSup_le (nonempty_scores ..)
  intro b hb
  apply le_sub_iff_add_le'.mpr
  obtain ⟨s,hs,t,ht,h⟩ := allocations k H kn psd S T ha hb
  exact h.trans (add_le_add (le_csSup (bounded S) hs) (le_csSup (bounded T) ht))

end WedgeQuadratic
