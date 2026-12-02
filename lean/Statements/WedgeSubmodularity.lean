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
public import Mathlib.Algebra.BigOperators.Option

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

noncomputable section
namespace WedgeQuadratic
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

def branchK (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (x : X i) := Z i none (some x)
def schur (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (x y : X i) :=
  Z i (some x) (some y)-branchK Z i x*branchK Z i y

private theorem rank_one {Y : Type*} [Fintype Y] (k u : Y→ℝ) :
    quadratic (fun x y=>k x*k y) u = (branchCharge k u)^2 := by
  unfold quadratic branchCharge
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  ring

theorem schur_identity (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (u : X i→ℝ) :
    quadratic (schur Z i) u = quadratic (fun x y=>Z i (some x) (some y)) u-(branchCharge (branchK Z i) u)^2 := by
  rw [←rank_one]
  simp only [quadratic,schur,sub_mul,Finset.sum_sub_distrib]

theorem schur_psd (Z : (i : ι) → Option (X i) → Option (X i) → ℝ)
    (diag : ∀ i,Z i none none=1) (symm : ∀ i x,Z i (some x) none=Z i none (some x))
    (psd : ∀ i w,0≤quadratic (Z i) w) (i : ι) (u : X i→ℝ) : 0≤quadratic (schur Z i) u := by
  let k := branchK Z i
  let c := branchCharge k u
  let w : Option (X i)→ℝ := Option.elim' (-c) u
  have eq : quadratic (Z i) w = quadratic (schur Z i) u := by
    rw [schur_identity]
    unfold quadratic
    simp only [Fintype.sum_option, w,Option.elim']
    simp_rw [diag,symm,one_mul]
    simp_rw [show ∀ x, Z i none (some x)=branchK Z i x from fun _ => rfl]
    have ca : (∑ x,branchK Z i x*(-c)*u x)=(-c)*c := by
      change (∑ x,k x*(-c)*u x)=(-c)*∑ x,k x*u x
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
    have cb : (∑ x,branchK Z i x*u x*(-c))=c*(-c) := by
      change (∑ x,k x*u x*(-c))=(∑ x,k x*u x)*(-c)
      rw [Finset.sum_mul]
    rw [Finset.sum_add_distrib,ca,cb]
    change _ = _-c^2
    ring
  rw [←eq]
  exact psd i w

def totalMass (S : Finset ι) (b : ℝ) (u : Weights X) := b+∑ i∈S,branchMass (u i)
def totalEnergy (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι)
    (b : ℝ) (u : Weights X) := (b+∑ i∈S,branchCharge (k i) (u i))^2+∑ i∈S,quadratic (H i) (u i)

theorem score_eq (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) (b : ℝ) (u : Weights X) :
    score k H S b u=2*totalMass S b u-totalEnergy k H S b u := by
  simp only [score,totalMass,totalEnergy,reward,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

/-- Physical energy in the wedge. The off-branch part is the sum of the
products of the two basepoint similarities for each ordered pair of branches. -/
theorem wedge_block_energy (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (S : Finset ι)
    (b : ℝ) (u : Weights X) :
    totalEnergy (branchK Z) (schur Z) S b u =
    b^2+2*b*(∑ i∈S,branchCharge (branchK Z i) (u i))+
      (∑ i∈S,quadratic (fun x y=> Z i (some x) (some y)) (u i))+
      ∑ i∈S,∑ j∈S.erase i,branchCharge (branchK Z i) (u i)*branchCharge (branchK Z j) (u j) := by
  let c := fun i => branchCharge (branchK Z i) (u i)
  have pair : (∑ i∈S,c i)^2 = (∑ i∈S,(c i)^2) + ∑ i∈S,∑ j∈S.erase i,c i*c j := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    simpa only [mul_comm] using (Finset.add_sum_erase S (fun j => c i*c j) hi).symm
  unfold totalEnergy
  simp_rw [schur_identity,Finset.sum_sub_distrib]
  change (b+∑ i∈S,c i)^2+(_-∑ i∈S,(c i)^2)= b^2+2*b*(∑ i∈S,c i)+_+_
  nlinarith [pair]

def weighted (a : ℝ) (u : Weights X) : Weights X := fun i x => a*u i x
theorem mass_scale (S : Finset ι) (a b : ℝ) (u : Weights X) :
    totalMass S (a*b) (weighted a u) = a*totalMass S b u := by
  simp only [totalMass,branchMass,weighted,mul_add,Finset.mul_sum]
theorem energy_scale (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι)
    (a b : ℝ) (u : Weights X) : totalEnergy k H S (a*b) (weighted a u) = a^2*totalEnergy k H S b u := by
  have c i : branchCharge (k i) (weighted a u i)=a*branchCharge (k i) (u i) := by
    simp only [branchCharge,weighted,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
  have q i : quadratic (H i) (weighted a u i)=a^2*quadratic (H i) (u i) := by
    simp only [quadratic,weighted,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  simp only [totalEnergy,c,q,←Finset.mul_sum,←mul_add,mul_pow]

def probabilities (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) : Set ℝ :=
  {v | ∃ b : ℝ, ∃ u : Weights X, 0≤b ∧ (∀ i x,0≤u i x) ∧ totalMass S b u=1 ∧ v=(totalEnergy k H S b u)⁻¹}

theorem charge_floor (k : Weights X) (kp : ∀ i x,0<k i x) : ∃ ε,0<ε ∧ ε≤1 ∧ ∀ i x,ε≤k i x := by
  classical
  let f : (Σ i,X i)→ℝ := fun p=>k p.1 p.2
  let F := insert 1 (Finset.univ.image f)
  have hn : F.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨F.min' hn,?_,F.min'_le _ (Finset.mem_insert_self ..),?_⟩
  · have h := F.min'_mem hn
    rcases Finset.mem_insert.mp h with u|u
    · rw [u]; norm_num
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp u
      rw [←hp]; exact kp _ _
  · intro i x
    exact F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,x⟩,Finset.mem_univ _,rfl⟩))

theorem energy_floor (k : Weights X) (H : (i : ι) → X i → X i → ℝ)
    (psd : ∀ i w,0≤quadratic (H i) w) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1) (ek : ∀ i x,ε≤k i x)
    (S : Finset ι) {b : ℝ} (bn : 0≤b) {u : Weights X} (un : ∀ i x,0≤u i x) :
    (ε*totalMass S b u)^2≤totalEnergy k H S b u := by
  have m : 0≤totalMass S b u := add_nonneg bn (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun x _=>un i x)))
  have c : ε*totalMass S b u ≤ b+∑ i∈S,branchCharge (k i) (u i) := by
    simp only [totalMass,branchMass,branchCharge,mul_add,Finset.mul_sum]
    apply add_le_add (by simpa using mul_le_mul_of_nonneg_right e1 bn)
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (ek i x) (un i x)))
  exact (pow_le_pow_left₀ (mul_nonneg ep.le m) c 2).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>psd i _)))

end WedgeQuadratic

noncomputable section
namespace WedgeQuadratic
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι→Type*} [∀ i,Fintype (X i)]

private theorem scaling_formula (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (S : Finset ι)
    (a b : ℝ) (u : Weights X) :
    score k H S (a*b) (weighted a u)=2*a*totalMass S b u-a^2*totalEnergy k H S b u := by
  rw [score_eq,mass_scale,energy_scale]; ring

private theorem square_score_bound {ε m e : ℝ} (ep : 0 < ε) (floor : (ε*m)^2 ≤ e) :
    2*m-e≤(ε^2)⁻¹ := by
  have pos : 0<ε^2 := sq_pos_of_pos ep
  rw [←one_div,le_div_iff₀ pos]
  nlinarith [sq_nonneg (ε^2*m-1),mul_le_mul_of_nonneg_right floor pos.le]

private theorem probability_nonempty (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (S : Finset ι) :
    (1 : ℝ) ∈ probabilities k H S := by
  refine ⟨1,fun _ _=>0,by norm_num,fun _ _=>le_rfl,?_,?_⟩ <;>
    simp [totalMass,totalEnergy,branchMass,branchCharge,quadratic]

theorem bounded_scores (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (kp : ∀ i x,0<k i x)
    (psd : ∀ i w,0≤quadratic (H i) w) (S : Finset ι) : BddAbove (scoreSet k H S) := by
  obtain ⟨ε,ep,e1,ek⟩ := charge_floor k kp
  refine ⟨(ε^2)⁻¹,?_⟩
  rintro _ ⟨b,u,bn,un,rfl⟩
  rw [score_eq]
  exact square_score_bound ep (energy_floor k H psd ep e1 ek S bn un)

theorem variational_duality (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (kp : ∀ i x,0<k i x)
    (psd : ∀ i w,0≤quadratic (H i) w) (S : Finset ι) :
    sSup (probabilities k H S) = sSup (scoreSet k H S) := by
  obtain ⟨ε,ep,e1,ek⟩ := charge_floor k kp
  have nonempty := probability_nonempty k H S
  have realize {y} (hy : y∈probabilities k H S) : y∈scoreSet k H S := by
    obtain ⟨b,u,bn,un,m,rfl⟩ := hy
    let e := totalEnergy k H S b u
    have lower := energy_floor k H psd ep e1 ek S bn un
    rw [m,mul_one] at lower
    have ep' : 0<e := (sq_pos_of_pos ep).trans_le lower
    refine ⟨e⁻¹*b,weighted e⁻¹ u,mul_nonneg (inv_nonneg.mpr ep'.le) bn,
      fun i x=>mul_nonneg (inv_nonneg.mpr ep'.le) (un i x),?_⟩
    rw [scaling_formula,m]
    change e⁻¹=2*e⁻¹*1-e⁻¹^2*e
    field_simp; ring
  have bd := bounded_scores k H kp psd S
  have bp : BddAbove (probabilities k H S) := bd.mono (fun _ h=>realize h)
  apply le_antisymm
  · exact csSup_le ⟨1,nonempty⟩ (fun y hy=>le_csSup bd (realize hy))
  · apply csSup_le (nonempty_scores ..)
    rintro _ ⟨b,u,bn,un,rfl⟩
    let m := totalMass S b u
    let e := totalEnergy k H S b u
    have mn : 0≤m := add_nonneg bn (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun x _=>un i x)))
    have lo : (ε*m)^2≤e := energy_floor k H psd ep e1 ek S bn un
    rw [score_eq]
    change 2*m-e ≤ _
    rcases eq_or_lt_of_le mn with hz|mp
    · have en := (sq_nonneg (ε*m)).trans lo
      rw [←hz]
      exact le_trans (by linarith : 2*0-e≤1) (le_csSup bp nonempty)
    · have ee : 0<e := (sq_pos_of_pos (mul_pos ep mp)).trans_le lo
      have valid : (m⁻¹^2*e)⁻¹∈probabilities k H S := by
        refine ⟨m⁻¹*b,weighted m⁻¹ u,mul_nonneg (inv_nonneg.mpr mp.le) bn,
          fun i x=>mul_nonneg (inv_nonneg.mpr mp.le) (un i x),?_,?_⟩
        · rw [mass_scale,show totalMass S b u=m from rfl, inv_mul_cancel₀ mp.ne']
        · rw [energy_scale]
      apply le_trans _ (le_csSup bp valid)
      rw [mul_inv_rev,inv_pow,inv_inv,←div_eq_inv_mul]
      apply (le_div_iff₀ ee).mpr
      nlinarith [sq_nonneg (m-e)]

/-- Submodularity under the source hypothesis on the *entire* branch matrices,
including the common basepoint. This uses the ordinary inverse probability energy. -/
theorem psd_submodular (Z : (i : ι)→Option (X i)→Option (X i)→ℝ)
    (unit : ∀ i,Z i none none=1)
    (pos : ∀ i x,0<Z i none (some x))
    (symm : ∀ i x,Z i (some x) none=Z i none (some x))
    (psd : ∀ i w,0≤quadratic (Z i) w) (S T : Finset ι) :
    sSup (probabilities (branchK Z) (schur Z) (S∪T))+sSup (probabilities (branchK Z) (schur Z) (S∩T)) ≤
      sSup (probabilities (branchK Z) (schur Z) S)+sSup (probabilities (branchK Z) (schur Z) T) := by
  have P := schur_psd Z unit symm psd
  have convertScore := variational_duality (branchK Z) (schur Z) pos P
  rw [convertScore (S∪T),convertScore (S∩T),convertScore S,convertScore T]
  exact submodular_of_psd _ _ (fun i x=>(pos i x).le) P (bounded_scores _ _ pos P) S T

end WedgeQuadratic
