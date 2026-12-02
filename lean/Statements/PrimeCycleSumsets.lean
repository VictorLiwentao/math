module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! ## Probability energy and its variational formula -/

section
noncomputable section
namespace PrimeCycleProbability
open Finset Matrix Set
variable {X : Type*} [Fintype X]

def energy (Z : X → X → ℝ) (w : X → ℝ) := ∑ i, ∑ j, w i * Z i j * w j

def mass (w : X → ℝ) := ∑ i, w i

def cone (A : Set X) (w : X → ℝ) := (∀ i, 0 ≤ w i) ∧ ∀ i, i ∉ A → w i = 0

def probabilities (A : Set X) : Set (X → ℝ) := {p | cone A p ∧ mass p = 1}

def diversity (Z : X → X → ℝ) (A : Set X) : ℝ :=
  (sInf (energy Z '' probabilities A))⁻¹

def score (Z : X → X → ℝ) (w : X → ℝ) := 2*mass w - energy Z w

private theorem mass_scale (r : ℝ) (w : X → ℝ) : mass (fun x => r * w x) = r * mass w := by
  simp [mass, mul_sum]

private theorem energy_scale (Z : X → X → ℝ) (r : ℝ) (w : X → ℝ) :
    energy Z (fun x => r * w x) = r^2 * energy Z w := by
  simp only [energy, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem cone_scale {A : Set X} {w : X → ℝ} (cw : cone A w) {r : ℝ} (hr : 0 ≤ r) :
    cone A (fun x => r * w x) :=
  ⟨fun i => mul_nonneg hr (cw.1 _), fun i hi => by simp [cw.2 i hi]⟩

private theorem probCompact (A : Set X) : IsCompact (probabilities A) := by
  have eqn : probabilities A = stdSimplex ℝ X ∩ ⋂ i : {x // x ∉ A}, {p : X → ℝ | p i = 0} := by
    ext p
    simp only [probabilities, mem_ofPred_eq, cone, mem_inter_iff, mem_iInter, Subtype.forall,
      stdSimplex, mass]
    tauto
  rw [eqn]
  exact (isCompact_stdSimplex ..).inter_right (isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const)

private theorem energy_pos {A : Set X} {p : X → ℝ} {Z : X → X → ℝ}
    (hZ : ∀ i j, 0 < Z i j) (hp : p ∈ probabilities A) : 0 < energy Z p := by
  have ex : ∃ i, 0 < p i := by
    by_contra! hn
    have hz i := le_antisymm (hn i) (hp.1.1 i)
    have := hp.2
    simp [mass, hz] at this
  obtain ⟨i, hi⟩ := ex
  exact sum_pos' (fun a _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hp.1.1 _) (hZ _ _).le) (hp.1.1 _))
    ⟨i,mem_univ _,sum_pos' (fun b _ => mul_nonneg (mul_nonneg hi.le (hZ _ _).le) (hp.1.1 _))
      ⟨i,mem_univ _,mul_pos (mul_pos hi (hZ _ _)) hi⟩⟩

theorem score_characterization {Z : X → X → ℝ} (hZ : ∀ i j, 0 < Z i j)
    {A : Set X} (hA : A.Nonempty) :
    IsGreatest (score Z '' {w | cone A w}) (diversity Z A) := by
  classical
  obtain ⟨x,hx⟩ := hA
  have pop : (probabilities A).Nonempty :=
    ⟨fun j => if j=x then 1 else 0, ⟨fun j => by by_cases h : j=x <;> simp [h], fun j hj => by
      simp [show j ≠ x from fun e => hj (e ▸ hx)]⟩, by simp [mass]⟩
  have cont : Continuous (energy Z) := by unfold energy; fun_prop
  obtain ⟨p,hp,mini⟩ := (probCompact A).exists_isMinOn pop cont.continuousOn
  have D : diversity Z A = (energy Z p)⁻¹ := by
    unfold diversity
    rw [(show IsLeast (energy Z '' probabilities A) (energy Z p) from
      ⟨⟨p,hp,rfl⟩, fun _ ⟨q,hq,e⟩ => e ▸ mini hq⟩).csInf_eq]
  rw [D]
  have pos := energy_pos hZ hp
  constructor
  · refine ⟨fun i => (energy Z p)⁻¹*p i, cone_scale hp.1 (inv_pos.mpr pos).le, ?_⟩
    rw [score, mass_scale, energy_scale, hp.2]
    field_simp
    ring
  · rintro _ ⟨w,hw,rfl⟩
    have nn : 0 ≤ mass w := sum_nonneg fun i _ => hw.1 i
    rcases eq_or_lt_of_le nn with hz|hpw
    · have zero : ∀ i, w i = 0 := fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hw.1 j)).mp hz.symm i (mem_univ _)
      simpa [score, mass, energy, zero] using pos.le
    · let q := fun i => (mass w)⁻¹*w i
      have hq : q ∈ probabilities A := ⟨cone_scale hw (inv_pos.mpr hpw).le, by
        dsimp [q]; rw [mass_scale, inv_mul_cancel₀ hpw.ne']⟩
      have low := mini hq
      change energy Z p ≤ energy Z q at low
      rw [show energy Z q = (mass w)⁻¹^2 * energy Z w from energy_scale ..] at low
      have bound : energy Z p * (mass w)^2 ≤ energy Z w := by
        calc
          _ ≤ ((mass w)⁻¹^2 * energy Z w) * (mass w)^2 := mul_le_mul_of_nonneg_right low (sq_nonneg _)
          _ = _ := by field_simp
      rw [score, ←one_div, le_div_iff₀ pos]
      nlinarith [sq_nonneg (mass w*energy Z p-1), mul_le_mul_of_nonneg_right bound pos.le]



end PrimeCycleProbability

end

/-! ## Cycle distances, ordered gaps and periodic weightings -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
open scoped Pointwise

/-- Clockwise offset of residues in their usual representatives. -/
def offset {N : ℕ} (x y : Fin N) := if x ≤ y then y.val-x.val else N+y.val-x.val

def cycleDist {N : ℕ} (x y : Fin N) := min (offset x y) (N-offset x y)

def kernel (q : ℝ) {N : ℕ} (x y : Fin N) := q^cycleDist x y

def periodic (q : ℝ) (N d : ℕ) := (q^d+q^(N-d))/(1-q^N)

private def flux (q : ℝ) (N d : ℕ) := (q^d-q^(N-d))/(1-q^N)

def f (q : ℝ) (d : ℕ) := (1-q^d)/(1+q^d)

variable {N m : ℕ}
abbrev Nodes (N m : ℕ) := Fin (m+1) ↪o Fin N
abbrev next (m : ℕ) := finRotate (m+1)

def gap (a : Nodes N m) (i : Fin (m+1)) :=
  ((a (next m i)).val + (if i = Fin.last m then N else 0)) - (a i).val

private theorem rotate_zero_iff (i : Fin (m+1)) : next m i = 0 ↔ i = Fin.last m := by
  rw [←finRotate_last (n:=m)]
  exact (next m).injective.eq_iff

theorem forward' (a : Nodes N m) (i : Fin (m+1)) :
    (a i).val < (a (next m i)).val + (if i = Fin.last m then N else 0) := by
  by_cases h : i = Fin.last m
  · simp [h]
    omega
  · have hi := a.strictMono ((lt_finRotate_iff_ne_last i).mpr h)
    simpa [h] using hi

theorem gap_pos (a : Nodes N m) (i : Fin (m+1)) : 0 < gap a i :=
  Nat.sub_pos_of_lt (forward' a i)

theorem gap_sum (a : Nodes N m) : ∑ i, gap a i = N := by
  have step (i : Fin (m+1)) : gap a i + (a i).val =
      (a (next m i)).val+(if i=Fin.last m then N else 0) := Nat.sub_add_cancel (forward' a i).le
  have eqn := Finset.sum_congr (s₁ := univ) rfl (fun i _ => step i)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at eqn
  rw [Equiv.sum_comp (next m) (fun i => (a i).val)] at eqn
  omega

private theorem offsets (a : Nodes N m) (i j : Fin (m+1)) :
    offset (a j) (a i) + gap a i =
      offset (a j) (a (next m i)) + (if next m i = j then N else 0) := by
  have hi := (a i).isLt
  have hj := (a j).isLt
  have hn := (a (next m i)).isLt
  have step := forward' a i
  have ord (u v : Fin (m+1)) : ((a u).val ≤ (a v).val) ↔ u.val ≤ v.val := a.le_iff_le
  have eqn (u v : Fin (m+1)) : (a u).val = (a v).val ↔ u.val = v.val := by simp [Fin.val_inj,a.injective.eq_iff]
  have rot : (next m i).val = if i = Fin.last m then 0 else i.val+1 := coe_finRotate i
  simp only [offset, gap, a.le_iff_le, Fin.le_def]
  have o₁ := ord j i
  have o₂ := ord j (next m i)
  have o₃ := ord (next m i) j
  have e₁ := eqn j (next m i)
  have ilast : i = Fin.last m ↔ i.val = m := Fin.ext_iff
  have jsame : next m i = j ↔ (next m i).val = j.val := Fin.ext_iff
  simp only [ilast,jsame] at rot step ⊢
  split_ifs at rot step ⊢ <;> omega

theorem offset_lt' (x y : Fin N) : offset x y < N := by
  have := x.isLt
  have := y.isLt
  unfold offset
  split <;> simp only [Fin.le_def] at * <;> omega

private theorem telescope {q : ℝ} (qpos : 0 ≤ q) (qlt : q < 1) (hN : 0 < N) {d g : ℕ}
    (step : d+g ≤ N) :
    (periodic q N d + periodic q N (d+g))*f q g =
      flux q N d - flux q N (d+g) := by
  have neg : 1-q^N ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ qpos qlt hN.ne').ne'
  have pn : 1+q^g ≠ 0 := by positivity
  have lemmaPow : q^(N-d) = q^(N-(d+g))*q^g := by rw [←pow_add];congr 1;omega
  unfold periodic flux f
  rw [lemmaPow,pow_add]
  field_simp
  ring

private theorem edge_telescope {q : ℝ} (hp : 0 ≤ q) (hq : q < 1) (a : Nodes N m) (j i : Fin (m+1)) :
    let d := offset (a j) (a i)
    let e := offset (a j) (a (next m i))
    (periodic q N d+periodic q N e)*f q (gap a i) =
      flux q N d - flux q N e + (if next m i = j then 2 else 0) := by
  dsimp only
  have pos := (a i).pos
  have off := offsets a i j
  by_cases h : next m i = j
  · have zero : offset (a j) (a (next m i)) = 0 := by simp [h,offset]
    rw [zero,if_pos h, zero_add] at off
    have step := telescope hp hq pos off.le
    rw [off] at step
    have dn : 1-q^N ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hp hq pos.ne').ne'
    have pEnds : periodic q N N = periodic q N 0 := by simp [periodic,add_comm]
    have endF : flux q N N = -1 := by simp [flux]; field_simp;ring
    have startF : flux q N 0 = 1 := by simp [flux,dn]
    rw [zero,if_pos h,startF]
    rw [pEnds,endF] at step
    linarith
  · rw [if_neg h,add_zero] at off ⊢
    rw [←off]
    exact telescope hp hq pos (off ▸ (offset_lt' _ _).le)

def weights (q : ℝ) (a : Nodes N m) (i : Fin (m+1)) :=
  (f q (gap a ((next m).symm i)) + f q (gap a i))/2

theorem periodic_rows {q : ℝ} (hp : 0 ≤ q) (hq : q < 1) (a : Nodes N m) (j : Fin (m+1)) :
    ∑ i, periodic q N (offset (a j) (a i))*weights q a i = 1 := by
  let P := fun i => periodic q N (offset (a j) (a i))
  let F := fun i => flux q N (offset (a j) (a i))
  let fᵢ := fun i => f q (gap a i)
  have edge (i) : (P i+P (next m i))*fᵢ i = F i-F (next m i)+(if next m i = j then 2 else 0) :=
    edge_telescope hp hq a j i
  have sum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => edge i)
  simp only [add_mul,sum_add_distrib,sum_sub_distrib] at sum
  rw [Equiv.sum_comp (next m) F] at sum
  have points := Equiv.sum_comp (next m) (fun i => if i = j then (2 : ℝ) else 0)
  simp only [sum_ite_eq',mem_univ,ite_true] at points
  rw [points] at sum
  have move := Equiv.sum_comp (next m) (fun i => P i*fᵢ ((next m).symm i))
  simp only [Equiv.symm_apply_apply] at move
  have add (i) : periodic q N (offset (a j) (a i))*weights q a i =
      (P i*fᵢ ((next m).symm i)+P i*fᵢ i)/2 := by unfold weights P fᵢ;ring
  simp only [add, ←sum_div,sum_add_distrib]
  linarith

theorem weights_mass (q : ℝ) (a : Nodes N m) : ∑ i, weights q a i = ∑ i, f q (gap a i) := by
  simp only [weights,←sum_div,sum_add_distrib, Equiv.sum_comp (next m).symm (fun i => f q (gap a i))]
  ring

/-- The first k residues in the standard representatives. -/
def arc (p k : ℕ) : Finset (ZMod p) := (Finset.range k).image Nat.cast

theorem arc_mono (p : ℕ) {k l : ℕ} (h : k ≤ l) : arc p k ⊆ arc p l :=
  image_mono _ (range_mono h)

theorem arc_cap {p k : ℕ} [NeZero p] (h : p ≤ k) : arc p k = Finset.univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_image.mpr ⟨x.val, mem_range.mpr (x.val_lt.trans_le h), ZMod.natCast_zmod_val _⟩

theorem arc_add {p k l : ℕ} [NeZero p] (hk : 0 < k) (hl : 0 < l) :
    arc p k + arc p l = arc p (min p (k+l-1)) := by
  have eqn : arc p k + arc p l = arc p (k+l-1) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨u+v, mem_range.mpr (by have := mem_range.mp hu; have := mem_range.mp hv; omega), Nat.cast_add u v⟩
    · rintro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      have bound := mem_range.mp hs
      let u := min s (k-1)
      let v := s-u
      have hu : u < k := by dsimp [u];omega
      have hv : v < l := by dsimp [u,v];omega
      exact Finset.mem_add.mpr ⟨(u:ZMod p), mem_image.mpr ⟨u,mem_range.mpr hu,rfl⟩,
        (v:ZMod p), mem_image.mpr ⟨v,mem_range.mpr hv,rfl⟩, by rw [←Nat.cast_add];congr 1; dsimp [u,v];omega⟩
  rw [eqn]
  rcases le_total p (k+l-1) with h|h
  · rw [min_eq_left h,arc_cap h,arc_cap le_rfl]
  · rw [min_eq_right h]

theorem sumset_reduction {p : ℕ} [NeZero p] (prime : p.Prime) (F : Finset (ZMod p) → ℝ)
    (mono_arc : ∀ k l, k ≤ l → F (arc p k) ≤ F (arc p l))
    (minimizes : ∀ A : Finset (ZMod p), A.Nonempty → F (arc p A.card) ≤ F A)
    (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty) :
    F (arc p A.card + arc p B.card) ≤ F (A+B) := by
  rw [arc_add ha.card_pos hb.card_pos]
  exact (mono_arc _ _ (ZMod.cauchy_davenport prime ha hb)).trans (minimizes _ (ha.add hb))

end PrimeCycleDiversity

end

/-! ## Coercivity of the unit-scale graph kernel -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
open scoped Fin.NatCast

def decay := Real.exp (-1)

theorem decay_bounds : 0.36787 < decay ∧ decay < 0.36788 := by
  rw [decay,Real.exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  · rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9

theorem offset_eq_val_sub {n : ℕ} (i j : Fin n) : offset i j = (j-i).val := by
  by_cases h : i ≤ j
  · simp [offset,h,Fin.sub_val_of_le h]
  · have lt : j < i := lt_of_not_ge h
    rw [offset,if_neg h,Fin.val_sub]
    rw [Nat.mod_eq_of_lt]
    · omega
    · have hi := i.isLt; have hj := j.isLt; change j.val < i.val at lt; omega

def radial {n : ℕ} (q : ℝ) (s : Fin n) := q^(min s.val (n-s.val))
theorem kernel_radial {n : ℕ} (q : ℝ) (i j : Fin n) : kernel q i j = radial q (j-i) := by
  simp [kernel,cycleDist,offset_eq_val_sub,radial]

theorem kernel_symm {n : ℕ} (q : ℝ) (x y : Fin n) : kernel q x y = kernel q y x := by
  unfold kernel cycleDist offset
  by_cases h : x = y
  · subst y; rfl
  have hx := x.isLt
  have hy := y.isLt
  have ne : x.val ≠ y.val := fun k => h (Fin.ext k)
  simp only [Fin.le_def]
  congr 1
  split_ifs <;> omega

variable {G : Type*} [AddCommGroup G] [Fintype G]
def corr (w : G → ℝ) (s : G) := ∑ x, w x*w (x+s)

private theorem recenter (w : G → ℝ) (a b : G) :
    ∑ x, w (x+a)*w (x+b) = corr w (b-a) := by
  have step := Equiv.sum_comp (Equiv.addRight a) (fun x => w x*w (x+(b-a)))
  simp only [Equiv.coe_addRight] at step
  simpa only [show ∀ x, x+a+(b-a)=x+b from fun x => by abel,corr] using step

theorem corr_neg (w : G → ℝ) (s : G) : corr w (-s) = corr w s := by
  have h := recenter w s 0
  simpa [corr,mul_comm] using h.symm

theorem corr_lower (w : G → ℝ) (s : G) : -(corr w 0) ≤ corr w s := by
  have positive := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (w x+w (x+s)))
  have expn (x : G) : (w x+w (x+s))^2=w x*w x+w (x+s)*w (x+s)+2*(w x*w (x+s)) := by ring
  simp only [expn,sum_add_distrib,←mul_sum] at positive
  rw [recenter,sub_self] at positive
  have zero : ∑ x, w x*w x = corr w 0 := by simp [corr]
  rw [zero] at positive
  linarith [show ∑ x,w x*w (x+s)=corr w s from rfl]

private theorem gram_lower (w : G → ℝ) (s : G) (q : ℝ) :
    0 ≤ (1/4+2*q^2)*corr w 0 + 2*q*corr w s + 2*q^2*corr w (s+s) := by
  have positive := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (w x/2+q*w (x+s)+q*w (x+(-s))))
  have expn (x : G) : (w x/2+q*w (x+s)+q*w (x+(-s)))^2 =
      1/4*(w (x+0)*w (x+0)) + q^2*(w (x+s)*w (x+s)) + q^2*(w (x+(-s))*w (x+(-s))) +
      q*(w (x+0)*w (x+s)) + q*(w (x+0)*w (x+(-s))) +
      2*q^2*(w (x+(-s))*w (x+s)) := by simp;ring
  simp only [expn,sum_add_distrib,←mul_sum,recenter,sub_self,sub_zero,sub_neg_eq_add,corr_neg] at positive
  linarith

variable {n : ℕ}
def E (q : ℝ) (w : Fin n → ℝ) := ∑ x, ∑ y, w x*kernel q x y*w y

private theorem E_offsets [NeZero n] (q : ℝ) (w : Fin n → ℝ) :
    E q w = ∑ s, radial q s*corr w s := by
  unfold E
  have row (x : Fin n) : ∑ y, w x*kernel q x y*w y = ∑ s, radial q s*(w x*w (x+s)) := by
    rw [←Equiv.sum_comp (Equiv.addLeft x) (fun y => w x*kernel q x y*w y)]
    apply sum_congr rfl
    intro s _
    simp [kernel_radial,mul_comm,mul_left_comm,mul_assoc]
  simp_rw [row]
  rw [sum_comm]
  simp [corr,mul_sum]

/-- Sum a radial quantity over one odd cycle by pairing opposite residues. -/
theorem sum_odd (h : ℕ) (f : Fin (2*h+1) → ℝ) (symm : ∀ x, f (-x) = f x) :
    ∑ x, f x = f 0 + 2 * ∑ i ∈ range h, f (Nat.cast (i+1)) := by
  let g (i : ℕ) := f (Nat.cast i)
  have cast (x : Fin (2*h+1)) : g x.val = f x := by simp [g]
  simp_rw [←cast]
  rw [Fin.sum_univ_eq_sum_range]
  change ∑ i ∈ range (2*h+1), g i = _
  conv_lhs => rw [show 2*h+1=(h+1)+h by omega, sum_range_add, sum_range_succ']
  have reflect : (∑ i ∈ range h, g (h+1+i)) = ∑ i ∈ range h, g (i+1) := by
    rw [←sum_range_reflect (fun i => g (h+1+i)) h]
    apply sum_congr rfl
    intro i hi
    have ilt := mem_range.mp hi
    have e : (Nat.cast (h+1+(h-1-i)) : Fin (2*h+1)) = -(Nat.cast (i+1) : Fin (2*h+1)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [←Nat.cast_add, show h+1+(h-1-i)+(i+1) = 2*h+1 by omega]
      simp
    dsimp [g]
    rw [e,symm]
  rw [reflect]
  have val (i : ℕ) (hi : i∈range h) : g ((Nat.cast (i+1) : Fin (2*h+1)).val) = g (i+1) := by
    simp [g]
  rw [sum_congr rfl val]
  change _ = g 0 + 2 * _
  ring

private theorem E_series (q : ℝ) (h : ℕ) (w : Fin (2*h+1) → ℝ) :
    E q w = corr w 0 + 2*∑ i ∈ range h, q^(i+1)*corr w (Nat.cast (i+1)) := by
  have symm (s : Fin (2*h+1)) : radial q (-s) = radial q s := by
    have eqn := kernel_symm q s 0
    simpa [kernel_radial] using eqn
  rw [E_offsets,sum_odd h _ (fun s => by simp [symm,corr_neg])]
  simp only [radial,Fin.val_zero,Nat.zero_min,pow_zero,one_mul]
  congr 2
  apply sum_congr rfl
  intro i hi
  have small := mem_range.mp hi
  have v : (Nat.cast (i+1) : Fin (2*h+1)).val = i+1 := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [v, Nat.min_eq_left (by omega : i+1≤2*h+1-(i+1))]

private theorem geometric_tail (q : ℝ) (hq : 0 ≤ q) (hl : q < 1) (m : ℕ) :
    ∑ i ∈ range m, q^(i+3) ≤ q^3/(1-q) := by
  simp_rw [pow_add,←sum_mul]
  rw [le_div_iff₀ (sub_pos.mpr hl)]
  rw [mul_right_comm,geom_sum_mul_neg]
  nlinarith [mul_nonneg (pow_nonneg hq m) (pow_nonneg hq 3)]

theorem coercive {h : ℕ} (hh : 2 ≤ h) (w : Fin (2*h+1) → ℝ) :
    (3/10)*∑ i, w i^2 ≤ E decay w := by
  let q := decay
  have qq := decay_bounds
  have q0 : 0 ≤ q := by dsimp [q];linarith
  have q1 : q < 1 := by dsimp [q];linarith
  have qp : q ≤ 37/100 := by dsimp [q];linarith
  rw [E_series]
  change _ ≤ corr w 0 + 2*∑ i ∈ range h, q^(i+1)*corr w (Nat.cast (i+1))
  let a := fun i : ℕ => q^(i+1)*corr w (Nat.cast (i+1))
  have decomp : ∑ i ∈ range h, a i = a 0 + a 1 + ∑ i ∈ range (h-2), a (2+i) := by
    conv_lhs => rw [show h = 2+(h-2) by omega,sum_range_add]
    simp [Finset.sum_range_succ]
  have sqn : 0 ≤ corr w 0 := by simp [corr]; exact sum_nonneg fun i _ => mul_self_nonneg _
  have tail : -(q^3/(1-q))*corr w 0 ≤ ∑ i ∈ range (h-2), a (2+i) := by
    calc
      _ ≤ (∑ i ∈ range (h-2), q^(i+3))*(-corr w 0) := by
        nlinarith [mul_le_mul_of_nonneg_right (geometric_tail q q0 q1 (h-2)) sqn]
      _ = ∑ i ∈ range (h-2), q^(i+3)*(-corr w 0) := sum_mul ..
      _ ≤ _ := sum_le_sum fun i _ => by
        dsimp [a]
        rw [show 2+i+1=i+3 by omega]
        exact mul_le_mul_of_nonneg_left (corr_lower w _) (pow_nonneg q0 _)
  have gram := gram_lower w 1 q
  have rad : 2*q^2 ≤ 2*(37/100:ℝ)^2 := by gcongr
  have tailBound : q^3/(1-q) ≤ (37/100:ℝ)^3/(1-37/100) := by
    apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
  have num : 3/10 ≤ 3/4 - 2*q^2 - 2*(q^3/(1-q)) := by linarith
  have zer : ∑ i, w i^2 = corr w 0 := by simp [corr,pow_two]
  rw [zer,show (∑ i ∈ range h, q^(i+1)*corr w (Nat.cast (i+1))) = _ from decomp]
  have first : a 0 = q*corr w 1 := by simp [a]
  have second : a 1 = q^2*corr w (1+1) := by norm_num [a]
  rw [first,second]
  nlinarith [mul_le_mul_of_nonneg_right num sqn]

end PrimeCycleDiversity

end

/-! ## Excess gap mass away from consecutive arcs -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
variable {N m : ℕ}

theorem decay_pos : 0 < decay := Real.exp_pos _
theorem decay_lt : decay < 1 := decay_bounds.2.trans (by norm_num)

theorem f_mono : Monotone (f decay) := by
  have hp := decay_pos
  intro i j ij
  have q : decay^j ≤ decay^i := pow_le_pow_of_le_one decay_pos.le decay_lt.le ij
  unfold f
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem f_le_one (d : ℕ) : f decay d ≤ 1 := by
  have hp := decay_pos
  unfold f
  apply (div_le_one (by positivity)).mpr
  linarith [pow_nonneg decay_pos.le d]

theorem f_numeric : 0.46 < f decay 1 ∧ f decay 1 < 0.463 ∧
    0.76 < f decay 2 ∧ 0.9 < f decay 3 ∧ f decay 3 < 0.906 := by
  have hp := decay_pos
  have h := decay_bounds
  have small (j : ℕ) := pow_le_pow_left₀ decay_pos.le h.2.le j
  have big (j : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.36787) h.1.le j
  unfold f
  simp only [pow_one]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_,(div_lt_iff₀ (by positivity)).mpr ?_,
    (lt_div_iff₀ (by positivity)).mpr ?_,(lt_div_iff₀ (by positivity)).mpr ?_,
    (div_lt_iff₀ (by positivity)).mpr ?_⟩ <;> nlinarith [small 2,small 3,big 3]

def long (a : Nodes N m) := univ.filter (fun i => 2 ≤ gap a i)
def intervalValue (N m : ℕ) := m*f decay 1+f decay (N-m)

theorem second_gap (a : Nodes N m) (nonarc : 2 ≤ (long a).card) :
    intervalValue N m + 0.15 ≤ ∑ i, f decay (gap a i) := by
  let d i := gap a i
  let l := long a
  let base i := f decay (d i)-f decay 1
  have nn i : 0 ≤ base i := sub_nonneg.mpr (f_mono (gap_pos a i))
  have membership i : i ∈ l ↔ 2 ≤ d i := by simp [l,long,d]
  have exactSum : ∑ i, f decay (gap a i) = (m+1 : ℝ)*f decay 1 + ∑ i,base i := by
    simp [base,d,sum_sub_distrib]
  have onlyLong : ∑ i, base i = ∑ i ∈ l, base i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ notin
    have h : d i = 1 := by have := gap_pos a i; have := mt (membership i).mpr notin; dsimp [d] at *; omega
    simp [base,h]
  let u := f decay 2 - f decay 1
  have ul : 0 ≤ u := sub_nonneg.mpr (f_mono (by norm_num))
  have lower i (hi : i ∈ l) : u ≤ base i := sub_le_sub_right (f_mono ((membership i).mp hi)) _
  have baseLower : (l.card:ℝ)*u ≤ ∑ i,base i := by
    rw [onlyLong,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum lower
  have ff := f_numeric
  have hl : (2:ℝ) ≤ l.card := by exact_mod_cast nonarc
  have hu := f_le_one (N-m)
  rw [exactSum]
  unfold intervalValue
  by_cases many : 3 ≤ l.card
  · have ma : (3:ℝ) ≤ l.card := by exact_mod_cast many
    dsimp [u] at baseLower ul
    nlinarith [mul_le_mul_of_nonneg_right ma ul]
  · have two : l.card = 2 := by change 2 ≤ l.card at nonarc;omega
    by_cases big : ∃ i, 3 ≤ d i
    · obtain ⟨i,hi⟩ := big
      have il : i ∈ l := (membership i).mpr (by omega)
      have rest : u ≤ ∑ j ∈ l.erase i, base j := by
        have lc : (l.erase i).card = 1 := by rw [card_erase_of_mem il,two]
        have h := sum_le_sum (s := l.erase i) (fun j hj => lower j (mem_of_mem_erase hj))
        simpa [lc] using h
      rw [onlyLong,←add_sum_erase _ _ il]
      have b : f decay 3-f decay 1 ≤ base i := sub_le_sub_right (f_mono hi) _
      dsimp [u] at rest
      linarith
    · have prop (i) : d i = 1+(if i ∈ l then 1 else 0) := by
        have p := gap_pos a i
        have neg : ¬3 ≤ d i := fun h => big ⟨i,h⟩
        have hh := membership i
        change 0 < d i at p
        by_cases hi : i∈l
        · have := hh.mp hi
          simp [hi];omega
        · have := mt hh.mpr hi
          simp [hi];omega
      have sumd := gap_sum a
      change ∑ i, d i = N at sumd
      simp only [prop,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,two] at sumd
      change (m+1)+2=N at sumd
      have size : N-m=3 := by omega
      rw [size]
      rw [two] at baseLower
      norm_num at baseLower
      dsimp [u] at baseLower
      linarith

end PrimeCycleDiversity

end

/-! ## Signed and nonnegative optimization on a finite kernel -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

def Q (K : X → X → ℝ) (w : X → ℝ) := ∑ i, ∑ j, w i*K i j*w j
def total (w : X → ℝ) := ∑ i,w i
def potential (K : X → X → ℝ) (w : X → ℝ) (i : X) := ∑ j,K i j*w j
def benefit (K : X → X → ℝ) (w : X → ℝ) := 2*total w - Q K w
def Allowed (signed : Bool) (w : X → ℝ) := signed = true ∨ ∀ i,0 ≤ w i
def scores (K : X → X → ℝ) (signed : Bool) : Set ℝ :=
  {s | ∃ w, Allowed signed w ∧ benefit K w = s}
def value (K : X → X → ℝ) (signed : Bool) := sSup (scores K signed)

theorem nonempty_scores (K : X → X → ℝ) (signed : Bool) : (scores K signed).Nonempty :=
  ⟨_,fun _ => 0,Or.inr (fun _ => le_rfl),rfl⟩

def boundedBelow (K : X → X → ℝ) (c : ℝ) := ∀ w, c * (∑ i, w i^2) ≤ Q K w

private theorem eval_Q (K : X → X → ℝ) (w : X → ℝ) :
    Q K w = ∑ i,w i*potential K w i := by
  simp only [Q,potential,mul_sum,mul_assoc]

private theorem cross_Q {K : X → X → ℝ} (symm : ∀ i j, K i j = K j i) (u v : X → ℝ) :
    ∑ i,u i*potential K v i = ∑ i,v i*potential K u i := by
  simp only [potential,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [symm j i]
  ring

private theorem expand_Q {K : X → X → ℝ} (symm : ∀ i j, K i j = K j i) (u v : X → ℝ) :
    Q K (fun i => u i+v i) = Q K u + 2*∑ i,v i*potential K u i + Q K v := by
  have pc (i) : potential K (fun j => u j+v j) i = potential K u i + potential K v i := by
    simp [potential,mul_add,sum_add_distrib]
  simp only [eval_Q,pc,add_mul,mul_add,sum_add_distrib]
  rw [cross_Q symm u v]
  ring

theorem trial_bound {K : X → X → ℝ} (symm : ∀ i j,K i j=K j i) {c : ℝ} (hc : 0 < c)
    (bd : boundedBelow K c) (w : X → ℝ) {r : ℝ} (residual : ∀ i, |1-potential K w i| ≤ r) (u : X → ℝ) :
    benefit K u ≤ benefit K w + Fintype.card X*(r^2/c) := by
  let d := fun i => u i-w i
  have ue : u = fun i => w i+d i := by funext i;dsimp [d];ring
  have mass : total (fun i => w i+d i) = total w + total d := by simp [total,sum_add_distrib]
  have line (i : X) : 2*d i*(1-potential K w i)-c*d i^2 ≤ r^2/c := by
    have sq : (1-potential K w i)^2 ≤ r^2 := by
      rw [←sq_abs (1-potential K w i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (residual i) _
    apply (le_div_iff₀ hc).mpr
    nlinarith [sq_nonneg (c*d i-(1-potential K w i))]
  have sum := sum_le_sum (s:=univ) (fun i _ => line i)
  simp only [mul_sub,mul_one,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
  have cross : ∑ i,2*d i*potential K w i=2*∑ i,d i*potential K w i := by simp [mul_sum,mul_assoc]
  rw [cross] at sum
  rw [ue,benefit,benefit,mass,expand_Q symm]
  unfold total
  linarith [bd d]

theorem scores_bdd {K : X → X → ℝ} {c : ℝ} (hc : 0 < c) (bd : boundedBelow K c) (signed : Bool) :
    BddAbove (scores K signed) := by
  refine ⟨Fintype.card X*(1/c),?_⟩
  rintro _ ⟨w,_,rfl⟩
  have le (i : X) : 2*w i-c*w i^2 ≤ 1/c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith [sq_nonneg (1-c*w i)]
  have sum := sum_le_sum (s:=univ) (fun i _ => le i)
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
  unfold benefit total
  linarith [bd w]

theorem weighting_exists {K : X → X → ℝ} {c : ℝ} (hc : 0 < c) (bd : boundedBelow K c) :
    ∃ w : X → ℝ, ∀ i,potential K w i=1 := by
  let T : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := potential K
      map_add' := fun u v => by funext i;simp [potential,mul_add,sum_add_distrib]
      map_smul' := fun r v => by funext i;simp [potential,mul_sum,mul_left_comm] }
  have ker : LinearMap.ker T = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w zero
    have pot (i : X) := congrFun zero i
    change ∀ i, potential K w i=0 at pot
    have qz : Q K w = 0 := by simp [eval_Q,pot]
    have b := bd w
    rw [qz] at b
    have sum : ∑ i,w i^2 = 0 := by
      apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
      by_contra! h
      exact (not_lt_of_ge b) (mul_pos hc h)
    funext i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp sum i (mem_univ _))
  have surj := (LinearMap.injective_iff_surjective (f:=T)).mp (LinearMap.ker_eq_bot.mp ker)
  obtain ⟨w,eq⟩ := surj (fun _ => 1)
  exact ⟨w,congrFun eq⟩

theorem weighting_value {K : X → X → ℝ} (symm : ∀ i j,K i j=K j i) {c : ℝ} (hc : 0 < c)
    (bd : boundedBelow K c) {w : X → ℝ} (hw : ∀ i, potential K w i = 1)
    (signed : Bool) (admissible : Allowed signed w) : value K signed = total w := by
  have eqn : benefit K w = total w := by simp [benefit,eval_Q,hw,total];ring
  apply le_antisymm
  · apply csSup_le (nonempty_scores ..)
    rintro _ ⟨u,_,rfl⟩
    have ub := trial_bound symm hc bd w (r:=0) (fun i => by simp [hw]) u
    simpa [eqn] using ub
  · exact le_csSup (scores_bdd hc bd signed) ⟨w,admissible,eqn⟩

theorem probability_value {K : X → X → ℝ} (kp : ∀ i j,0 < K i j) [Nonempty X] :
    value K false = PrimeCycleProbability.diversity K Set.univ := by
  have seteq : scores K false = PrimeCycleProbability.score K '' {w | PrimeCycleProbability.cone Set.univ w} := by
    ext s
    simp [scores,Allowed,PrimeCycleProbability.cone, benefit,PrimeCycleProbability.score,Q,PrimeCycleProbability.energy,total,PrimeCycleProbability.mass]
  rw [value,seteq,(PrimeCycleProbability.score_characterization kp Set.univ_nonempty).csSup_eq]

def push (a : X ↪ Y) (u : X → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ i, if a i=y then u i else 0

theorem push_on (a : X ↪ Y) (u : X → ℝ) (i : X) : push a u (a i)=u i := by
  classical
  simp [push,a.injective.eq_iff]

theorem push_off (a : X ↪ Y) (u : X → ℝ) {y : Y} (hy : y ∉ Set.range a) : push a u y=0 := by
  classical
  simp [push,show ∀ i,a i ≠ y from fun i eqn => hy ⟨i,eqn⟩]

theorem push_sum (a : X ↪ Y) (u : X → ℝ) (f : Y → ℝ) :
    ∑ y, push a u y*f y = ∑ i,u i*f (a i) := by
  classical
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem push_total (a : X ↪ Y) (u : X → ℝ) : total (push a u) = total u := by
  simpa [total] using push_sum a u (fun _ => 1)

theorem push_Q (K : Y → Y → ℝ) (a : X ↪ Y) (u : X → ℝ) :
    Q K (push a u) = Q (fun i j => K (a i) (a j)) u := by
  rw [eval_Q, push_sum, eval_Q]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold potential
  simpa [mul_comm] using push_sum a u (K (a i))

theorem push_sq (a : X ↪ Y) (w : X → ℝ) : ∑ y,push a w y^2 = ∑ i,w i^2 := by
  simpa [pow_two,push_on] using push_sum a w (push a w)

theorem restrict_bound {K : Y → Y → ℝ} {c : ℝ} (h : boundedBelow K c) (a : X ↪ Y) :
    boundedBelow (fun i j => K (a i) (a j)) c := by
  intro w
  simpa [push_sq,push_Q] using h (push a w)

theorem value_mono {K : Y → Y → ℝ} {c : ℝ} (hc : 0 < c) (bd : boundedBelow K c)
    (a : X ↪ Y) (signed : Bool) : value (fun i j => K (a i) (a j)) signed ≤ value K signed := by
  apply csSup_le (nonempty_scores ..)
  rintro _ ⟨w,ok,rfl⟩
  apply le_csSup (scores_bdd hc bd _)
  refine ⟨push a w,?_,?_⟩
  · rcases ok with h|h
    · exact Or.inl h
    · apply Or.inr
      intro y
      classical
      apply sum_nonneg
      intro i _
      split <;> simp [h]
  · simp [benefit,push_total,push_Q]

end PrimeCycleDiversity

end

/-! ## Comparison of the periodic and graph kernels -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
open scoped Fin.NatCast
variable {N m : ℕ}

def selected (a : Nodes N m) := fun i j => kernel decay (a i) (a j)
def periodicAt (a : Nodes N m) := fun i j => periodic decay N (offset (a i) (a j))

private theorem wpos (a : Nodes N m) (i) : 0 ≤ weights decay a i := by
  have fp (j) : 0 ≤ f decay (gap a j) := (le_trans (by norm_num) f_numeric.1.le).trans (f_mono (gap_pos a j))
  exact div_nonneg (add_nonneg (fp _) (fp _)) (by norm_num)

private theorem correction {N : ℕ} (i j : Fin N) :
    periodic decay N (offset i j) - kernel decay i j =
      (decay^(N-cycleDist i j)+decay^N*decay^(cycleDist i j))/(1-decay^N) := by
  have small := offset_lt' i j
  have nz : 1-decay^N ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ decay_pos.le decay_lt i.pos.ne').ne'
  unfold periodic kernel cycleDist
  by_cases h : offset i j ≤ N - offset i j
  · rw [min_eq_left h]
    field_simp
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    rw [show N-(N-offset i j)=offset i j by omega]
    field_simp
    ring

private theorem dominates (a : Nodes N m) (i j) : selected a i j ≤ periodicAt a i j := by
  have nz : 0 < 1-decay^N := sub_pos.mpr (pow_lt_one₀ decay_pos.le decay_lt (a i).pos.ne')
  change kernel decay _ _ ≤ periodic decay _ _
  apply sub_nonneg.mp
  rw [correction]
  have hp := decay_pos
  positivity

private theorem residual_eq (a : Nodes N m) (i) :
    1-potential (selected a) (weights decay a) i =
      ∑ j, (periodicAt a i j-selected a i j)*weights decay a j := by
  simp only [sub_mul,sum_sub_distrib]
  rw [show (∑ j,periodicAt a i j*weights decay a j) = 1 from periodic_rows decay_pos.le decay_lt a i]
  rfl

private theorem respos (a : Nodes N m) (i) :
    0 ≤ 1-potential (selected a) (weights decay a) i := by
  rw [residual_eq]
  exact sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (dominates a i j)) (wpos a j))

private theorem trial (a : Nodes N m) :
    benefit (selected a) (weights decay a) = total (weights decay a) +
      ∑ i,weights decay a i*(1-potential (selected a) (weights decay a) i) := by
  simp only [benefit,Q,total,potential,mul_sub,mul_one,sum_sub_distrib,mul_sum,mul_assoc]
  rw [←mul_sum]
  ring

theorem value_lower {h : ℕ} (hh : 2 ≤ h) (a : Nodes (2*h+1) m) (signed : Bool) :
    (∑ i,f decay (gap a i)) ≤ value (selected a) signed := by
  have bd := restrict_bound (K := kernel decay) (show boundedBelow _ (3/10) from coercive hh) a.toEmbedding
  have inSet : benefit (selected a) (weights decay a) ∈ scores (selected a) signed :=
    ⟨_,Or.inr (wpos a),rfl⟩
  have h₁ := le_csSup (scores_bdd (by norm_num : (0:ℝ)<3/10) bd signed) inSet
  apply le_trans _ h₁
  rw [trial,total,weights_mass]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (wpos a i) (respos a i))

def intervalNodes (bound : m+1 ≤ N) : Nodes N m :=
  (Fin.castLEOrderEmb bound)

@[simp] theorem interval_gap (bound : m+1 ≤ N) (i : Fin (m+1)) :
    gap (intervalNodes bound) i = if i=Fin.last m then N-m else 1 := by
  change ((next m i).val+(if i=Fin.last m then N else 0))-i.val = _
  rw [coe_finRotate]
  by_cases h : i=Fin.last m <;> simp [h]

theorem interval_mass (bound : m+1 ≤ N) : total (weights decay (intervalNodes bound)) = intervalValue N m := by
  rw [total,weights_mass]
  have eqn (i : Fin (m+1)) : f decay (gap (intervalNodes bound) i) =
      f decay 1 + (if i=Fin.last m then f decay (N-m)-f decay 1 else 0) := by
    rw [interval_gap];split <;> ring
  simp only [eqn,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  unfold intervalValue
  push_cast
  ring

theorem size_of_nonarc (a : Nodes N m) (na : 2 ≤ (long a).card) : m+3 ≤ N ∧ 1 ≤ m := by
  have le (i) : 1 + (if i∈long a then 1 else 0) ≤ gap a i := by
    by_cases h : i ∈ long a
    · simpa [h] using (mem_filter.mp h).2
    · simpa [h] using (show 1 ≤ gap a i from gap_pos a i)
  have nSum := sum_le_sum (s:=univ) (fun i _ => le i)
  simp only [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,gap_sum,Finset.filter_mem_eq_inter,Finset.univ_inter] at nSum
  change (m+1)+(long a).card ≤ N at nSum
  have cl := (long a).card_le_univ
  rw [Fintype.card_fin] at cl
  omega

private theorem interval_upper {h : ℕ} (hh : 2 ≤ h) (bound : m+1 ≤ 2*h+1) (signed : Bool)
    {r : ℝ} (res : ∀ i,1-potential (selected (intervalNodes bound)) (weights decay (intervalNodes bound)) i ≤ r) :
    value (selected (intervalNodes bound)) signed ≤
      intervalValue (2*h+1) m + intervalValue (2*h+1) m*r + (m+1)*(r^2/(3/10)) := by
  let a := intervalNodes bound
  have bd := restrict_bound (K := kernel decay) (show boundedBelow _ (3/10) from coercive hh) a.toEmbedding
  apply csSup_le (nonempty_scores ..)
  rintro _ ⟨u,_,rfl⟩
  have upper := trial_bound (K:=selected a) (fun i j => kernel_symm decay (a i) (a j)) (by norm_num : (0:ℝ)<3/10)
    bd (weights decay a) (r:=r) (fun i => by rw [abs_of_nonneg (respos a i)]; exact res i) u
  have h₁ := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (res i) (wpos a i))
  rw [←sum_mul] at h₁
  have mass := interval_mass bound
  change total (weights decay a) = _ at mass
  change _ ≤ total (weights decay a)*r at h₁
  change _ ≤ benefit (selected a) (weights decay a) + _ at upper
  rw [trial,mass] at upper
  rw [mass] at h₁
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at upper
  dsimp only [a] at upper h₁
  linarith

private theorem scalar_err {h : ℕ} (hh : 5 ≤ h) (i j : Fin (2*h+1)) :
    periodic decay (2*h+1) (offset i j)-kernel decay i j ≤ (3/2)*decay^(h+1) := by
  rw [correction]
  have dsmall : cycleDist i j ≤ h := by unfold cycleDist; have := offset_lt' i j; omega
  have tail := pow_le_pow_of_le_one decay_pos.le decay_lt.le (by omega : h+1 ≤ 2*h+1-cycleDist i j)
  have p : decay^h ≤ 1/10 := by
    calc
      _ ≤ decay^3 := pow_le_pow_of_le_one decay_pos.le decay_lt.le (by omega)
      _ ≤ (0.36788:ℝ)^3 := pow_le_pow_left₀ decay_pos.le decay_bounds.2.le _
      _ ≤ _ := by norm_num
  have pN : decay^(2*h+1) ≤ 1/10 := (pow_le_pow_of_le_one decay_pos.le decay_lt.le (by omega : h ≤ 2*h+1)).trans p
  have up : decay^(cycleDist i j) ≤ 1 := pow_le_one₀ decay_pos.le decay_lt.le
  have split : decay^(2*h+1) = decay^(h+1)*decay^h := by rw [←pow_add]; congr 1;omega
  have e0 := pow_nonneg decay_pos.le (h+1)
  apply (div_le_iff₀ (by linarith : 0 < 1-decay^(2*h+1))).mpr
  nlinarith [mul_le_mul_of_nonneg_left up (pow_nonneg decay_pos.le (2*h+1)),
    mul_le_mul_of_nonneg_left p e0, mul_le_mul_of_nonneg_left pN e0]

private theorem small_tail {h : ℕ} (hh : 5 ≤ h) : (h:ℝ)^2*((3/2)*decay^(h+1)) ≤ 1/10 := by
  induction h, hh using Nat.le_induction with
  | base =>
    have := pow_le_pow_left₀ decay_pos.le decay_bounds.2.le 6
    norm_num
    nlinarith
  | succ h hh ih =>
    have hr : (5:ℝ) ≤ h := by exact_mod_cast hh
    have ratio : (h+1:ℝ)^2*decay ≤ (h:ℝ)^2 := by
      have compare := pow_le_pow_left₀ (by positivity : 0 ≤ (h+1:ℝ)) (by linarith : (h+1:ℝ) ≤ (3/2)*h) 2
      nlinarith [mul_le_mul_of_nonneg_left decay_bounds.2.le (sq_nonneg (h+1:ℝ)), sq_nonneg (h:ℝ)]
    rw [Nat.cast_succ, pow_succ (n:=h+1)]
    nlinarith [mul_le_mul_of_nonneg_right ratio (pow_nonneg decay_pos.le (h+1))]

theorem large_arc {h m : ℕ} (hh : 5 ≤ h) (hm : m+3 ≤ 2*h+1) (signed : Bool) :
    value (selected (intervalNodes (by omega : m+1 ≤ 2*h+1))) signed < intervalValue (2*h+1) m+0.15 := by
  let a := intervalNodes (by omega : m+1 ≤ 2*h+1)
  let V := intervalValue (2*h+1) m
  let δ := (3/2)*decay^(h+1)
  let r := V*δ
  have mass : total (weights decay a) = V := interval_mass _
  have vpos : 0 ≤ V := mass ▸ sum_nonneg (s:=univ) (fun i _ => wpos a i)
  have dp : 0 ≤ δ := mul_nonneg (by norm_num) (pow_nonneg decay_pos.le _)
  have rp : 0 ≤ r := mul_nonneg vpos dp
  have vBound : V ≤ h := by
    have size : (m:ℝ)+2 ≤ 2*h := by exact_mod_cast (by omega : m+2 ≤ 2*h)
    have ff := f_numeric
    have fmax := f_le_one (2*h+1-m)
    dsimp [V,intervalValue]
    nlinarith [mul_le_mul_of_nonneg_left ff.2.1.le (Nat.cast_nonneg m), (show (5:ℝ) ≤ h by exact_mod_cast hh)]
  have res (i) : 1-potential (selected a) (weights decay a) i ≤ r := by
    rw [residual_eq]
    have H := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_right (scalar_err hh (a i) (a j)) (wpos a j))
    change _ ≤ ∑ j, δ*weights decay a j at H
    rw [←mul_sum] at H
    change _ ≤ δ*total (weights decay a) at H
    rw [mass,mul_comm δ V] at H
    exact H
  have hr : (h:ℝ)*r ≤ 1/10 := by
    have hz := small_tail hh
    dsimp [r]
    change (h:ℝ)^2*δ ≤ _ at hz
    nlinarith [mul_le_mul_of_nonneg_right vBound (mul_nonneg (Nat.cast_nonneg h) dp)]
  have rTiny : r ≤ 1/50 := by
    have hr5 : (5:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_right hr5 rp]
  have u := interval_upper (by omega : 2 ≤ h) (by omega : m+1 ≤ 2*h+1) signed res
  change _ ≤ V+V*r+((m:ℝ)+1)*(r^2/(3/10)) at u
  have sz : (m:ℝ)+1 ≤ 2*h := by exact_mod_cast (by omega : m+1 ≤ 2*h)
  nlinarith [mul_le_mul_of_nonneg_right vBound rp, mul_le_mul_of_nonneg_right sz (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr rp, mul_le_mul_of_nonneg_left rTiny (show (0:ℝ) ≤ 1/10 by norm_num)]


private def err₇ (i j : Fin 7) :=
  ((0.36788:ℝ)^(7-cycleDist i j) + (0.36788:ℝ)^7*(0.36788:ℝ)^(cycleDist i j))/(1-(0.36788:ℝ)^7)

private theorem row₇ (i : Fin 7) : (∑ j, err₇ i j) ≤ 0.058 := by
  fin_cases i <;> norm_num [err₇,cycleDist,offset,Fin.sum_univ_succ,Fin.le_def]

theorem seven_arc {m : ℕ} (hm : m+3 ≤ 7) (hm₁ : 1 ≤ m) (signed : Bool) :
    value (selected (intervalNodes (by omega : m+1 ≤ 7))) signed < intervalValue 7 m + 0.15 := by
  let a := intervalNodes (by omega : m+1 ≤ 7)
  have hp := decay_pos
  have mx i : weights decay a i ≤ 0.7315 := by
    have neq : (Fin.last m : Fin (m+1)) ≠ 0 := by intro eq;have e := congrArg Fin.val eq; simp at e;omega
    have notBoth : ¬ ((next m).symm i=Fin.last m ∧ i=Fin.last m) := by
      rintro ⟨left,h⟩
      have e := (next m).symm_apply_eq.mp left
      rw [finRotate_last] at e
      exact neq (h ▸ e)
    have lo := f_le_one (7-m)
    have hi := f_numeric.2.1
    simp only [a,weights,interval_gap]
    split_ifs <;> first | tauto | linarith
  have Vub : intervalValue 7 m ≤ 2.758 := by
    unfold intervalValue
    by_cases e : m=4
    · subst m
      norm_num
      linarith [f_numeric.2.1, f_numeric.2.2.2.2]
    · have mb : (m:ℝ) ≤ 3 := by exact_mod_cast (by omega : m≤3)
      nlinarith [mul_le_mul_of_nonneg_left f_numeric.2.1.le (Nat.cast_nonneg m),f_le_one (7-m)]
  have positive (x y) : 0 ≤ err₇ x y := by unfold err₇; positivity
  have dom (x y : Fin 7) : periodic decay 7 (offset x y) - kernel decay x y ≤ err₇ x y := by
    rw [correction]
    unfold err₇
    apply div_le_div₀ (by positivity) _ (by norm_num) _
    · gcongr <;> exact decay_bounds.2.le
    · gcongr <;> exact decay_bounds.2.le
  have res (i) : 1-potential (selected a) (weights decay a) i ≤ 0.0425 := by
    rw [residual_eq]
    have each (j) : (periodicAt a i j-selected a i j)*weights decay a j ≤ err₇ (a i) (a j)*0.7315 :=
      mul_le_mul (dom _ _) (mx _) (wpos a _) (positive _ _)
    have s₁ := sum_le_sum (s:=univ) (fun j _ => each j)
    rw [←sum_mul] at s₁
    have s₂ := sum_le_sum_of_subset_of_nonneg (s := univ.map a.toEmbedding) (subset_univ _)
      (fun j _ _ => positive (a i) j)
    rw [sum_map] at s₂
    have full := row₇ (a i)
    change (∑ j,err₇ (a i) (a j)) ≤ _ at s₂
    linarith
  have ub := interval_upper (h:=3) (by norm_num) (m:=m) (by omega) signed res
  change _ ≤ intervalValue 7 m + intervalValue 7 m*0.0425 + ((m:ℝ)+1)*(0.0425^2/(3/10)) at ub
  have mb : (m:ℝ) ≤ 4 := by exact_mod_cast (by omega : m≤4)
  linarith

end PrimeCycleDiversity

end

/-! ## Consecutive parametrizations and the five-cycle exception -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
open scoped Fin.NatCast
variable {N m : ℕ} [NeZero N]

theorem node_count (a : Nodes N m) : m+1 ≤ N := by
  simpa using Fintype.card_le_of_injective a a.injective

def IsConsecutive (a : Nodes N m) := ∃ s : Fin (m+1), ∀ i : Fin (m+1),
    a (s+i) = a s + (Nat.cast i.val : Fin N)

private theorem next_plus (a : Nodes N m) (i : Fin (m+1)) :
    a i + (Nat.cast (gap a i) : Fin N) = a (next m i) := by
  have bound := Nat.sub_add_cancel (forward' a i).le
  change gap a i + (a i).val = (a (next m i)).val + (if i = Fin.last m then N else 0) at bound
  have h := congrArg (fun j : ℕ => (Nat.cast j : Fin N)) bound
  simp only [Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_ite, Fin.natCast_self, Nat.cast_zero,
    ite_self, add_zero] at h
  simpa [add_comm] using h

theorem consecutive_of_small (a : Nodes N m) (few : (long a).card ≤ 1) : IsConsecutive a := by
  obtain ⟨e,ex⟩ := card_le_one_iff_subset_singleton.mp few
  let s := next m e
  have induction_step (k : ℕ) (hk : k ≤ m) : a (s+(Nat.cast k : Fin (m+1))) = a s + Nat.cast k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ik : s+(Nat.cast k : Fin (m+1)) ≠ e := by
        intro eq
        have hh := congrArg (next m) eq
        change next m (s+(Nat.cast k : Fin (m+1))) = s at hh
        rw [finRotate_apply] at hh
        have sum : s+(Nat.cast (k+1) : Fin (m+1)) = s+0 := by simpa [Nat.cast_succ,add_assoc] using hh
        have eqz := congrArg Fin.val (add_left_cancel sum)
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at eqz
        simp at eqz
      have one : gap a (s+Nat.cast k) = 1 := by
        have no : s+Nat.cast k ∉ long a := fun h => ik (mem_singleton.mp (ex h))
        have pos := gap_pos a (s+Nat.cast k)
        simp [long] at no
        omega
      have step := next_plus a (s+Nat.cast k)
      rw [one,Nat.cast_one,ih (by omega),finRotate_apply] at step
      simpa [Nat.cast_succ,add_assoc] using step.symm
  exact ⟨s,fun i => by simpa using induction_step i.val (by omega)⟩

theorem relabel_value {X Y : Type*} [Fintype X] [Fintype Y] (K : Y → Y → ℝ) (e : X ≃ Y) (signed : Bool) :
    value (fun i j => K (e i) (e j)) signed = value K signed := by
  have eqn : scores (fun i j => K (e i) (e j)) signed = scores K signed := by
    ext s
    constructor
    · rintro ⟨w,ad,b⟩
      refine ⟨push e.toEmbedding w, ?_, ?_⟩
      · rcases ad with h|h
        · exact Or.inl h
        · apply Or.inr
          intro y
          obtain ⟨i,rfl⟩ := e.surjective y
          exact push_on e.toEmbedding w i ▸ h i
      · simpa [benefit,push_total,push_Q] using b
    · rintro ⟨w,ad,b⟩
      let v := fun x => w (e x)
      have same : push e.toEmbedding v = w := by
        funext y
        obtain ⟨i,rfl⟩ := e.surjective y
        exact push_on e.toEmbedding v i
      refine ⟨v,ad.imp id (fun h i => h (e i)),?_⟩
      rw [←same] at b
      simpa [benefit,push_total,push_Q] using b
  rw [value,value,eqn]

theorem value_of_consecutive (a : Nodes N m) (h : IsConsecutive a) (signed : Bool) :
    value (selected a) signed = value (selected (intervalNodes (node_count a))) signed := by
  obtain ⟨s,eqn⟩ := h
  rw [←relabel_value (selected a) (Equiv.addLeft s) signed]
  congr 1
  funext i j
  change kernel decay (a (s+i)) (a (s+j)) = kernel decay ((intervalNodes (node_count a)) i) ((intervalNodes (node_count a)) j)
  rw [eqn,eqn,kernel_radial,kernel_radial,add_sub_add_left_eq_sub]
  have bound (k : Fin (m+1)) : (Nat.cast k.val : Fin N) = intervalNodes (node_count a) k := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (k.isLt.trans_le (node_count a))
  rw [bound,bound]
  
private def longCount {k : ℕ} (b : Fin (k+1) → Fin 5) :=
  (univ.filter fun i => 2 ≤ ((b (next k i)).val + (if i = Fin.last k then 5 else 0))-(b i).val).card

private def Compare₅ {k : ℕ} (h : k+1 ≤ 5) (b : Fin (k+1) → Fin 5) (e : Fin (k+1) → Fin (k+1)) :=
  Function.Injective e ∧
  (∀ i j, cycleDist ((intervalNodes h) i) ((intervalNodes h) j) ≤ cycleDist (b (e i)) (b (e j))) ∧
  (∃ i j, cycleDist ((intervalNodes h) i) ((intervalNodes h) j) < cycleDist (b (e i)) (b (e j)))

private theorem check2 (u v : Fin 5) (huv : u < v) (nonarc : 2 ≤ longCount ![u,v]) :
    Compare₅ (by decide) ![u,v] id := by
  unfold Compare₅ Function.Injective
  decide +revert +kernel

private theorem check3 (u v w : Fin 5) (huv : u < v) (hvw : v < w) (nonarc : 2 ≤ longCount ![u,v,w]) :
    Compare₅ (by decide) ![u,v,w] id ∨ Compare₅ (by decide) ![u,v,w] ![0,2,1] ∨
      Compare₅ (by decide) ![u,v,w] ![1,0,2] := by
  unfold Compare₅ Function.Injective
  decide +revert +kernel

private theorem five_compare {m : ℕ} (a : Nodes 5 m) (ha : 2 ≤ (long a).card) :
    ∃ e, Compare₅ (node_count a) a e := by
  obtain ⟨size,pos⟩ := size_of_nonarc a ha
  have which : m=1 ∨ m=2 := by omega
  rcases which with rfl|rfl
  · have e : (a : Fin 2 → Fin 5) = ![a 0,a 1] := by funext i;fin_cases i <;> rfl
    change 2 ≤ longCount a at ha
    rw [e] at ha ⊢
    exact ⟨_,check2 _ _ (a.strictMono (by decide : (0:Fin 2)<1)) ha⟩
  · have e : (a : Fin 3 → Fin 5) = ![a 0,a 1,a 2] := by funext i;fin_cases i <;> rfl
    change 2 ≤ longCount a at ha
    rw [e] at ha ⊢
    rcases check3 _ _ _ (a.strictMono (by decide : (0:Fin 3)<1)) (a.strictMono (by decide : (1:Fin 3)<2)) ha with h|h|h
    all_goals exact ⟨_,h⟩

private theorem five_weights {m : ℕ} (h : m=1 ∨ m=2) (bound : m+1 ≤ 5) :
    ∃ w, (∀ i, 0 < w i) ∧ ∀ i, potential (selected (intervalNodes bound)) w i=1 := by
  let q := decay
  have pos : 0 < q := decay_pos
  have lt : q < 1 := decay_lt
  rcases h with rfl|rfl
  · refine ⟨fun _ => 1/(1+q), fun _ => by positivity, ?_⟩
    intro i
    fin_cases i <;> norm_num [potential,selected,intervalNodes,kernel,cycleDist,offset,Fin.sum_univ_succ,Fin.le_def,q] <;>
      field_simp [show 1+decay≠0 by linarith [decay_pos]] <;> ring
  · refine ⟨![1/(1+q),(1-q)/(1+q),1/(1+q)], ?_, ?_⟩
    · intro i
      have sub : 0 < 1-q := sub_pos.mpr lt
      fin_cases i <;> simp <;> positivity
    · intro i
      fin_cases i <;> norm_num [potential,selected,intervalNodes,kernel,cycleDist,offset,Fin.sum_univ_succ,Fin.le_def,q] <;>
        field_simp [show 1+decay≠0 by linarith [decay_pos]] <;> ring

theorem five_strict {m : ℕ} (a : Nodes 5 m) (ha : 2 ≤ (long a).card) (signed : Bool) :
    value (selected (intervalNodes (node_count a))) signed < value (selected a) signed := by
  obtain ⟨e,inj,dom,⟨i,j,strict⟩⟩ := five_compare a ha
  obtain ⟨sz,pos⟩ := size_of_nonarc a ha
  let b := intervalNodes (node_count a)
  obtain ⟨w,wp,row⟩ := five_weights (by omega : m=1 ∨ m=2) (node_count a)
  have pd : boundedBelow (kernel decay (N:=5)) (3/10) := coercive (h:=2) (by decide)
  have cap := weighting_value (fun i j => kernel_symm decay (b i) (b j)) (by norm_num : (0:ℝ)<3/10)
    (restrict_bound pd b.toEmbedding) row signed (Or.inr (fun i => (wp i).le))
  have weak (x y) : w x * selected a (e x) (e y) * w y ≤ w x * selected b x y * w y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one decay_pos.le decay_lt.le (dom x y)) (wp x).le) (wp y).le
  have st : w i * selected a (e i) (e j) * w j < w i*selected b i j*w j :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ decay_pos decay_lt strict) (wp i)) (wp j)
  have strictE : Q (fun x y => selected a (e x) (e y)) w < Q (selected b) w :=
    sum_lt_sum (fun x _ => sum_le_sum (fun y _ => weak x y)) ⟨i,mem_univ _,
      sum_lt_sum (fun y _ => weak i y) ⟨j,mem_univ _,st⟩⟩
  let emb : Fin (m+1) ↪ Fin (m+1) := ⟨e,inj⟩
  have allowed : Allowed signed (push emb w) := Or.inr (fun y => by
    classical
    apply sum_nonneg
    intro i _
    split <;> first | exact (wp i).le | exact le_rfl)
  have other := le_csSup (scores_bdd (by norm_num : (0:ℝ)<3/10) (restrict_bound pd a.toEmbedding) signed)
    (show benefit (selected a) (push emb w) ∈ scores (selected a) signed from ⟨_,allowed,rfl⟩)
  change value (selected b) signed = total w at cap
  change value (selected b) signed < _
  rw [cap]
  have qw : Q (selected b) w = total w := by
    simp only [Q, ←mul_assoc, total]
    apply sum_congr rfl
    intro k _
    have h := row k
    change ∑ y,selected b k y * w y = 1 at h
    simpa [mul_sum,mul_assoc] using congrArg (fun z => w k*z) h
  change _ ≤ value (selected a) signed at other
  rw [benefit,push_Q,push_total] at other
  change 2*total w-Q (fun x y => selected a (e x) (e y)) w ≤ _ at other
  linarith

end PrimeCycleDiversity

end

/-! ## Sharp fixed-cardinality and sumset theorems -/

section
noncomputable section
namespace PrimeCycleDiversity
open Finset
open scoped Pointwise Fin.NatCast
variable {p m : ℕ} [NeZero p]

/-- Unit-scale exponential similarity for the undirected cycle graph. -/
def residueKernel (x y : ZMod p) := kernel decay ((ZMod.finEquiv p).symm x) ((ZMod.finEquiv p).symm y)

theorem residueKernel_eq_exp (x y : ZMod p) : residueKernel x y =
    Real.exp (-(cycleDist ((ZMod.finEquiv p).symm x) ((ZMod.finEquiv p).symm y) : ℝ)) := by
  simp [residueKernel,kernel,decay,←Real.exp_nat_mul]

def setValue (S : Finset (ZMod p)) (signed : Bool) :=
  value (fun x y : S => residueKernel x.val y.val) signed

def magnitude (S : Finset (ZMod p)) := setValue S true

def maximumDiversity (S : Finset (ZMod p)) :=
  PrimeCycleProbability.diversity (fun x y : S => residueKernel x.val y.val) Set.univ

def IsArc (S : Finset (ZMod p)) :=
  ∃ c : ZMod p, ∀ x, x ∈ S ↔ ∃ i : Fin S.card, c + (i.val : ZMod p) = x

private theorem complete_bound {n : ℕ}
    (dist : ∀ i j : Fin n, cycleDist i j = if i=j then 0 else 1) :
    boundedBelow (kernel (N:=n) decay) (3/10) := by
  classical
  intro w
  have term (i j : Fin n) :
      w i*kernel decay i j*w j = (if i=j then (1-decay)*w i^2 else 0) + decay*w i*w j := by
    by_cases h : i=j
    · subst j
      simp only [kernel,dist,eq_self,ite_true,pow_zero,mul_one]
      ring
    · simp only [kernel,dist,if_neg h,pow_one,zero_add]
      ring
  have eqn : Q (kernel decay) w = (1-decay)*(∑ i,w i^2) + decay*(∑ i,w i)^2 := by
    simp only [Q,term,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum]
    rw [←sum_mul,←mul_sum]
    ring
  rw [eqn]
  have gap : (3/10:ℝ) ≤ 1-decay := by linarith [decay_bounds.2]
  exact (mul_le_mul_of_nonneg_right gap (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (w i)))).trans
    (le_add_of_nonneg_right (mul_nonneg decay_pos.le (sq_nonneg (∑ i,w i))))

theorem prime_bound (hp : p.Prime) : boundedBelow (kernel (N:=p) decay) (3/10) := by
  rcases hp.eq_two_or_odd' with rfl|⟨h,rfl⟩
  · apply complete_bound
    decide +kernel
  · by_cases hh : 2 ≤ h
    · exact coercive hh
    · have h1 : h=1 := by have := hp.two_le;omega
      subst h
      apply complete_bound
      decide +kernel

private def subsetEmbedding (S : Finset (ZMod p)) : S ↪ Fin p :=
  ⟨fun x => (ZMod.finEquiv p).symm x.val,fun _ _ h => Subtype.ext ((ZMod.finEquiv p).symm.injective h)⟩

theorem magnitude_weighting (hp : p.Prime) (S : Finset (ZMod p)) :
    (∃ w : S → ℝ, ∀ i : S, (∑ j : S, residueKernel i.val j.val * w j)=1) ∧
    ∀ w : S → ℝ, (∀ i : S, (∑ j : S, residueKernel i.val j.val * w j)=1) →
      magnitude S = ∑ i,w i := by
  let K := fun x y : S => residueKernel x.val y.val
  have bd : boundedBelow K (3/10) := restrict_bound (prime_bound hp) (subsetEmbedding S)
  exact ⟨weighting_exists (by norm_num) bd,fun w hw =>
    weighting_value (fun _ _ => kernel_symm _ _ _) (by norm_num) bd hw true (Or.inl rfl)⟩

private theorem diversity_eq (S : Finset (ZMod p)) (hs : S.Nonempty) :
    maximumDiversity S = setValue S false := by
  haveI : Nonempty S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  exact (probability_value (fun _ _ => pow_pos decay_pos _)).symm

private theorem values_monotone (hp : p.Prime) {S T : Finset (ZMod p)} (h : S ⊆ T) (b : Bool) :
    setValue S b ≤ setValue T b := by
  let e : S ↪ T := ⟨fun x => ⟨x.val,h x.property⟩,fun _ _ eqn => Subtype.ext (congrArg (fun z : T => z.val) eqn)⟩
  exact value_mono (by norm_num : (0:ℝ)<3/10) (restrict_bound (prime_bound hp) (subsetEmbedding T)) e b

private theorem strict_nonarc (hp : p.Prime) (a : Nodes p m) (ha : 2 ≤ (long a).card) (b : Bool) :
    value (selected (intervalNodes (node_count a))) b < value (selected a) b := by
  obtain ⟨sz,pos⟩ := size_of_nonarc a ha
  rcases hp.eq_two_or_odd' with rfl|⟨h,rfl⟩
  · omega
  · have hh : 2 ≤ h := by omega
    by_cases h5 : 5 ≤ h
    · exact (large_arc h5 sz b).trans_le ((second_gap a ha).trans (value_lower hh a b))
    · have ho : h=2 ∨ h=3 ∨ h=4 := by omega
      rcases ho with rfl|rfl|rfl
      · exact five_strict a ha b
      · exact (seven_arc sz pos b).trans_le ((second_gap a ha).trans (value_lower hh a b))
      · exact ((by decide : ¬Nat.Prime (2*4+1)) hp).elim

private theorem residue_nat (i : Fin p) : (ZMod.finEquiv p) i = (i.val : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (Fin.cast_val_eq_self i).symm

private theorem translate_kernel (c x y : ZMod p) :
    residueKernel (c+x) (c+y) = residueKernel x y := by
  simp only [residueKernel, map_add, kernel_radial,add_sub_add_left_eq_sub]

private theorem param_value {k : ℕ} (S : Finset (ZMod p)) (g : Fin k → ZMod p)
    (inj : Function.Injective g) (rep : ∀ x, x ∈ S ↔ ∃ i, g i=x) (b : Bool) :
    setValue S b = value (fun i j => residueKernel (g i) (g j)) b := by
  let e : Fin k ≃ S := Equiv.ofBijective
    (fun i => ⟨g i,(rep _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h), fun y => by
      obtain ⟨i,hi⟩ := (rep _).mp y.property
      exact ⟨i,Subtype.ext hi⟩⟩
  exact (relabel_value (fun x y : S => residueKernel x.val y.val) e b).symm

private theorem sorted_rep (S : Finset (ZMod p)) (size : S.card=m+1) :
    ∃ a : Nodes p m, ∀ x, x ∈ S ↔ ∃ i, (ZMod.finEquiv p) (a i)=x := by
  let T := S.map (ZMod.finEquiv p).symm.toEquiv.toEmbedding
  have len : T.card=m+1 := by simpa [T] using size
  let a := T.orderEmbOfFin len
  refine ⟨a,fun x => ?_⟩
  have iff_mem : (ZMod.finEquiv p).symm x ∈ T ↔ x ∈ S := by simp [T]
  rw [←iff_mem]
  change (ZMod.finEquiv p).symm x ∈ (T : Set (Fin p)) ↔ _
  rw [←T.range_orderEmbOfFin len]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(ZMod.finEquiv p).eq_symm_apply.mp hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,(ZMod.finEquiv p).eq_symm_apply.mpr hi⟩

private theorem translated_value (S : Finset (ZMod p)) (bound : m+1 ≤ p) (c : ZMod p)
    (rep : ∀ x, x ∈ S ↔ ∃ i : Fin (m+1), c+(i.val : ZMod p)=x) (b : Bool) :
    setValue S b = value (selected (intervalNodes bound)) b := by
  let a := intervalNodes bound
  have idn (i : Fin (m+1)) : (ZMod.finEquiv p) (a i) = (i.val : ZMod p) := residue_nat _
  have inj : Function.Injective (fun i : Fin (m+1) => c+(i.val : ZMod p)) := by
    intro i j e
    apply a.injective
    apply (ZMod.finEquiv p).injective
    simpa only [idn] using add_left_cancel e
  rw [param_value S _ inj rep]
  congr 1
  funext i j
  rw [translate_kernel,←idn i,←idn j]
  simp [residueKernel,selected,a]

private theorem canonical_value (bound : m+1 ≤ p) (b : Bool) :
    setValue (arc p (m+1)) b = value (selected (intervalNodes bound)) b := by
  apply translated_value _ bound 0 _ b
  intro x
  simp only [arc,mem_image,mem_range,zero_add]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨i.val,i.isLt,e⟩⟩

private theorem consecutive_set (S : Finset (ZMod p)) (size : S.card=m+1) (a : Nodes p m)
    (rep : ∀ x, x ∈ S ↔ ∃ i, (ZMod.finEquiv p) (a i)=x) (h : IsConsecutive a) : IsArc S := by
  obtain ⟨s,hs⟩ := h
  refine ⟨(ZMod.finEquiv p) (a s),?_⟩
  rw [size]
  intro x
  rw [rep]
  have step (i : Fin (m+1)) : (ZMod.finEquiv p) (a (s+i)) =
      (ZMod.finEquiv p) (a s) + (i.val : ZMod p) := by
    rw [hs,map_add,residue_nat (Nat.cast i.val : Fin p),Fin.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le (node_count a))]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j-s,by simpa using (step (j-s)).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨s+i, step i⟩

theorem fixed_cardinality (hp : p.Prime) (S : Finset (ZMod p)) (hs : S.Nonempty) (b : Bool) :
    setValue (arc p S.card) b ≤ setValue S b ∧
    (setValue (arc p S.card) b = setValue S b ↔ IsArc S) := by
  obtain ⟨m,size⟩ : ∃ m, S.card=m+1 := ⟨S.card-1,by have := hs.card_pos;omega⟩
  obtain ⟨a,rep⟩ := sorted_rep S size
  have sel := param_value S _ ((ZMod.finEquiv p).injective.comp a.injective) rep b
  simp only [residueKernel,Function.comp_apply,RingEquiv.symm_apply_apply] at sel
  change setValue S b = value (selected a) b at sel
  have bound := node_count a
  have back : IsArc S → setValue (arc p S.card) b = setValue S b := by
    rintro ⟨c,hc⟩
    rw [size] at hc ⊢
    rw [canonical_value bound,translated_value S bound c hc]
  by_cases small : (long a).card ≤ 1
  · have geom := consecutive_of_small a small
    have arcs := consecutive_set S size a rep geom
    exact ⟨(back arcs).le,⟨fun _ => arcs,back⟩⟩
  · have lt : setValue (arc p S.card) b < setValue S b := by
      rw [size,canonical_value bound,sel]
      exact strict_nonarc hp a (by omega) b
    exact ⟨lt.le,⟨fun h => (lt.ne h).elim,back⟩⟩

private theorem arc_nonempty {k : ℕ} (hk : 0 < k) : (arc p k).Nonempty :=
  (nonempty_range_iff.mpr (Nat.ne_of_gt hk)).image _

theorem fixed_cardinality_invariants (hp : p.Prime) (S : Finset (ZMod p)) (hs : S.Nonempty) :
    magnitude (arc p S.card) ≤ magnitude S ∧ maximumDiversity (arc p S.card) ≤ maximumDiversity S ∧
    (magnitude (arc p S.card) = magnitude S ↔ IsArc S) ∧
    (maximumDiversity (arc p S.card) = maximumDiversity S ↔ IsArc S) := by
  rw [diversity_eq S hs,diversity_eq _ (arc_nonempty hs.card_pos)]
  exact ⟨(fixed_cardinality hp S hs true).1,(fixed_cardinality hp S hs false).1,
    (fixed_cardinality hp S hs true).2,(fixed_cardinality hp S hs false).2⟩

theorem sumset_extremality (hp : p.Prime) (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty) :
    magnitude (arc p A.card + arc p B.card) ≤ magnitude (A+B) ∧
    maximumDiversity (arc p A.card + arc p B.card) ≤ maximumDiversity (A+B) := by
  have cmp (b : Bool) := sumset_reduction hp (fun S => setValue S b)
    (fun k l h => values_monotone hp (arc_mono p h) b) (fun S hs => (fixed_cardinality hp S hs b).1) A B ha hb
  rw [diversity_eq _ (ha.add hb),diversity_eq _ ((arc_nonempty ha.card_pos).add (arc_nonempty hb.card_pos))]
  exact ⟨cmp true,cmp false⟩

end PrimeCycleDiversity

end
