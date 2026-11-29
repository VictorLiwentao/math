module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Interval
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

section
namespace IndependenceRoots
open Polynomial
def Stable (P : ℝ[X]) := ∀ z : ℂ, aeval z P=0 → z.re≤0
def Minor (A : ℝ[X]) := 0≤A.coeff 0 ∧ 0≤A.coeff 1 ∧
  0≤A.coeff 1*A.coeff 2-A.coeff 0*A.coeff 3
theorem minor_mul {A B : ℝ[X]} (a : Minor A) (b : Minor B) : Minor (A*B) := by
  obtain ⟨a0,a1,ad⟩ := a
  obtain ⟨b0,b1,bd⟩ := b
  unfold Minor
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.reduceSub,zero_add,Nat.zero_sub,Nat.sub_zero]
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [mul_nonneg (sq_nonneg (A.coeff 0)) bd,mul_nonneg (sq_nonneg (B.coeff 0)) ad,
    mul_nonneg (mul_nonneg a1 b1) (add_nonneg (mul_nonneg a1 b0) (mul_nonneg a0 b1))]
theorem minor_factor {P : ℝ[X]} (a : 0≤P.leadingCoeff) (b : 0≤P.reverse.coeff 1)
    (c : 0≤P.reverse.coeff 2) (hi : P.natDegree≤2) : Minor P.reverse := by
  have z : P.reverse.coeff 3=0 := coeff_eq_zero_of_natDegree_lt (by have := P.reverse_natDegree_le; omega)
  exact ⟨by simpa using a,b,by rw [z,mul_zero,sub_zero]; exact mul_nonneg b c⟩
theorem lin_minor (r : ℝ) (s : r≤0) : Minor (X-C r).reverse := by
  have nd := natDegree_X_sub_C r
  apply minor_factor
  · simp
  · rw [coeff_reverse,nd,revAt_le (by decide)]
    simpa using s
  · rw [coeff_eq_zero_of_natDegree_lt (by have := (X-C r).reverse_natDegree_le; omega)]
  · omega
theorem quad_data (b c : ℝ) : (X^2+C b*X+C c).natDegree=2 ∧ (X^2+C b*X+C c).Monic := by
  have nd : (X^2+C b*X+C c).natDegree=2 := by compute_degree <;> norm_num
  refine ⟨nd,?_⟩
  change (X^2+C b*X+C c).coeff _=1
  rw [nd]; simp [coeff_add,coeff_mul_X,coeff_X_pow,coeff_C]
theorem quad_minor (b c : ℝ) (h : 0≤b) (g : 0≤c) : Minor (X^2+C b*X+C c).reverse := by
  obtain ⟨nd,m⟩ := quad_data b c
  apply minor_factor
  · rw [m.leadingCoeff]; norm_num
  · rw [coeff_reverse,nd,revAt_le (by decide)]
    simpa [coeff_add,coeff_X_pow,coeff_C,coeff_mul_X] using h
  · rw [coeff_reverse,nd,revAt_le (by decide)]
    simpa using g
  · omega
theorem stable_minor (P : ℝ[X]) (positive : 0<P.leadingCoeff) (stable : Stable P) : Minor P.reverse := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have nz : P≠0 := fun e => by simp [e] at positive
    by_cases zero : n=0
    · have pc : C (P.coeff 0)=P := eq_C_of_natDegree_eq_zero (hd.trans zero) |>.symm
      rw [←pc,reverse_C]
      have pos : 0≤P.coeff 0 := by simpa [leadingCoeff,hd,zero] using positive.le
      simpa [Minor,coeff_C] using pos
    have root : ∃ z : ℂ, aeval z P=0 := IsAlgClosed.exists_aeval_eq_zero _ P (by
      intro e
      have := natDegree_eq_of_degree_eq_some (show P.degree=(0:ℕ) from e)
      omega)
    obtain ⟨z,hz⟩ := root
    have sr := stable z hz
    have combine (A : ℝ[X]) (am : A.Monic) (pd : 0<A.natDegree) (amin : Minor A.reverse) (div : A∣P) :
        Minor P.reverse := by
      obtain ⟨B,eq⟩ := div
      have bn : B≠0 := by rintro rfl; simp [eq] at nz
      have deg := natDegree_mul am.ne_zero bn
      rw [←eq,hd] at deg
      have bp : 0<B.leadingCoeff := by simpa [eq,leadingCoeff_mul,am.leadingCoeff] using positive
      have bs : Stable B := fun t ht => stable t (by simp [eq,ht])
      rw [eq,reverse_mul_of_domain]
      exact minor_mul amin (ih B.natDegree (by omega) B bp bs rfl)
    by_cases real : z.im=0
    · apply combine (X-C z.re) (monic_X_sub_C _) (by simp) (lin_minor _ sr)
      apply dvd_iff_isRoot.mpr
      apply Complex.ofReal_injective
      have ez : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [real])
      have hr : aeval (algebraMap ℝ ℂ z.re) P=0 := ez.symm ▸ hz
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hr
      simpa only [Complex.coe_algebraMap,Complex.ofReal_zero] using hr
    · have form : X^2-C (2*z.re)*X+C (‖z‖^2) = X^2+C (-(2*z.re))*X+C (‖z‖^2) := by simp; ring
      obtain ⟨deg,m⟩ := quad_data (-(2*z.re)) (‖z‖^2)
      apply combine _ m (by omega) (quad_minor _ _ (by linarith) (sq_nonneg _))
      rw [←form]
      exact quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hz real

/-- Failure of the second leading Hurwitz minor forces a right-half-plane root. -/
theorem right_root {P : ℝ[X]} (pos : 0<P.leadingCoeff) (k : ℕ) (deg : P.natDegree=k) (three : 3≤k)
    (bad : P.coeff (k-1)*P.coeff (k-2)<P.coeff k*P.coeff (k-3)) :
    ∃ z : ℂ, aeval z P=0 ∧ 0<z.re := by
  by_contra! none
  have h := (stable_minor P pos none).2.2
  simp only [coeff_reverse,deg,revAt_le (by omega : 1≤k),revAt_le (by omega : 2≤k),
    revAt_le three,revAt_le (Nat.zero_le _),Nat.sub_zero] at h
  linarith
end IndependenceRoots
end
section
namespace IndependenceRoots

variable {E : Type} [Fintype E] [DecidableEq E]
abbrev Sample (E : Type) := E → Bool
def probWeight (q : ℝ) (g : Sample E) := ∏ e, if g e then q else 1-q
def mass (q : ℝ) (A : Finset (Sample E)) := ∑ g∈A,probWeight q g
def cylinder (S : Finset E) := Finset.univ.filter (fun g : Sample E => ∀ e∈S, g e=true)

@[simp] theorem mem_cylinder {S : Finset E} {g : Sample E} : g∈cylinder S ↔ ∀ e∈S,g e=true := by simp [cylinder]
theorem cylinder_inter (S T : Finset E) : cylinder S∩cylinder T=cylinder (S∪T) := by
  ext g; simp only [Finset.mem_inter,mem_cylinder,Finset.forall_mem_union]

@[simp] theorem cylinder_empty : cylinder (∅ : Finset E)=Finset.univ := by ext; simp
theorem weight_nonneg {q : ℝ} (h : q∈Set.Icc 0 1) (g : Sample E) : 0≤probWeight q g := by
  apply Finset.prod_nonneg; intro e he; split <;> linarith [h.1,h.2]
theorem mass_mono {q : ℝ} (h : q∈Set.Icc 0 1) {A B : Finset (Sample E)} (sub : A⊆B) :
    mass q A≤mass q B := Finset.sum_le_sum_of_subset_of_nonneg sub fun g _ _ => weight_nonneg h g
theorem mass_union_le {q : ℝ} (h : q∈Set.Icc 0 1) (A B : Finset (Sample E)) :
    mass q (A∪B)≤mass q A+mass q B := by
  have e := Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=probWeight q)
  have pos : 0≤mass q (A∩B) := Finset.sum_nonneg fun _ _ => weight_nonneg h _
  unfold mass at *; linarith
theorem mass_split (q : ℝ) (A B : Finset (Sample E)) : mass q (A\B)+mass q (A∩B)=mass q A := by
  rw [mass,mass,mass,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
theorem mass_cylinder (q : ℝ) (S : Finset E) : mass q (cylinder S)=q^S.card := by
  classical
  let L (e : E) (b : Bool) : ℝ := if e∈S ∧ b=false then 0 else if b then q else 1-q
  have one (g : Sample E) : (if g∈cylinder S then probWeight q g else 0)=∏ e,L e (g e) := by
    by_cases good : g∈cylinder S
    · rw [if_pos good]; apply Finset.prod_congr rfl; intro e _
      by_cases eS : e∈S
      · simp [L,eS,mem_cylinder.mp good e eS]
      · simp [L,eS]
    · rw [if_neg good]
      obtain ⟨e,mem,bad⟩ : ∃ e∈S,g e≠true := by simpa using good
      symm; apply Finset.prod_eq_zero (Finset.mem_univ e); simp [L,mem,Bool.eq_false_of_not_eq_true bad]
  have row (e : E) : ∑ b : Bool,L e b=if e∈S then q else 1 := by by_cases h : e∈S <;> simp [L,h]
  calc
    _ = ∑ g : Sample E, if g∈cylinder S then probWeight q g else 0 := by simp only [mass,Fintype.sum_ite_mem]
    _ = ∑ g : Sample E, ∏ e,L e (g e) := Finset.sum_congr rfl fun g _ => one g
    _ = ∏ e,∑ b : Bool,L e b := (Fintype.prod_sum _).symm
    _ = _ := by simp only [row,Fintype.prod_ite_mem,Finset.prod_const]
theorem mass_univ (q : ℝ) : mass q (Finset.univ : Finset (Sample E))=1 := by simpa using mass_cylinder q (∅:Finset E)

variable {I : Type} [DecidableEq I]
def noneOf (C : I → Finset E) (T : Finset I) : Finset (Sample E) :=
  Finset.univ.filter (fun g => ∀ i∈T,g∉cylinder (C i))

@[simp] theorem mem_none {C : I → Finset E} {T : Finset I} {g : Sample E} :
    g∈noneOf C T ↔ ∀ i∈T,g∉cylinder (C i) := by simp [noneOf]

@[simp] theorem none_empty (C : I → Finset E) : noneOf C ∅=Finset.univ := by ext; simp
theorem none_insert (C : I → Finset E) (i : I) (T : Finset I) :
    noneOf C (insert i T)=noneOf C T\cylinder (C i) := by ext; simp [and_comm]

/-- All edge-disjoint cylinders jointly generate events independent of the
planted set S. The members of the family may overlap one another. -/
theorem disjoint_avoid (q : ℝ) (S : Finset E) (C : I → Finset E) (T : Finset I)
    (avoid : ∀ i∈T,Disjoint S (C i)) (D : Finset E) (dis : Disjoint S D) :
    mass q (cylinder (S∪D)∩noneOf C T)=q^S.card*mass q (cylinder D∩noneOf C T) := by
  classical
  induction T using Finset.induction_on generalizing D with
  | empty => simp [mass_cylinder,Finset.card_union_of_disjoint dis,pow_add]
  | @insert i T hi ih =>
    have di := avoid i (Finset.mem_insert_self _ _)
    have dT : ∀ j∈T,Disjoint S (C j) := fun _ h => avoid _ (Finset.mem_insert_of_mem h)
    have old := ih dT D dis
    have both := ih dT (D∪C i) (Finset.disjoint_union_right.mpr ⟨dis,di⟩)
    have split (A : Finset E) :
        mass q (cylinder A∩noneOf C (insert i T)) + mass q (cylinder (A∪C i)∩noneOf C T) =
          mass q (cylinder A∩noneOf C T) := by
      convert mass_split q (cylinder A∩noneOf C T) (cylinder (C i)) using 2
      · congr 1; ext; simp [none_insert]; tauto
      · congr 1; ext; simp only [←cylinder_inter,Finset.mem_inter]; tauto
    have h₁ := split (S∪D)
    have h₂ := congrArg (q^S.card * ·) (split D)
    rw [Finset.union_assoc] at h₁
    linarith
def cost (q : ℝ) (C : I → Finset E) (i j : I) := if i≠j ∧ ¬Disjoint (C i) (C j) then q^(C i∪C j).card else 0

/-- A finite upper bound on the probability that no candidate appears,
with an additive correction only for pairs sharing an underlying edge. -/
theorem no_hit_bound {q : ℝ} (hq : q∈Set.Icc 0 1) (C : I → Finset E) (T : Finset I) :
    mass q (noneOf C T)≤ (∏ i∈T,(1-q^(C i).card))+∑ i∈T,∑ j∈T,cost q C i j := by
  classical
  have cost0 (i j) : 0≤cost q C i j := by unfold cost; split <;> first | exact pow_nonneg hq.1 _ | exact le_rfl
  induction T using Finset.induction_on with
  | empty => simp [mass_univ]
  | @insert i T hi ih =>
    let U := T.filter (fun j => Disjoint (C i) (C j))
    let B := T.filter (fun j => ¬Disjoint (C i) (C j))
    let S := cylinder (C i)
    let N := noneOf C T
    have ind : mass q (S∩noneOf C U)=q^(C i).card*mass q (noneOf C U) := by
      simpa [S] using disjoint_avoid q (C i) C U (fun j hj => (Finset.mem_filter.mp hj).2) ∅ (by simp)
    have sub : N⊆noneOf C U := fun g h => mem_none.mpr fun j J => mem_none.mp h j (Finset.mem_filter.mp J).1
    have containment : S∩noneOf C U ⊆ (N∩S)∪B.biUnion (fun j => S∩cylinder (C j)) := by
      intro g hg
      by_cases yes : g∈N
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨yes,(Finset.mem_inter.mp hg).1⟩)
      · obtain ⟨j,inside,seen⟩ : ∃ j∈T,g∈cylinder (C j) := by simpa [N] using yes
        have bad : ¬Disjoint (C i) (C j) := fun d => (mem_none.mp (Finset.mem_inter.mp hg).2 j (Finset.mem_filter.mpr ⟨inside,d⟩)) seen
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨inside,bad⟩,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hg).1,seen⟩⟩)
    have boundB : ∀ (D : Finset I), mass q (D.biUnion (fun j => S∩cylinder (C j))) ≤ ∑ j∈D,q^(C i∪C j).card := by
      intro D; induction D using Finset.induction_on with
      | empty => simp [mass]
      | insert j D hj ih =>
        simp only [Finset.biUnion_insert,Finset.sum_insert hj]
        apply (mass_union_le hq _ _).trans
        simpa only [S,cylinder_inter,mass_cylinder] using add_le_add_right ih (q^(C i∪C j).card)
    have cov := (mass_mono hq containment).trans ((mass_union_le hq _ _).trans (add_le_add_right (boundB B) _))
    have bc : (∑ j∈B,q^(C i∪C j).card)=∑ j∈T,cost q C i j := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl
      intro j hj
      have ne : i≠j := fun e => hi (e ▸ hj)
      simp [cost,ne]
    rw [ind,bc] at cov
    have pick := (mul_le_mul_of_nonneg_left (mass_mono hq sub) (pow_nonneg hq.1 _)).trans cov
    have split := mass_split q N S
    rw [none_insert,Finset.prod_insert hi]
    change mass q (N\S)≤_
    have qmax := (pow_le_one₀ hq.1 hq.2 : q^(C i).card≤1)
    have step := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr qmax)
    have grow (j) : ∑ l∈T,cost q C j l ≤ ∑ l∈insert i T,cost q C j l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun l _ _ => cost0 j l
    have inc := Finset.sum_le_sum (fun j (_ : j∈T) => grow j)
    rw [Finset.sum_insert hi]
    have ci := grow i
    have nonneg : 0≤∑ j∈T,∑ l∈T,cost q C j l := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => cost0 j l))
    change (1-q^(C i).card)*mass q N ≤_ at step
    nlinarith [mul_nonneg (pow_nonneg hq.1 (C i).card) nonneg]
end IndependenceRoots
end
section
namespace IndependenceRoots

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exactly one Bernoulli coordinate for each unordered pair of different vertices. -/
abbrev Edge (V : Type) [DecidableEq V] := {e : Finset V // e.card=2}
def inside (S : Finset V) : Finset (Edge V) := Finset.univ.filter (fun e => e.val⊆S)
def level (V : Type) [Fintype V] [DecidableEq V] (s : ℕ) := (Finset.univ : Finset V).powersetCard s

@[simp] theorem level_mem (S : Finset V) (s : ℕ) : S∈level V s ↔ S.card=s := by simp [level]
@[simp] theorem level_card (s : ℕ) : (level V s).card=(Fintype.card V).choose s := by simp [level]

@[simp] theorem inside_card (S : Finset V) : (inside S).card=S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_bij (fun (e : Edge V) _ => e.val)
  · intro e he; exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,e.property⟩
  · intro _ _ _ _ eq; exact Subtype.ext eq
  · intro x hx
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hx
    exact ⟨⟨x,sz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,rfl⟩
theorem inside_inter (S T : Finset V) : inside S ∩ inside T=inside (S∩T) := by
  ext; simp [inside,Finset.subset_inter_iff]
theorem union_edge_card {S T : Finset V} {s} (a : S.card=s) (b : T.card=s) :
    (inside S∪inside T).card=2*s.choose 2-(S∩T).card.choose 2 := by
  have h := Finset.card_union_add_card_inter (inside S) (inside T)
  rw [inside_inter,inside_card,inside_card,inside_card,a,b] at h; omega
theorem overlap_card (S : Finset V) {s l : ℕ} (hs : S.card=s) (ll : l≤s) :
    ((level V s).filter (fun T => (S∩T).card=l)).card=s.choose l*(Fintype.card V-s).choose (s-l) := by
  classical
  let P := S.powersetCard l ×ˢ Sᶜ.powersetCard (s-l)
  have union_image : ((level V s).filter (fun T => (S∩T).card=l)) = P.image (fun x => x.1∪x.2) := by
    ext T; constructor
    · intro h
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp h
      have sT := (level_mem _ _).mp mem
      let A := S∩T
      let B := T\S
      have eb : B.card=s-l := by have := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm T S] at this; dsimp [B]; omega
      refine Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,eq⟩,
        Finset.mem_powersetCard.mpr ⟨fun b m => Finset.mem_compl.mpr (Finset.mem_sdiff.mp m).2,eb⟩⟩,?_⟩
      ext x; simp [A,B]; tauto
    · intro h
      obtain ⟨⟨A,B⟩,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,b⟩ := Finset.mem_product.mp m
      obtain ⟨sa,ca⟩ := Finset.mem_powersetCard.mp a
      obtain ⟨sb,cb⟩ := Finset.mem_powersetCard.mp b
      have d : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy => Finset.mem_compl.mp (sb hy) (sa hx))
      have eq : S∩(A∪B)=A := by
        ext x
        simp only [Finset.mem_inter,Finset.mem_union]
        constructor <;> intro p
        · exact p.2.resolve_right fun b => Finset.mem_compl.mp (sb b) p.1
        · exact ⟨sa p,Or.inl p⟩
      exact Finset.mem_filter.mpr ⟨(level_mem _ _).mpr (by rw [Finset.card_union_of_disjoint d,ca,cb];omega),by change (S∩(A∪B)).card=l;rw [eq];exact ca⟩
  rw [union_image,Finset.card_image_of_injOn]
  · simp [P,Finset.card_compl,hs]
  · intro x hx y hy eq
    have split (z : Finset V × Finset V) (hz : z∈P) :
        S∩(z.1∪z.2)=z.1 ∧ (z.1∪z.2)\S=z.2 := by
      obtain ⟨p,q⟩ := Finset.mem_product.mp hz
      have a := (Finset.mem_powersetCard.mp p).1
      have b := (Finset.mem_powersetCard.mp q).1
      constructor <;> ext v <;> simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
      · exact ⟨fun h => h.2.resolve_right (fun m => Finset.mem_compl.mp (b m) h.1),fun h => ⟨a h,Or.inl h⟩⟩
      · exact ⟨fun h => h.1.resolve_left (fun m => h.2 (a m)),fun h => ⟨Or.inr h,Finset.mem_compl.mp (b h)⟩⟩
    have xeq := split x hx
    change x.1∪x.2=y.1∪y.2 at eq
    rw [eq] at xeq
    exact Prod.ext (xeq.1.symm.trans (split y hy).1) (xeq.2.symm.trans (split y hy).2)
def X (s : ℕ) (g : Sample (Edge V)) := ((level V s).filter (fun S => g∈cylinder (inside S))).card
def mean (n s : ℕ) (q : ℝ) := (n.choose s:ℝ)*q^(s.choose 2)
def jointSum (n s l : ℕ) (q : ℝ) := (n.choose s:ℝ)*(s.choose l:ℝ)*((n-s).choose (s-l):ℕ)*q^(2*s.choose 2-l.choose 2)
def expect {E : Type} [Fintype E] [DecidableEq E] (q : ℝ) (v : Sample E → ℝ) := ∑ g,probWeight q g*v g
theorem X_sum (s : ℕ) (g : Sample (Edge V)) : (X s g:ℝ)=∑ S∈level V s, if g∈cylinder (inside S) then 1 else 0 := by
  simp [X]
theorem firstMoment (s : ℕ) (q : ℝ) : expect q (fun g : Sample (Edge V) => (X s g:ℝ))=mean (Fintype.card V) s q := by
  classical
  unfold expect
  simp_rw [X_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ S∈level V s,q^(s.choose 2) := by
      apply Finset.sum_congr rfl
      intro S h
      have e := mass_cylinder q (inside S)
      rw [inside_card,(level_mem _ _).mp h] at e
      convert e using 1
      simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_mem,mass]
    _ = _ := by simp [mean]
end IndependenceRoots
end
section
namespace IndependenceRoots

variable {V : Type} [Fintype V] [DecidableEq V]
def off (n s : ℕ) (q : ℝ) := ∑ l∈Finset.Ico 2 s,jointSum n s l q
theorem restricted_cost (s : ℕ) (q : ℝ) {S T : Finset V} (hs : S.card=s) (ht : T.card=s) :
    cost q inside S T = if (S∩T).card∈Finset.Ico 2 s then q^(2*s.choose 2-(S∩T).card.choose 2) else 0 := by
  have cl : (S∩T).card≤s := hs ▸ Finset.card_le_card Finset.inter_subset_left
  have eq : S=T ↔ (S∩T).card=s := by
    constructor
    · rintro rfl; simpa
    · intro h
      have a := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁:=S) (s₂:=T)) (by omega)
      have b := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=S) (s₂:=T)) (by omega)
      exact a.symm.trans b
  have pos : ¬Disjoint (inside S) (inside T) ↔ 2≤(S∩T).card := by
    rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero,inside_inter,inside_card]
    exact Nat.choose_ne_zero_iff
  have test : (S≠T ∧ ¬Disjoint (inside S) (inside T)) ↔ (S∩T).card∈Finset.Ico 2 s := by
    rw [ne_eq,not_congr eq,pos,Finset.mem_Ico]; omega
  simp only [cost,test,union_edge_card hs ht]
theorem full_cost (q : ℝ) (s : ℕ) :
    (∑ S∈level V s,∑ T∈level V s,cost q inside S T)=off (Fintype.card V) s q := by
  classical
  let n := Fintype.card V
  let J (l : ℕ) : ℝ := (s.choose l:ℝ)*((n-s).choose (s-l):ℝ)*q^(2*s.choose 2-l.choose 2)
  have row (S : Finset V) (hs : S∈level V s) :
      (∑ T∈level V s,cost q inside S T)= ∑ l∈Finset.Ico 2 s,J l := by
    have range (T : Finset V) (_ : T∈level V s) : (S∩T).card∈Finset.range (s+1) :=
      Finset.mem_range.mpr (by have := Finset.card_le_card (Finset.inter_subset_left (s₁:=S) (s₂:=T)); rw [(level_mem _ _).mp hs] at this;omega)
    rw [←Finset.sum_fiberwise_of_maps_to range]
    calc
      _ = ∑ l∈Finset.range (s+1), if l∈Finset.Ico 2 s then J l else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        have ll := Finset.mem_range.mp hl
        calc
          _ = ∑ _T∈(level V s).filter (fun T => (S∩T).card=l), if l∈Finset.Ico 2 s then q^(2*s.choose 2-l.choose 2) else 0 := by
            apply Finset.sum_congr rfl
            intro T mem; obtain ⟨t,e⟩ := Finset.mem_filter.mp mem
            rw [restricted_cost _ _ ((level_mem _ _).mp hs) ((level_mem _ _).mp t),e]
          _ = _ := by
            rw [Finset.sum_const,overlap_card _ ((level_mem _ _).mp hs) (by omega)]
            by_cases mem : l∈Finset.Ico 2 s <;> simp [mem,J,n,nsmul_eq_mul,mul_assoc]
      _ = _ := by
        rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr]
        intro l hl; exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hl).2;omega)
  rw [Finset.sum_congr rfl row,Finset.sum_const,level_card,nsmul_eq_mul,Finset.mul_sum]
  unfold off
  apply Finset.sum_congr rfl
  intro l _; dsimp [J,jointSum,n];ring
theorem secondMoment (s : ℕ) {q : ℝ} (hq : q∈Set.Icc 0 1) :
    expect q (fun g : Sample (Edge V) => (X s g:ℝ)^2) ≤
       mean (Fintype.card V) s q^2+mean (Fintype.card V) s q+off (Fintype.card V) s q := by
  classical
  let L := level V s
  let C := @inside V _ _
  let p := q^(s.choose 2)
  have p0 : 0≤p := pow_nonneg hq.1 _
  have e : expect q (fun g : Sample (Edge V) => (X s g:ℝ)^2)=∑ S∈L,∑ T∈L,q^(C S∪C T).card := by
    unfold expect
    simp_rw [pow_two,X_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [←mass_cylinder,←cylinder_inter]
    calc
      _ = ∑ g : Sample (Edge V), if g∈cylinder (C S)∩cylinder (C T) then probWeight q g else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases a : g∈cylinder (C S) <;> by_cases b : g∈cylinder (C T) <;>
          simp only [C] at * <;> simp only [Finset.mem_inter,a,b,and_true,true_and,and_false,false_and,if_true,if_false,mul_zero,zero_mul,mul_one]
      _ = _ := Fintype.sum_ite_mem _ _
  have per (S T : Finset V) (hs : S∈L) (ht : T∈L) :
      q^(C S∪C T).card ≤ p*p+(if S=T then p else 0)+cost q C S T := by
    have a : (C S).card=s.choose 2 := by simp [C,(level_mem _ _).mp hs]
    have b : (C T).card=s.choose 2 := by simp [C,(level_mem _ _).mp ht]
    by_cases eq : S=T
    · subst T; simp [a,p,cost]; positivity
    by_cases d : Disjoint (C S) (C T)
    · simp [d,eq,cost,Finset.card_union_of_disjoint d,a,b,pow_add,p]
    · simp [d,eq,cost]; positivity
  rw [e,←full_cost (V:=V) q s]
  calc
    _ ≤ ∑ S∈L,∑ T∈L,(p*p+(if S=T then p else 0)+cost q C S T) :=
      Finset.sum_le_sum fun S hs => Finset.sum_le_sum fun T ht => per S T hs ht
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      have diag (S : Finset V) (hs : S∈L) : (∑ T∈L, if S=T then p else 0)=p := by simp [eq_comm,hs]
      rw [Finset.sum_congr rfl diag,Finset.sum_const,nsmul_eq_mul]
      simp [L,C,p,mean];ring
theorem no_max_set (s : ℕ) {q : ℝ} (hq : q∈Set.Icc 0 1) :
    mass q (noneOf (@inside V _ _) (level V s)) ≤ Real.exp (-(mean (Fintype.card V) s q))+off (Fintype.card V) s q := by
  have collision := no_hit_bound hq (@inside V _ _) (level V s)
  rw [full_cost] at collision
  apply collision.trans
  apply add_le_add_left
  have prod : (∏ S∈level V s,(1-q^(inside S).card))=(1-q^(s.choose 2))^(Fintype.card V).choose s := by
    rw [←level_card (V:=V),←Finset.prod_const]
    exact Finset.prod_congr rfl fun S hs => by rw [inside_card,(level_mem _ _).mp hs]
  rw [prod]
  have lim := Real.add_one_le_exp (-q^(s.choose 2))
  calc
    _ ≤ (Real.exp (-q^(s.choose 2)))^((Fintype.card V).choose s) := by
      apply pow_le_pow_left₀ (by have := pow_le_one₀ hq.1 hq.2 (n:=s.choose 2);linarith)
      linarith
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; unfold mean;ring
end IndependenceRoots
end
section
namespace IndependenceRoots
open Polynomial

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The independence polynomial of the graph. A true coordinate means its
unordered pair is missing, so S is independent exactly on cylinder (inside S). -/
noncomputable def independencePolynomial (g : Sample (Edge V)) : ℝ[X] :=
  ∑ j∈Finset.range (Fintype.card V + 1), Polynomial.monomial j ((IndependenceRoots.X j g):ℝ)
theorem coeff_independence (g : Sample (Edge V)) (j : ℕ) :
    (independencePolynomial g).coeff j=(IndependenceRoots.X j g:ℝ) := by
  classical
  by_cases bound : j≤Fintype.card V
  · simp [independencePolynomial,finset_sum_coeff,coeff_monomial,eq_comm,Finset.mem_range,show j<Fintype.card V+1 by omega]
  · have empty : level V j=∅ := by apply Finset.card_eq_zero.mp; rw [level_card,Nat.choose_eq_zero_of_lt (by omega)]
    simp only [independencePolynomial,finsetSum_coeff,coeff_monomial,X,empty,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have il := Finset.mem_range.mp hi
    split <;> first | rfl | omega
theorem degree_from (g : Sample (Edge V)) {k : ℕ} (has : 0<X k g) (abs : X (k+1) g=0) :
    (independencePolynomial g).natDegree=k := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j gt
    rw [coeff_independence]
    norm_cast
    by_contra! pos
    obtain ⟨S,hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos : 0<X j g)
    obtain ⟨hS,good⟩ := Finset.mem_filter.mp hS
    obtain ⟨T,sub,ce⟩ := Finset.exists_subset_card_eq (show k+1≤S.card by rw [(level_mem _ _).mp hS];omega)
    have hits : g∈cylinder (inside T) := mem_cylinder.mpr fun e he => mem_cylinder.mp good e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.trans sub⟩)
    have mem : T∈(level V (k+1)).filter (fun W => g∈cylinder (inside W)) :=
      Finset.mem_filter.mpr ⟨(level_mem _ _).mpr ce,hits⟩
    have := Finset.card_pos.mpr ⟨T,mem⟩
    change 0<X (k+1) g at this;omega
  · apply le_natDegree_of_ne_zero
    rw [coeff_independence];exact_mod_cast has.ne'

noncomputable def event {E : Type} [Fintype E] [DecidableEq E] (P : Sample E → Prop) : Finset (Sample E) := by
  classical exact Finset.univ.filter P

@[simp] theorem event_mem {E : Type} [Fintype E] [DecidableEq E] {P : Sample E → Prop} {g} :
    g∈event P ↔ P g := by simp [event]

noncomputable def unstable (V : Type) [Fintype V] [DecidableEq V] :=
  event (fun g : Sample (Edge V) => ∃ z : ℂ, aeval z (independencePolynomial g)=0 ∧ 0<z.re)

noncomputable def deviation (s : ℕ) (q δ : ℝ) := event (fun g : Sample (Edge V) =>
  δ*mean (Fintype.card V) s q ≤ |(X s g:ℝ)-mean (Fintype.card V) s q|)
theorem positive_mass {s : ℕ} {q : ℝ} (hq : q∈Set.Icc 0 1) :
    mass q (event (fun g : Sample (Edge V) => 0<X s g)) ≤ mean (Fintype.card V) s q := by
  rw [←firstMoment (V:=V)]
  unfold mass expect
  rw [←Fintype.sum_ite_mem]
  apply Finset.sum_le_sum
  intro g _
  by_cases h : 0<X s g
  · rw [if_pos (event_mem.mpr h)]
    apply le_mul_of_one_le_right (weight_nonneg hq g)
    change (1:ℝ)≤X s g
    exact_mod_cast (show 1≤X s g by omega)
  · rw [if_neg (fun mem => h (event_mem.mp mem))]
    exact mul_nonneg (weight_nonneg hq _) (Nat.cast_nonneg _)
theorem deviation_bound {s : ℕ} {q δ : ℝ} (hq : q∈Set.Icc 0 1) (dp : 0<δ) (mp : 0<mean (Fintype.card V) s q) :
    mass q (deviation (V:=V) s q δ) ≤
      (mean (Fintype.card V) s q+off (Fintype.card V) s q)/(δ*mean (Fintype.card V) s q)^2 := by
  classical
  let m := mean (Fintype.card V) s q
  let D := deviation (V:=V) s q δ
  have sum1 : ∑ g : Sample (Edge V),probWeight q g =1 := mass_univ q
  have first := firstMoment (V:=V) s q
  have second := secondMoment (V:=V) s hq
  have variance : expect q (fun g : Sample (Edge V) => ((X s g:ℝ)-m)^2)≤m+off (Fintype.card V) s q := by
    have id : ∀ g : Sample (Edge V),probWeight q g*((X s g:ℝ)-m)^2 =
       probWeight q g*(X s g:ℝ)^2-2*m*(probWeight q g*(X s g:ℝ))+probWeight q g*m^2 := by intro g;ring
    unfold expect at *
    simp_rw [id]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,first,sum1]
    change _≤m+_
    dsimp [m] at *;nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos dp mp))).mpr
  apply le_trans _ variance
  change (∑ g∈D,probWeight q g)*(δ*m)^2≤_
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
    (fun g _ _ => mul_nonneg (weight_nonneg hq g) (sq_nonneg ((X s g:ℝ)-m))))
  intro g hg
  have below : δ*m≤|(X s g:ℝ)-m| := event_mem.mp hg
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hq _)
  simpa using pow_le_pow_left₀ (mul_pos dp mp).le below 2
theorem event_cover {k : ℕ} (three : 3≤k) {q δ : ℝ} (hq : q∈Set.Icc 0 1) (dp : 0<δ) (small : δ<1)
    (fit : (1+δ)^2*mean (Fintype.card V) (k-1) q*mean (Fintype.card V) (k-2) q <
      (1-δ)*mean (Fintype.card V) (k-3) q) :
    Finset.univ ⊆ unstable V ∪ noneOf inside (level V k) ∪ event (fun g : Sample (Edge V) => 0<X (k+1) g)
      ∪ deviation (k-1) q δ ∪ deviation (k-2) q δ ∪ deviation (k-3) q δ := by
  classical
  intro g _
  simp only [Finset.mem_union]
  by_contra no
  simp only [not_or] at no
  obtain ⟨⟨⟨⟨⟨a,b⟩,noneNext⟩,d₁⟩,d₂⟩,d₃⟩ := no
  have c : ¬0<X (k+1) g := fun h => noneNext (event_mem.mpr h)
  have ok {s : ℕ} (h : g∉deviation s q δ) :
      (1-δ)*mean (Fintype.card V) s q < X s g ∧ (X s g:ℝ)<(1+δ)*mean (Fintype.card V) s q := by
    have v := abs_lt.mp (lt_of_not_ge (fun e => h (event_mem.mpr e)))
    constructor <;> linarith
  have a₁ := (ok (s:=k-1) d₁).2
  have a₂ := (ok (s:=k-2) d₂).2
  have a₃ := (ok (s:=k-3) d₃).1
  have hk : 0<X k g := by
    have mem : ∃ S∈level V k,g∈cylinder (inside S) := by simpa using b
    obtain ⟨S,hs,hg⟩ := mem; exact Finset.card_pos.mpr ⟨S,Finset.mem_filter.mpr ⟨hs,hg⟩⟩
  have deg := degree_from g hk (by omega)
  have det : (X (k-1) g:ℝ)*X (k-2) g < X k g* (X (k-3) g:ℝ) := by
    have prod := (mul_le_mul_of_nonneg_right a₁.le (Nat.cast_nonneg (X (k-2) g))).trans_lt (mul_lt_mul_of_pos_left a₂ ((Nat.cast_nonneg _).trans_lt a₁))
    have one : (1:ℝ)≤X k g := by exact_mod_cast (show 1≤X k g by omega)
    nlinarith [mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (X (k-3) g))]
  apply a
  apply event_mem.mpr
  apply right_root (P:=independencePolynomial g) _ k deg three
  · simpa only [coeff_independence] using det
  · rw [leadingCoeff,deg,coeff_independence];exact_mod_cast hk
end IndependenceRoots
end
section
namespace IndependenceRoots
open Filter
open scoped Topology
def kAt (r : ℕ) := 8*r+1
def mu (n s : ℕ) (q : ℝ) := (n.choose s:ℝ)*q^(s.choose 2)
theorem edges_k (r : ℕ) : (kAt r).choose 2=4*r*kAt r := by
  unfold kAt
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  apply Nat.div_eq_of_eq_mul_left (by decide)
  ring
theorem many_choose (m k : ℕ) (pos : 0<k) : m^k≤((m+1)*k).choose k := by
  have raw := Nat.pow_le_choose (α:=ℝ) k ((m+1)*k)
  have f : (k.factorial:ℝ)≤(k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
  have a : m*k ≤ (m+1)*k+1-k := by rw [Nat.add_mul]; omega
  have b : (m:ℝ)^k*k.factorial≤((m+1)*k+1-k:ℕ)^k := by
    calc
      _ ≤ (m:ℝ)^k*k^k := by gcongr
      _ = ((m*k:ℕ):ℝ)^k := by push_cast; rw [mul_pow]
      _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_left a _
  have := (le_div_iff₀ (by positivity : (0:ℝ)<k.factorial)).mpr b
  exact_mod_cast this.trans raw

noncomputable def nAt (q lam : ℝ) (r : ℕ) : ℕ := by
  classical exact if h : ∃ n : ℕ, lam≤mu n (kAt r) q then Nat.find h else 0
theorem tuned_bounds {q lam : ℝ} (qp : 0<q) (qu : q≤1) (lp : 0<lam) (lu : lam≤1) (r : ℕ) :
    lam≤mu (nAt q lam r) (kAt r) q ∧
    (∀ m<nAt q lam r, mu m (kAt r) q<lam) ∧
    lam≤(nAt q lam r:ℝ)*q^(4*r) ∧ (nAt q lam r:ℝ)*q^(4*r)≤3*kAt r := by
  classical
  let k := kAt r
  let t := q^(4*r)
  have tp : 0<t := pow_pos qp _
  have tu : t≤1 := pow_le_one₀ qp.le qu
  let m := ⌈1/t⌉₊
  have mp : 1≤(m:ℝ)*t := (div_le_iff₀ tp).mp (Nat.le_ceil _)
  have mu' (n : ℕ) : mu n k q=(n.choose k:ℝ)*t^k := by simp only [mu,k,edges_k,pow_mul,t]
  have kp : 0<k := by simp [k,kAt]
  have big : lam≤mu ((m+1)*k) k q := by
    rw [mu']
    calc
      _ ≤ 1 := lu
      _ ≤ ((m:ℝ)*t)^k := one_le_pow₀ mp
      _ ≤ _ := by rw [mul_pow]; gcongr; exact_mod_cast many_choose m k kp
  have ex : ∃ n : ℕ, lam≤mu n k q := ⟨_,big⟩
  have eq : nAt q lam r=Nat.find ex := by simp [nAt,k,ex]
  rw [eq]
  have found := Nat.find_spec ex
  refine ⟨found,fun n h => lt_of_not_ge (Nat.find_min ex h),?_,?_⟩
  · have cap : mu (Nat.find ex) k q ≤ ((Nat.find ex:ℝ)*t)^k := by
      rw [mu',mul_pow]; gcongr; exact_mod_cast Nat.choose_le_pow _ _
    have lpow : lam^k≤lam := by simpa using pow_le_pow_of_le_one lp.le lu kp
    exact le_of_pow_le_pow_left₀ kp.ne' (by positivity) (lpow.trans (found.trans cap))
  · have le := Nat.find_min' ex big
    have castle : (Nat.find ex:ℝ)≤(m+1:ℝ)*k := by exact_mod_cast le
    have msmall : (m:ℝ)≤1/t+1 := (Nat.ceil_lt_add_one (by positivity : 0≤1/t)).le
    change (Nat.find ex:ℝ)*t≤3*k
    calc
      _ ≤ ((m+1:ℝ)*k)*t := by gcongr
      _ ≤ ((1/t+1+1)*k)*t := by gcongr
      _ = (1+2*t)*k := by field_simp; ring
      _ ≤ _ := by gcongr <;> linarith
theorem k_geom {q : ℝ} (qp : 0<q) (qu : q<1) (a : ℕ) :
    Tendsto (fun r : ℕ => (kAt r:ℝ)^a*q^r) atTop (𝓝 0) := by
  have limit := tendsto_pow_const_mul_const_pow_of_lt_one a qp.le qu
  have c := limit.const_mul (9^a:ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by simpa using c)
  filter_upwards [eventually_ge_atTop 1] with r rr
  change (kAt r:ℝ)^a*q^r≤9^a*(r^a*q^r)
  rw [←mul_assoc,←mul_pow]
  gcongr
  dsimp [kAt]
  push_cast
  linarith [show (1:ℝ)≤r by exact_mod_cast rr]
theorem tuned_relative {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    Tendsto (fun r : ℕ => (kAt r:ℝ)/(nAt q lam r:ℝ)) atTop (𝓝 0) := by
  have lime := (k_geom qp qu 1).div_const lam
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by simpa using lime)
  apply Eventually.of_forall
  intro r
  have h := (tuned_bounds qp qu.le lp lu r).2.2.1
  have nn : 0<(nAt q lam r:ℝ) := by by_contra! le; nlinarith [mul_nonpos_of_nonpos_of_nonneg le (pow_nonneg qp.le (4*r))]
  rw [div_le_div_iff₀ nn lp]
  have e : q^(4*r)≤q^r := pow_le_pow_of_le_one qp.le qu.le (by omega)
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left e nn.le)) (show 0≤(kAt r:ℝ) by positivity)]
theorem tuned_limit {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    Tendsto (fun r => mu (nAt q lam r) (kAt r) q) atTop (𝓝 lam) := by
  have ratio := tuned_relative qp qu lp lu
  have denom := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ratio
  have upper := tendsto_const_nhds (x:=lam) |>.div denom (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using upper)
  · exact Eventually.of_forall fun r => (tuned_bounds qp qu.le lp lu r).1
  · filter_upwards [ratio.eventually_lt_const (by norm_num : (0:ℝ)<1)] with r small
    let n := nAt q lam r
    let k := kAt r
    have b := tuned_bounds qp qu.le lp lu r
    have np : (0:ℝ)<n := by by_contra! le; nlinarith [mul_nonpos_of_nonpos_of_nonneg le (pow_nonneg qp.le (4*r)),b.2.2.1]
    have kn : k<n := by exact_mod_cast ((div_lt_one np).mp small)
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have prev := b.2.1 m (show m<nAt q lam r by change m<n;omega)
    have exactRatio : mu n k q*((n:ℝ)-k)=mu m k q*n := by
      have h := Nat.choose_mul_succ_eq m k
      have hs : k≤m+1 := by omega
      have cast : ((m+1).choose k:ℝ)*((m:ℝ)+1-k)=(m.choose k:ℝ)*(m+1) := by simpa [Nat.cast_sub hs] using congrArg (fun a : ℕ => (a:ℝ)) h.symm
      rw [hm]; unfold mu; push_cast; linarith [congrArg (· * q^(k.choose 2)) cast]
    change mu n k q≤lam/(1-(k:ℝ)/n)
    apply (le_div_iff₀ (by linarith : 0<1-(k:ℝ)/n)).mpr
    apply (le_of_mul_le_mul_right (a:= (n:ℝ)) _ np)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right prev.le np.le]
end IndependenceRoots
end
section
namespace IndependenceRoots
theorem goes_back {n s l : ℕ} (ns : s<n) (ls : l≤s) :
    ((n-s).choose (s-l):ℝ) ≤ (n.choose s:ℝ)*((s:ℝ)/((n:ℝ)-s))^l := by
  have den : (0:ℝ)<(n:ℝ)-s := by exact sub_pos.mpr (by exact_mod_cast ns)
  have atN : (n.choose (s-l):ℝ) ≤ (n.choose s:ℝ)*((s:ℝ)/((n:ℝ)-s))^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      let t := s-(l+1)
      have step : t+1=s-l := by dsimp [t]; omega
      have tn : t≤n := by dsimp [t]; omega
      have cp := Nat.choose_succ_right_eq n t
      have cast : (n.choose (t+1):ℝ)*(t+1)=(n.choose t:ℝ)*(n-t) := by
        simpa [Nat.cast_sub tn] using congrArg (fun c : ℕ => (c:ℝ)) cp
      have sub : (n.choose t:ℝ)≤(n.choose (s-l):ℝ)*((s:ℝ)/(n-s)) := by
        rw [←step,←mul_div_assoc,le_div_iff₀ den]
        have ts : (t:ℝ)+1≤s := by exact_mod_cast (show t+1≤s by omega)
        nlinarith [mul_nonneg (Nat.cast_nonneg (n.choose t)) (show 0≤(s:ℝ)-t by linarith),
          mul_nonneg (Nat.cast_nonneg (n.choose (t+1))) (sub_nonneg.mpr ts)]
      change (n.choose t:ℝ)≤_
      rw [pow_succ,←mul_assoc]
      exact sub.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (div_nonneg (Nat.cast_nonneg _) den.le))
  exact (show ((n-s).choose (s-l):ℝ)≤n.choose (s-l) by exact_mod_cast Nat.choose_le_choose (s-l) (Nat.sub_le n s)).trans atN
theorem pair_formula (s : ℕ) : 2*s.choose 2=s*(s-1) := by simpa [Nat.mul_comm] using Nat.choose_succ_right_eq s 1
theorem low_overlap {n s l r : ℕ} (ns : s<n) (ls : l≤s) (lr : l≤4*r+1)
    {q : ℝ} (qp : 0<q) (qu : q≤1) :
    jointSum n s l q ≤ (mu n s q)^2 * ((s:ℝ)^2/(((n:ℝ)-s)*q^(2*r+1)))^l := by
  have d : l.choose 2≤(2*r+1)*l := by
    have t := pair_formula l
    nlinarith [Nat.mul_le_mul_left l (show l-1≤2*(2*r+1) by omega)]
  have power : q^(2*s.choose 2-l.choose 2)≤q^(2*s.choose 2)/(q^(2*r+1))^l := by
    rw [le_div_iff₀ (by positivity),←pow_mul,←pow_add]
    apply pow_le_pow_of_le_one qp.le qu
    omega
  have denom : (n:ℝ)-s≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast ns.ne')
  calc
    _ ≤ (n.choose s:ℝ)*(s:ℝ)^l*((n.choose s:ℝ)*((s:ℝ)/(n-s))^l)*(q^(2*s.choose 2)/(q^(2*r+1))^l) := by
      unfold jointSum
      have posden : 0≤(n:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast ns.le)
      have back := goes_back (l:=l) ns ls
      have few : (s.choose l:ℝ)≤(s:ℝ)^l := by exact_mod_cast Nat.choose_le_pow s l
      gcongr <;> positivity
    _ = _ := by
      unfold mu
      rw [Nat.mul_comm 2 (s.choose 2),pow_mul]
      simp only [div_pow,mul_pow,←pow_mul]
      field_simp;ring
theorem high_exp {s l r : ℕ} (r0 : 4≤r) (rs : 8*r≤s+2) (ls : l≤s) (lr : 4*r+1<l) :
    l.choose 2+(s-l)*(6*r-4) ≤ s.choose 2 := by
  have Es := pair_formula s
  have El := pair_formula l
  have cs : s-1+1=s := by omega
  have cl : l-1+1=l := by omega
  have cf : 6*r-4+4=6*r := by omega
  have cd := Nat.sub_add_cancel ls
  have bound : 2*(6*r-4)≤s+l-1 := by omega
  have prod := Nat.mul_le_mul_left (s-l) bound
  zify [ls,show 1≤s by omega,show 1≤l by omega,show 4≤6*r by omega,show 1≤s+l by omega] at Es El prod ⊢
  nlinarith
theorem high_overlap {n s l r : ℕ} (r0 : 4≤r) (rs : 8*r≤s+2) (ls : l≤s) (lr : 4*r+1<l)
    {q : ℝ} (qp : 0<q) (qu : q≤1) :
    jointSum n s l q ≤ mu n s q*((s:ℝ)*n*q^(6*r-4))^(s-l) := by
  have h := high_exp r0 rs ls lr
  have power : q^(2*s.choose 2-l.choose 2)≤q^(s.choose 2)*(q^(6*r-4))^(s-l) := by
    rw [←pow_mul,←pow_add]; apply pow_le_pow_of_le_one qp.le qu
    rw [Nat.mul_comm (6*r-4)]; omega
  have c : (s.choose l:ℝ)≤(s:ℝ)^(s-l) := by rw [←Nat.choose_symm ls];exact_mod_cast Nat.choose_le_pow s (s-l)
  have d : ((n-s).choose (s-l):ℝ)≤(n:ℝ)^(s-l) := by
    exact_mod_cast (Nat.choose_le_pow (n-s) (s-l)).trans (Nat.pow_le_pow_left (Nat.sub_le n s) _)
  calc
    _ ≤ (n.choose s:ℝ)*(s:ℝ)^(s-l)*(n:ℝ)^(s-l)*(q^(s.choose 2)*(q^(6*r-4))^(s-l)) := by
      unfold jointSum;gcongr
    _ = _ := by unfold mu; rw [mul_pow,mul_pow];ring
end IndependenceRoots
end
section
namespace IndependenceRoots
open Filter
open scoped Topology

noncomputable def smallBase (q lam : ℝ) (r : ℕ) := (2/lam+3)*(kAt r:ℝ)^2*q^r
theorem overlap_error {q lam : ℝ} (qp : 0<q) (qu : q≤1) (lp : 0<lam) {n s r : ℕ}
    (r0 : 4≤r) (sr : 8*r≤s+2) (sk : s≤kAt r) (ns : 2*kAt r≤n)
    (below : lam≤(n:ℝ)*q^(4*r)) (above : (n:ℝ)*q^(4*r)≤3*kAt r)
    (base1 : smallBase q lam r≤1) :
    off n s q ≤ (kAt r:ℝ)*smallBase q lam r*((mu n s q)^2+mu n s q) := by
  let k := kAt r
  let B := smallBase q lam r
  let m := mu n s q
  have kp : 0<k := by simp [k,kAt]
  have sn : s<n := by change s≤k at sk;change 2*k≤n at ns;omega
  have kr : (s:ℝ)≤k := by exact_mod_cast sk
  have ds : (n:ℝ)/2≤(n:ℝ)-s := by
    have h : (2:ℝ)*k≤n := by exact_mod_cast ns
    linarith
  have den : 0<(n:ℝ)-s := sub_pos.mpr (by exact_mod_cast sn)
  have low : (s:ℝ)^2/(((n:ℝ)-s)*q^(2*r+1))≤B := by
    have pr : q^(4*r)≤q^(2*r+1)*q^r := by rw [←pow_add];apply pow_le_pow_of_le_one qp.le qu;omega
    have bk : lam≤2*((n:ℝ)-s)*q^(2*r+1)*q^r := by
      have inc := (mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg n))
      have two := mul_le_mul_of_nonneg_right (show (n:ℝ)≤2*(n-s) by linarith) (mul_nonneg (pow_nonneg qp.le (2*r+1)) (pow_nonneg qp.le r))
      linarith only [below,inc,two]
    calc
      _ ≤ (2/lam)*(k:ℝ)^2*q^r := by
        apply (div_le_iff₀ (mul_pos den (pow_pos qp _))).mpr
        have h := mul_le_mul_of_nonneg_left bk (sq_nonneg (k:ℝ))
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) kr 2) lp.le]
      _ ≤ B := by dsimp [B,smallBase,k];gcongr;linarith
  have high : (s:ℝ)*n*q^(6*r-4)≤B := by
    have pr : q^(6*r-4)≤q^(4*r)*q^r := by rw [←pow_add];apply pow_le_pow_of_le_one qp.le qu;omega
    calc
      _ ≤ (k:ℝ)*n*(q^(4*r)*q^r) := by gcongr
      _ = (k:ℝ)*((n:ℝ)*q^(4*r))*q^r := by ring
      _ ≤ (k:ℝ)*(3*k)*q^r := by gcongr
      _ ≤ B := by dsimp [B,smallBase,k]; nlinarith [mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) lp.le) (sq_nonneg (kAt r:ℝ))) (pow_nonneg qp.le r)]
  have m0 : 0≤m := by dsimp [m,mu]; positivity
  have B0 : 0≤B := by dsimp [B,smallBase];positivity
  calc
    off n s q ≤ ∑ _l∈Finset.Ico 2 s,(m^2+m)*B := by
      apply Finset.sum_le_sum; intro l hl; obtain ⟨lmin,lmax⟩ := Finset.mem_Ico.mp hl
      by_cases le : l≤4*r+1
      · apply (low_overlap sn lmax.le le qp qu).trans
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (by positivity) low l).trans (by simpa using pow_le_pow_of_le_one B0 base1 (show 1≤l by omega))
      · apply (high_overlap r0 sr lmax.le (by omega) qp qu).trans
        apply mul_le_mul (by nlinarith [sq_nonneg m]) _ (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (by positivity) high (s-l)).trans (by simpa using pow_le_pow_of_le_one B0 base1 (show 1≤s-l by omega))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      change _≤(k:ℝ)*B*(m^2+m)
      rw [mul_right_comm (k:ℝ) B,mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show s-2≤k by dsimp [k];omega)
theorem base_vanishes {q lam : ℝ} (qp : 0<q) (qu : q<1) (a : ℕ) :
    Tendsto (fun r : ℕ => (kAt r:ℝ)^a*smallBase q lam r) atTop (𝓝 0) := by
  have h := (k_geom qp qu (a+2)).const_mul (2/lam+3)
  convert h using 1
  · funext r;unfold smallBase;rw [pow_add];ring
  · ring
theorem kAt_top : Tendsto kAt atTop atTop := by
  apply tendsto_atTop.mpr; intro b
  filter_upwards [eventually_ge_atTop b] with n h
  unfold kAt;omega
theorem large_order {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    ∀ᶠ r in atTop, 2*kAt r≤nAt q lam r := by
  filter_upwards [(tuned_relative qp qu lp lu).eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with r h
  have lo := (tuned_bounds qp qu.le lp lu r).2.2.1
  have np : 0<(nAt q lam r:ℝ) := by
    by_contra! le; nlinarith [mul_nonpos_of_nonpos_of_nonneg le (pow_nonneg qp.le (4*r))]
  have h' := (div_lt_iff₀ np).mp h
  exact_mod_cast (show (2:ℝ)*kAt r≤nAt q lam r by linarith)
theorem errors_uniform {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    ∀ᶠ r in atTop, ∀ s : ℕ, 8*r≤s+2 → s≤kAt r →
      off (nAt q lam r) s q ≤ (kAt r:ℝ)*smallBase q lam r*((mu (nAt q lam r) s q)^2+mu (nAt q lam r) s q) := by
  have tends : Tendsto (smallBase q lam) atTop (𝓝 0) := by simpa using base_vanishes (lam:=lam) qp qu 0
  filter_upwards [large_order qp qu lp lu,tends.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 4] with r big b rr s low high
  obtain ⟨_,_,lc,uc⟩ := tuned_bounds qp qu.le lp lu r
  exact overlap_error qp qu.le lp rr low high big lc uc b
end IndependenceRoots
end
section
namespace IndependenceRoots
open Filter
open scoped Topology

noncomputable def growth (n s : ℕ) (q : ℝ) := ((n:ℝ)-s)/(s+1)*q^s
theorem mu_next (n s : ℕ) (sn : s≤n) (q : ℝ) : mu n (s+1) q=mu n s q*growth n s q := by
  have e : ((n.choose (s+1)):ℝ)*(s+1)=(n.choose s:ℝ)*(n-s) := by
    simpa [Nat.cast_sub sn] using congrArg (fun c : ℕ => (c:ℝ)) (Nat.choose_succ_right_eq n s)
  have ed : (s+1).choose 2=s.choose 2+s := by rw [Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
  unfold mu growth;rw [ed,pow_add];field_simp
  nlinarith [congrArg (· * (q^(s.choose 2)*q^s)) e]
theorem growth_vanishes {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) (j : ℕ) :
    Tendsto (fun r => growth (nAt q lam r) (kAt r-j) q) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (by simpa using (k_geom qp qu 1).const_mul (3:ℝ))
  · filter_upwards [large_order qp qu lp lu] with r h
    unfold growth;apply mul_nonneg _ (pow_nonneg qp.le _)
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show kAt r-j≤nAt q lam r by omega))
  · filter_upwards [large_order qp qu lp lu,eventually_ge_atTop j] with r big jr
    let n := nAt q lam r
    let k := kAt r
    have qup := (tuned_bounds qp qu.le lp lu r).2.2.2
    have pw : q^(k-j)≤q^(4*r)*q^r := by
      rw [←pow_add];apply pow_le_pow_of_le_one qp.le qu.le;dsimp [k,kAt];omega
    have div : ((n:ℝ)-(k-j:ℕ))/((k-j:ℕ)+1)≤n := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (Nat.cast_nonneg (k-j))]
    change ((n:ℝ)-(k-j:ℕ))/((k-j:ℕ)+1)*q^(k-j) ≤ 3*((k:ℝ)*q^r)
    calc
      _ ≤ (n:ℝ)*(q^(4*r)*q^r) := mul_le_mul div pw (pow_nonneg qp.le _) (Nat.cast_nonneg _)
      _ = ((n:ℝ)*q^(4*r))*q^r := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right qup (pow_nonneg qp.le r)]
theorem mu_bound_shift {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) (j : ℕ) :
    ∀ᶠ r in atTop, lam≤mu (nAt q lam r) (kAt r-j) q := by
  induction j with
  | zero => exact Eventually.of_forall (fun r => by simpa using (tuned_bounds qp qu.le lp lu r).1)
  | succ j ih =>
    filter_upwards [ih,(growth_vanishes qp qu lp lu (j+1)).eventually_le_const (by norm_num : (0:ℝ)<1),
      large_order qp qu lp lu,kAt_top.eventually_ge_atTop (j+1)] with r prev rat ord ge
    let s := kAt r-(j+1)
    have step := mu_next (nAt q lam r) s (by dsimp [s];omega) q
    have eq : s+1=kAt r-j := by dsimp [s];omega
    rw [eq] at step
    have m0 : 0≤mu (nAt q lam r) s q := by unfold mu;positivity
    change lam≤mu (nAt q lam r) s q
    rw [step] at prev
    exact prev.trans (mul_le_of_le_one_right m0 rat)
theorem lower_counts_grow {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) (j : ℕ) :
    Tendsto (fun r => mu (nAt q lam r) (kAt r-(j+1)) q) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have lim := growth_vanishes qp qu lp lu (j+1)
  filter_upwards [mu_bound_shift qp qu lp lu j,lim.eventually_le_const (div_pos lp (show 0<max 1 b by positivity)),
    large_order qp qu lp lu,kAt_top.eventually_ge_atTop (j+1)] with r prev rat big ge
  let s := kAt r-(j+1)
  let n := nAt q lam r
  have m0 : 0≤mu n s q := by unfold mu;positivity
  have step := mu_next n s (by dsimp [s,n];omega) q
  rw [show s+1=kAt r-j by dsimp [s];omega] at step
  change lam≤mu n (kAt r-j) q at prev
  rw [step] at prev
  have h := prev.trans (mul_le_mul_of_nonneg_left rat m0)
  have mp : 0<max 1 b := by positivity
  rw [←mul_div_assoc,le_div_iff₀ mp] at h
  change b≤mu n s q
  exact (le_max_right 1 b).trans (by nlinarith)
theorem next_goes_zero {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    Tendsto (fun r => mu (nAt q lam r) (kAt r+1) q) atTop (𝓝 0) := by
  have g : Tendsto (fun r => growth (nAt q lam r) (kAt r) q) atTop (𝓝 0) := by simpa using growth_vanishes qp qu lp lu 0
  apply Tendsto.congr' _ (by simpa using (tuned_limit qp qu lp lu).mul g)
  filter_upwards [large_order qp qu lp lu] with r ord
  exact (mu_next _ _ (by omega) q).symm

noncomputable def corr (n k : ℕ) : ℝ := (1+2/((k-2:ℕ):ℝ))*(1+2/((n-k+1:ℕ):ℝ))
theorem correct_ratio {n k : ℕ} (kn : k≤n) (lo : 3≤k) {q : ℝ} (qp : 0<q) :
    mu n (k-1) q*mu n (k-2) q=mu n (k-3) q*((mu n k q/q^2)*corr n k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le kn
  let n := 3+t+d
  have A := mu_next n (t+2) (by dsimp [n];omega) q
  have C := mu_next n t (by dsimp [n];omega) q
  have pt : t+2+1=3+t := by omega
  rw [pt] at A
  have eq₁ : 3+t-1=t+2 := by omega
  have eq₂ : 3+t-2=t+1 := by omega
  have eq₃ : 3+t-3=t := by omega
  change mu n (3+t-1) q*mu n (3+t-2) q=_
  rw [eq₁,eq₂,C,eq₃]
  change _=mu n t q*((mu n (3+t) q/q^2)*corr n (3+t))
  rw [A]
  simp only [growth,corr,eq₂,show n-(3+t)+1=d+1 by dsimp [n];omega, n,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add]
  field_simp
  ring
theorem corr_one {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lu : lam≤1) :
    Tendsto (fun r => corr (nAt q lam r) (kAt r)) atTop (𝓝 1) := by
  have a : Tendsto (fun r => kAt r-2) atTop atTop := by
    apply tendsto_atTop.mpr;intro b;filter_upwards [kAt_top.eventually_ge_atTop (b+2)] with r h;omega
  have b : Tendsto (fun r => nAt q lam r-kAt r+1) atTop atTop := by
    apply tendsto_atTop.mpr;intro b
    filter_upwards [large_order qp qu lp lu,kAt_top.eventually_ge_atTop b] with r h1 h2;omega
  have L := tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)
  simpa [corr] using (tendsto_const_nhds (x:=(1:ℝ)) |>.add (L.comp a)).mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add (L.comp b))
theorem margin {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lt : lam<q^2) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∀ᶠ r in atTop,
      let n := nAt q lam r; let k := kAt r
      (1+δ)^2*mu n (k-1) q*mu n (k-2) q<(1-δ)*mu n (k-3) q := by
  let x := lam/q^2
  have xp : 0<x := div_pos lp (sq_pos_of_pos qp)
  have xu : x<1 := (div_lt_one (sq_pos_of_pos qp)).mpr lt
  have lu : lam≤1 := by nlinarith [mul_pos qp (sub_pos.mpr qu)]
  let δ := (1-x)/8
  have dp : 0<δ := by dsimp [δ];linarith
  have du : δ<1 := by dsimp [δ];linarith
  have inside : (1+δ)^2*x<1-δ := by
    have E : 8*δ=1-x := by ring
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr xu.le),mul_nonneg dp.le (sub_nonneg.mpr du.le),mul_nonneg dp.le (sub_nonneg.mpr xu.le)]
  refine ⟨δ,dp,du,?_⟩
  have lim := (((tuned_limit qp qu lp lu).div_const (q^2)).mul (corr_one qp qu lp lu)).const_mul ((1+δ)^2)
  have e := lim.eventually_lt_const (by simpa [x] using inside : (1+δ)^2*(lam/q^2*1)<1-δ)
  filter_upwards [e,large_order qp qu lp lu,kAt_top.eventually_ge_atTop 3,mu_bound_shift qp qu lp lu 3] with r v big three low
  dsimp only
  have eq := correct_ratio (by omega : kAt r≤nAt q lam r) three qp
  have p := mul_lt_mul_of_pos_right v (lp.trans_le low)
  rw [mul_assoc,eq];nlinarith
end IndependenceRoots
end
section
namespace IndependenceRoots
open Filter
open scoped Topology

/-- Probability in G(n,p). Simple graphs are represented by one independent
Bernoulli coordinate per two-element vertex set; true means a missing edge. -/
noncomputable def rightProbability (n : ℕ) (p : ℝ) := mass (1-p) (unstable (Fin n))
theorem loss_sum {n k : ℕ} (three : 3≤k) {q δ : ℝ} (hq : q∈Set.Icc 0 1) (dp : 0<δ) (du : δ<1)
    (fit : (1+δ)^2*mu n (k-1) q*mu n (k-2) q<(1-δ)*mu n (k-3) q) :
    1 ≤ mass q (unstable (Fin n))+(Real.exp (-mu n k q)+off n k q)+mu n (k+1) q+
      mass q (deviation (V:=Fin n) (k-1) q δ)+mass q (deviation (V:=Fin n) (k-2) q δ)+mass q (deviation (V:=Fin n) (k-3) q δ) := by
  let A := unstable (Fin n)
  let B := noneOf (@inside (Fin n) _ _) (level (Fin n) k)
  let C := event (fun g : Sample (Edge (Fin n)) => 0<X (k+1) g)
  let D := deviation (V:=Fin n) (k-1) q δ
  let E := deviation (V:=Fin n) (k-2) q δ
  let F := deviation (V:=Fin n) (k-3) q δ
  have contain := event_cover (V:=Fin n) three hq dp du (by simpa [mu,mean] using fit)
  have mass1 := mass_mono hq contain
  rw [mass_univ] at mass1
  change 1≤mass q (((((A∪B)∪C)∪D)∪E)∪F) at mass1
  have nohit : mass q B≤Real.exp (-mu n k q)+off n k q := by simpa [B,mu,mean] using no_max_set (V:=Fin n) k hq
  have greater : mass q C≤mu n (k+1) q := by simpa [C,mu,mean] using positive_mass (V:=Fin n) (s:=k+1) hq
  change 1≤mass q A+_+_+mass q D+mass q E+mass q F
  linarith [mass_union_le hq A B,mass_union_le hq (A∪B) C,mass_union_le hq ((A∪B)∪C) D,
    mass_union_le hq (((A∪B)∪C)∪D) E,mass_union_le hq ((((A∪B)∪C)∪D)∪E) F]
theorem tuned_instability {q lam : ℝ} (qp : 0<q) (qu : q<1) (lp : 0<lam) (lt : lam<q^2) :
    1-Real.exp (-lam)≤limsup (fun n => mass q (unstable (Fin n))) atTop := by
  classical
  have lu : lam≤1 := by nlinarith [mul_pos qp (sub_pos.mpr qu)]
  let n := nAt q lam
  let m (j r : ℕ) := mu (n r) (kAt r-j) q
  let e (r : ℕ) := (kAt r:ℝ)*smallBase q lam r
  have M : Tendsto (m 0) atTop (𝓝 lam) := by simpa [m,n] using tuned_limit qp qu lp lu
  have E : Tendsto e atTop (𝓝 0) := by simpa [e] using base_vanishes (lam:=lam) qp qu 1
  obtain ⟨δ,dp,du,fits⟩ := margin qp qu lp lt
  let miss (j r : ℕ) := (1/m j r+e r*(1+1/m j r))/δ^2
  have miss0 (j : ℕ) : Tendsto (miss (j+1)) atTop (𝓝 0) := by
    have inv := tendsto_inv_atTop_zero.comp (lower_counts_grow qp qu lp lu j)
    simpa [miss,m,n,one_div] using (inv.add (E.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add inv))).div_const (δ^2)
  have next := next_goes_zero qp qu lp lu
  let err (r : ℕ) := 1-(Real.exp (-m 0 r)+e r*((m 0 r)^2+m 0 r))-mu (n r) (kAt r+1) q-miss 1 r-miss 2 r-miss 3 r
  have tends : Tendsto err atTop (𝓝 (1-Real.exp (-lam))) := by
    have fail := (Real.continuous_exp.continuousAt.tendsto.comp M.neg).add (E.mul ((M.pow 2).add M))
    simpa [err,n] using (((((tendsto_const_nhds (x:=(1:ℝ)) |>.sub fail).sub next).sub (miss0 0)).sub (miss0 1)).sub (miss0 2))
  have lower : ∀ᶠ r in atTop, err r≤mass q (unstable (Fin (n r))) := by
    filter_upwards [fits,errors_uniform qp qu lp lu,kAt_top.eventually_ge_atTop 3,
      mu_bound_shift qp qu lp lu 1,mu_bound_shift qp qu lp lu 2,mu_bound_shift qp qu lp lu 3] with r fit bounds k3 g1 g2 g3
    let k := kAt r
    have base := loss_sum k3 ⟨qp.le,qu.le⟩ dp du fit
    have bound (j : ℕ) (j3 : j≤3) :
        off (n r) (k-j) q≤e r*((m j r)^2+m j r) := by
      apply bounds
      · dsimp [k,kAt];omega
      · omega
    have deviations (j : ℕ) (j3 : j≤3) (pos : 0<m j r) :
        mass q (deviation (V:=Fin (n r)) (k-j) q δ) ≤ miss j r := by
      have upper := deviation_bound (V:=Fin (n r)) (s:=k-j) ⟨qp.le,qu.le⟩ dp (by simpa [m,k,mu,mean] using pos)
      simp only [Fintype.card_fin] at upper
      change _ ≤ (m j r+off (n r) (k-j) q)/(δ*m j r)^2 at upper
      refine upper.trans ?_
      calc
        _ ≤ (m j r+e r*((m j r)^2+m j r))/(δ*m j r)^2 := by gcongr;exact bound j j3
        _ = miss j r := by dsimp [miss];field_simp <;> ring
    have D1 := deviations 1 (by decide) (lp.trans_le g1)
    have D2 := deviations 2 (by decide) (lp.trans_le g2)
    have D3 := deviations 3 (by decide) (lp.trans_le g3)
    have O := bound 0 (by decide)
    simp only [Nat.sub_zero] at O
    change 1≤mass q (unstable (Fin (n r)))+(Real.exp (-m 0 r)+off (n r) k q)+mu (n r) (k+1) q+_+_+_ at base
    dsimp only [err];change _-mu (n r) (k+1) q-_-_-_≤_
    linarith only [base,O,D1,D2,D3]
  have bounded : atTop.IsBoundedUnder (·≤·) (fun n : ℕ => mass q (unstable (Fin n))) := by
    use 1
    change ∀ᶠ n : ℕ in atTop,mass q (unstable (Fin n))≤1
    exact Eventually.of_forall fun n => (mass_mono ⟨qp.le,qu.le⟩ (Finset.subset_univ (unstable (Fin n)))).trans_eq (mass_univ _)
  apply le_of_forall_lt
  intro b hb
  obtain ⟨v,bv,vx⟩ := exists_between hb
  apply bv.trans_le
  apply le_limsup_of_frequently_le _ bounded
  apply frequently_atTop.mpr
  intro N
  obtain ⟨r,hit,large,ge,within⟩ := ((tends.eventually_const_lt vx).and (lower.and ((kAt_top.eventually_ge_atTop N).and (large_order qp qu lp lu)))).exists
  exact ⟨n r,by dsimp [n];omega,hit.le.trans large⟩

/-- For every fixed link probability 0<p<1 the upper limiting probability
of a positive-real-part independence root is at least 1-exp(-(1-p)^2). -/
theorem right_half_plane_limsup (p : ℝ) (p0 : 0<p) (p1 : p<1) :
    1-Real.exp (-((1-p)^2)) ≤ limsup (fun n => rightProbability n p) atTop := by
  let q := 1-p
  have qp : 0<q := sub_pos.mpr p1
  have qu : q<1 := by dsimp [q];linarith
  have cont : Tendsto (fun t : ℝ => 1-Real.exp (-t)) (𝓝[<] (q^2)) (𝓝 (1-Real.exp (-(q^2)))) :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto).mono_left inf_le_left
  apply le_of_tendsto cont
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sq_pos_of_pos qp))) ] with lam a b
  exact tuned_instability qp qu b a
end IndependenceRoots
end
section
namespace IndependenceRoots
open Polynomial Filter

variable {V : Type} [Fintype V] [DecidableEq V]
def asGraph (g : Sample (Edge V)) : SimpleGraph V where
  Adj x y := ∃ e : Edge V,e.val={x,y} ∧ g e=false
  symm := ⟨fun x y ⟨e,m,h⟩ => ⟨e,by simpa [Finset.pair_comm] using m,h⟩⟩
  loopless := ⟨by rintro x ⟨e,eq,h⟩;have sz := e.property;rw [eq] at sz;simp at sz⟩
theorem pair_adj (g : Sample (Edge V)) (e : Edge V) {x y : V} (eq : e.val={x,y}) :
    (asGraph g).Adj x y ↔ g e=false := by
  constructor
  · rintro ⟨d,de,h⟩
    have same : d=e := Subtype.ext (de.trans eq.symm)
    simpa [←same] using h
  · exact fun h => ⟨e,eq,h⟩

noncomputable def asSample (G : SimpleGraph V) (e : Edge V) : Bool := by
  classical exact decide (G.IsIndepSet (e.val:Set V))
theorem pair_missing (G : SimpleGraph V) {x y : V} (ne : x≠y) (e : Edge V) (eq : e.val={x,y}) :
    asSample G e=true ↔ ¬G.Adj x y := by
  classical
  simp only [asSample,decide_eq_true_eq,eq,SimpleGraph.isIndepSet_iff,Finset.coe_insert,Finset.coe_singleton]
  constructor
  · exact fun h => h (by simp) (by simp) ne
  · intro no i hi j hj ij
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact (ij rfl).elim | exact no | exact fun a => no a.symm

noncomputable def graphEquiv : Sample (Edge V) ≃ SimpleGraph V where
  toFun := asGraph
  invFun := asSample
  left_inv g := by
    funext e
    obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp e.property
    have h := (pair_missing (asGraph g) ne e eq).trans (not_congr (pair_adj g e eq))
    cases a : g e <;> simp_all
  right_inv G := by
    ext x y
    by_cases ne : x=y
    · subst y; simp
    · let e : Edge V := ⟨{x,y},by simp [ne]⟩
      rw [pair_adj (asSample G) e rfl]
      have h := pair_missing G ne e rfl
      cases b : asSample G e <;> simp_all
theorem graph_independent (g : Sample (Edge V)) (S : Finset V) :
    (asGraph g).IsIndepSet (S:Set V) ↔ g∈cylinder (inside S) := by
  constructor
  · intro h
    apply mem_cylinder.mpr
    intro e mem
    obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp e.property
    have sub := (Finset.mem_filter.mp mem).2
    have no := h (sub (show x∈e.val by simp [eq])) (sub (show y∈e.val by simp [eq])) ne
    have zero : g e≠false := fun f => no ((pair_adj g e eq).mpr f)
    simpa using zero
  · intro good x hx y hy ne adj
    obtain ⟨e,eq,h⟩ := adj
    have mem : e∈inside S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq]; exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)⟩
    exact Bool.noConfusion (h.symm.trans (mem_cylinder.mp good e mem))

noncomputable def graphPolynomial (G : SimpleGraph V) : ℝ[X] := by
  classical exact ∑ j∈Finset.range (Fintype.card V+1),monomial j ((G.indepSetFinset j).card:ℝ)
theorem asGraph_polynomial (g : Sample (Edge V)) : graphPolynomial (asGraph g)=independencePolynomial g := by
  classical
  unfold graphPolynomial independencePolynomial
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  apply congrArg Finset.card
  ext S
  simp only [SimpleGraph.mem_indepSetFinset_iff,SimpleGraph.isNIndepSet_iff,graph_independent,Finset.mem_filter,level_mem,and_comm]

noncomputable def graphFraction (n : ℕ) : ℝ := by
  classical exact (((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => ∃ z : ℂ,aeval z (graphPolynomial G)=0 ∧ 0<z.re)).card:ℝ) /
    Fintype.card (SimpleGraph (Fin n))
theorem uniform_fraction (n : ℕ) : rightProbability n (1/2)=graphFraction n := by
  classical
  let e : Sample (Edge (Fin n)) ≃ SimpleGraph (Fin n) := graphEquiv
  let N := Fintype.card (Edge (Fin n))
  have prob (g : Sample (Edge (Fin n))) : probWeight (1-1/2) g=(1/2:ℝ)^N := by
    unfold probWeight
    simp only [show (1-(1/2:ℝ))=1/2 by norm_num,ite_self,Finset.prod_const,Finset.card_univ,N]
  have num : (unstable (Fin n)).card =
      ((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => ∃ z : ℂ,aeval z (graphPolynomial G)=0 ∧ 0<z.re)).card := by
    apply Finset.card_bij (fun g _ => e g)
    · intro g hg;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [e,graphEquiv,Equiv.coe_fn_mk,asGraph_polynomial] using (event_mem.mp hg)⟩
    · exact fun _ _ _ _ eq => e.injective eq
    · intro G hG
      refine ⟨e.symm G,?_,e.apply_symm_apply _⟩
      apply event_mem.mpr
      rw [←asGraph_polynomial]
      simpa only [show asGraph (e.symm G)=G from e.apply_symm_apply G] using (Finset.mem_filter.mp hG).2
  have count : Fintype.card (SimpleGraph (Fin n))=2^N := by rw [←Fintype.card_congr e];simp [Sample,N,Fintype.card_pi]
  unfold rightProbability mass graphFraction
  simp_rw [prob]
  simp only [Finset.sum_const,nsmul_eq_mul,num,count,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,one_mul,inv_pow]

/-- The labelled uniform-graph specialization exceeds twenty-two percent. -/
theorem uniform_twenty_two_percent : 11/50 < limsup graphFraction atTop := by
  have bound := right_half_plane_limsup (1/2) (by norm_num) (by norm_num)
  simp only [uniform_fraction] at bound
  apply lt_of_lt_of_le _ bound
  have lower := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1/4) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at lower
  norm_num
  rw [Real.exp_neg]
  have exp := Real.exp_pos (1/4)
  have h : (Real.exp (1/4))⁻¹ < 39/50 := by rw [inv_lt_comm₀ exp (by norm_num)];norm_num;linarith
  linarith
end IndependenceRoots

end
