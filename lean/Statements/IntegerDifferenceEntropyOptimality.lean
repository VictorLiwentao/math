module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace IntegerEntropy
open Real Set Finset MeasureTheory
open scoped ENNReal NNReal

structure Law where
  p : ℤ → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : HasSum p 1

def TraceConcave (P : Law) : Prop :=
  (∀ i j k : ℤ, i≤j → j≤k → 0<P.p i → 0<P.p k → 0<P.p j) ∧
    ∀ i : ℤ, P.p (i-1)*P.p (i+1)≤(P.p i)^2

def joint (P Q : Law) (z : ℤ×ℤ) := P.p z.1*Q.p z.2

theorem joint_sum (P Q : Law) : Summable (joint P Q) :=
  P.total.summable.mul_of_nonneg Q.total.summable P.nonneg Q.nonneg

def difference (P : Law) (d : ℤ) := ∑' j,P.p (d+j)*P.p j

def coordinates : ℤ×ℤ ≃ ℤ×ℤ where
  toFun z := (z.1+z.2,z.2)
  invFun z := (z.1-z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp

def shannon {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,ENNReal.ofReal (-f i*Real.log (f i))

theorem atom_le_one {α : Type*} {f : α→ℝ} (h : ∀i,0≤f i) (m : HasSum f 1) (i : α) : f i≤1 := by
  rw [←m.tsum_eq];exact m.summable.le_tsum i (fun _ _ => h _)

def powerMass {α : Type*} (f : α→ℝ) (r : ℝ) := ∑' i,ENNReal.ofReal (f i^r)

def renyi {α : Type*} (f : α→ℝ) (r : ℝ) : EReal := ENNReal.log ((powerMass f r)^((1-r)⁻¹))

def peak {α : Type*} (f : α→ℝ) := ⨆ i,ENNReal.ofReal (f i)

def minEntropy {α : Type*} (f : α→ℝ) := ENNReal.log (peak f)⁻¹

def numberPositive {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,if 0<f i then 1 else 0

def hartley {α : Type*} (f : α→ℝ) := ENNReal.log (numberPositive f)
inductive Order where
  | zero
  | one
  | finite (r : ℝ) (positive : 0<r) (different : r≠1)
  | infinity

def entropy {α : Type*} (order : Order) (f : α→ℝ) : EReal :=
  match order with
  | .zero => hartley f
  | .one => shannon f
  | .finite r _ _ => renyi f r
  | .infinity => minEntropy f

end IntegerEntropy

namespace IntegerEntropy
open MeasureTheory Real Set
open scoped ENNReal NNReal

def geom (r : ℝ) (i : ℤ) := if 0≤ i then (1-r)*r^i.toNat else 0
theorem geom_nat (r : ℝ) (k : ℕ) : geom r k=(1-r)*r^k := by simp [geom]
theorem geom_neg (r : ℝ) (k : ℕ) : geom r (-(k+1:ℤ))=0 := by
  unfold geom
  exact if_neg (not_le.mpr (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (Int.natCast_nonneg k) zero_lt_one)))
theorem geom_total {r : ℝ} (r0 : 0<r) (r1 : r<1) :
    HasSum (fun k : ℕ => (1-r)*r^k) 1 := by
  have h := (hasSum_geometric_of_lt_one r0.le r1).mul_left (1-r)
  simpa [mul_inv_cancel₀ (sub_ne_zero.mpr r1.ne')] using h

def geometric {r : ℝ} (r0 : 0<r) (r1 : r<1) : Law where
  p := geom r
  nonneg i := by unfold geom;split <;> positivity
  total := by
    have h : HasSum (fun k : ℕ => geom r k) 1 := by simpa only [geom_nat] using geom_total r0 r1
    have n : HasSum (fun k : ℕ => geom r (-(k+1:ℤ))) 0  := by simp only [geom_neg];exact hasSum_zero
    simpa using h.of_nat_of_neg_add_one (f:=geom r) n

theorem geometric_concave {r : ℝ} (r0 : 0<r) (r1 : r<1) : TraceConcave (geometric r0 r1) := by
  have pos (i : ℤ) : 0<geom r i ↔ 0≤ i := by by_cases h : 0≤ i <;> simp [geom,h,(mul_pos (sub_pos.mpr r1) (pow_pos r0 _))]
  constructor
  · change ∀ i j k : ℤ,i≤j → j≤k → 0<geom r i → 0<geom r k → 0<geom r j
    intro i j k ij _ hi _;exact (pos j).mpr ((pos i).mp hi |>.trans ij)
  · intro i;change geom r (i-1)*geom r (i+1)≤geom r i^2
    by_cases h : 0≤ i-1
    · have hi : 0≤ i := by omega
      have hp : 0≤ i+1 := by omega
      simp only [geom,if_pos h,if_pos hi,if_pos hp]
      have e : (i-1).toNat+(i+1).toNat=i.toNat+i.toNat := by omega
      apply le_of_eq
      calc
        _ = (1-r)^2*r^((i-1).toNat+(i+1).toNat) := by rw [pow_add] <;> ring
        _ = _ := by rw [e,pow_add] <;> ring
    · simp only [geom,if_neg h,zero_mul];exact sq_nonneg _

theorem diff_symm (P : Law) (d : ℤ) : difference P (-d)=difference P d := by
  unfold difference
  rw [←(Equiv.addRight d).tsum_eq (fun j => P.p (-d+j)*P.p j)]
  apply tsum_congr;intro j
  simp [add_comm,add_left_comm,mul_comm]

def rightWeight (r : ℝ) := (1+r)⁻¹
def leftWeight (r : ℝ) := r/(1+r)

theorem geometric_ray {r : ℝ} (r0 : 0<r) (r1 : r<1) (d : ℕ) :
    difference (geometric r0 r1) d=rightWeight r*geom r d := by
  let f := fun j : ℤ => geom r ((d:ℤ)+j)*geom r j
  change (∑' j,f j)=_
  have pos (j : ℕ) : f j=((1-r)^2*r^d)*(r^2)^j := by
    change geom r (↑(d+j):ℤ)*geom r j=_;rw [geom_nat,geom_nat,pow_add,←pow_mul,show 2*j=j+j by omega,pow_add];ring
  have neg (j : ℕ) : f (-(j+1:ℤ))=0 := by unfold f;rw [geom_neg,mul_zero]
  have rr : r^2<1 := by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+r by linarith)]
  have h := (hasSum_geometric_of_lt_one (sq_nonneg r) rr).mul_left ((1-r)^2*r^d)
  have sp : Summable (fun j : ℕ => f j) := by simpa only [pos] using h.summable
  have sn : Summable (fun j : ℕ => f (-(j+1:ℤ))) := by simp only [neg];exact summable_zero
  rw [tsum_of_nat_of_neg_add_one sp sn];simp only [pos,neg,tsum_zero,add_zero,h.tsum_eq,geom_nat,rightWeight]
  field_simp [show 1-r^2≠0 by linarith,show 1+r≠0 by linarith];ring

theorem geometric_left {r : ℝ} (r0 : 0<r) (r1 : r<1) (d : ℕ) :
    difference (geometric r0 r1) (-(d+1:ℤ))=leftWeight r*geom r d := by
  rw [diff_symm];change difference (geometric r0 r1) (↑(d+1):ℤ)=_
  rw [geometric_ray,geom_nat,geom_nat,pow_succ];unfold leftWeight rightWeight;ring

theorem geometric_powers {r : ℝ} (r0 : 0<r) (r1 : r<1) {α : ℝ} (a0 : 0<α) :
    Summable (fun k : ℕ => (geom r k)^α) := by
  have h : r^α < 1 := Real.rpow_lt_one r0.le r1 a0
  have ss := (summable_geometric_of_lt_one (Real.rpow_nonneg r0.le α) h).mul_left ((1-r)^α)
  apply ss.congr;intro k
  rw [geom_nat,Real.mul_rpow (sub_nonneg.mpr r1.le) (pow_nonneg r0.le _)]
  rw [←Real.rpow_natCast_mul r0.le,←Real.rpow_natCast (r^α) k,←Real.rpow_mul r0.le];congr 2;ring

theorem geometric_entropy_summable {r : ℝ} (r0 : 0<r) (r1 : r<1) :
    Summable (fun k : ℕ => -geom r k*Real.log (geom r k)) := by
  have s1 := (summable_geometric_of_lt_one r0.le r1).mul_left (-(1-r)*Real.log (1-r))
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r) (by simpa [Real.norm_eq_abs,abs_of_pos r0] using r1)).mul_left (-(1-r)*Real.log r)
  apply (s1.add s2).congr;intro k
  rw [geom_nat,Real.log_mul (sub_pos.mpr r1).ne' (pow_pos r0 _).ne',Real.log_pow]
  simp only [Pi.add_apply,pow_one];ring

end IntegerEntropy

namespace IntegerEntropy
open Real Set MeasureTheory
open scoped NNReal ENNReal Topology

theorem weights {r : ℝ} (r0 : 0<r) :
    0<rightWeight r ∧ 0<leftWeight r ∧ rightWeight r+leftWeight r=1 := by
  unfold rightWeight leftWeight
  exact ⟨by positivity,by positivity,by field_simp <;> ring⟩

theorem shannon_ray {r : ℝ} (r0 : 0<r) (r1 : r<1) {a : ℝ} (ap : 0<a) (a1 : a≤1) :
    (∑' k : ℕ,ENNReal.ofReal (-(a*geom r k)*log (a*geom r k)))=
      ENNReal.ofReal (a*(∑' k : ℕ,-geom r k*log (geom r k))-a*log a) := by
  have gm := geom_total r0 r1
  have s := geometric_entropy_summable r0 r1
  have gg : HasSum (fun k : ℕ => geom r k) 1 := by simpa [geom_nat] using gm
  have sg := s.mul_left a
  have sa := gg.summable.mul_left (a*log a)
  have f (k : ℕ) : -(a*geom r k)*log (a*geom r k) =
      a*(-geom r k*log (geom r k))-a*log a*geom r k := by
    have pos : 0<geom r k := by rw [geom_nat];positivity
    rw [Real.log_mul ap.ne' pos.ne'];ring
  simp_rw [f]
  have nn (k : ℕ) : 0≤a*(-geom r k*log (geom r k))-a*log a*geom r k := by
    rw [←f]
    have p : 0≤geom r k := (geometric r0 r1).nonneg (k:ℤ)
    have m : a*geom r k≤1 := mul_le_one₀ a1 p (atom_le_one (geometric r0 r1).nonneg (geometric r0 r1).total (k:ℤ))
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [mul_nonneg ap.le p]) (Real.log_nonpos (mul_nonneg ap.le p) m)
  rw [←ENNReal.ofReal_tsum_of_nonneg nn (sg.sub sa),sg.tsum_sub sa,tsum_mul_left,tsum_mul_left,gg.tsum_eq,mul_one]

def binShannon (r : ℝ) := -rightWeight r*log (rightWeight r)-leftWeight r*log (leftWeight r)
def binRenyi (r t : ℝ) := log ((rightWeight r)^t+(leftWeight r)^t)/(1-t)

theorem geom_entropy_formula {r : ℝ} (r0 : 0<r) (r1 : r<1) :
    let S := ∑' k : ℕ,-geom r k*log (geom r k)
    shannon (geometric r0 r1).p=ENNReal.ofReal S ∧
    shannon (difference (geometric r0 r1))=ENNReal.ofReal (S+binShannon r) := by
  obtain ⟨ap,bp,ab⟩ := weights r0
  let S := ∑' k : ℕ,-geom r k*log (geom r k)
  have S0 : 0≤S := tsum_nonneg fun k =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ((geometric r0 r1).nonneg (k:ℤ)))
      (Real.log_nonpos ((geometric r0 r1).nonneg (k:ℤ)) (atom_le_one (geometric r0 r1).nonneg (geometric r0 r1).total (k:ℤ)))
  have ray (a : ℝ) (ap : 0<a) (a1 : a≤1) := shannon_ray r0 r1 ap a1
  have g (a : ℝ) (h : 0<a) (j : a≤1) : 0≤a*S-a*log a := by
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le j)).trans (mul_nonneg h.le S0))
  constructor
  · unfold shannon;rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
    change (∑' k : ℕ,ENNReal.ofReal (-geom r k*log (geom r k)))+(∑' k : ℕ,ENNReal.ofReal (-geom r (-(k+1:ℤ))*log (geom r (-(k+1:ℤ)))))=_
    simp only [geom_neg,log_zero,mul_zero,neg_zero,ENNReal.ofReal_zero,tsum_zero,add_zero]
    simpa only [one_mul,Real.log_one,sub_zero] using ray 1 one_pos le_rfl
  · unfold shannon;rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
    simp_rw [geometric_ray r0 r1,geometric_left r0 r1,ray _ ap (by linarith),ray _ bp (by linarith)]
    rw [←ENNReal.ofReal_add (g _ ap (by linarith)) (g _ bp (by linarith))]
    congr 1;change _=S+binShannon r;unfold binShannon; nlinarith [congrArg (fun t : ℝ => t*S) ab]

theorem renyi_real {α : Type*} (f : α→ℝ) (t S : ℝ) (s0 : 0<S) (h : powerMass f t=ENNReal.ofReal S) :
    renyi f t = (Real.log S/(1-t) : ℝ) := by
  rw [renyi,h,ENNReal.ofReal_rpow_of_pos s0,ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos s0 _),Real.log_rpow s0];congr 1;ring

theorem geom_renyi_formula {r : ℝ} (r0 : 0<r) (r1 : r<1) {t : ℝ} (t0 : 0<t) :
    let S := ∑' k : ℕ,(geom r k)^t
    renyi (geometric r0 r1).p t=((log S/(1-t):ℝ):EReal) ∧
    renyi (difference (geometric r0 r1)) t=((log S/(1-t)+binRenyi r t:ℝ):EReal) := by
  obtain ⟨ap,bp,_⟩ := weights r0
  let S := ∑' k : ℕ,(geom r k)^t
  have gp (k : ℕ) : 0<geom r k := by rw [geom_nat];positivity
  have ss := geometric_powers r0 r1 t0
  have S0 : 0<S := lt_of_lt_of_le (Real.rpow_pos_of_pos (gp 0) t) (ss.le_tsum 0 fun k _ => Real.rpow_nonneg (gp k).le _)
  have ray (a : ℝ) (h : 0<a) :
      (∑' k : ℕ,ENNReal.ofReal ((a*geom r k)^t))=ENNReal.ofReal (a^t*S) := by
    simp_rw [Real.mul_rpow h.le (gp _).le]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (Real.rpow_nonneg h.le _) (Real.rpow_nonneg (gp k).le _)) (ss.mul_left _),tsum_mul_left]
  have pos := add_pos (Real.rpow_pos_of_pos ap t) (Real.rpow_pos_of_pos bp t)
  constructor
  · apply renyi_real _ _ _ S0
    unfold powerMass;rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
    change (∑' k : ℕ,ENNReal.ofReal ((geom r k)^t))+(∑' k : ℕ,ENNReal.ofReal ((geom r (-(k+1:ℤ)))^t))=_
    simp only [geom_neg,Real.zero_rpow t0.ne',ENNReal.ofReal_zero,tsum_zero,add_zero]
    simpa only [one_mul,Real.one_rpow] using ray 1 one_pos
  · have hd : powerMass (difference (geometric r0 r1)) t=ENNReal.ofReal (((rightWeight r)^t+(leftWeight r)^t)*S) := by
      unfold powerMass;rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
      simp_rw [geometric_ray r0 r1,geometric_left r0 r1,ray _ ap,ray _ bp]
      rw [←ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ap.le _) S0.le) (mul_nonneg (Real.rpow_nonneg bp.le _) S0.le),add_mul]
    rw [renyi_real _ _ _ (mul_pos pos S0) hd,Real.log_mul pos.ne' S0.ne'];congr 1;unfold binRenyi;ring

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real Finset
open scoped NNReal ENNReal

def uniformAtom (N : ℕ) (i : ℤ) : ℝ := if i∈Finset.Icc (0:ℤ) N then ((N+1:ℕ):ℝ)⁻¹ else 0

def uniformLaw (N : ℕ) : Law where
  p := uniformAtom N
  nonneg i := by unfold uniformAtom;split <;> positivity
  total := by
    let s := Finset.Icc (0:ℤ) N
    have hs : HasSum (uniformAtom N) (∑ i∈s,uniformAtom N i) :=
      hasSum_sum_of_ne_finset_zero (s:=s) (fun i hi => by unfold uniformAtom;rw [if_neg hi])
    have e : (∑ i∈s,uniformAtom N i)=1 := by
      calc
        _ = ∑ _i∈s,((N+1:ℕ):ℝ)⁻¹ := Finset.sum_congr rfl fun i hi => by rw [uniformAtom,if_pos hi]
        _ = 1 := by simp [s,Int.card_Icc,Int.toNat_of_nonneg,field]
    exact e ▸ hs

theorem uniform_concave (N : ℕ) : TraceConcave (uniformLaw N) := by
  have pos (i : ℤ) : 0<uniformAtom N i ↔ i∈Finset.Icc (0:ℤ) N := by
    unfold uniformAtom;split <;> simp_all <;> positivity
  constructor
  · intro i j k ij jk hi hk;apply (pos j).mpr
    have ⟨a,_⟩ := Finset.mem_Icc.mp ((pos i).mp hi)
    have ⟨_,b⟩ := Finset.mem_Icc.mp ((pos k).mp hk)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i;change uniformAtom N (i-1)*uniformAtom N (i+1)≤uniformAtom N i^2
    by_cases h : i-1∈Finset.Icc (0:ℤ) N <;> by_cases g : i+1∈Finset.Icc (0:ℤ) N
    · have a := Finset.mem_Icc.mp h;have b := Finset.mem_Icc.mp g
      have m : i∈Finset.Icc (0:ℤ) N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      simp [uniformAtom,h,g,m,pow_two]
    all_goals apply le_trans _ (sq_nonneg _);simp [uniformAtom,h,g]

theorem uniform_support (N : ℕ) (d : ℤ) :
    0<difference (uniformLaw N) d ↔ d∈Finset.Icc (-(N:ℤ)) N := by
  let P := uniformLaw N
  have hs : Summable (fun j : ℤ => P.p (d+j)*P.p j) := ((coordinates.summable_iff.mpr (joint_sum P P)).prod_factor d)
  have pp (j : ℤ) : 0<P.p j ↔ j∈Finset.Icc (0:ℤ) N := by
    change 0<uniformAtom N j ↔ _;unfold uniformAtom;split <;> simp_all <;> positivity
  constructor
  · contrapose!
    intro bad
    suffices hh : difference P d=0 by exact hh.le
    unfold difference;rw [←tsum_zero (α:=ℝ) (β:=ℤ)];apply tsum_congr;intro j
    by_contra! h
    have pa := (pp (d+j)).mp (lt_of_le_of_ne (P.nonneg _) (Ne.symm (left_ne_zero_of_mul h)))
    have pb := (pp j).mp (lt_of_le_of_ne (P.nonneg _) (Ne.symm (right_ne_zero_of_mul h)))
    have aa := Finset.mem_Icc.mp pa;have bb := Finset.mem_Icc.mp pb
    exact bad (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · intro h
    let j := max 0 (-d)
    have hd := Finset.mem_Icc.mp h
    have p := mul_pos ((pp (d+j)).mpr (Finset.mem_Icc.mpr ⟨by dsimp [j];omega,by dsimp [j];omega⟩))
      ((pp j).mpr (Finset.mem_Icc.mpr ⟨le_max_left ..,by dsimp [j];omega⟩))
    exact p.trans_le (hs.le_tsum j (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _)))

theorem count_interval {f : ℤ→ℝ} {l r : ℤ} (pos : ∀i,0<f i ↔ i∈Finset.Icc l r) :
    numberPositive f = ((Finset.Icc l r).card:ℝ≥0∞) := by
  unfold numberPositive;simp_rw [pos]
  rw [tsum_eq_sum (s:=Finset.Icc l r) (fun i hi => by simp [hi])]
  calc
    _ = ∑ _i∈Finset.Icc l r,(1:ℝ≥0∞) := Finset.sum_congr rfl (fun i hi => by simp [hi])
    _ = _ := by simp

theorem uniform_counts (N : ℕ) :
    numberPositive (uniformLaw N).p=((N+1:ℕ):ℝ≥0∞) ∧
    numberPositive (difference (uniformLaw N))=((2*N+1:ℕ):ℝ≥0∞) := by
  have p (i : ℤ) : 0<(uniformLaw N).p i ↔ i∈Finset.Icc (0:ℤ) N := by
    change 0<uniformAtom N i ↔ _;unfold uniformAtom;split <;> simp_all <;> positivity
  rw [count_interval p,count_interval (uniform_support N)]
  constructor <;> congr 1 <;> simp [Int.card_Icc] <;> omega

theorem hartley_sharp {C : ℝ} (h : C < Real.log 2) :
    ∃ P : Law,TraceConcave P ∧ hartley P.p+(C: EReal)<hartley (difference P) := by
  have ec : Real.exp C<2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp h
  obtain ⟨N,hn⟩ := exists_nat_gt ((2-Real.exp C)⁻¹)
  have d0 : 0<2-Real.exp C := by linarith
  have hp : (2-Real.exp C)⁻¹ < (N+1:ℝ) := by linarith
  have mul : 1 < (N+1:ℝ)*(2-Real.exp C) := by rw [←one_div] at hp;exact (div_lt_iff₀ d0).mp hp
  have pos₁ : 0<(N+1:ℝ) := by positivity
  have pos₂ : 0<(2*N+1:ℝ) := by positivity
  refine ⟨uniformLaw N,uniform_concave N,?_⟩
  obtain ⟨z,dd⟩ := uniform_counts N
  unfold hartley;rw [z,dd]
  have A : ((N+1:ℕ):ℝ≥0∞)=ENNReal.ofReal (N+1:ℝ)  := by exact_mod_cast (ENNReal.ofReal_natCast (N+1)).symm
  have B : ((2*N+1:ℕ):ℝ≥0∞)=ENNReal.ofReal (2*N+1:ℝ) := by norm_cast
  rw [A,B,ENNReal.log_ofReal_of_pos pos₁,ENNReal.log_ofReal_of_pos pos₂,←EReal.coe_add,EReal.coe_lt_coe_iff]
  apply (Real.lt_log_iff_exp_lt pos₂).mpr
  rw [Real.exp_add,Real.exp_log pos₁];linarith

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real Filter
open scoped Topology ENNReal NNReal

theorem approach_one {F : ℝ→ℝ} (c : ContinuousAt F 1) {a : ℝ} (lt : a < F 1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ a<F r := by
  have p : ∀ᶠ r : ℝ in 𝓝[<] 1,0<r := (lt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds
  have b : ∀ᶠ r : ℝ in 𝓝[<] 1,r<1 := self_mem_nhdsWithin
  exact (p.and (b.and ((c.tendsto.eventually (lt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds))).exists

theorem binShannon_one : binShannon 1=Real.log 2 := by
  unfold binShannon rightWeight leftWeight
  norm_num [Real.log_inv]
  ring_nf
  rw [one_div,Real.log_inv,neg_neg]

theorem binRenyi_one (t : ℝ) (h : t≠1) : binRenyi 1 t=Real.log 2 := by
  have h2 : (0:ℝ)<2 := by norm_num
  have w : rightWeight 1=2⁻¹ := by norm_num [rightWeight]
  have v : leftWeight 1=2⁻¹ := by norm_num [leftWeight]
  rw [binRenyi,w,v,←two_mul,Real.log_mul h2.ne' (Real.rpow_pos_of_pos (inv_pos.mpr h2) t).ne',Real.log_rpow (inv_pos.mpr h2),Real.log_inv]
  field_simp [sub_ne_zero.mpr h.symm];ring

theorem shannon_sharp {C : ℝ} (C0 : 0≤C) (lt : C<Real.log 2) :
    ∃ P : Law,TraceConcave P ∧ shannon P.p+ENNReal.ofReal C<shannon (difference P) := by
  have c : ContinuousAt binShannon 1 := by
    unfold binShannon rightWeight leftWeight
    fun_prop (disch := norm_num)
  obtain ⟨r,r0,r1,gain⟩ := approach_one c (binShannon_one ▸ lt)
  obtain ⟨h,g⟩ := geom_entropy_formula r0 r1
  have S0 : 0≤∑' k : ℕ,-geom r k*log (geom r k) := tsum_nonneg (fun k =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ((geometric r0 r1).nonneg (k:ℤ)))
      (Real.log_nonpos ((geometric r0 r1).nonneg (k:ℤ)) (atom_le_one (geometric r0 r1).nonneg (geometric r0 r1).total (k:ℤ))))
  refine ⟨geometric r0 r1,geometric_concave r0 r1,?_⟩
  rw [h,g,←ENNReal.ofReal_add S0 C0]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg S0 C0)).mpr (add_lt_add_right gain _)

theorem renyi_sharp {t : ℝ} (t0 : 0<t) (tn : t≠1) {C : ℝ} (lt : C<Real.log 2) :
    ∃ P : Law,TraceConcave P ∧ renyi P.p t+(C:EReal)<renyi (difference P) t := by
  have c : ContinuousAt (fun r => binRenyi r t) 1 := by
    unfold binRenyi rightWeight leftWeight
    fun_prop (disch := first | positivity | norm_num)
  obtain ⟨r,r0,r1,gain⟩ := approach_one c (show C<binRenyi 1 t by simpa [binRenyi_one t tn] using lt)
  obtain ⟨h,g⟩ := geom_renyi_formula r0 r1 t0
  refine ⟨geometric r0 r1,geometric_concave r0 r1,?_⟩
  rw [h,g,←EReal.coe_add,EReal.coe_lt_coe_iff];linarith

theorem peak_attained {α : Type*} {f : α→ℝ} (i : α) (h : ∀j,f j≤f i) : peak f=ENNReal.ofReal (f i) :=
  le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal (h j)) (le_iSup (fun j => ENNReal.ofReal (f j)) i)

theorem geometric_max {r : ℝ} (r0 : 0<r) (r1 : r<1) :
    peak (geometric r0 r1).p=ENNReal.ofReal (1-r) ∧
    peak (difference (geometric r0 r1))=ENNReal.ofReal (rightWeight r*(1-r)) := by
  let P := geometric r0 r1
  obtain ⟨ap,bp,_⟩ := weights r0
  have less (k : ℕ) : geom r k ≤ 1-r := by
    rw [geom_nat];exact mul_le_of_le_one_right (sub_nonneg.mpr r1.le) (pow_le_one₀ r0.le r1.le)
  have cmp : leftWeight r ≤ rightWeight r := by unfold leftWeight rightWeight;rw [←one_div];exact div_le_div_of_nonneg_right r1.le (by positivity)
  have gz : geom r (0:ℤ)=1-r := by simp [geom]
  constructor
  · change peak P.p=_
    rw [peak_attained (i:=(0:ℤ))];change ENNReal.ofReal (geom r 0)=_;rw [gz]
    intro j;change geom r j≤geom r 0;rw [gz];cases j with
    | ofNat k => exact less k
    | negSucc k => change geom r (-(k+1:ℤ))≤_;rw [geom_neg];linarith
  · have zero : difference P 0 = rightWeight r*(1-r) := by simpa [P,gz] using geometric_ray r0 r1 0
    rw [peak_attained (i:=(0:ℤ)),zero]
    intro j;change difference P j≤difference P 0;rw [zero]
    cases j with
    | ofNat k => change difference (geometric r0 r1) (k:ℤ)≤_;rw [geometric_ray];exact mul_le_mul_of_nonneg_left (less k) ap.le
    | negSucc k =>
      change difference (geometric r0 r1) (-(k+1:ℤ))≤_
      rw [geometric_left];exact mul_le_mul cmp (less k) ((geometric r0 r1).nonneg (k:ℤ)) ap.le

theorem minEntropy_sharp {C : ℝ} (lt : C<Real.log 2) :
    ∃ P : Law,TraceConcave P ∧ minEntropy P.p+(C:EReal)<minEntropy (difference P) := by
  have c : ContinuousAt (fun r : ℝ => Real.log (1+r)) 1 := by fun_prop (disch := norm_num)
  obtain ⟨r,r0,r1,gain⟩ := approach_one c (a:=C) (by norm_num at *;exact lt)
  obtain ⟨p,d⟩ := geometric_max r0 r1
  have a0 := (weights r0).1
  have wpos := sub_pos.mpr r1
  refine ⟨geometric r0 r1,geometric_concave r0 r1,?_⟩
  unfold minEntropy;rw [p,d,←ENNReal.ofReal_inv_of_pos wpos,←ENNReal.ofReal_inv_of_pos (mul_pos a0 wpos),
    ENNReal.log_ofReal_of_pos (inv_pos.mpr wpos),ENNReal.log_ofReal_of_pos (inv_pos.mpr (mul_pos a0 wpos)),
    ←EReal.coe_add,EReal.coe_lt_coe_iff,Real.log_inv,Real.log_inv,Real.log_mul a0.ne' wpos.ne']
  unfold rightWeight;rw [Real.log_inv];linarith

end IntegerEntropy

namespace IntegerEntropy
open Real Set Finset MeasureTheory
open scoped ENNReal NNReal

theorem sharp_all_orders (order : Order) {C : ℝ} (h : C<Real.log 2) :
    ∃ P : Law,TraceConcave P ∧ entropy order P.p+(C : EReal)<entropy order (difference P) := by
  cases order with
  | zero => exact hartley_sharp h
  | finite r hp ne => exact renyi_sharp hp ne h
  | infinity => exact minEntropy_sharp h
  | one =>
    let B := max C 0
    have b0 : 0≤B := le_max_right .. 
    have bl : B<Real.log 2 := max_lt h (Real.log_pos (by norm_num))
    obtain ⟨P,lc,hb⟩ := shannon_sharp b0 bl
    have bound := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hb
    rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left b0] at bound
    exact ⟨P,lc,(add_le_add_right (EReal.coe_le_coe_iff.mpr (le_max_left C 0)) _).trans_lt bound⟩

end IntegerEntropy
