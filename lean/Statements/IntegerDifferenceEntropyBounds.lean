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

@[expose] public section
noncomputable section
namespace IntegerEntropy
open Finset Set

structure Law where
  p : ℤ → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : HasSum p 1

def TraceConcave (P : Law) : Prop :=
  (∀ i j k : ℤ, i≤j → j≤k → 0<P.p i → 0<P.p k → 0<P.p j) ∧
    ∀ i : ℤ, P.p (i-1)*P.p (i+1)≤(P.p i)^2

theorem one_minor (P : Law) (lc : TraceConcave P) {i j : ℤ} (h : i≤j) :
    P.p i * P.p (j+1) ≤ P.p (i+1)*P.p j := by
  induction j,h using Int.leInduction with
  | base => exact le_of_eq (mul_comm ..)
  | succ k hk ih =>
    by_cases e : P.p i=0
    · rw [e,zero_mul]; exact mul_nonneg (P.nonneg _) (P.nonneg _)
    by_cases f : P.p (k+1+1)=0
    · rw [f,mul_zero]; exact mul_nonneg (P.nonneg _) (P.nonneg _)
    have pos := lc.1 i (k+1) (k+1+1) (by omega) (by omega)
      (lt_of_le_of_ne (P.nonneg _) (Ne.symm e)) (lt_of_le_of_ne (P.nonneg _) (Ne.symm f))
    have adj := lc.2 (k+1)
    rw [show k+1-1=k by omega] at adj
    apply le_of_mul_le_mul_right (a:=P.p (k+1)) _ pos
    calc
      _ = (P.p i*P.p (k+1))*P.p (k+1+1) := by ring
      _ ≤ (P.p (i+1)*P.p k)*P.p (k+1+1) := mul_le_mul_of_nonneg_right ih (P.nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left adj (P.nonneg (i+1))]

theorem shift_minor (P : Law) (lc : TraceConcave P) {i j : ℤ} (h : i≤j) (m : ℕ) :
    P.p i*P.p (j+m) ≤ P.p j*P.p (i+m) := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    simp only [Nat.cast_succ,←add_assoc]
    by_cases a : P.p i=0
    · rw [a,zero_mul]; exact mul_nonneg (P.nonneg _) (P.nonneg _)
    by_cases b : P.p (j+m+1)=0
    · rw [b,mul_zero]; exact mul_nonneg (P.nonneg _) (P.nonneg _)
    have pos := lc.1 i (j+m) (j+m+1) (by omega) (by omega)
      (lt_of_le_of_ne (P.nonneg _) (Ne.symm a)) (lt_of_le_of_ne (P.nonneg _) (Ne.symm b))
    have step := one_minor P lc (i:=i+m) (j:=j+m) (by omega)
    apply le_of_mul_le_mul_right (a:=P.p (j+m)) _ pos
    calc
      _ = (P.p i*P.p (j+m))*P.p (j+m+1) := by ring
      _ ≤ (P.p j*P.p (i+m))*P.p (j+m+1) := mul_le_mul_of_nonneg_right ih (P.nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left step (P.nonneg j)]

def shift (P : Law) (m : ℤ) : Law where
  p i := P.p (i+m)
  nonneg i := P.nonneg _
  total := (Equiv.addRight m).hasSum_iff.mpr P.total

def mass (P : Law) (A : Set ℤ) := ∑' i,A.indicator P.p i
def joint (P Q : Law) (z : ℤ×ℤ) := P.p z.1*Q.p z.2
def prob (P Q : Law) (A : Set (ℤ×ℤ)) := ∑' z,A.indicator (joint P Q) z

theorem joint_sum (P Q : Law) : Summable (joint P Q) :=
  P.total.summable.mul_of_nonneg Q.total.summable P.nonneg Q.nonneg

theorem prob_rect (P Q : Law) (A B : Set ℤ) :
    prob P Q (A ×ˢ B)=mass P A*mass Q B := by
  classical
  have hA := P.total.summable.indicator (s:=A)
  have hB := Q.total.summable.indicator (s:=B)
  have xy := hA.mul_of_nonneg hB (fun i => indicator_nonneg (fun j _ => P.nonneg j) i)
    (fun i => indicator_nonneg (fun j _ => Q.nonneg j) i)
  rw [prob,mass,mass,hA.tsum_mul_tsum hB xy]
  apply tsum_congr; intro z
  by_cases h : z.1∈A <;> by_cases e : z.2∈B <;> simp [joint,h,e,Set.indicator]

theorem mass_compl (P : Law) (A : Set ℤ) : mass P Aᶜ=1-mass P A := by
  rw [eq_sub_iff_add_eq,mass,mass,←Summable.tsum_add (P.total.summable.indicator _) (P.total.summable.indicator _),←P.total.tsum_eq]
  apply tsum_congr; intro i
  by_cases h : i∈A <;> simp [h,Set.indicator]

theorem prob_swap (P Q : Law) (A : Set (ℤ×ℤ)) :
    prob Q P A=prob P Q (Prod.swap ⁻¹' A) := by
  classical
  rw [prob,prob,←(Equiv.prodComm ℤ ℤ).tsum_eq (fun z => A.indicator (joint Q P) z)]
  apply tsum_congr; intro z
  by_cases h : z.swap∈A <;> simp [joint,Set.indicator,h,mul_comm]

theorem prob_shift (P : Law) (m : ℤ) (A : Set (ℤ×ℤ)) :
    prob P (shift P m) A=prob P P ((fun z : ℤ×ℤ => (z.1,z.2-m)) ⁻¹' A) := by
  classical
  let e := (Equiv.refl ℤ).prodCongr (Equiv.addRight (-m))
  rw [prob,prob,←e.tsum_eq (fun z => A.indicator (joint P (shift P m)) z)]
  apply tsum_congr; intro z
  by_cases h : (z.1,z.2-m)∈A <;> simp [e,Set.indicator,joint,shift,sub_eq_add_neg,Prod.map] at h ⊢ <;> simp [h]

theorem mass_shift (P : Law) (m : ℤ) (A : Set ℤ) :
    mass (shift P m) A=mass P ((fun i => i-m) ⁻¹' A) := by
  classical
  rw [mass,mass,←(Equiv.addRight (-m)).tsum_eq (fun i => A.indicator (shift P m).p i)]
  apply tsum_congr; intro i
  by_cases h : i-m∈A <;> simp [shift,Set.indicator,sub_eq_add_neg] at h ⊢ <;> simp [h]

theorem subtract_event {α : Type*} (f : α→ℝ) (hs : Summable f) {A B C : Set α}
    (sub : B⊆A) (diff : ∀ z,z∈C ↔ z∈A ∧ z∉B) :
    (∑' z,A.indicator f z) - (∑' z,B.indicator f z) = ∑' z,C.indicator f z := by
  rw [←(hs.indicator A).tsum_sub (hs.indicator B)]
  apply tsum_congr; intro z
  by_cases a : z∈A <;> by_cases b : z∈B <;> simp [Set.indicator,a,b,diff]
  exact (a (sub b)).elim

theorem ordered_test (P : Law) (lc : TraceConcave P) (m : ℕ) (t : ℤ) :
    mass P (Set.Ico t (t+m)) ≤ prob P P {z | -(m:ℤ)<z.1-z.2 ∧ z.1-z.2≤m} := by
  classical
  let Q := shift P m
  let A := Set.Ici t
  let upper := {z : ℤ×ℤ | z.2<z.1}
  let rect := A ×ˢ Aᶜ
  have first : prob P Q rect - prob Q P rect=mass P (Set.Ico t (t+m)) := by
    rw [show rect=A ×ˢ Aᶜ from rfl,prob_rect,prob_rect,mass_compl,mass_compl]
    rw [show mass P A*(1-mass Q A)-mass Q A*(1-mass P A)=mass P A-mass Q A by ring]
    rw [show mass Q A=mass P ((fun i => i-(m:ℤ)) ⁻¹' A) from mass_shift ..]
    apply subtract_event _ P.total.summable
    · intro z hz; change t≤z-(m:ℤ) at hz; change t≤z; omega
    · intro z; change (t≤z ∧ z<t+m) ↔ (t≤z ∧ ¬t≤z-(m:ℤ)); omega
  have last : prob P Q upper - prob Q P upper = prob P P {z | -(m:ℤ)<z.1-z.2 ∧ z.1-z.2≤m} := by
    let H := fun z : ℤ×ℤ => (z.1,z.2-(m:ℤ))
    have lhs : prob P Q upper=prob P P (H ⁻¹' upper) := prob_shift .. 
    have rhs : prob Q P upper=prob P P (Prod.swap ⁻¹' H ⁻¹' Prod.swap ⁻¹' upper) :=
      (prob_swap P Q upper).trans ((prob_shift P m (Prod.swap ⁻¹' upper)).trans (prob_swap P P _))
    rw [lhs,rhs]
    apply subtract_event _ (joint_sum P P)
    · intro z h; change z.2<z.1-(m:ℤ) at h; change z.2-(m:ℤ)<z.1; omega
    · intro z; change (-(m:ℤ)<z.1-z.2 ∧ z.1-z.2≤m) ↔ (z.2-(m:ℤ)<z.1 ∧ ¬z.2<z.1-(m:ℤ)); omega
  rw [←first,←last,prob,prob,prob,prob,
    ←((joint_sum P Q).indicator rect).tsum_sub ((joint_sum Q P).indicator rect),
    ←((joint_sum P Q).indicator upper).tsum_sub ((joint_sum Q P).indicator upper)]
  apply Summable.tsum_le_tsum _ ((joint_sum P Q).indicator _ |>.sub ((joint_sum Q P).indicator _))
    ((joint_sum P Q).indicator _ |>.sub ((joint_sum Q P).indicator _))
  intro z
  by_cases a : z.2<z.1
  · have pos := shift_minor P lc a.le m
    by_cases b : z∈rect
    · simp [upper,a,b]
    · simp [upper,a,b,joint,Q,shift]; linarith
  · have b : z∉rect := by
      intro h; have hi : t≤z.1 := h.1; have hj : ¬t≤z.2 := h.2; omega
    simp [upper,a,b]

end IntegerEntropy

namespace IntegerEntropy
open Finset

theorem interval_floor (P : Law) (lc : TraceConcave P) {a b c : ℤ} (h : a≤b) (g : b≤c) :
    min (P.p a) (P.p c) ≤ P.p b := by
  by_cases ab : P.p a ≤ P.p b
  · exact (min_le_left ..).trans ab
  have drop : ∃ k, a≤k ∧ k<b ∧ P.p (k+1)<P.p k := by
    by_contra! nd
    apply ab
    induction b,h using Int.leInduction with
    | base => exact le_rfl
    | succ j h ih =>
      have h' : ∀ k,a≤k → k<j → P.p k≤P.p (k+1) := fun k u v => nd k u (by omega)
      exact (ih (by omega) (by intro a; exact ab (a.trans (nd j h (by omega)))) h').trans (nd j h (by omega))
  obtain ⟨k,_,kb,hd⟩ := drop
  have pk := (P.nonneg _).trans_lt hd
  have down (j : ℤ) (kj : k≤j) : P.p (j+1)≤P.p j := by
    apply le_of_mul_le_mul_left _ pk
    exact (one_minor P lc kj).trans (mul_le_mul_of_nonneg_right hd.le (P.nonneg _))
  apply (min_le_right ..).trans
  induction c,g using Int.leInduction with
  | base => exact le_rfl
  | succ j h ih => exact (down j (by omega)).trans ih

theorem compress_enclosed (P : Law) (lc : TraceConcave P) (n : ℕ) (a : ℤ)
    (s : Finset ℤ) (hs : s⊆Ico a (a+n)) :
    ∃ t : ℤ, ∑ i∈s,P.p i ≤ ∑ i∈Ico t (t+s.card),P.p i := by
  classical
  induction n generalizing a s with
  | zero =>
    have eq : s=∅ := by simpa using hs
    simp [eq]
  | succ n ih =>
    let b := a+(n:ℤ)
    have cover {x} (hx : x∈s) : a≤x ∧ x≤b := by have := mem_Ico.mp (hs hx); dsimp [b]; omega
    by_cases all : Ico a (b+1) ⊆ s
    · have eq : s=Ico a (b+1) := Finset.Subset.antisymm (by simpa [b, Nat.cast_succ,add_assoc] using hs) all
      refine ⟨a,?_⟩
      rw [eq,Int.card_Ico]
      have len : (b+1-a).toNat=n+1 := by dsimp [b]; omega
      rw [len]; simp [b,Nat.cast_succ,add_assoc]
    obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp all
    have inJ := mem_Ico.mp hj
    have shiftLeft (r : Finset ℤ) (bound : ∀ x∈r,a<x ∧ x≤b) (c : r.card=s.card)
        (dom : ∑ i∈s,P.p i ≤ ∑ i∈r,P.p i) :
        ∃ t : ℤ, ∑ i∈s,P.p i ≤ ∑ i∈Ico t (t+s.card),P.p i := by
      have sub : r⊆Ico (a+1) (a+1+n) := by
        intro x hx; obtain ⟨l,u⟩ := bound x hx; dsimp [b] at u; apply mem_Ico.mpr; omega
      obtain ⟨t,ht⟩ := ih (a+1) r sub
      rw [c] at ht; exact ⟨t,dom.trans ht⟩
    have shiftRight (r : Finset ℤ) (bound : ∀ x∈r,a≤x ∧ x<b) (c : r.card=s.card)
        (dom : ∑ i∈s,P.p i ≤ ∑ i∈r,P.p i) :
        ∃ t : ℤ, ∑ i∈s,P.p i ≤ ∑ i∈Ico t (t+s.card),P.p i := by
      have sub : r⊆Ico a (a+n) := fun x hx => mem_Ico.mpr (bound x hx)
      obtain ⟨t,ht⟩ := ih a r sub
      rw [c] at ht; exact ⟨t,dom.trans ht⟩
    by_cases ha : a∈s
    · by_cases hb : b∈s
      · have mid := interval_floor P lc inJ.1 (show j≤b by omega)
        have aj : a<j := lt_of_le_of_ne inJ.1 (fun eq => hjs (eq ▸ ha))
        have jb : j<b := lt_of_le_of_ne (by omega) (fun eq => hjs (eq ▸ hb))
        by_cases small : P.p a≤P.p b
        · rw [min_eq_left small] at mid
          have fresh : j∉s.erase a := fun h => hjs (mem_of_mem_erase h)
          apply shiftLeft (insert j (s.erase a)) _ _ _
          · intro x hx; rcases mem_insert.mp hx with rfl|hx
            · exact ⟨aj,jb.le⟩
            · obtain ⟨ne,hx⟩ := mem_erase.mp hx
              exact ⟨lt_of_le_of_ne (cover hx).1 ne.symm,(cover hx).2⟩
          · rw [card_insert_of_notMem fresh,card_erase_add_one ha]
          · rw [sum_insert fresh,←add_sum_erase s P.p ha]; linarith
        · rw [min_eq_right (le_of_not_ge small)] at mid
          have fresh : j∉s.erase b := fun h => hjs (mem_of_mem_erase h)
          apply shiftRight (insert j (s.erase b)) _ _ _
          · intro x hx; rcases mem_insert.mp hx with rfl|hx
            · exact ⟨aj.le,jb⟩
            · obtain ⟨ne,hx⟩ := mem_erase.mp hx
              exact ⟨(cover hx).1,lt_of_le_of_ne (cover hx).2 ne⟩
          · rw [card_insert_of_notMem fresh,card_erase_add_one hb]
          · rw [sum_insert fresh,←add_sum_erase s P.p hb]; linarith
      · exact shiftRight s (fun x hx => ⟨(cover hx).1,lt_of_le_of_ne (cover hx).2 (fun e => hb (e ▸ hx))⟩) rfl le_rfl
    · exact shiftLeft s (fun x hx => ⟨lt_of_le_of_ne (cover hx).1 (fun e => ha (e ▸ hx)),(cover hx).2⟩) rfl le_rfl

theorem best_block (P : Law) (lc : TraceConcave P) (s : Finset ℤ) :
    ∃ t : ℤ, ∑ i∈s,P.p i ≤ ∑ i∈Ico t (t+s.card),P.p i := by
  by_cases h : s.Nonempty
  · let a := s.min' h
    let b := s.max' h
    apply compress_enclosed P lc (b-a+1).toNat a s
    intro i hi
    have u : i≤b := le_max' _ _ hi
    have l : a ≤ i := min'_le _ _ hi
    exact mem_Ico.mpr ⟨l,by omega⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

end IntegerEntropy

namespace IntegerEntropy
open Finset

def difference (P : Law) (d : ℤ) := ∑' j,P.p (d+j)*P.p j
def coordinates : ℤ×ℤ ≃ ℤ×ℤ where
  toFun z := (z.1+z.2,z.2)
  invFun z := (z.1-z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem difference_nonneg (P : Law) (d : ℤ) : 0≤difference P d :=
  tsum_nonneg fun j => mul_nonneg (P.nonneg _) (P.nonneg _)

theorem event_difference (P : Law) (A : Set ℤ) :
    prob P P {w | w.1-w.2∈A} = ∑' d,A.indicator (difference P) d := by
  classical
  let f := ({w : ℤ×ℤ | w.1-w.2∈A} : Set _).indicator (joint P P)
  have sm : Summable (f ∘ coordinates) := coordinates.summable_iff.mpr ((joint_sum P P).indicator _)
  change (∑' w,f w)=_
  rw [←coordinates.tsum_eq f]
  change (∑' w,(f ∘ coordinates) w)=_
  rw [sm.tsum_prod]
  apply tsum_congr; intro d
  by_cases h : d∈A
  · simp [f,difference,Set.indicator,h,coordinates,joint,Function.comp_def]
  · simp [f,difference,Set.indicator,h,coordinates,joint,Function.comp_def]

def differenceLaw (P : Law) : Law where
  p := difference P
  nonneg := difference_nonneg P
  total := by
    have sm : Summable (joint P P ∘ coordinates) := coordinates.summable_iff.mpr (joint_sum P P)
    have ss : Summable (difference P) := sm.prod
    apply ss.hasSum_iff.mpr
    calc
      _ = ∑' z,(joint P P ∘ coordinates) z := sm.tsum_prod.symm
      _ = ∑' z,joint P P z := coordinates.tsum_eq _
      _ = (∑' i,P.p i)*(∑' i,P.p i) := (P.total.summable.tsum_mul_tsum P.total.summable (joint_sum P P)).symm
      _ = 1 := by rw [P.total.tsum_eq]; norm_num

theorem finite_mass {α : Type*} (f : α→ℝ) (s : Finset α) :
    (∑' x,(s : Set α).indicator f x)=∑ x∈s,f x := by classical exact (sum_eq_tsum_indicator f s).symm

def central (m : ℕ) := Ioc (-(m:ℤ)) (m:ℤ)
theorem central_card (m : ℕ) : (central m).card=2*m := by simp [central,Int.card_Ioc]; omega

theorem even_mass (P : Law) (lc : TraceConcave P) (s : Finset ℤ) :
    ∑ i∈s,P.p i ≤ ∑ j∈central s.card,difference P j := by
  obtain ⟨t,h⟩ := best_block P lc s
  have hr := ordered_test P lc s.card t
  rw [show Set.Ico t (t+(s.card:ℤ))=(Ico t (t+(s.card:ℤ)) : Finset ℤ) by ext; simp,mass,finite_mass] at hr
  have hh := event_difference P (central s.card)
  rw [finite_mass] at hh
  apply h.trans
  apply hr.trans_eq
  simpa only [central,Finset.mem_coe,Finset.mem_Ioc] using hh

theorem rebalance (f : ℤ→ℝ) (a b : Finset ℤ) :
    ∃ c d : Finset ℤ, c.card≤d.card ∧ d.card≤c.card+1 ∧ c.card+d.card=a.card+b.card ∧
      (∑ i∈a,f i)+(∑ i∈b,f i)=(∑ i∈c,f i)+(∑ i∈d,f i) := by
  classical
  suffices main : ∀ n (a b : Finset ℤ), b.card=n → a.card≤n →
    ∃ c d : Finset ℤ,c.card≤d.card ∧ d.card≤c.card+1 ∧ c.card+d.card=a.card+b.card ∧
      (∑ i∈a,f i)+(∑ i∈b,f i)=(∑ i∈c,f i)+(∑ i∈d,f i) by
    rcases le_total a.card b.card with h|h
    · exact main _ a b rfl h
    · obtain ⟨c,d,cc,dc,sz,hv⟩ := main _ b a rfl h
      exact ⟨c,d,cc,dc,by omega,by linarith⟩
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b bn ab
    by_cases next : b.card≤a.card+1
    · exact ⟨a,b,by omega,next,rfl,rfl⟩
    have nsub : ¬b⊆a := fun h => next (by have := card_le_card h; omega)
    obtain ⟨x,xb,xa⟩ := Finset.not_subset.mp nsub
    have dc := card_erase_add_one xb
    have ac := card_insert_of_notMem xa
    obtain ⟨c,d,cc,dd,sz,eq⟩ := ih (b.erase x).card (by omega) (insert x a) (b.erase x) rfl (by omega)
    rw [sum_insert xa] at eq
    have remove := add_sum_erase b f xb
    exact ⟨c,d,cc,dd,by omega,by linarith⟩

theorem central_step (m : ℕ) :
    central (m+1)=insert (-(m:ℤ)) (insert ((m:ℤ)+1) (central m)) := by
  ext i; simp [central]; omega

theorem two_blocks (P : Law) (lc : TraceConcave P) (a b : Finset ℤ) :
    ∃ s : Finset ℤ,s.card=a.card+b.card ∧
      ((∑ i∈a,P.p i)+(∑ i∈b,P.p i))/2 ≤ ∑ j∈s,difference P j := by
  obtain ⟨u,v,uv,vu,sz,eq⟩ := rebalance P.p a b
  have hu := even_mass P lc u
  have hv := even_mass P lc v
  rw [eq,←sz]
  by_cases same : v.card=u.card
  · rw [same] at hv ⊢
    exact ⟨central u.card,by rw [central_card]; omega,by linarith⟩
  have plus : v.card=u.card+1 := by omega
  let d : ℤ := u.card
  have hL : -d∉central u.card := by simp [central,d]
  have hR : d+1∉central u.card := by simp [central,d]
  have ne : -d≠d+1 := by dsimp [d];omega
  rw [plus,central_step,Finset.sum_insert (by simpa [ne,d] using hL),Finset.sum_insert hR] at hv
  by_cases cmp : difference P (-d) ≤ difference P (d+1)
  · refine ⟨insert (d+1) (central u.card),?_,?_⟩
    · rw [card_insert_of_notMem hR,central_card];omega
    · rw [sum_insert hR]; change _ ≤ difference P (d+1)+_ ; change _≤difference P (-d)+(difference P (d+1)+_) at hv; linarith
  · refine ⟨insert (-d) (central u.card),?_,?_⟩
    · rw [card_insert_of_notMem hL,central_card];omega
    · rw [sum_insert hL]; change _≤difference P (-d)+(difference P (d+1)+_) at hv; linarith

/-- Finite-set form of majorization on countable alphabets. -/
def Majorizes {α β : Type*} (f : α→ℝ) (g : β→ℝ) :=
  ∀ t : Finset β,∃ s : Finset α,s.card=t.card ∧ ∑ j∈t,g j ≤ ∑ i∈s,f i
def doubled (P : Law) (j : Bool×ℤ) := P.p j.2/2

theorem difference_majorizes (P : Law) (lc : TraceConcave P) :
    Majorizes (difference P) (doubled P) := by
  classical
  intro t
  let fiber (b : Bool) := (t.filter (fun z => z.1=b)).image Prod.snd
  let emb (b : Bool) : ℤ ↪ Bool×ℤ := ⟨(b,·),fun _ _ h => congrArg Prod.snd h⟩
  have emb_apply (b : Bool) (i : ℤ) : emb b i=(b,i) := rfl
  have image (b : Bool) : (fiber b).map (emb b)=t.filter (fun z => z.1=b) := by
    ext z; rcases z with ⟨c,i⟩; cases b <;> cases c <;> simp [fiber,Finset.mem_map,Finset.mem_image,emb_apply]
  have disj : Disjoint (t.filter (fun z => z.1=false)) (t.filter (fun z => z.1=true)) := by
    apply Finset.disjoint_left.mpr; intro z h hz; simp at h hz; simp_all
  have union : t.filter (fun z => z.1=false) ∪ t.filter (fun z => z.1=true)=t := by
    ext z; cases h : z.1 <;> simp [h]
  obtain ⟨s,sc,h⟩ := two_blocks P lc (fiber false) (fiber true)
  refine ⟨s,?_,?_⟩
  · rw [←union,card_union_of_disjoint disj,←image,←image,card_map,card_map,sc]
  · rw [←union,sum_union disj,←image,←image,Finset.sum_map,Finset.sum_map]
    simpa [doubled,Finset.sum_div,add_div,emb_apply] using h

end IntegerEntropy

namespace IntegerEntropy
open Finset Set MeasureTheory Real
open scoped NNReal ENNReal

theorem doubled_total (P : Law) : HasSum (doubled P) 1 := by
  let f := fun _ : Bool => (1/2:ℝ)
  have sf : Summable f := Summable.of_finite
  have prod := sf.mul_of_nonneg P.total.summable (fun b => by dsimp [f];norm_num) P.nonneg
  have total := sf.tsum_mul_tsum P.total.summable prod
  have bool : (∑' b,f b)=1 := by simp [tsum_fintype,f]
  rw [bool,P.total.tsum_eq,one_mul] at total
  have hd : doubled P=(fun z : Bool×ℤ => f z.1 * P.p z.2) := by ext;unfold doubled f;ring
  rw [hd];exact prod.hasSum_iff.mpr total.symm

def hinge (x c : ℝ) := max (x-c) 0
theorem hinge_summable {α : Type*} {f : α→ℝ} (hn : ∀ x,0≤f x) (s : Summable f) {c : ℝ} (hc : 0≤c) :
    Summable (fun i => hinge (f i) c) :=
  s.of_nonneg_of_le (fun _ => le_max_right ..) (fun i => max_le (by linarith) (hn _))

theorem stop_loss {α β : Type*} {f : α→ℝ} {g : β→ℝ} (fnn : ∀ i,0≤f i) (sf : Summable f)
    (h : Majorizes f g) {c : ℝ} (hc : 0≤c) :
    (∑' j,hinge (g j) c) ≤ ∑' i,hinge (f i) c := by
  classical
  apply Real.tsum_le_of_sum_le (fun j => le_max_right ..)
  intro t
  let v := t.filter fun j => c≤g j
  obtain ⟨s,sc,le⟩ := h v
  have sv : ∑ j∈t,hinge (g j) c = ∑ j∈v,(g j-c) := by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    by_cases h : c≤g j
    · simp [hinge,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [hinge,h,max_eq_right (by linarith : g j-c≤0)]
  calc
    _ = _ := sv
    _ = (∑ j∈v,g j)-v.card*c := by simp [sum_sub_distrib]
    _ ≤ (∑ i∈s,f i)-s.card*c := by rw [sc];linarith
    _ = ∑ i∈s,(f i-c) := by simp [sum_sub_distrib]
    _ ≤ ∑ i∈s,hinge (f i) c := sum_le_sum fun _ _ => le_max_left .. 
    _ ≤ _ := (hinge_summable fnn sf hc).sum_le_tsum _ (fun _ _ => le_max_right ..)

theorem clipped_eq {A : Type*} {v : A→ℝ} (z : ∀ x,0≤v x) (m : HasSum v 1) {c : ℝ} (hc : 0≤c) :
      (∑' x,min (v x) c)=1-∑' x,hinge (v x) c := by
    rw [←m.tsum_eq,←m.summable.tsum_sub (hinge_summable z m.summable hc)]
    apply tsum_congr; intro i;unfold hinge;grind

theorem clipped_mass {α β : Type*} {f : α→ℝ} {g : β→ℝ} (fnn : ∀ i,0≤f i) (sf : HasSum f 1)
    (gnn : ∀ j,0≤g j) (sg : HasSum g 1) (h : Majorizes f g) {c : ℝ} (hc : 0≤c) :
    (∑' i,min (f i) c) ≤ ∑' j,min (g j) c := by
  rw [clipped_eq fnn sf hc,clipped_eq gnn sg hc];exact sub_le_sub_left (stop_loss fnn sf.summable h hc) _

theorem difference_clip (P : Law) (lc : TraceConcave P) {c : ℝ} (hc : 0≤c) :
    (∑' i,min (difference P i) c) ≤ ∑' j,min (doubled P j) c :=
  clipped_mass (difference_nonneg P) (differenceLaw P).total (fun j => div_nonneg (P.nonneg _) (by norm_num))
    (doubled_total P) (difference_majorizes P lc) hc

end IntegerEntropy

namespace IntegerEntropy
open Finset Set MeasureTheory Real
open scoped ENNReal NNReal

def kernel (x t : ℝ) := min x t / t
theorem ker_bounds {x t : ℝ} (x0 : 0≤x) (t0 : 0<t) : 0≤kernel x t ∧ kernel x t ≤ 1 :=
  ⟨div_nonneg (le_min x0 t0.le) t0.le,(div_le_one t0).mpr (min_le_right ..)⟩

theorem ker_integrable {x : ℝ} (x0 : 0≤x) : IntegrableOn (kernel x) (Set.Ioc 0 1) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' (f:=kernel x) hi
    (((measurable_const.min measurable_id).div measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have h := ker_bounds x0 ht.1
  rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2

theorem ker_integral {x : ℝ} (x0 : 0≤x) (x1 : x≤1) :
    (∫ t in Set.Ioc 0 1,kernel x t)=x+(-x*Real.log x) := by
  by_cases z : x=0
  · subst x;simp
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    simp [kernel,min_eq_left ht.1.le]
  have xp : 0<x := lt_of_le_of_ne x0 (Ne.symm z)
  have hi := ker_integrable x0
  rw [←Ioc_union_Ioc_eq_Ioc x0 x1,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc_right x1)) (hi.mono_set (Set.Ioc_subset_Ioc_left x0))]
  have l : (∫ t in Set.Ioc 0 x,kernel x t)=x := by
    rw [setIntegral_congr_fun (g:=fun _ => (1:ℝ)) measurableSet_Ioc (fun t ht => by
      rw [kernel,min_eq_right ht.2,div_self ht.1.ne'])]
    simp [Real.volume_real_Ioc_of_le x0]
  rw [l]
  have h : (∫ t in Set.Ioc x 1,kernel x t)=∫ t in x..1,x*(1/t) := by
    rw [intervalIntegral.integral_of_le x1];apply setIntegral_congr_fun measurableSet_Ioc;intro t ht
    simp [kernel,min_eq_left ht.1.le,div_eq_mul_inv]
  rw [h,intervalIntegral.integral_const_mul,integral_one_div_of_pos xp zero_lt_one,one_div,Real.log_inv];ring

def shannon {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,ENNReal.ofReal (-f i*Real.log (f i))

theorem atom_le_one {α : Type*} {f : α→ℝ} (h : ∀i,0≤f i) (m : HasSum f 1) (i : α) : f i≤1 := by
  rw [←m.tsum_eq];exact m.summable.le_tsum i (fun _ _ => h _)

theorem kernel_representation {α : Type*} [Countable α] {f : α→ℝ} (h : ∀i,0≤f i) (m : HasSum f 1) :
    (∫⁻ t in Set.Ioc (0:ℝ) 1,∑' i,ENNReal.ofReal (kernel (f i) t))=1+shannon f := by
  rw [lintegral_tsum (fun i => by unfold kernel;fun_prop)]
  have point (i : α) : (∫⁻ t in Set.Ioc (0:ℝ) 1,ENNReal.ofReal (kernel (f i) t)) =
      ENNReal.ofReal (f i)+ENNReal.ofReal (-f i*Real.log (f i)) := by
    have le := atom_le_one h m i
    rw [←ofReal_integral_eq_lintegral_ofReal (ker_integrable (h i))
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht;exact (ker_bounds (h i) ht.1).1),
      ker_integral (h i) le,ENNReal.ofReal_add (h i) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (h _)) (Real.log_nonpos (h _) le))]
  simp_rw [point];rw [ENNReal.tsum_add,←ENNReal.ofReal_tsum_of_nonneg h m.summable,m.tsum_eq,ENNReal.ofReal_one];rfl

theorem summed_kernel {A : Type*} {v : A→ℝ} (nn : ∀i,0≤v i) (sm : HasSum v 1) {t : ℝ} (ht : 0<t) :
      (∑' i,ENNReal.ofReal (kernel (v i) t))=ENNReal.ofReal ((∑' i,min (v i) t)/t) := by
    have sc : Summable (fun i => min (v i) t) := sm.summable.of_nonneg_of_le (fun i => le_min (nn _) ht.le) (fun _ => min_le_left ..)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => (ker_bounds (nn i) ht).1) (sc.div_const _)]
    unfold kernel;rw [tsum_div_const]

theorem shannon_of_majorizes {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (f0 : ∀i,0≤f i) (fm : HasSum f 1) (g0 : ∀j,0≤g j) (gm : HasSum g 1) (h : Majorizes f g) :
    shannon f ≤ shannon g := by
  suffices hs : 1+shannon f ≤ 1+shannon g by exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hs
  rw [←kernel_representation f0 fm,←kernel_representation g0 gm]
  apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  rw [summed_kernel f0 fm ht.1,summed_kernel g0 gm ht.1]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (clipped_mass f0 fm g0 gm h ht.1.le) ht.1.le)

theorem shannon_doubled (P : Law) : shannon (doubled P)=shannon P.p+ENNReal.ofReal (Real.log 2) := by
  have atAtom (x : ℝ) (nn : 0≤x) (le : x≤1) :
      ENNReal.ofReal (-(x/2)*Real.log (x/2))=
        (ENNReal.ofReal (-x*Real.log x)+ENNReal.ofReal x*ENNReal.ofReal (Real.log 2))/2 := by
    by_cases z : x=0
    · simp [z]
    have p := Real.log_nonpos nn le
    have log0 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    rw [Real.log_div z (by norm_num),←ENNReal.ofReal_mul nn,←ENNReal.ofReal_add (mul_nonneg_of_nonpos_of_nonpos (by linarith) p) (mul_nonneg nn log0),
      ←show ENNReal.ofReal (2:ℝ)=2 by norm_num,←ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1;ring
  unfold shannon
  have tot := ENNReal.ofReal_tsum_of_nonneg P.nonneg P.total.summable
  rw [P.total.tsum_eq,ENNReal.ofReal_one] at tot
  rw [ENNReal.tsum_prod'];simp only [doubled,atAtom _ (P.nonneg _) (atom_le_one P.nonneg P.total _),tsum_fintype,Fintype.sum_bool]
  simp_rw [div_eq_mul_inv,ENNReal.tsum_mul_right,ENNReal.tsum_add,ENNReal.tsum_mul_right,←tot,one_mul]
  rw [←mul_add,show (2:ℝ≥0∞)⁻¹+2⁻¹=1 by rw [←two_mul,ENNReal.mul_inv_cancel] <;> norm_num,mul_one]

theorem shannon_difference (P : Law) (lc : TraceConcave P) :
    shannon (difference P) ≤ shannon P.p + ENNReal.ofReal (Real.log 2) := by
  rw [←shannon_doubled]
  exact shannon_of_majorizes (difference_nonneg P) (differenceLaw P).total
    (fun j => div_nonneg (P.nonneg _) (by norm_num)) (doubled_total P) (difference_majorizes P lc)

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped ENNReal NNReal

def highPiece (r x t : ℝ) := hinge x t * t^(r-2)
def lowPiece (r x t : ℝ) := min x t * t^(r-2)

theorem integrate_power {r x y : ℝ} (xy : x≤y) (h : -1<r ∨ (r≠-1 ∧ 0<x)) :
    (∫ t in Ioc x y,t^r)=(y^(r+1)-x^(r+1))/(r+1) := by
  rw [←intervalIntegral.integral_of_le xy];apply integral_rpow
  rcases h with h|⟨ne,px⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne,by rw [uIcc_of_le xy];intro o;linarith [o.1]⟩

theorem integrable_power {r x y : ℝ} (xy : x≤y) (h : -1<r ∨ 0<x) :
    IntegrableOn (fun t : ℝ => t^r) (Ioc x y) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le xy).mp
  rcases h with hr|px
  · exact intervalIntegral.intervalIntegrable_rpow' hr
  · exact intervalIntegral.intervalIntegrable_rpow (Or.inr (by rw [uIcc_of_le xy];intro o;linarith [o.1]))

theorem high_integral {r x : ℝ} (hr : 1<r) (hx : 0≤x) (x1 : x≤1) :
    IntegrableOn (highPiece r x) (Ioc 0 1) ∧
    (∫ t in Ioc 0 1,highPiece r x t)=x^r/(r*(r-1)) := by
  let F := fun t : ℝ => x*t^(r-2)-t^(r-1)
  have e0 : -1<r-2 := by linarith
  have e1 : -1<r-1 := by linarith
  have h0 := integrable_power hx (Or.inl e0)
  have h1 := integrable_power hx (Or.inl e1)
  have iF : IntegrableOn F (Ioc 0 x) := (h0.const_mul x).sub h1
  have equal : EqOn (highPiece r x) F (Ioc 0 x) := by
    intro t ht
    have rp : t*t^(r-2)=t^(r-1) := by nth_rewrite 1 [←Real.rpow_one t];rw [←Real.rpow_add ht.1];congr 1;ring
    change max (x-t) 0*t^(r-2)=x*t^(r-2)-t^(r-1)
    rw [max_eq_left (sub_nonneg.mpr ht.2)];linarith only [rp]
  have zero : EqOn (highPiece r x) (fun _ => (0:ℝ)) (Ioc x 1) := fun t ht => by
    simp [highPiece,hinge,max_eq_right (sub_nonpos.mpr ht.1.le)]
  have iL := iF.congr_fun equal.symm measurableSet_Ioc
  have iR : IntegrableOn (highPiece r x) (Ioc x 1) :=
    (integrableOn_zero ..).congr_fun zero.symm measurableSet_Ioc
  rw [←Ioc_union_Ioc_eq_Ioc hx x1,integrableOn_union,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc iL iR,
    setIntegral_congr_fun measurableSet_Ioc equal,setIntegral_congr_fun measurableSet_Ioc zero]
  refine ⟨⟨iL,iR⟩,?_⟩
  simp only [integral_zero,add_zero]
  change (∫ t in Ioc 0 x, x*t^(r-2)-t^(r-1))=_
  rw [integral_sub (h0.const_mul _) h1,integral_const_mul,integrate_power hx (Or.inl e0),
    integrate_power hx (Or.inl e1),show r-2+1=r-1 by ring,show r-1+1=r by ring,
    Real.zero_rpow (by linarith : r-1≠0),Real.zero_rpow (by linarith : r≠0),sub_zero,sub_zero]
  have ex : x*x^(r-1)=x^r := by
    by_cases z : x=0
    · simp [z,Real.zero_rpow (by linarith : r≠0)]
    · nth_rewrite 1 [←Real.rpow_one x];rw [←Real.rpow_add (lt_of_le_of_ne hx (Ne.symm z))];congr 1;ring
  field_simp [show r-1≠0 by linarith,show r≠0 by linarith]
  nlinarith [congrArg (fun t : ℝ => t*r) ex]

theorem low_integral {r x : ℝ} (hr : 0<r) (r1 : r<1) (hx : 0≤x) (x1 : x≤1) :
    IntegrableOn (lowPiece r x) (Ioc 0 1) ∧
    (∫ t in Ioc 0 1,lowPiece r x t)=(x^r-r*x)/(r*(1-r)) := by
  by_cases z : x=0
  · subst x
    have zz : EqOn (lowPiece r 0) (fun _ => (0:ℝ)) (Ioc 0 1) := fun t ht => by simp [lowPiece,min_eq_left ht.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc zz]
    exact ⟨(integrableOn_zero ..).congr_fun zz.symm measurableSet_Ioc,by simp [Real.zero_rpow hr.ne']⟩
  have xp := lt_of_le_of_ne hx (Ne.symm z)
  have e1 : -1<r-1 := by linarith
  have h1 := integrable_power hx (Or.inl e1)
  have h2 := integrable_power (r:=r-2) x1 (Or.inr xp)
  have leq : EqOn (lowPiece r x) (fun t => t^(r-1)) (Ioc 0 x) := by
    intro t ht;unfold lowPiece;rw [min_eq_right ht.2]
    nth_rewrite 1 [←Real.rpow_one t];rw [←Real.rpow_add ht.1];congr 1;ring
  have req : EqOn (lowPiece r x) (fun t => x*t^(r-2)) (Ioc x 1) := fun t ht => by simp [lowPiece,min_eq_left ht.1.le]
  have iL := h1.congr_fun leq.symm measurableSet_Ioc
  have hR : IntegrableOn (fun t : ℝ => x*t^(r-2)) (Ioc x 1) := h2.const_mul x
  have iR := hR.congr_fun req.symm measurableSet_Ioc
  rw [←Ioc_union_Ioc_eq_Ioc hx x1,integrableOn_union,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc iL iR,
    setIntegral_congr_fun measurableSet_Ioc leq,setIntegral_congr_fun measurableSet_Ioc req]
  refine ⟨⟨iL,iR⟩,?_⟩
  rw [integral_const_mul,integrate_power hx (Or.inl e1),integrate_power x1 (Or.inr ⟨by linarith,xp⟩),
    show r-1+1=r by ring,show r-2+1=r-1 by ring,Real.zero_rpow hr.ne',sub_zero,Real.one_rpow]
  have ex : x*x^(r-1)=x^r := by nth_rewrite 1 [←Real.rpow_one x];rw [←Real.rpow_add xp];congr 1;ring
  field_simp [hr.ne',show 1-r≠0 by linarith,show r-1≠0 by linarith]
  nlinarith [ex,congrArg (fun t : ℝ => t*r) ex,congrArg (fun t : ℝ => t*r^2) ex]

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped NNReal ENNReal

def powerMass {α : Type*} (f : α→ℝ) (r : ℝ) := ∑' i,ENNReal.ofReal (f i^r)
def integrated {α : Type*} (f : α→ℝ) (F : ℝ→ℝ→ℝ) :=
  ∫⁻ t in Ioc (0:ℝ) 1,∑' i,ENNReal.ofReal (F (f i) t)

theorem integrated_sum {α : Type*} [Countable α] (f : α→ℝ) (F : ℝ→ℝ→ℝ)
    (m : ∀ i,Measurable (F (f i))) (ii : ∀ i,IntegrableOn (F (f i)) (Ioc 0 1))
    (nn : ∀ i,∀ t∈Ioc (0:ℝ) 1,0≤F (f i) t) :
    integrated f F = ∑' i,ENNReal.ofReal (∫ t in Ioc 0 1,F (f i) t) := by
  rw [integrated,lintegral_tsum (fun i => (m i).ennreal_ofReal.aemeasurable)]
  apply tsum_congr;intro i
  exact (ofReal_integral_eq_lintegral_ofReal (ii i)
    (by filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht;exact nn i t ht)).symm

theorem high_representation {α : Type*} [Countable α] {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1)
    {r : ℝ} (hr : 1<r) :
    powerMass f r=ENNReal.ofReal (r*(r-1))*integrated f (highPiece r) := by
  have cp : 0<r*(r-1) := mul_pos (by linarith) (by linarith)
  rw [integrated_sum f (highPiece r) (fun i => by unfold highPiece hinge;fun_prop)
    (fun i => (high_integral hr (fnn i) (atom_le_one fnn fm i)).1)
    (fun i t ht => mul_nonneg (le_max_right ..) (Real.rpow_nonneg ht.1.le _)),←ENNReal.tsum_mul_left]
  apply tsum_congr;intro i
  rw [(high_integral hr (fnn i) (atom_le_one fnn fm i)).2,←ENNReal.ofReal_mul cp.le]
  congr 1;field_simp [cp.ne']

theorem low_representation {α : Type*} [Countable α] {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1)
    {r : ℝ} (hr : 0<r) (r1 : r<1) :
    powerMass f r=ENNReal.ofReal r+ENNReal.ofReal (r*(1-r))*integrated f (lowPiece r) := by
  have cp : 0<r*(1-r) := mul_pos hr (by linarith)
  have mass : ∑' i,ENNReal.ofReal (f i)=1 := by rw [←ENNReal.ofReal_tsum_of_nonneg fnn fm.summable,fm.tsum_eq,ENNReal.ofReal_one]
  rw [integrated_sum f (lowPiece r) (fun i => by unfold lowPiece;fun_prop)
    (fun i => (low_integral hr r1 (fnn i) (atom_le_one fnn fm i)).1)
    (fun i t ht => mul_nonneg (le_min (fnn _) ht.1.le) (Real.rpow_nonneg ht.1.le _)),←ENNReal.tsum_mul_left]
  conv_rhs => lhs;rw [←mul_one (ENNReal.ofReal r),←mass,←ENNReal.tsum_mul_left]
  rw [←ENNReal.tsum_add];apply tsum_congr;intro i
  have np : 0≤∫ t in Ioc 0 1,lowPiece r (f i) t := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    exact mul_nonneg (le_min (fnn _) ht.1.le) (Real.rpow_nonneg ht.1.le _))
  rw [←ENNReal.ofReal_mul hr.le,←ENNReal.ofReal_mul cp.le,←ENNReal.ofReal_add (mul_nonneg hr.le (fnn i)) (mul_nonneg cp.le np),
    (low_integral hr r1 (fnn i) (atom_le_one fnn fm i)).2]
  congr 1;field_simp [cp.ne'];ring

theorem weighted_sum {α : Type*} {f : α→ℝ} (nn : ∀ i,0≤f i) (s : Summable f) {v : ℝ} (v0 : 0≤v) :
    (∑' i,ENNReal.ofReal (f i*v))=ENNReal.ofReal ((∑' i,f i)*v) := by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (nn _) v0) (s.mul_right _),tsum_mul_right]

theorem high_power_order {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g)
    {r : ℝ} (hr : 1<r) : powerMass g r ≤ powerMass f r := by
  rw [high_representation gnn gm hr,high_representation fnn fm hr]
  apply mul_le_mul_of_nonneg_left _ (zero_le);apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have p := Real.rpow_nonneg ht.1.le (r-2)
  unfold highPiece;rw [weighted_sum (f:=fun j => hinge (g j) t) (fun _ => le_max_right ..) (hinge_summable gnn gm.summable ht.1.le) p,
    weighted_sum (f:=fun i => hinge (f i) t) (fun _ => le_max_right ..) (hinge_summable fnn fm.summable ht.1.le) p]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (stop_loss fnn fm.summable maj ht.1.le) p)

theorem low_power_order {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g)
    {r : ℝ} (hr : 0<r) (r1 : r<1) : powerMass f r ≤ powerMass g r := by
  rw [low_representation gnn gm hr r1,low_representation fnn fm hr r1]
  apply add_le_add_right;apply mul_le_mul_of_nonneg_left _ (zero_le);apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have p := Real.rpow_nonneg ht.1.le (r-2)
  unfold lowPiece
  rw [weighted_sum (fun i => le_min (fnn i) ht.1.le) (fm.summable.of_nonneg_of_le (fun i => le_min (fnn i) ht.1.le) (fun _ => min_le_left ..)) p,
    weighted_sum (fun i => le_min (gnn i) ht.1.le) (gm.summable.of_nonneg_of_le (fun i => le_min (gnn i) ht.1.le) (fun _ => min_le_left ..)) p]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (clipped_mass fnn fm gnn gm maj ht.1.le) p)

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped ENNReal NNReal

/-- The logarithm of the effective support size, using the ordinary Rényi formula at orders other than one. -/
def renyi {α : Type*} (f : α→ℝ) (r : ℝ) : EReal := ENNReal.log ((powerMass f r)^((1-r)⁻¹))

theorem powerMass_pos {α : Type*} {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1) (r : ℝ) :
    0<powerMass f r := by
  have h : ∃i,0<f i := by
    by_contra! hh
    have all : f=fun _ => 0 := funext fun i => le_antisymm (hh i) (fnn i)
    rw [all] at fm
    simpa using fm.tsum_eq
  obtain ⟨i,hi⟩ := h
  unfold powerMass
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hi r)) (ENNReal.le_tsum (f:=fun i => ENNReal.ofReal ((f i)^r)) i)

theorem doubled_power (P : Law) (r : ℝ) :
    powerMass (doubled P) r=(2:ℝ≥0∞)^(1-r)*powerMass P.p r := by
  let t : ℝ≥0∞ := (2:ℝ≥0∞)^(-r)
  have atom (i : ℤ) : ENNReal.ofReal ((P.p i/2)^r)=t*ENNReal.ofReal (P.p i^r) := by
    rw [Real.div_rpow (P.nonneg _) (by norm_num),div_eq_mul_inv,mul_comm,←Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [t]
  unfold powerMass;rw [ENNReal.tsum_prod']
  simp only [doubled,atom,ENNReal.tsum_mul_left,tsum_fintype,Fintype.sum_bool]
  rw [←two_mul,sub_eq_add_neg,ENNReal.rpow_add _ _ (by norm_num) (by norm_num),ENNReal.rpow_one,mul_assoc]

theorem renyi_doubled (P : Law) {r : ℝ} (nr : r≠1) :
    renyi (doubled P) r = renyi P.p r+(Real.log 2 : ℝ) := by
  have hr : 1-r≠0 := sub_ne_zero.mpr nr.symm
  rw [renyi,doubled_power,ENNReal.mul_rpow_of_ne_zero (by positivity) (powerMass_pos P.nonneg P.total r).ne',
    ←ENNReal.rpow_mul,mul_inv_cancel₀ hr,ENNReal.rpow_one,ENNReal.log_mul_add,add_comm]
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two];rfl

theorem renyi_difference (P : Law) (lc : TraceConcave P) {r : ℝ} (rp : 0<r) (nr : r≠1) :
    renyi (difference P) r ≤ renyi P.p r+(Real.log 2 : ℝ) := by
  let f := difference P
  let g := doubled P
  have fnn := difference_nonneg P
  have fm := (differenceLaw P).total
  have gnn (j : Bool×ℤ) : 0≤g j := div_nonneg (P.nonneg _) (by norm_num)
  have gm := doubled_total P
  have maj := difference_majorizes P lc
  rw [←renyi_doubled P nr];apply ENNReal.log_le_log
  rcases lt_or_gt_of_ne nr with h|h
  · exact ENNReal.rpow_le_rpow (low_power_order fnn fm gnn gm maj rp h) (inv_nonneg.mpr (by linarith))
  · have p := high_power_order fnn fm gnn gm maj h
    have rsign : 0≤ -((1-r)⁻¹) := neg_nonneg.mpr (inv_nonpos.mpr (by linarith))
    have cmp := ENNReal.rpow_le_rpow p rsign
    rw [ENNReal.rpow_neg,ENNReal.rpow_neg] at cmp
    exact ENNReal.inv_le_inv.mp cmp

def peak {α : Type*} (f : α→ℝ) := ⨆ i,ENNReal.ofReal (f i)
def minEntropy {α : Type*} (f : α→ℝ) := ENNReal.log (peak f)⁻¹

theorem peak_majorizes {α β : Type*} {f : α→ℝ} {g : β→ℝ} (maj : Majorizes f g) : peak g ≤ peak f := by
  classical
  apply iSup_le;intro j;obtain ⟨s,sz,h⟩ := maj {j}
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by simpa using sz)
  simp at h
  exact (ENNReal.ofReal_le_ofReal h).trans (le_iSup (fun i => ENNReal.ofReal (f i)) i)

theorem peak_doubled (P : Law) : peak (doubled P) = (2:ℝ≥0∞)⁻¹*peak P.p := by
  have atom (j : Bool×ℤ) : ENNReal.ofReal (doubled P j)= (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p j.2) := by
    rw [doubled,div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
  unfold peak
  simp_rw [atom]
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le;intro j;exact le_iSup (fun i : ℤ => (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p i)) j.2
  · apply iSup_le;intro i;exact le_iSup (fun j : Bool×ℤ => (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p j.2)) (false,i)

theorem minEntropy_difference (P : Law) (lc : TraceConcave P) :
    minEntropy (difference P) ≤ minEntropy P.p+(Real.log 2 : ℝ) := by
  have p := peak_majorizes (difference_majorizes P lc)
  have bound := ENNReal.log_le_log (ENNReal.inv_le_inv.mpr p)
  rw [peak_doubled,ENNReal.mul_inv (by norm_num) (by norm_num),inv_inv,ENNReal.log_mul_add,add_comm] at bound
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two] at bound;exact bound

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped NNReal ENNReal
open Finset

def numberPositive {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,if 0<f i then 1 else 0
def hartley {α : Type*} (f : α→ℝ) := ENNReal.log (numberPositive f)

theorem support_order {α β : Type*} {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g) :
    numberPositive f≤numberPositive g := by
  classical
  apply ENNReal.summable.tsum_le_of_sum_le;intro s
  let v := s.filter fun i => 0<f i
  have card : (∑ i∈s, if 0<f i then (1:ℝ≥0∞) else 0)=(v.card:ℝ≥0∞) := by simp [v,←Finset.sum_filter]
  rw [card]
  by_cases empty : v.Nonempty
  · let t := v.inf' empty f
    have t0 : 0<t := (Finset.lt_inf'_iff ..).mpr (fun i h => (mem_filter.mp h).2)
    have small (i : α) (h : i∈v) : t≤f i := Finset.inf'_le _ h
    have sf : Summable (fun i => min (f i) t) := fm.summable.of_nonneg_of_le (fun i => le_min (fnn _) t0.le) (fun _ => min_le_left ..)
    have df : (v.card:ℝ) ≤ (∑' i,min (f i) t)/t := by
      apply (le_div_iff₀ t0).mpr
      calc
        _ = ∑ i∈v,t := by simp
        _ = ∑ i∈v,min (f i) t := sum_congr rfl fun i h => (min_eq_right (small i h)).symm
        _ ≤ _ := sf.sum_le_tsum _ (fun _ _ => le_min (fnn _) t0.le)
    have cmp := div_le_div_of_nonneg_right (clipped_mass fnn fm gnn gm maj t0.le) t0.le
    have cardeq : ENNReal.ofReal (v.card:ℝ)=(v.card:ℝ≥0∞) := by simp
    rw [←cardeq]
    apply (ENNReal.ofReal_le_ofReal (df.trans cmp)).trans
    rw [←summed_kernel gnn gm t0];apply ENNReal.tsum_le_tsum;intro j
    by_cases p : 0<g j
    · simp only [if_pos p];exact (ENNReal.ofReal_le_ofReal (ker_bounds (gnn j) t0).2).trans_eq ENNReal.ofReal_one
    · have z := le_antisymm (le_of_not_gt p) (gnn j)
      simp [p,kernel,z,min_eq_left t0.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty];simp

theorem hartley_difference (P : Law) (lc : TraceConcave P) :
    hartley (difference P) ≤ hartley P.p + (Real.log 2:ℝ) := by
  have cmp := support_order (difference_nonneg P) (differenceLaw P).total
    (fun j : Bool×ℤ => show 0≤doubled P j from div_nonneg (P.nonneg _) (by norm_num)) (doubled_total P) (difference_majorizes P lc)
  have eq : numberPositive (doubled P)=numberPositive P.p*2 := by
    unfold numberPositive;rw [ENNReal.tsum_prod'];simp only [doubled,div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),tsum_fintype,Fintype.sum_bool,mul_two]
  apply (ENNReal.log_le_log cmp).trans_eq
  rw [eq,ENNReal.log_mul_add]
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two];rfl

end IntegerEntropy

namespace IntegerEntropy
open Real Set Finset MeasureTheory
open scoped ENNReal NNReal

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
theorem all_orders (P : Law) (lc : TraceConcave P) (order : Order) :
    entropy order (difference P) ≤ entropy order P.p+(Real.log 2:ℝ) := by
  cases order with
  | zero => exact hartley_difference P lc
  | one =>
    have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (shannon_difference P lc)
    rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left (log_nonneg (by norm_num : (1:ℝ)≤2))] at h
    exact h
  | finite r hp ne => exact renyi_difference P lc hp ne
  | infinity => exact minEntropy_difference P lc

end IntegerEntropy
