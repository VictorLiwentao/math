module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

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
