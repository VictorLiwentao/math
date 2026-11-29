module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

section

namespace SchurWitness
open Finset

def step {n} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ := (p i).val - (i.val : ℤ)

theorem negligible_tail {n} (w : Fin n→ℤ) (pos : ∀ i,1≤w i) (descending : Antitone w)
    (p : Equiv.Perm (Fin n)) (image_pos : ∀ i, 1≤w i + step p i) (i : Fin n) (one : w i=1) :
    p i=i := by
  by_cases e : p i=i
  · exact e
  have cmp : i<p i := by
    have := image_pos i
    simp only [step,one] at this
    have ne : (p i).val≠i.val := fun h => e (Fin.ext h)
    change i.val<(p i).val
    omega
  have eq : w (p i)=1 := by have := descending cmp.le; have := pos (p i); omega
  exact p.injective (negligible_tail w pos descending p image_pos (p i) eq)
termination_by n-i.val
decreasing_by have := (p i).isLt; change i.val < (p i).val at cmp; omega

/-- A transfer of one box from row a+1 to row a, without sorting the parts.
The part order is immaterial for the multipartite graph. -/
def transfer {n} (w : Fin (n+1)→ℤ) (a : Fin n) (i : Fin (n+1)) : ℤ :=
  if i=a.castSucc then w i+1 else if i=a.succ then w i-1 else w i

theorem transfer_pos {n} {w : Fin (n+1)→ℤ} {a : Fin n} (pos : ∀ i,1≤w i) (right : 2≤w a.succ) (i) :
    1≤transfer w a i := by
  unfold transfer; split <;> rename_i h
  · have := pos i; omega
  · split <;> rename_i e
    · subst i; omega
    · exact pos _

theorem transfer_energy {n} (w : Fin (n+1)→ℤ) (a : Fin n) :
    ∑ i, (transfer w a i)^2 = (∑ i,w i^2) + 2*(w a.castSucc - w a.succ + 1) := by
  have ab : a.castSucc≠a.succ := by intro h; have := congrArg Fin.val h; simp at this
  have eq i : (transfer w a i)^2 = w i^2 +
      (if i=a.castSucc then 2*w a.castSucc+1 else 0) + (if i=a.succ then 1-2*w a.succ else 0) := by
    by_cases h : i=a.castSucc
    · subst i; simp [transfer,ab]; ring
    by_cases e : i=a.succ
    · subst i; simp [transfer,Ne.symm ab]; ring
    simp [transfer,h,e]
  simp_rw [eq]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

/-- From one charge for each moved point, a total quadratic displacement
of at most two and nonidentity force a single transposition. -/
theorem sign_of_energy {n} (p : Equiv.Perm (Fin n)) (ne : p≠1)
    (low : ∑ i, (step p i)^2 ≤ 2) : p.sign = -1 := by
  have hcard : (p.support.card:ℤ) ≤ ∑ i, (step p i)^2 := by
    calc
      (p.support.card:ℤ) = ∑ i ∈ p.support, (1:ℤ) := by simp
      _ ≤ ∑ i ∈ p.support, (step p i)^2 := Finset.sum_le_sum fun i hi => by
        have hn := Equiv.Perm.mem_support.mp hi
        have : (p i).val ≠ i.val := fun h => hn (Fin.ext h)
        by_cases h : (p i).val < i.val
        · have ht : step p i≤ -1 := by unfold step; omega
          nlinarith [sq_nonneg (step p i+1)]
        · have ht : 1≤step p i := by unfold step; omega
          nlinarith [sq_nonneg (step p i-1)]
      _ ≤ ∑ i, (step p i)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have h2 := Equiv.Perm.two_le_card_support_of_ne_one ne
  exact (Equiv.Perm.card_support_eq_two.mp (show p.support.card=2 by omega)).sign_eq

theorem negative_sign {n} {w : Fin (n+1)→ℤ} (pos : ∀ i,1≤w i) (desc : Antitone w)
    {a : Fin n} (right : 2≤w a.succ)
    (small : ∀ i : Fin n, 2≤w i.succ → w a.castSucc - w a.succ ≤ w i.castSucc - w i.succ)
    (p q : Equiv.Perm (Fin (n+1)))
    (sizes : ∀ i, transfer w a (q i) = w i + step p i) : p.sign= -1 := by
  let d := w a.castSucc - w a.succ
  have hd : 0≤d := sub_nonneg.mpr (desc (Fin.castSucc_le_succ a))
  have ip (i) : 1≤w i+step p i := sizes i ▸ transfer_pos pos right (q i)
  let h (i : Fin (n+1)) : ℤ := if w i=1 then 0 else w i+d*i.val
  have anti : Antitone h := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have drop := desc (Fin.castSucc_le_succ i)
    by_cases e : w i.succ=1
    · simp only [h,e,ite_true]; split <;> first | exact le_rfl | exact add_nonneg (by have := pos i.castSucc; omega) (mul_nonneg hd (by positivity))
    · have ge : 2≤w i.succ := by have := pos i.succ; omega
      have ne : w i.castSucc≠1 := by omega
      simp only [h,e,ne,if_false,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      have gap : d ≤ w i.castSucc-w i.succ := small i ge
      linarith
  let index (i : Fin (n+1)) : ℤ := i.val
  have inc : Monotone index := fun i j hij => by
    dsimp [index]; exact_mod_cast (show i.val≤j.val from hij)
  have sorted := (anti.antivary inc).sum_mul_le_sum_mul_comp_perm (σ := p)
  have nonneg : (0:ℤ) ≤ ∑ i, (w i * step p i + d*(index i * step p i)) := by
    have point i : w i * step p i + d*(index i * step p i) = h i * index (p i) - h i * index i := by
      by_cases e : w i=1
      · have fixed := negligible_tail w pos desc p ip i e
        simp [h,e,step,fixed,index]
      · simp [h,e,step,index]; ring
    simp_rw [point]
    rw [sum_sub_distrib]; exact sub_nonneg.mpr sorted
  let energy := ∑ i, (step p i)^2
  have identity : 2*(∑ i, index i * step p i) + energy = 0 := by
    calc
      _ = ∑ i, ((index (p i))^2-(index i)^2) := by
        dsimp [energy]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i _
        dsimp [step,index]; ring
      _ = 0 := by rw [sum_sub_distrib,Equiv.sum_comp p (fun i => (index i)^2),sub_self]
  have eq : 2*(∑ i, w i*step p i) + energy = 2*(d+1) := by
    have en := transfer_energy w a
    have perm := Equiv.sum_comp q (fun i => (transfer w a i)^2)
    simp only [sizes] at perm
    have terms i : (w i + step p i)^2 = w i^2 + 2*(w i*step p i) + (step p i)^2 := by ring
    simp_rw [terms] at perm
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,en] at perm
    dsimp [energy,d]
    omega
  have low : energy ≤ 2 := by
    rw [sum_add_distrib,← Finset.mul_sum] at nonneg
    by_contra! bad
    have hp : 0 < (d+1)*(energy-2) := mul_pos (by omega) (by omega)
    nlinarith [congrArg (fun y : ℤ => d*y) identity]
  apply sign_of_energy p _ low
  intro e
  subst p
  have : energy=0 := by simp [energy,step]
  simp [step,this] at eq
  omega

end SchurWitness

end

section

namespace SchurWitness
open Finset

/-- Monomial coefficient after multiplying the r-color chromatic polynomial
by the Vandermonde alternant. Each permutation term requires its own vector
of exponents in a proper coloring. -/
abbrev Term {V : Type*} (G : SimpleGraph V) {r} (w : Fin r→ℤ) (p : Equiv.Perm (Fin r)) :=
  {c : V→Fin r // (∀ x y, G.Adj x y → c x≠c y) ∧
    ∀ i, (Nat.card {x : V // c x=i} : ℤ)=w i+step p i}

noncomputable def schurCoeff {V : Type*} (G : SimpleGraph V) {r} (w : Fin r→ℤ) : ℤ :=
  ∑ p : Equiv.Perm (Fin r), (p.sign:ℤ)*(Nat.card (Term G w p):ℤ)

abbrev Vertex {r} (mu : Fin r→ℤ) := (i : Fin r) × Fin (mu i).toNat

def multipartite {r} (mu : Fin r→ℤ) : SimpleGraph (Vertex mu) where
  Adj x y := x.1≠y.1
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ => fun h => h rfl⟩

theorem multipartite_connected {n} (mu : Fin (n+2)→ℤ) (pos : ∀ i,1≤mu i) :
    (multipartite mu).Connected := by
  let first (i : Fin (n+2)) : Vertex mu := ⟨i,⟨0,by have := pos i; omega⟩⟩
  haveI : Nonempty (Vertex mu) := ⟨first 0⟩
  refine ⟨fun x y => ?_⟩
  by_cases eq : x.1=y.1
  · obtain ⟨j,hj⟩ := exists_ne x.1
    have h₁ : (multipartite mu).Adj x (first j) := Ne.symm hj
    have h₂ : (multipartite mu).Adj (first j) y := by
      change j ≠ y.1
      rwa [← eq]
    exact h₁.reachable.trans h₂.reachable
  · exact (show (multipartite mu).Adj x y from eq).reachable

theorem vertex_count {r} (mu : Fin r→ℤ) (pos : ∀ i,1≤mu i) :
    (Nat.card (Vertex mu) : ℤ) = ∑ i, mu i := by
  change (Nat.card (Sigma _) : ℤ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  simp [Int.toNat_of_nonneg (show 0≤mu i by have := pos i; omega)]

theorem part_count {r} (mu : Fin r→ℤ) (i) :
    Nat.card {x : Vertex mu // x.1=i} = (mu i).toNat := by
  let eq : Fin (mu i).toNat ≃ {x : Vertex mu // x.1=i} :=
    { toFun := fun v => ⟨⟨i,v⟩,rfl⟩
      invFun := fun v => v.2 ▸ v.val.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨j,b⟩,h⟩; change j=i at h; subst j; rfl }
  simpa using Nat.card_congr eq.symm

theorem monochromatic {r} (mu : Fin r→ℤ) (pos : ∀ i,1≤mu i) (c : Vertex mu→Fin r)
    (proper : ∀ x y, (multipartite mu).Adj x y → c x≠c y) :
    ∃ q : Equiv.Perm (Fin r), ∀ i, (Nat.card {x : Vertex mu // c x=i} : ℤ) = mu (q i) := by
  classical
  let first (i : Fin r) : Vertex mu := ⟨i,⟨0,by have := pos i; omega⟩⟩
  let col (i : Fin r) := c (first i)
  have inject : Function.Injective col := by
    intro i j e
    by_contra ne
    exact proper (first i) (first j) ne e
  let e : Equiv.Perm (Fin r) := Equiv.ofBijective col ⟨inject,Finite.surjective_of_injective inject⟩
  have equation (x : Vertex mu) : c x=e x.1 := by
    have h : x.1=e.symm (c x) := by
      by_contra ne
      exact proper x (first (e.symm (c x))) ne (e.apply_symm_apply (c x)).symm
    rw [h,e.apply_symm_apply]
  refine ⟨e.symm,fun i => ?_⟩
  let E : {x : Vertex mu // c x=i} ≃ {x : Vertex mu // x.1=e.symm i} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x => by simp [equation,e.eq_symm_apply])
  rw [Nat.card_congr E,part_count]
  exact Int.toNat_of_nonneg (by have := pos (e.symm i); omega)

theorem multipartite_negative {n} {w : Fin (n+1)→ℤ} (pos : ∀ i,1≤w i) (desc : Antitone w)
    (a : Fin n) (right : 2≤w a.succ)
    (small : ∀ i : Fin n, 2≤w i.succ → w a.castSucc - w a.succ ≤ w i.castSucc - w i.succ) :
    schurCoeff (multipartite (transfer w a)) w < 0 := by
  classical
  let mu := transfer w a
  let G := multipartite mu
  have good (p : Equiv.Perm (Fin (n+1))) (t : Term G w p) : p.sign= -1 := by
    obtain ⟨q,sizes⟩ := monochromatic mu (transfer_pos pos right) t.val t.2.1
    exact negative_sign pos desc right small p q fun i => (sizes i).symm.trans (t.2.2 i)
  have build : Nonempty (Term G w (Equiv.swap a.castSucc a.succ)) := by
    refine ⟨fun x => x.1, (fun _ _ h => h),fun i => ?_⟩
    rw [part_count,Int.toNat_of_nonneg (by dsimp [mu]; have := transfer_pos pos right i; omega)]
    have ab : a.castSucc≠a.succ := by intro e; have := congrArg Fin.val e; simp at this
    by_cases eq : i=a.castSucc
    · subst i; simp [mu,transfer,step,ab] <;> ring
    by_cases eq' : i=a.succ
    · subst i; simp [mu,transfer,step,Ne.symm ab] <;> ring
    simp [step,mu,transfer,eq,eq',Equiv.swap_apply_of_ne_of_ne eq eq']
  have nonpos p (_ : p∈(univ : Finset (Equiv.Perm (Fin (n+1))))) :
      (Equiv.Perm.sign p:ℤ)*(Nat.card (Term G w p):ℤ) ≤ 0 := by
    by_cases ne : Nonempty (Term G w p)
    · rw [good p ne.some]; simp
    · haveI := not_nonempty_iff.mp ne; simp
  apply Finset.sum_neg' nonpos
  refine ⟨Equiv.swap a.castSucc a.succ,mem_univ _,?_⟩
  rw [good _ build.some]
  haveI := build
  have hp := Nat.card_pos (α := Term G w (Equiv.swap a.castSucc a.succ))
  simpa using (show (0:ℤ) < (Nat.card (Term G w (Equiv.swap a.castSucc a.succ)) : ℤ) by exact_mod_cast hp)

/-- Every nonhook partition admits a complete multipartite witness with a
negative coefficient at the prescribed Schur shape. The second row being
at least two is exactly the nonhook condition. -/
theorem nonhook_witness {n} (w : Fin (n+2)→ℤ) (pos : ∀ i,1≤w i) (desc : Antitone w)
    (nonhook : 2≤w (0 : Fin (n+1)).succ) :
    ∃ mu : Fin (n+2)→ℤ, (∀ i,1≤mu i) ∧ (∑ i,mu i)=(∑ i,w i) ∧ (multipartite mu).Connected ∧ schurCoeff (multipartite mu) w<0 := by
  classical
  let S := univ.filter (fun i : Fin (n+1) => 2≤w i.succ)
  obtain ⟨a,ha,minimal⟩ := S.exists_min_image (fun i => w i.castSucc-w i.succ)
    ⟨0,mem_filter.mpr ⟨mem_univ _,nonhook⟩⟩
  have h := (mem_filter.mp ha).2
  refine ⟨transfer w a,transfer_pos pos h,?_,multipartite_connected _ (transfer_pos pos h),multipartite_negative pos desc a h
    (fun i hi => minimal i (mem_filter.mpr ⟨mem_univ _,hi⟩))⟩
  have ab : a.castSucc ≠ a.succ := by intro e; have := congrArg Fin.val e; simp at this
  have row i : transfer w a i = w i + (if i=a.castSucc then 1 else 0) - (if i=a.succ then 1 else 0) := by
    by_cases h : i=a.castSucc
    · subst i; simp [transfer,ab]
    by_cases e : i=a.succ <;> simp [transfer,h,e,Ne.symm ab]
  simp_rw [row]
  simp [sum_add_distrib,sum_sub_distrib]

theorem prescribed_graph {n} (w : Fin (n+2)→ℤ) (pos : ∀ i,1≤w i) (desc : Antitone w)
    (nonhook : 2≤w (0 : Fin (n+1)).succ) :
    ∃ mu : Fin (n+2)→ℤ, (∀ i,1≤mu i) ∧ (Nat.card (Vertex mu) : ℤ) = (∑ i,w i) ∧
      (multipartite mu).Connected ∧ schurCoeff (multipartite mu) w<0 := by
  obtain ⟨mu,positive,sizes,conn,neg⟩ := nonhook_witness w pos desc nonhook
  exact ⟨mu,positive,(vertex_count mu positive).trans sizes,conn,neg⟩

end SchurWitness

end
