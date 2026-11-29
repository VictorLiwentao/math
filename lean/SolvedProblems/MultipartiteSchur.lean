module

public import SolvedProblems.SchurWitnessEnergy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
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
