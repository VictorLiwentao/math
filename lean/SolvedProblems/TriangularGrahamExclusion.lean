module

public import SolvedProblems.TriangularGrahamWitnesses

@[expose] public section
namespace TriangularGraham

/-- Common multiple of precisely the index range that can occur at weight 644. -/
def unit644 : ℕ := 144403552893600

theorem index_bound (s : List ℕ) {k : ℕ} (hk : k∈s) : triangle k ≤ weight s := by
  induction s with
  | nil => simp at hk
  | cons i s ih =>
    change triangle k ≤ triangle i + weight s
    rcases List.mem_cons.mp hk with e|e
    · rw [e]; omega
    · exact (ih e).trans (by omega)

theorem bounded_index {k : ℕ} (h : triangle k ≤ 644) : k ≤ 35 := by
  have e := doubled k
  by_contra! le
  nlinarith only [h,e,Nat.mul_le_mul le (show 37≤k+1 by omega)]

theorem all_divide : ∀ k : Fin 35, (k.val+1)∣unit644 := by decide

/-- A partial multiplicity vector with coordinates 1,...,k, represented inductively. -/
inductive Tally (u : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil : Tally u 0 0 0
  | add {k w b : ℕ} (old : Tally u k w b) (i : ℕ) :
      Tally u (k+1) (w+i*triangle (k+1)) (b+i*(u/(k+1)))

theorem tally_empty (u k : ℕ) : Tally u k 0 0 := by
  induction k with
  | zero => exact .nil
  | succ k ih => simpa using ih.add 0

theorem tally_insert {u k w b : ℕ} (h : Tally u k w b) {j : ℕ} (hj : 0<j) (le : j≤k) :
    Tally u k (w+triangle j) (b+u/j) := by
  induction h with
  | nil => omega
  | @add k w b old i ih =>
    by_cases last : j=k+1
    · subst j; simpa [Nat.succ_mul,←add_assoc] using old.add (i+1)
    · have up := (ih (by omega)).add i
      simpa only [add_right_comm] using up

theorem count_list (u k : ℕ) (s : List ℕ) (bounds : ∀ j∈s,0<j ∧ j≤k) :
    Tally u k (weight s) (paid u s) := by
  induction s with
  | nil => exact tally_empty u k
  | cons a s ih =>
    have old := ih fun j hj => bounds _ (by simp [hj])
    have se := bounds a (by simp)
    simpa only [weight,paid,List.map_cons,List.sum_cons,add_comm] using tally_insert old se.1 se.2

def stepGcd (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => (stepGcd u k).gcd (u/(k+1))

theorem tally_divides {u k w b : ℕ} (h : Tally u k w b) : stepGcd u k ∣ b := by
  induction h with
  | nil => exact dvd_zero _
  | add old i ih =>
    apply Nat.dvd_add
    · exact (Nat.gcd_dvd_left _ _).trans ih
    · exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _

/-- Exhaust all multiplicities at the largest remaining index. A prefix gcd
eliminates a state only when its remaining mass cannot be assembled. -/
def search (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,w,b => decide (w=0 ∧ b=0)
  | k+1,w,b =>
    if stepGcd u (k+1) ∣ b then
      (List.range (min (w/triangle (k+1)) (b/(u/(k+1))) + 1)).any
        (fun i => search u k (w-i*triangle (k+1)) (b-i*(u/(k+1))))
    else false

theorem search_complete {u k w b : ℕ} (h : Tally u k w b) (le : k≤u) : search u k w b=true := by
  induction h with
  | nil => rfl
  | @add k w b old i ih =>
    rw [search,if_pos (tally_divides (old.add i)),List.any_eq_true]
    have tp : 0 < triangle (k+1) := by have := doubled (k+1); nlinarith
    have up : 0<u/(k+1) := Nat.div_pos le (by omega)
    refine ⟨i,List.mem_range.mpr (by
      apply Nat.lt_succ_of_le
      apply le_min
      · apply (Nat.le_div_iff_mul_le tp).2; omega
      · apply (Nat.le_div_iff_mul_le up).2; omega), ?_⟩
    simpa using ih (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem search_644 : search unit644 35 644 unit644 = false := by decide

theorem excluded : ¬Feasible 644 1 := by
  rintro ⟨s,hs,w,m⟩
  have bounds (k : ℕ) (hk : k ∈ s) : 0<k ∧ k≤35 :=
    ⟨hs k hk,bounded_index (w ▸ index_bound s hk)⟩
  have divisors (k : ℕ) (hk : k∈s) : 0<k ∧ k∣unit644 := by
    obtain ⟨pos,le⟩ := bounds k hk
    have cert := all_divide ⟨k-1,by omega⟩
    exact ⟨pos,by simpa [Nat.sub_add_cancel pos] using cert⟩
  have e := clear_paid unit644 s divisors
  rw [m,one_mul] at e
  have budget : unit644=paid unit644 s := by exact_mod_cast e
  have tally := count_list unit644 35 s bounds
  rw [w,←budget] at tally
  have test := search_complete tally (by decide)
  rw [search_644] at test
  contradiction

end TriangularGraham
