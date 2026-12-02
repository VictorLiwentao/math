module

public import SolvedProblems.ZeroWordDeficiency

@[expose] public section
namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal Function

def prefixValue (X : Path) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*prefixValue X n + (X n).toNat

def cylinder (w : Word) : Set Path := {X | prefixValue X w.1 = w.2}

theorem prefixValue_lt (X : Path) (n : ℕ) : prefixValue X n < 2^n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [prefixValue, pow_succ]
    cases X n <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem prefixValue_eq (X Y : Path) (n : ℕ) :
    prefixValue X n = prefixValue Y n ↔ ∀ j<n, X j = Y j := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    have eq : prefixValue X (n+1) = prefixValue Y (n+1) ↔
        prefixValue X n = prefixValue Y n ∧ X n = Y n := by
      rw [prefixValue, prefixValue]
      cases X n <;> cases Y n <;> simp <;> omega
    rw [eq, ih]
    constructor
    · rintro ⟨h,e⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
      · exact h _ lt
      · exact e
    · intro h
      exact ⟨fun j hj => h _ (Nat.lt_succ_of_lt hj), h _ (Nat.lt_succ_self _)⟩

theorem exists_extension (n i : ℕ) (hi : i<2^n) : ∃ X : Path, prefixValue X n = i := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by simpa using hi
    exact ⟨fun _ => false, this.symm⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨X,hX⟩ := ih (i/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hi)
    let Y : Path := fun j => if j=n then decide (i%2=1) else X j
    have e : prefixValue Y n = prefixValue X n :=
      (prefixValue_eq ..).mpr fun j hj => by simp [Y,ne_of_lt hj]
    refine ⟨Y,?_⟩
    rw [prefixValue,e,hX]
    change 2*(i/2) + (if n=n then decide (i%2=1) else X n).toNat = i
    rw [if_pos rfl]
    by_cases h : i%2=1 <;> simp [h] <;> omega

private theorem cylinder_as_pi {n i : ℕ} {X : Path} (hX : prefixValue X n = i) :
    cylinder (n,i) = Set.pi (Finset.range n) (fun j => {X j}) := by
  ext Y
  change prefixValue Y n = i ↔ ∀ j ∈ (↑(Finset.range n) : Set ℕ), Y j ∈ {X j}
  simp [← hX, prefixValue_eq]

theorem cylinder_empty {n i : ℕ} (h : ¬i < 2^n) : cylinder (n,i) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro X hx
  exact h ((show prefixValue X n = i from hx) ▸ prefixValue_lt X n)

theorem measurable_cylinder (w : Word) : MeasurableSet (cylinder w) := by
  obtain ⟨n,i⟩ := w
  by_cases hi : i<2^n
  · obtain ⟨X,hX⟩ := exists_extension n i hi
    rw [cylinder_as_pi hX]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  · rw [cylinder_empty hi]; exact .empty

theorem cylinder_probability {n i : ℕ} (hi : i<2^n) :
    fairCoin (cylinder (n,i)) = (2:ℝ≥0∞)⁻¹^n := by
  obtain ⟨X,hX⟩ := exists_extension n i hi
  rw [cylinder_as_pi hX,fairCoin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [bitLaw]

theorem prefix_quotient (X : Path) (n t : ℕ) :
    prefixValue X (n+t) / 2^t = prefixValue X n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+t.succ = (n+t)+1 by omega, prefixValue, pow_succ, Nat.mul_comm (2^t),
      ← Nat.div_div_eq_div_mul]
    have e : (2*prefixValue X (n+t) + (X (n+t)).toNat)/2 = prefixValue X (n+t) := by
      cases X (n+t) <;> simp <;> omega
    rwa [e]

theorem cylinder_partition (n i t : ℕ) :
    cylinder (n,i) = ⋃ j : Fin (2^t), cylinder (n+t, i*2^t+j.val) := by
  ext X
  constructor
  · intro hx
    let z := prefixValue X (n+t)
    let j : Fin (2^t) := ⟨z%2^t,Nat.mod_lt _ (by positivity)⟩
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    have h : z/2^t = i := (prefix_quotient X n t).trans hx
    change z = i*2^t + z%2^t
    rw [← h]
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div z (2^t)).symm
  · intro hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    change prefixValue X (n+t) = i*2^t+j.val at hj
    change prefixValue X n = i
    rw [← prefix_quotient X n t,hj, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt j.isLt, zero_add]

theorem disjoint_children (n i t : ℕ) :
    Pairwise (Disjoint on fun j : Fin (2^t) => cylinder (n+t,i*2^t+j.val)) := by
  intro a b ne
  apply Set.disjoint_left.mpr
  intro X ha hb
  exact ne (Fin.ext (Nat.add_left_cancel ((show prefixValue X (n+t) = _ from ha).symm.trans hb)))

noncomputable def extensionMin (T : Path → ℝ≥0∞) (w : Word) : ℝ≥0∞ :=
  ⨅ X : {X // X ∈ cylinder w}, T X.val

end FiniteWordDeficiency
