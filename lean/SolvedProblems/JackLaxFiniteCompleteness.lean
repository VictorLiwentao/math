module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite

private theorem length_le_sum {p : Shape} (pos : ∀ j∈p, 0<j) : p.length≤p.sum := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have A := pos x (by simp)
    have B := ih (fun j hj => pos j (by simp [hj]))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem mem_partitionsAux (l : ℕ) (p : Shape) (b : ℕ) (len : p.length≤l)
    (positive : ∀ j∈p, 0<j) (sorted : p.Pairwise (·≥·)) (bound : ∀ j∈p, j≤b) :
    p∈partitionsAux l p.sum b := by
  induction l generalizing p b with
  | zero =>
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p; simp [partitionsAux]
  | succ l ih =>
    cases p with
    | nil => simp [partitionsAux]
    | cons x p =>
      have x_pos := positive x (by simp)
      have x_le := bound x (by simp)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      have S : k+1+p.sum≠0 := by omega
      simp only [List.sum_cons,partitionsAux,Nat.succ_add,Nat.succ_ne_zero,ite_false,List.mem_flatMap]
      refine ⟨k,List.mem_range.mpr (lt_min (by omega) (by omega)),?_⟩
      apply List.mem_map.mpr
      have recursive :=  ih p (k+1) (by simp at len; omega) (fun j hj => positive j (by simp [hj]))
        sorted.of_cons (fun j hj => (List.pairwise_cons.mp sorted).1 j hj)
      exact ⟨p,by simpa using recursive,rfl⟩

theorem all_labels_complete (p : Shape) (positive : ∀ j∈p, 0<j) (sorted : p.Pairwise (·≥·))
    (c : Corner) (hc : c∈corners p) : (p,c)∈allLabels p.sum := by
  have bound' (q : Shape) (j : ℕ) (hj : j∈q) : j≤q.sum := by
    induction q with
    | nil => simp at hj
    | cons x q ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hj with eq|mem
      · omega
      · have := ih mem; omega
  have bound := bound' p
  unfold allLabels
  apply List.mem_flatMap.mpr
  exact ⟨p,mem_partitionsAux _ p _ (length_le_sum positive) positive sorted bound,List.mem_map.mpr ⟨c,hc,rfl⟩⟩

end JackLaxFinite

