module

public import SolvedProblems.TriangularGrahamPackets
public import SolvedProblems.TriangularGrahamExtension
public import SolvedProblems.TriangularGrahamExclusion

@[expose] public section
namespace TriangularGraham

/-- Eight reserved copies of 12 complete a reciprocal mass of one. -/
theorem start_interval : Interval 12 5937 2088 := by
  intro d le
  obtain ⟨s,hs,w,m⟩ := third_interval (n:=5313+d) (by omega) (by omega)
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [w]; norm_num [triangle]; omega
  · rw [m]; norm_num
  · have bound := length_bound s hs
    omega

theorem short_above {n : ℕ} (hn : 645≤n) : Short n := by
  by_cases small : n≤5937
  · obtain ⟨s,hs,w,m⟩ := ordinary_interval hn small
    have := length_bound s hs
    exact ⟨s,hs,w,m,by omega⟩
  · have := fill (n-5937) (by decide : 0<12) (by decide : shift 12≤2088) start_interval
    simpa only [show 5937+(n-5937)=n by omega] using this

/-- Kim's sharp conjecture with repetitions, with the maximal excluded weight and a
uniform logarithmic bound on the number of positive indices in every large witness. -/
theorem cutoff_with_length :
    (¬Feasible 644 1) ∧ ∀ n≥645, ∃ s : List ℕ,
      Positive s ∧ weight s=n ∧ mass s=1 ∧ s.length≤7409+12*Nat.log2 n :=
  ⟨excluded,fun _ hn => short_above hn⟩

/-- The largest exception for triangular Graham partitions is exactly 644. -/
theorem last_exception : IsGreatest {n : ℕ | ¬Feasible n 1} 644 := by
  refine ⟨excluded,?_⟩
  intro n hn
  by_contra! big
  obtain ⟨s,hs,w,m,_⟩ := short_above (n:=n) (by omega)
  exact hn ⟨s,hs,w,m⟩

end TriangularGraham
