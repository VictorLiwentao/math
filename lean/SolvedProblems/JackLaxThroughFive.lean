module
public import SolvedProblems.JackLaxFiniteCompleteness
public import SolvedProblems.JackLaxFiniteDegree0
public import SolvedProblems.JackLaxFiniteDegree1
public import SolvedProblems.JackLaxFiniteDegree2
public import SolvedProblems.JackLaxFiniteDegree3
public import SolvedProblems.JackLaxFiniteDegree4
public import SolvedProblems.JackLaxFiniteDegree5
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace JackLaxFinite

def certified : ℕ → List (Witness × List Term)
  | 0 => Degree0.table
  | 1 => Degree1.table
  | 2 => Degree2.table
  | 3 => Degree3.table
  | 4 => Degree4.table
  | 5 => Degree5.table
  | _ => []

theorem through_five {R : Type*} [CommRing R] (p : Shape) (hp : p.sum≤5)
    (positive : ∀ j∈p, 0<j) (sorted : p.Pairwise (·≥·)) (c : Corner) (hc : c∈corners p) :
    ∃ u J, (u,J)∈certified p.sum ∧ u.shape=p ∧ u.corner=c ∧
      (J.filter fun a => a.parts=List.replicate p.sum 1)=[⟨0,List.replicate p.sum 1,[1]⟩] ∧
      (∀ a∈u.terms, a.marked+a.parts.sum=p.sum ∧ a.coefficients.length≤p.sum-a.parts.length+1) ∧
      ∀ e f w : R, ∀ V : ℕ→R, satisfies p.sum e f w V u J := by
  have every := all_labels_complete p positive sorted c hc
  generalize hn : p.sum = n at *
  have cover : ((certified n).map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels n).toFinset := by
    interval_cases n <;> first
    | exact Degree0.all_labels
    | exact Degree1.all_labels
    | exact Degree2.all_labels
    | exact Degree3.all_labels
    | exact Degree4.all_labels
    | exact Degree5.all_labels
  have hm : (p,c) ∈ ((certified n).map fun z => (z.1.shape,z.1.corner)).toFinset := by
    rw [cover]; exact List.mem_toFinset.mpr every
  obtain ⟨⟨u,J⟩,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have norm : (J.filter fun a => a.parts=List.replicate n 1)=[⟨0,List.replicate n 1,[1]⟩] ∧
      (∀ a∈u.terms, a.marked+a.parts.sum=n ∧ a.coefficients.length≤n-a.parts.length+1) := by
    interval_cases n <;> first
    | exact Degree0.normalized_leading_and_degree _ mem
    | exact Degree1.normalized_leading_and_degree _ mem
    | exact Degree2.normalized_leading_and_degree _ mem
    | exact Degree3.normalized_leading_and_degree _ mem
    | exact Degree4.normalized_leading_and_degree _ mem
    | exact Degree5.normalized_leading_and_degree _ mem
  refine ⟨u,J,mem,(congrArg Prod.fst eq),(congrArg Prod.snd eq),norm.1,norm.2,?_⟩
  intro e f w V
  interval_cases n <;> first
  | exact Degree0.all_equations e f w V _ mem
  | exact Degree1.all_equations e f w V _ mem
  | exact Degree2.all_equations e f w V _ mem
  | exact Degree3.all_equations e f w V _ mem
  | exact Degree4.all_equations e f w V _ mem
  | exact Degree5.all_equations e f w V _ mem

theorem forty_five_labels : ((List.range 6).map fun n => (certified n).length).sum=45 := by decide
end JackLaxFinite

