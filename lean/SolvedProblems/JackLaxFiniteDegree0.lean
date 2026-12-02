module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree0

def jack_empty : List Term :=
  [⟨0,[],[1]⟩]

def witness0 : Witness :=
  ⟨[],(0,0),[⟨0,[],[1]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_empty)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 0).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 0 1) = [⟨0,List.replicate 0 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 0 ∧ a.coefficients.length≤0-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 0 e f w V witness0 jack_empty := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_empty,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 0 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl
  all_goals first | exact checked0 ..

end Degree0
end JackLaxFinite
