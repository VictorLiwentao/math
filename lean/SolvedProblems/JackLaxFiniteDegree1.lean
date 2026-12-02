module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree1

def jack_1 : List Term :=
  [⟨0,[1],[1]⟩]

def witness0 : Witness :=
  ⟨[1],(0,1),[⟨0,[1],[1]⟩, ⟨1,[],[0,1]⟩]⟩

def witness1 : Witness :=
  ⟨[1],(1,0),[⟨0,[1],[1]⟩, ⟨1,[],[-1]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1), (witness1,jack_1)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 1).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 1 1) = [⟨0,List.replicate 1 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 1 ∧ a.coefficients.length≤1-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 1 e f w V witness0 jack_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 1 e f w V witness1 jack_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 1 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 ..

end Degree1
end JackLaxFinite
