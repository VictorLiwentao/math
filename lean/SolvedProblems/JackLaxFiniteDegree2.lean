module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree2

def jack_1_1 : List Term :=
  [⟨0,[1,1],[1]⟩, ⟨0,[2],[-1]⟩]

def jack_2 : List Term :=
  [⟨0,[1,1],[1]⟩, ⟨0,[2],[0,1]⟩]

def witness0 : Witness :=
  ⟨[1,1],(0,1),[⟨0,[1,1],[1]⟩, ⟨0,[2],[-1]⟩, ⟨1,[1],[0,1]⟩, ⟨2,[],[0,-1]⟩]⟩

def witness1 : Witness :=
  ⟨[1,1],(2,0),[⟨0,[1,1],[1]⟩, ⟨0,[2],[-1]⟩, ⟨1,[1],[-2]⟩, ⟨2,[],[2]⟩]⟩

def witness2 : Witness :=
  ⟨[2],(0,2),[⟨0,[1,1],[1]⟩, ⟨0,[2],[0,1]⟩, ⟨1,[1],[0,2]⟩, ⟨2,[],[0,0,2]⟩]⟩

def witness3 : Witness :=
  ⟨[2],(1,0),[⟨0,[1,1],[1]⟩, ⟨0,[2],[0,1]⟩, ⟨1,[1],[-1]⟩, ⟨2,[],[0,-1]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1_1), (witness1,jack_1_1), (witness2,jack_2), (witness3,jack_2)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 2).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 2 1) = [⟨0,List.replicate 2 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 2 ∧ a.coefficients.length≤2-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 2 e f w V witness0 jack_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 2 e f w V witness1 jack_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked2 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 2 e f w V witness2 jack_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness2,jack_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked3 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 2 e f w V witness3 jack_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness3,jack_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 2 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 .. | exact checked2 .. | exact checked3 ..

end Degree2
end JackLaxFinite
