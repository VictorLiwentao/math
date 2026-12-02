module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree3

def jack_1_1_1 : List Term :=
  [⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-3]⟩, ⟨0,[3],[2]⟩]

def jack_2_1 : List Term :=
  [⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-1,1]⟩, ⟨0,[3],[0,-1]⟩]

def jack_3 : List Term :=
  [⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[0,3]⟩, ⟨0,[3],[0,0,2]⟩]

def witness0 : Witness :=
  ⟨[1,1,1],(0,1),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-3]⟩, ⟨0,[3],[2]⟩, ⟨1,[1,1],[0,1]⟩, ⟨1,[2],[0,-1]⟩, ⟨2,[1],[0,-2]⟩, ⟨3,[],[0,2]⟩]⟩

def witness1 : Witness :=
  ⟨[1,1,1],(3,0),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-3]⟩, ⟨0,[3],[2]⟩, ⟨1,[1,1],[-3]⟩, ⟨1,[2],[3]⟩, ⟨2,[1],[6]⟩, ⟨3,[],[-6]⟩]⟩

def witness2 : Witness :=
  ⟨[2,1],(0,2),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-1,1]⟩, ⟨0,[3],[0,-1]⟩, ⟨1,[1,1],[0,2]⟩, ⟨1,[2],[0,-1]⟩, ⟨2,[1],[0,-1,2]⟩, ⟨3,[],[0,0,-2]⟩]⟩

def witness3 : Witness :=
  ⟨[2,1],(1,1),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-1,1]⟩, ⟨0,[3],[0,-1]⟩, ⟨1,[1,1],[-1,1]⟩, ⟨1,[2],[1,1,1]⟩, ⟨2,[1],[0,-3]⟩, ⟨3,[],[0,1,-1]⟩]⟩

def witness4 : Witness :=
  ⟨[2,1],(2,0),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[-1,1]⟩, ⟨0,[3],[0,-1]⟩, ⟨1,[1,1],[-2]⟩, ⟨1,[2],[0,-1]⟩, ⟨2,[1],[2,-1]⟩, ⟨3,[],[0,2]⟩]⟩

def witness5 : Witness :=
  ⟨[3],(0,3),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[0,3]⟩, ⟨0,[3],[0,0,2]⟩, ⟨1,[1,1],[0,3]⟩, ⟨1,[2],[0,0,3]⟩, ⟨2,[1],[0,0,6]⟩, ⟨3,[],[0,0,0,6]⟩]⟩

def witness6 : Witness :=
  ⟨[3],(1,0),[⟨0,[1,1,1],[1]⟩, ⟨0,[2,1],[0,3]⟩, ⟨0,[3],[0,0,2]⟩, ⟨1,[1,1],[-1]⟩, ⟨1,[2],[0,-1]⟩, ⟨2,[1],[0,-2]⟩, ⟨3,[],[0,0,-2]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1_1_1), (witness1,jack_1_1_1), (witness2,jack_2_1), (witness3,jack_2_1), (witness4,jack_2_1), (witness5,jack_3), (witness6,jack_3)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 3).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 3 1) = [⟨0,List.replicate 3 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 3 ∧ a.coefficients.length≤3-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness0 jack_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness1 jack_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked2 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness2 jack_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness2,jack_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked3 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness3 jack_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness3,jack_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked4 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness4 jack_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness4,jack_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked5 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness5 jack_3 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness5,jack_3,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked6 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 3 e f w V witness6 jack_3 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness6,jack_3,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 3 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 .. | exact checked2 .. | exact checked3 .. | exact checked4 .. | exact checked5 .. | exact checked6 ..

end Degree3
end JackLaxFinite
