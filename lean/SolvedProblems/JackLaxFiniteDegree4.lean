module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree4

def jack_1_1_1_1 : List Term :=
  [⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-6]⟩, ⟨0,[2,2],[3]⟩, ⟨0,[3,1],[8]⟩, ⟨0,[4],[-6]⟩]

def jack_2_1_1 : List Term :=
  [⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-3,1]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[2,-2]⟩, ⟨0,[4],[0,2]⟩]

def jack_2_2 : List Term :=
  [⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-2,2]⟩, ⟨0,[2,2],[1,1,1]⟩, ⟨0,[3,1],[0,-4]⟩, ⟨0,[4],[0,1,-1]⟩]

def jack_3_1 : List Term :=
  [⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-1,3]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[0,-2,2]⟩, ⟨0,[4],[0,0,-2]⟩]

def jack_4 : List Term :=
  [⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[0,6]⟩, ⟨0,[2,2],[0,0,3]⟩, ⟨0,[3,1],[0,0,8]⟩, ⟨0,[4],[0,0,0,6]⟩]

def witness0 : Witness :=
  ⟨[1,1,1,1],(0,1),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-6]⟩, ⟨0,[2,2],[3]⟩, ⟨0,[3,1],[8]⟩, ⟨0,[4],[-6]⟩, ⟨1,[1,1,1],[0,1]⟩, ⟨1,[2,1],[0,-3]⟩, ⟨1,[3],[0,2]⟩, ⟨2,[1,1],[0,-3]⟩, ⟨2,[2],[0,3]⟩, ⟨3,[1],[0,6]⟩, ⟨4,[],[0,-6]⟩]⟩

def witness1 : Witness :=
  ⟨[1,1,1,1],(4,0),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-6]⟩, ⟨0,[2,2],[3]⟩, ⟨0,[3,1],[8]⟩, ⟨0,[4],[-6]⟩, ⟨1,[1,1,1],[-4]⟩, ⟨1,[2,1],[12]⟩, ⟨1,[3],[-8]⟩, ⟨2,[1,1],[12]⟩, ⟨2,[2],[-12]⟩, ⟨3,[1],[-24]⟩, ⟨4,[],[24]⟩]⟩

def witness2 : Witness :=
  ⟨[2,1,1],(0,2),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-3,1]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[2,-2]⟩, ⟨0,[4],[0,2]⟩, ⟨1,[1,1,1],[0,2]⟩, ⟨1,[2,1],[0,-4]⟩, ⟨1,[3],[0,2]⟩, ⟨2,[1,1],[0,-2,2]⟩, ⟨2,[2],[0,0,-2]⟩, ⟨3,[1],[0,2,-4]⟩, ⟨4,[],[0,0,4]⟩]⟩

def witness3 : Witness :=
  ⟨[2,1,1],(1,1),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-3,1]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[2,-2]⟩, ⟨0,[4],[0,2]⟩, ⟨1,[1,1,1],[-1,1]⟩, ⟨1,[2,1],[3,0,1]⟩, ⟨1,[3],[-2,-1,-1]⟩, ⟨2,[1,1],[0,-4]⟩, ⟨2,[2],[0,1,-1]⟩, ⟨3,[1],[0,5,-1]⟩, ⟨4,[],[0,-2,2]⟩]⟩

def witness4 : Witness :=
  ⟨[2,1,1],(3,0),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-3,1]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[2,-2]⟩, ⟨0,[4],[0,2]⟩, ⟨1,[1,1,1],[-3]⟩, ⟨1,[2,1],[3,-2]⟩, ⟨1,[3],[0,2]⟩, ⟨2,[1,1],[6,-1]⟩, ⟨2,[2],[0,3]⟩, ⟨3,[1],[-6,4]⟩, ⟨4,[],[0,-6]⟩]⟩

def witness5 : Witness :=
  ⟨[2,2],(0,2),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-2,2]⟩, ⟨0,[2,2],[1,1,1]⟩, ⟨0,[3,1],[0,-4]⟩, ⟨0,[4],[0,1,-1]⟩, ⟨1,[1,1,1],[0,2]⟩, ⟨1,[2,1],[0,-2,2]⟩, ⟨1,[3],[0,0,-2]⟩, ⟨2,[1,1],[0,-2,2]⟩, ⟨2,[2],[0,2,2,2]⟩, ⟨3,[1],[0,0,-6]⟩, ⟨4,[],[0,0,2,-2]⟩]⟩

def witness6 : Witness :=
  ⟨[2,2],(2,0),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-2,2]⟩, ⟨0,[2,2],[1,1,1]⟩, ⟨0,[3,1],[0,-4]⟩, ⟨0,[4],[0,1,-1]⟩, ⟨1,[1,1,1],[-2]⟩, ⟨1,[2,1],[2,-2]⟩, ⟨1,[3],[0,2]⟩, ⟨2,[1,1],[2,-2]⟩, ⟨2,[2],[-2,-2,-2]⟩, ⟨3,[1],[0,6]⟩, ⟨4,[],[0,-2,2]⟩]⟩

def witness7 : Witness :=
  ⟨[3,1],(0,3),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-1,3]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[0,-2,2]⟩, ⟨0,[4],[0,0,-2]⟩, ⟨1,[1,1,1],[0,3]⟩, ⟨1,[2,1],[0,-2,3]⟩, ⟨1,[3],[0,0,-2]⟩, ⟨2,[1,1],[0,-1,6]⟩, ⟨2,[2],[0,0,-3]⟩, ⟨3,[1],[0,0,-4,6]⟩, ⟨4,[],[0,0,0,-6]⟩]⟩

def witness8 : Witness :=
  ⟨[3,1],(1,1),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-1,3]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[0,-2,2]⟩, ⟨0,[4],[0,0,-2]⟩, ⟨1,[1,1,1],[-1,1]⟩, ⟨1,[2,1],[1,0,3]⟩, ⟨1,[3],[0,1,1,2]⟩, ⟨2,[1,1],[0,-4]⟩, ⟨2,[2],[0,1,-1]⟩, ⟨3,[1],[0,1,-5]⟩, ⟨4,[],[0,0,2,-2]⟩]⟩

def witness9 : Witness :=
  ⟨[3,1],(2,0),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[-1,3]⟩, ⟨0,[2,2],[0,-1]⟩, ⟨0,[3,1],[0,-2,2]⟩, ⟨0,[4],[0,0,-2]⟩, ⟨1,[1,1,1],[-2]⟩, ⟨1,[2,1],[0,-4]⟩, ⟨1,[3],[0,0,-2]⟩, ⟨2,[1,1],[2,-2]⟩, ⟨2,[2],[0,2]⟩, ⟨3,[1],[0,4,-2]⟩, ⟨4,[],[0,0,4]⟩]⟩

def witness10 : Witness :=
  ⟨[4],(0,4),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[0,6]⟩, ⟨0,[2,2],[0,0,3]⟩, ⟨0,[3,1],[0,0,8]⟩, ⟨0,[4],[0,0,0,6]⟩, ⟨1,[1,1,1],[0,4]⟩, ⟨1,[2,1],[0,0,12]⟩, ⟨1,[3],[0,0,0,8]⟩, ⟨2,[1,1],[0,0,12]⟩, ⟨2,[2],[0,0,0,12]⟩, ⟨3,[1],[0,0,0,24]⟩, ⟨4,[],[0,0,0,0,24]⟩]⟩

def witness11 : Witness :=
  ⟨[4],(1,0),[⟨0,[1,1,1,1],[1]⟩, ⟨0,[2,1,1],[0,6]⟩, ⟨0,[2,2],[0,0,3]⟩, ⟨0,[3,1],[0,0,8]⟩, ⟨0,[4],[0,0,0,6]⟩, ⟨1,[1,1,1],[-1]⟩, ⟨1,[2,1],[0,-3]⟩, ⟨1,[3],[0,0,-2]⟩, ⟨2,[1,1],[0,-3]⟩, ⟨2,[2],[0,0,-3]⟩, ⟨3,[1],[0,0,-6]⟩, ⟨4,[],[0,0,0,-6]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1_1_1_1), (witness1,jack_1_1_1_1), (witness2,jack_2_1_1), (witness3,jack_2_1_1), (witness4,jack_2_1_1), (witness5,jack_2_2), (witness6,jack_2_2), (witness7,jack_3_1), (witness8,jack_3_1), (witness9,jack_3_1), (witness10,jack_4), (witness11,jack_4)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 4).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 4 1) = [⟨0,List.replicate 4 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 4 ∧ a.coefficients.length≤4-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness0 jack_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness1 jack_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked2 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness2 jack_2_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness2,jack_2_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked3 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness3 jack_2_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness3,jack_2_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked4 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness4 jack_2_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness4,jack_2_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked5 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness5 jack_2_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness5,jack_2_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked6 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness6 jack_2_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness6,jack_2_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked7 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness7 jack_3_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness7,jack_3_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked8 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness8 jack_3_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness8,jack_3_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked9 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness9 jack_3_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness9,jack_3_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked10 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness10 jack_4 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness10,jack_4,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked11 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 4 e f w V witness11 jack_4 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness11,jack_4,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 4 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 .. | exact checked2 .. | exact checked3 .. | exact checked4 .. | exact checked5 .. | exact checked6 .. | exact checked7 .. | exact checked8 .. | exact checked9 .. | exact checked10 .. | exact checked11 ..

end Degree4
end JackLaxFinite
