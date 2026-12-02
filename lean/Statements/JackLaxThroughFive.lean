module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace JackLaxFinite
abbrev Shape := List ℕ
abbrev Corner := ℕ × ℕ

def corners (p : Shape) : List Corner :=
  (List.range (p.length+1)).filterMap fun i =>
    if i=0 ∨ p[i]?.getD 0 < p[i-1]?.getD 0 then some (i,p[i]?.getD 0) else none

def partitionsAux : ℕ → ℕ → ℕ → List Shape
  | 0,n,_ => if n=0 then [[]] else []
  | l+1,n,b => if n=0 then [[]] else
    (List.range (min n b)).flatMap fun k => (partitionsAux l (n-(k+1)) (k+1)).map ((k+1) :: ·)

def allLabels (n : ℕ) : List (Shape × Corner) :=
  (partitionsAux n n n).flatMap fun p => (corners p).map fun c => (p,c)

structure Term where
  marked : ℕ
  parts : Shape
  coefficients : List ℤ
deriving DecidableEq, Repr

structure Witness where
  shape : Shape
  corner : Corner
  terms : List Term
deriving DecidableEq, Repr

variable {R : Type*} [CommRing R]

def coeff (n : ℕ) (e f : R) (a : Term) : R :=
  (a.coefficients.zipIdx.map fun ⟨v,k⟩ => (v:R)*e^k*(-f)^(n-a.parts.length-k)).sum
def powerMonomial (V : ℕ → R) (p : Shape) := (p.map V).prod
def value (n : ℕ) (e f w : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * w^a.marked * powerMonomial V a.parts).sum
def onMonomial (e f w : R) (V : ℕ→R) (d : ℕ) (p : Shape) : R :=
  (e+f)*d*w^d*powerMonomial V p +
  ((List.range d).map fun k => w^(d-(k+1))*V (k+1)*powerMonomial V p).sum -
  e*f*(p.zipIdx.map fun ⟨k,i⟩ => (k:R)*w^(d+k)*powerMonomial V (p.eraseIdx i)).sum
def lax (n : ℕ) (e f w : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * onMonomial e f w V a.marked a.parts).sum
def jackOnMonomial (e f : R) (V : ℕ→R) (p : Shape) : R :=
  (p.zipIdx.map fun ⟨a,i⟩ =>
    (e+f)*a*(a-1:ℕ)*powerMonomial V p +
    (a:R)*((List.range (a-1)).map fun k =>
      V (k+1)*V (a-(k+1))*powerMonomial V (p.eraseIdx i)).sum -
    2*e*f*(a:R)*(((p.take i).zipIdx).map fun ⟨b,j⟩ =>
      (b:R)*V (a+b)*powerMonomial V ((p.eraseIdx i).eraseIdx j)).sum).sum
def jackAction (n : ℕ) (e f : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * jackOnMonomial e f V a.parts).sum
def content (e f : R) (c : Corner) : R := c.2*e+c.1*f
def contentSum (e f : R) (p : Shape) : R :=
  (p.zipIdx.map fun ⟨a,i⟩ => ((List.range a).map fun j => content e f (i,j)).sum).sum
def satisfies (n : ℕ) (e f w : R) (V : ℕ→R) (u : Witness) (J : List Term) : Prop :=
  lax n e f w V u.terms = content e f u.corner * value n e f w V u.terms ∧
  value n e f 0 V u.terms = value n e f 0 V J ∧
  jackAction n e f V J = 2 * contentSum e f u.shape * value n e f 0 V J

end JackLaxFinite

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

namespace JackLaxFinite
namespace Degree5

def jack_1_1_1_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩]

def jack_2_1_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩]

def jack_2_2_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩]

def jack_3_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩]

def jack_3_2 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩]

def jack_4_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩]

def jack_5 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩]

def witness0 : Witness :=
  ⟨[1,1,1,1,1],(0,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩, ⟨1,[1,1,1,1],[0,1]⟩, ⟨1,[2,1,1],[0,-6]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,8]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[0,-4]⟩, ⟨2,[2,1],[0,12]⟩, ⟨2,[3],[0,-8]⟩, ⟨3,[1,1],[0,12]⟩, ⟨3,[2],[0,-12]⟩, ⟨4,[1],[0,-24]⟩, ⟨5,[],[0,24]⟩]⟩

def witness1 : Witness :=
  ⟨[1,1,1,1,1],(5,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩, ⟨1,[1,1,1,1],[-5]⟩, ⟨1,[2,1,1],[30]⟩, ⟨1,[2,2],[-15]⟩, ⟨1,[3,1],[-40]⟩, ⟨1,[4],[30]⟩, ⟨2,[1,1,1],[20]⟩, ⟨2,[2,1],[-60]⟩, ⟨2,[3],[40]⟩, ⟨3,[1,1],[-60]⟩, ⟨3,[2],[60]⟩, ⟨4,[1],[120]⟩, ⟨5,[],[-120]⟩]⟩

def witness2 : Witness :=
  ⟨[2,1,1,1],(0,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[0,2]⟩, ⟨1,[2,1,1],[0,-9]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,10]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[0,-3,2]⟩, ⟨2,[2,1],[0,3,-6]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,6,-6]⟩, ⟨3,[2],[0,0,6]⟩, ⟨4,[1],[0,-6,12]⟩, ⟨5,[],[0,0,-12]⟩]⟩

def witness3 : Witness :=
  ⟨[2,1,1,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[6,-2,1]⟩, ⟨1,[2,2],[-3,-1,-1]⟩, ⟨1,[3,1],[-8,0,-2]⟩, ⟨1,[4],[6,2,2]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,7,-2]⟩, ⟨2,[3],[0,-2,2]⟩, ⟨3,[1,1],[0,11,-1]⟩, ⟨3,[2],[0,-3,3]⟩, ⟨4,[1],[0,-14,4]⟩, ⟨5,[],[0,6,-6]⟩]⟩

def witness4 : Witness :=
  ⟨[2,1,1,1],(4,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[-4]⟩, ⟨1,[2,1,1],[12,-3]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[-8,6]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[12,-1]⟩, ⟨2,[2,1],[-12,9]⟩, ⟨2,[3],[0,-8]⟩, ⟨3,[1,1],[-24,6]⟩, ⟨3,[2],[0,-12]⟩, ⟨4,[1],[24,-18]⟩, ⟨5,[],[0,24]⟩]⟩

def witness5 : Witness :=
  ⟨[2,2,1],(0,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[0,2]⟩, ⟨1,[2,1,1],[0,-5,2]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[0,2,-4]⟩, ⟨1,[4],[0,0,3]⟩, ⟨2,[1,1,1],[0,-3,2]⟩, ⟨2,[2,1],[0,5,-1,2]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,2,-8]⟩, ⟨3,[2],[0,-2,1,-2]⟩, ⟨4,[1],[0,0,11,-2]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness6 : Witness :=
  ⟨[2,2,1],(2,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[-2,1]⟩, ⟨1,[2,1,1],[6,-2,2]⟩, ⟨1,[2,2],[0,5,3,1]⟩, ⟨1,[3,1],[-4,0,-4]⟩, ⟨1,[4],[0,-4,-1,-1]⟩, ⟨2,[1,1,1],[2,-6]⟩, ⟨2,[2,1],[-6,0,-6]⟩, ⟨2,[3],[4,6,6]⟩, ⟨3,[1,1],[0,14,-2]⟩, ⟨3,[2],[0,-8,-2,-2]⟩, ⟨4,[1],[0,-10,10]⟩, ⟨5,[],[0,4,-6,2]⟩]⟩

def witness7 : Witness :=
  ⟨[2,2,1],(3,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[-3]⟩, ⟨1,[2,1,1],[6,-4]⟩, ⟨1,[2,2],[-3,-1,-1]⟩, ⟨1,[3,1],[0,8]⟩, ⟨1,[4],[0,-3,1]⟩, ⟨2,[1,1,1],[6,-2]⟩, ⟨2,[2,1],[-6,4,-2]⟩, ⟨2,[3],[0,-2,2]⟩, ⟨3,[1,1],[-6,10]⟩, ⟨3,[2],[6,2,4]⟩, ⟨4,[1],[0,-18,2]⟩, ⟨5,[],[0,6,-6]⟩]⟩

def witness8 : Witness :=
  ⟨[3,1,1],(0,3),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[0,3]⟩, ⟨1,[2,1,1],[0,-7,3]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,4,-4]⟩, ⟨1,[4],[0,0,4]⟩, ⟨2,[1,1,1],[0,-2,6]⟩, ⟨2,[2,1],[0,0,-12]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,2,-8,6]⟩, ⟨3,[2],[0,0,2,-6]⟩, ⟨4,[1],[0,0,8,-12]⟩, ⟨5,[],[0,0,0,12]⟩]⟩

def witness9 : Witness :=
  ⟨[3,1,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[3,-1,3]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[-2,1,-1,2]⟩, ⟨1,[4],[0,-2,-1,-2]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,4,-4]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,5,-5]⟩, ⟨3,[2],[0,0,5]⟩, ⟨4,[1],[0,-2,9,-2]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness10 : Witness :=
  ⟨[3,1,1],(3,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[-3]⟩, ⟨1,[2,1,1],[3,-7]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,4,-4]⟩, ⟨1,[4],[0,0,4]⟩, ⟨2,[1,1,1],[6,-2]⟩, ⟨2,[2,1],[0,12]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[-6,8,-2]⟩, ⟨3,[2],[0,-6,2]⟩, ⟨4,[1],[0,-12,8]⟩, ⟨5,[],[0,0,-12]⟩]⟩

def witness11 : Witness :=
  ⟨[3,2],(0,3),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[0,3]⟩, ⟨1,[2,1,1],[0,-4,6]⟩, ⟨1,[2,2],[0,1,1,3]⟩, ⟨1,[3,1],[0,0,-8]⟩, ⟨1,[4],[0,0,1,-3]⟩, ⟨2,[1,1,1],[0,-2,6]⟩, ⟨2,[2,1],[0,2,-4,6]⟩, ⟨2,[3],[0,0,2,-2]⟩, ⟨3,[1,1],[0,0,-10,6]⟩, ⟨3,[2],[0,0,4,2,6]⟩, ⟨4,[1],[0,0,2,-18]⟩, ⟨5,[],[0,0,0,6,-6]⟩]⟩

def witness12 : Witness :=
  ⟨[3,2],(1,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[-1,2]⟩, ⟨1,[2,1,1],[2,-2,6]⟩, ⟨1,[2,2],[-1,-3,-5]⟩, ⟨1,[3,1],[0,4,0,4]⟩, ⟨1,[4],[0,-1,-1,-4]⟩, ⟨2,[1,1,1],[0,-6,2]⟩, ⟨2,[2,1],[0,6,0,6]⟩, ⟨2,[3],[0,0,6,6,4]⟩, ⟨3,[1,1],[0,2,-14]⟩, ⟨3,[2],[0,-2,-2,-8]⟩, ⟨4,[1],[0,0,10,-10]⟩, ⟨5,[],[0,0,-2,6,-4]⟩]⟩

def witness13 : Witness :=
  ⟨[3,2],(2,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[-2]⟩, ⟨1,[2,1,1],[2,-5]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[0,4,-2]⟩, ⟨1,[4],[0,0,3]⟩, ⟨2,[1,1,1],[2,-3]⟩, ⟨2,[2,1],[-2,1,-5]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,8,-2]⟩, ⟨3,[2],[0,-2,1,-2]⟩, ⟨4,[1],[0,-2,11]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness14 : Witness :=
  ⟨[4,1],(0,4),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[0,4]⟩, ⟨1,[2,1,1],[0,-3,12]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-6,8]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[0,-1,12]⟩, ⟨2,[2,1],[0,0,-9,12]⟩, ⟨2,[3],[0,0,0,-8]⟩, ⟨3,[1,1],[0,0,-6,24]⟩, ⟨3,[2],[0,0,0,-12]⟩, ⟨4,[1],[0,0,0,-18,24]⟩, ⟨5,[],[0,0,0,0,-24]⟩]⟩

def witness15 : Witness :=
  ⟨[4,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[1,-2,6]⟩, ⟨1,[2,2],[0,1,1,3]⟩, ⟨1,[3,1],[0,2,0,8]⟩, ⟨1,[4],[0,0,2,2,6]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,2,-7]⟩, ⟨2,[3],[0,0,2,-2]⟩, ⟨3,[1,1],[0,1,-11]⟩, ⟨3,[2],[0,0,3,-3]⟩, ⟨4,[1],[0,0,4,-14]⟩, ⟨5,[],[0,0,0,6,-6]⟩]⟩

def witness16 : Witness :=
  ⟨[4,1],(2,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[-2]⟩, ⟨1,[2,1,1],[0,-9]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-10]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[2,-3]⟩, ⟨2,[2,1],[0,6,-3]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,6,-6]⟩, ⟨3,[2],[0,0,6]⟩, ⟨4,[1],[0,0,12,-6]⟩, ⟨5,[],[0,0,0,12]⟩]⟩

def witness17 : Witness :=
  ⟨[5],(0,5),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩, ⟨1,[1,1,1,1],[0,5]⟩, ⟨1,[2,1,1],[0,0,30]⟩, ⟨1,[2,2],[0,0,0,15]⟩, ⟨1,[3,1],[0,0,0,40]⟩, ⟨1,[4],[0,0,0,0,30]⟩, ⟨2,[1,1,1],[0,0,20]⟩, ⟨2,[2,1],[0,0,0,60]⟩, ⟨2,[3],[0,0,0,0,40]⟩, ⟨3,[1,1],[0,0,0,60]⟩, ⟨3,[2],[0,0,0,0,60]⟩, ⟨4,[1],[0,0,0,0,120]⟩, ⟨5,[],[0,0,0,0,0,120]⟩]⟩

def witness18 : Witness :=
  ⟨[5],(1,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩, ⟨1,[1,1,1,1],[-1]⟩, ⟨1,[2,1,1],[0,-6]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-8]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[0,-4]⟩, ⟨2,[2,1],[0,0,-12]⟩, ⟨2,[3],[0,0,0,-8]⟩, ⟨3,[1,1],[0,0,-12]⟩, ⟨3,[2],[0,0,0,-12]⟩, ⟨4,[1],[0,0,0,-24]⟩, ⟨5,[],[0,0,0,0,-24]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1_1_1_1_1), (witness1,jack_1_1_1_1_1), (witness2,jack_2_1_1_1), (witness3,jack_2_1_1_1), (witness4,jack_2_1_1_1), (witness5,jack_2_2_1), (witness6,jack_2_2_1), (witness7,jack_2_2_1), (witness8,jack_3_1_1), (witness9,jack_3_1_1), (witness10,jack_3_1_1), (witness11,jack_3_2), (witness12,jack_3_2), (witness13,jack_3_2), (witness14,jack_4_1), (witness15,jack_4_1), (witness16,jack_4_1), (witness17,jack_5), (witness18,jack_5)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 5).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 5 1) = [⟨0,List.replicate 5 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 5 ∧ a.coefficients.length≤5-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness0 jack_1_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness1 jack_1_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked2 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness2 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness2,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked3 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness3 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness3,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked4 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness4 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness4,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked5 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness5 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness5,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked6 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness6 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness6,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked7 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness7 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness7,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked8 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness8 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness8,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked9 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness9 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness9,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked10 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness10 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness10,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked11 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness11 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness11,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked12 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness12 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness12,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked13 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness13 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness13,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked14 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness14 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness14,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked15 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness15 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness15,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked16 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness16 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness16,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked17 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness17 jack_5 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness17,jack_5,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked18 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness18 jack_5 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness18,jack_5,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 5 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 .. | exact checked2 .. | exact checked3 .. | exact checked4 .. | exact checked5 .. | exact checked6 .. | exact checked7 .. | exact checked8 .. | exact checked9 .. | exact checked10 .. | exact checked11 .. | exact checked12 .. | exact checked13 .. | exact checked14 .. | exact checked15 .. | exact checked16 .. | exact checked17 .. | exact checked18 ..

end Degree5
end JackLaxFinite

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
