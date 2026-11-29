module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Corrector
open Polynomial
open scoped Polynomial

noncomputable def hom : List ℤ → ℤ[X] → ℤ[X] → ℤ[X]
  | [], _, _ => 0
  | a::w, u, v => C a * v^w.length + u * hom w u v

def Signs (w : List ℤ) := ∀ a ∈ w, a=1 ∨ a= -1

def Good (w : List ℤ) (m : ℕ) (lead : ℤ) : Prop :=
  ∀ u v : ℤ[X], u.eval 0 = 1 → v.eval 0 = 1 → ∃ q : ℤ[X],
    hom w u v = (v-u)^m*q ∧ q.eval 0 = lead

def Block (n m : ℕ) : Prop := ∃ w : List ℤ, w.length=n ∧ Signs w ∧ ∃ c≠0, Good w m c

theorem hom_append (a b : List ℤ) (u v : ℤ[X]) :
    hom (a++b) u v = hom a u v * v^b.length + u^a.length*hom b u v := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp only [List.cons_append,hom,ih,List.length_cons,List.length_append,pow_add,pow_succ]; ring

theorem hom_scale (s : ℤ) (a : List ℤ) (u v : ℤ[X]) :
    hom (a.map (s*·)) u v = C s * hom a u v := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp only [List.map_cons,hom,List.length_map,map_mul,ih]; ring

theorem hom_one (a : List ℤ) (u v : ℤ[X]) (hu : u.eval 0=1) (hv : v.eval 0=1) :
    (hom a u v).eval 0 = a.sum := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp [hom,eval_add,eval_mul,eval_pow,hu,hv,ih]

/-- Coefficient list for multiplying a homogeneous word by v-u. -/
def diff (s : ℤ) : List ℤ → List ℤ
  | [] => [-s]
  | x::xs => (x-s)::diff x xs

theorem diff_length (s : ℤ) (a : List ℤ) : (diff s a).length = a.length+1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [diff,ih]

theorem hom_diff (s : ℤ) (a : List ℤ) (u v : ℤ[X]) :
    hom (diff s a) u v = (v-u)*hom a u v - C s*v^a.length := by
  induction a generalizing s with
  | nil => simp [diff,hom]
  | cons x xs ih =>
    simp only [diff,hom,diff_length,ih,pow_succ,List.length_cons,map_sub]; ring

def diffs : ℕ → List ℤ → List ℤ
  | 0, w => w
  | m+1, w => diff 0 (diffs m w)

theorem primitive (a : List ℤ) (m : ℕ) : Good (diffs m a) m a.sum := by
  intro u v hu hv
  refine ⟨hom a u v,?_,hom_one a u v hu hv⟩
  induction m with
  | zero => simp [diffs]
  | succ n ih => simp [diffs,hom_diff,ih,pow_succ]; ring

def tensor (a b : List ℤ) := b.flatMap (fun t => a.map (t*·))

theorem tensor_length (a b : List ℤ) : (tensor a b).length=a.length*b.length := by
  induction b with
  | nil => simp [tensor]
  | cons x xs ih => change ((a.map (x*·))++tensor a xs).length=_; simp [ih,Nat.mul_succ,Nat.add_comm]

theorem hom_tensor (a b : List ℤ) (u v : ℤ[X]) :
    hom (tensor a b) u v = hom a u v * hom b (u^a.length) (v^a.length) := by
  induction b with
  | nil => simp [tensor,hom]
  | cons x xs ih =>
    change hom ((a.map (x*·))++tensor a xs) u v = _
    simp only [hom_append,hom_scale,hom,tensor_length,ih, List.length_map,pow_mul]
    ring

theorem tensor_block {n m k j} (A : Block n m) (B : Block k j) (pos : 0<n) : Block (n*k) (m+j) := by
  obtain ⟨a,rfl,sa,c,cn,ca⟩ := A
  obtain ⟨b,rfl,sb,d,dn,db⟩ := B
  refine ⟨tensor a b,tensor_length _ _,?_,c*d*(a.length:ℤ)^j,by positivity,?_⟩
  · intro x hx
    obtain ⟨s,hs,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases sb s hs with h|h <;> rcases sa y hy with e|e <;> simp [h,e]
  · intro u v hu hv
    obtain ⟨Q,hQ,q0⟩ := ca u v hu hv
    obtain ⟨R,hR,r0⟩ := db (u^a.length) (v^a.length) (by simp [eval_pow,hu]) (by simp [eval_pow,hv])
    let G := ∑ i ∈ Finset.range a.length, v^i * u^(a.length-1-i)
    have hG : G*(v-u)=v^a.length-u^a.length := geom_sum₂_mul v u _
    have g0 : G.eval 0 = (a.length:ℤ) := by simp [G,eval_finsetSum,eval_mul,eval_pow,hu,hv]
    refine ⟨Q*R*G^j,?_,?_⟩
    · rw [hom_tensor,hQ,hR,←hG,pow_add,mul_pow]; ring
    · simp [eval_mul,eval_pow,q0,r0,g0]

def Positive (n m : ℕ) : Prop := ∃ w : List ℤ, w.length=n ∧ Signs w ∧ ∃ c>0, Good w m c

theorem orient {n m} (A : Block n m) : Positive n m := by
  obtain ⟨w,hw,sw,c,cn,hc⟩ := A
  rcases lt_or_gt_of_ne cn with neg|pos
  · refine ⟨w.map ((-1:ℤ)*·),by simpa using hw,?_, -c,by omega,?_⟩
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      rcases sw s hs with e|e <;> simp [e]
    · intro u v hu hv
      obtain ⟨q,e,e'⟩ := hc u v hu hv
      exact ⟨-q,by rw [hom_scale,e]; simp,by simp [eval_neg,e']⟩
  · exact ⟨w,hw,sw,c,pos,hc⟩

theorem concatenate {n k m} (A : Positive n m) (B : Positive k m) : Positive (n+k) m := by
  obtain ⟨a,rfl,sa,c,cp,ca⟩ := A
  obtain ⟨b,rfl,sb,d,dp,db⟩ := B
  refine ⟨a++b,by simp,fun x hx => (List.mem_append.mp hx).elim (sa x) (sb x), c+d,by omega,?_⟩
  intro u v hu hv
  obtain ⟨q,hq,q0⟩ := ca u v hu hv
  obtain ⟨r,hr,r0⟩ := db u v hu hv
  exact ⟨q*v^b.length+u^a.length*r,by rw [hom_append,hq,hr]; ring,
    by simp [eval_add,eval_mul,eval_pow,hu,hv,q0,r0]⟩

theorem power_block {n m} (a : Block n m) (hn : 0<n) (k : ℕ) : Block (n^k) (m*k) := by
  induction k with
  | zero => exact ⟨[1],by simp,by simp [Signs],1,by decide,by simp [Good,hom]⟩
  | succ k ih => simpa [pow_succ,Nat.mul_succ] using tensor_block ih a (Nat.pow_pos hn)

end Corrector
