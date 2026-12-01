module

public import SolvedProblems.ProfiniteEffectiveTower

@[expose] public section
namespace ProfiniteGraph.Effective
open Radix
variable (R : ℕ→ℕ→Bool)

def flag (v : ℕ) := decide (5≤v)
def signedAdd (m a b : ℕ) (s : Bool) := (a+(if s then m-b else b))%m
def signedInv (m a : ℕ) (s : Bool) := (if s then a else m-a)%m
def vertexMul (u v : ℕ) := signedAdd 5 (u%5) (v%5) (flag u) + (if (flag u).xor (flag v) then 5 else 0)
def vertexInv (u : ℕ) := signedInv 5 (u%5) (flag u) + (if flag u then 5 else 0)

theorem vertex_mul (p q : ZMod 5) (s t : Bool) :
    vertexMul (vertexCode p s) (vertexCode q t) = vertexCode (p+twist s q) (s.xor t) := by
  revert p q s t;decide
theorem vertex_inv (p : ZMod 5) (s : Bool) :
    vertexInv (vertexCode p s) = vertexCode (-twist s p) s := by
  revert p s;decide
theorem edge_mul (p q : ZMod 3) (s : Bool) :
    signedAdd 3 p.val q.val s=(p+twist s q).val := by revert p q s;decide
theorem edge_inv (p : ZMod 3) (s : Bool) :
    signedInv 3 p.val s=(-twist s p).val := by revert p s;decide

def bit (u i : ℕ) := flag (lookup R u i i)
def productAt (u v i j : ℕ) :=
  if i=j then vertexMul (lookup R u i i) (lookup R v i i)
  else if i<j ∧ R i j=true then signedAdd 3 (lookup R u i j) (lookup R v i j) ((bit R u i).xor (bit R u j))
  else 0
def inverseAt (u i j : ℕ) :=
  if i=j then vertexInv (lookup R u i i)
  else if i<j ∧ R i j=true then signedInv 3 (lookup R u i j) ((bit R u i).xor (bit R u j))
  else 0

theorem bit_encode {n} (g : Stage R n) (i : Fin n) : bit R (encode R g) i=g.bits i := by
  rw [bit,lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).2

theorem productAt_encode {n} (g h : Stage R n) (i j : Fin n) :
    productAt R (encode R g) (encode R h) i j=which R (g*h) i j := by
  by_cases eq:i=j
  · subst j;simp only [productAt,ite_true,lookup_encode,which];exact vertex_mul ..
  · have ne : i.val≠j.val := fun e=>eq (Fin.ext e)
    by_cases e:i<j ∧ R i j=true
    · simp only [productAt,if_neg ne,if_pos (show i.val<j.val ∧ R i j=true from e),lookup_encode,which,if_neg eq,dif_pos e,bit_encode]
      exact edge_mul ..
    · simp only [productAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from e),which,if_neg eq,dif_neg e]

theorem inverseAt_encode {n} (g : Stage R n) (i j : Fin n) :
    inverseAt R (encode R g) i j=which R g⁻¹ i j := by
  by_cases eq:i=j
  · subst j;simp only [inverseAt,ite_true,lookup_encode,which];exact vertex_inv ..
  · have ne : i.val≠j.val := fun e=>eq (Fin.ext e)
    by_cases e:i<j ∧ R i j=true
    · simp only [inverseAt,if_neg ne,if_pos (show i.val<j.val ∧ R i j=true from e),lookup_encode,which,if_neg eq,dif_pos e,bit_encode]
      exact edge_inv ..
    · simp only [inverseAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from e),which,if_neg eq,dif_neg e]

def multiplyCode (n u v : ℕ) := pack (radix R) (fun q=>productAt R u v (Nat.unpair q).1 (Nat.unpair q).2) (n*n)
def inverseCode (n u : ℕ) := pack (radix R) (fun q=>inverseAt R u (Nat.unpair q).1 (Nat.unpair q).2) (n*n)

theorem multiplyCode_encode {n} (g h : Stage R n) :
    multiplyCode R n (encode R g) (encode R h)=(encode R (g*h)).val := by
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq]
  exact productAt_encode R g h ⟨_,(unpair_lt_square hq).1⟩ ⟨_,(unpair_lt_square hq).2⟩

theorem inverseCode_encode {n} (g : Stage R n) :
    inverseCode R n (encode R g)=(encode R g⁻¹).val := by
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq]
  exact inverseAt_encode R g ⟨_,(unpair_lt_square hq).1⟩ ⟨_,(unpair_lt_square hq).2⟩

theorem unitCode_encode (n : ℕ) : (encode R (1 : Stage R n)).val=0 := by
  have Z : ∀i,pack (radix R) (fun _=>0) i=0 := by intro i;induction i <;> simp_all [pack]
  refine Eq.trans ?_ (Z (n*n))
  apply pack_congr;intro q hq
  unfold slot;rw [dif_pos hq];unfold which
  split <;> first | rfl | split <;> rfl

theorem restricted_digit {n} (g : Stage R (n+1)) {q : ℕ} (hq : q<n*n) :
    slot R (GraphTower.restrict (Rel R) (Nat.le_succ n) g) q=slot R g q := by
  have hs : q<(n+1)*(n+1) := by nlinarith
  simp only [slot,dif_pos hq,dif_pos hs,which,Fin.mk.injEq,Fin.mk_lt_mk]
  split <;> first | rfl | split <;> rfl

theorem bondCode_encode {n} (g : Stage R (n+1)) :
    (encode R g).val%size R n=(encode R (GraphTower.restrict _ (Nat.le_succ n) g)).val := by
  change (encode R g).val % span (radix R) (n*n)=_
  rw [←pack_digit]
  apply pack_congr;intro q hq
  have hs : q<(n+1)*(n+1) := by nlinarith
  exact (digit_pack (positive R) _ (fun _ h=>slot_bound R g h) hs).trans (restricted_digit R g hq).symm

end ProfiniteGraph.Effective
