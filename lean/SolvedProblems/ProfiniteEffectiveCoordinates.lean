module

public import SolvedProblems.ProfiniteMixedRadix
public import SolvedProblems.ProfiniteGraphTower

@[expose] public section
namespace ProfiniteGraph.Effective
open Radix
variable (R : ℕ→ℕ→Bool)
abbrev Rel (i j : ℕ) := R i j=true
abbrev Stage (n : ℕ) := GraphTower.G (Rel R) n
def baseAt (i j : ℕ) : ℕ := if i=j then 10 else if i<j ∧ R i j=true then 3 else 1
def radix (q : ℕ) := baseAt R (Nat.unpair q).1 (Nat.unpair q).2
theorem positive (q : ℕ) : 0<radix R q := by unfold radix baseAt;split <;> first | decide | split <;> decide

def size (n : ℕ) := span (radix R) (n*n)
@[simp] theorem radix_pair (i j : ℕ) : radix R (Nat.pair i j)=baseAt R i j := by simp [radix]

def vertexCode (p : ZMod 5) (b : Bool) := p.val+(if b then 5 else 0)
theorem vertex_lt (p : ZMod 5) (b : Bool) : vertexCode p b<10 := by have h:=ZMod.val_lt p;cases b <;> simp [vertexCode] <;> omega

def which {n} (g : Stage R n) (i j : Fin n) : ℕ :=
  if i=j then vertexCode (g.point i) (g.bits i)
  else if h : i<j ∧ R i.val j.val=true then (g.edge ⟨(i,j),h⟩).val else 0

theorem which_lt {n} (g : Stage R n) (i j : Fin n) : which R g i j<baseAt R i j := by
  by_cases eq:i=j
  · subst j;simp [which,baseAt,vertex_lt]
  · have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
    by_cases h:i<j ∧ R i j=true
    · simp only [which,if_neg eq,dif_pos h,baseAt,if_neg ne,
        if_pos (show i.val<j.val ∧ R i j=true from h)]
      exact ZMod.val_lt _
    · simp [which,eq,h,baseAt,ne,show ¬(i.val<j.val ∧ R i j=true) from h]

def slot {n} (g : Stage R n) (q : ℕ) : ℕ :=
  if h:q<n*n then which R g ⟨_,(unpair_lt_square h).1⟩ ⟨_,(unpair_lt_square h).2⟩ else 0

theorem slot_bound {n} (g : Stage R n) {q : ℕ} (h : q<n*n) : slot R g q<radix R q := by
  unfold slot;rw [dif_pos h];exact which_lt .. 
theorem slot_pair {n} (g : Stage R n) (i j : Fin n) : slot R g (Nat.pair i j)=which R g i j := by
  have h:=pair_lt_square i.isLt j.isLt
  simp [slot,h]

def encode {n} (g : Stage R n) : Fin (size R n) :=
  ⟨pack (radix R) (slot R g) _,pack_lt (positive R) _ (fun _ h=>slot_bound R g h)⟩

def lookup (c a b : ℕ) : ℕ := digit (radix R) c (Nat.pair a b)

theorem lookup_encode {n} (g : Stage R n) (i j : Fin n) : lookup R (encode R g).val i j=which R g i j :=
  (digit_pack (positive R) _ (fun q h=>slot_bound R g (q:=q) h) (pair_lt_square i.isLt j.isLt)).trans (slot_pair ..)

def restore (n : ℕ) (c : ℕ) : Stage R n where
  point i:=(lookup R c i i : ZMod 5)
  edge e:=(lookup R c e.val.1 e.val.2 : ZMod 3)
  bits i:=decide (5≤lookup R c i i)

theorem unpack_vertex (p : ZMod 5) (b : Bool) :
    ((vertexCode p b : ℕ) : ZMod 5)=p ∧ decide (5≤vertexCode p b)=b := by
  have h:=ZMod.val_lt p
  cases b <;> simp [vertexCode,Nat.not_le.mpr h] <;> decide

theorem restore_encode {n} (g : Stage R n) : restore R n (encode R g)=g := by
  apply Element.ext
  · intro i;change ((lookup R _ i i : ℕ) : ZMod 5)=_
    rw [lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).1
  · rintro ⟨⟨i,j⟩,h⟩
    change ((lookup R _ i j : ℕ) : ZMod 3)=_
    rw [lookup_encode];simp [which,ne_of_lt h.1,h.1,h.2]
  · intro i;change decide (5≤lookup R _ i i)=_
    rw [lookup_encode];simp only [which,ite_true];exact (unpack_vertex ..).2

theorem quote_vertex {v : ℕ} (h : v<10) : vertexCode (v : ZMod 5) (decide (5≤v))=v := by
  by_cases lo:5≤v <;> simp [vertexCode,lo,ZMod.val_natCast] <;> omega

theorem which_restore (n c : ℕ) (i j : Fin n) : which R (restore R n c) i j=lookup R c i j := by
  have bound: lookup R c i j<baseAt R i j := by simpa only [lookup,digit,radix_pair] using Nat.mod_lt (c/span (radix R) (Nat.pair i j)) (positive R (Nat.pair i j))
  by_cases eq:i=j
  · subst j;simp only [which,ite_true];apply quote_vertex (by simpa [baseAt] using bound)
  · have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
    by_cases h:i<j ∧ R i j=true
    · rw [which,if_neg eq,dif_pos h]
      change ((lookup R c i j : ℕ) : ZMod 3).val=_
      exact (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (by simpa [baseAt,ne,show i.val<j.val ∧ R i j=true from h] using bound))
    · simp only [which,if_neg eq,dif_neg h]
      rw [baseAt,if_neg ne,if_neg (show ¬(i.val<j.val ∧ R i j=true) from h)] at bound
      omega

theorem encode_restore (n) (c : Fin (size R n)) : encode R (restore R n c)=c := by
  apply Fin.ext
  change pack _ _ _=c.val
  calc
    _=pack (radix R) (digit (radix R) c.val) (n*n) := by
      apply pack_congr;intro q h
      unfold slot;rw [dif_pos h,which_restore]
      simp [lookup,Nat.pair_unpair]
    _=c.val := (pack_digit ..).trans (Nat.mod_eq_of_lt c.isLt)

def numbering (n) : Stage R n ≃ Fin (size R n) :=
  ⟨encode R,fun c=>restore R n c,restore_encode R,encode_restore R n⟩

end ProfiniteGraph.Effective
