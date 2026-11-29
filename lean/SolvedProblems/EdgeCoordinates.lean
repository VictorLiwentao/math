module

public import SolvedProblems.EdgeIndiscernible
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace EdgeAvoidance

def triple (a b c : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => c+n

theorem triple_inc {a b c : ℕ} (ab : a < b) (bc : b < c) : StrictMono (triple a b c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => exact ab
  | 1 => exact bc
  | n+2 => change c+n < c+(n+1); omega

def bump (v : ℕ) (n : ℕ) := 2*n + if n = v then 1 else 0
def dbl (n : ℕ) := 2*n

theorem dbl_inc : StrictMono dbl := by intro a b h; dsimp [dbl]; omega
theorem bump_inc (v : ℕ) : StrictMono (bump v) := by
  intro i j h
  dsimp [bump]
  split <;> split <;> omega

theorem row_iff {L : Labels} (h : EqInvariant L) {i j k} (ij : i < j) (jk : j < k) :
    L i j = L i k ↔ L 0 1 = L 0 2 := by
  exact h (0,1) (0,2) (triple i j k) id (triple_inc ij jk) strictMono_id

theorem col_iff {L : Labels} (h : EqInvariant L) {i j k} (ij : i < j) (jk : j < k) :
    L i k = L j k ↔ L 0 2 = L 1 2 := by
  exact h (0,2) (1,2) (triple i j k) id (triple_inc ij jk) strictMono_id

def RowConstant (L : Labels) := L 0 1 = L 0 2
def ColConstant (L : Labels) := L 0 2 = L 1 2

theorem row {L : Labels} (h : EqInvariant L) {i j k : ℕ} (ij : i < j) (ik : i < k) :
    L i j = L i k ↔ j = k ∨ RowConstant L := by
  rcases lt_trichotomy j k with a | rfl | a
  · simp [a.ne,row_iff h ij a,RowConstant]
  · simp
  · conv_lhs => rw [eq_comm]
    simp [a.ne',row_iff h ik a,RowConstant]

theorem col {L : Labels} (h : EqInvariant L) {i j k : ℕ} (ik : i < k) (jk : j < k) :
    L i k = L j k ↔ i = j ∨ ColConstant L := by
  rcases lt_trichotomy i j with a | rfl | a
  · simp [a.ne,col_iff h a jk,ColConstant]
  · simp
  · conv_lhs => rw [eq_comm]
    simp [a.ne',col_iff h a ik,ColConstant]

theorem fst_mode {L : Labels} (h : EqInvariant L) (hr : RowConstant L)
    {p q : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) :
    val L p = val L q ↔ p.1 = q.1 ∨ ColConstant L := by
  let M := max p.2 q.2 + 1
  have pM : p.1 < M := po.trans_le (by dsimp [M]; omega)
  have qM : q.1 < M := qo.trans_le (by dsimp [M]; omega)
  change L p.1 p.2 = L q.1 q.2 ↔ _
  rw [(row h po pM).2 (.inr hr),(row h qo qM).2 (.inr hr)]
  exact col h pM qM

theorem snd_mode {L : Labels} (h : EqInvariant L) (hc : ColConstant L)
    {p q : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) :
    val L p = val L q ↔ p.2 = q.2 ∨ RowConstant L := by
  have p0 : 0 < p.2 := by omega
  have q0 : 0 < q.2 := by omega
  change L p.1 p.2 = L q.1 q.2 ↔ _
  rw [(col h po p0).2 (.inr hc),(col h qo q0).2 (.inr hc)]
  exact row h p0 q0

theorem unchanged {L : Labels} {R : Relation} {p q r : Edge} (h : law L R p q r)
    {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (eq : val L (lift u q) = val L (lift v q)) (er : val L (lift u r) = val L (lift v r)) :
    val L (lift u p) = val L (lift v p) := by
  have a := h u hu
  have b := h v hv
  dsimp [holds] at a b
  rw [eq,er] at a
  exact (mul_left_cancel₀ R.ha) (by linarith only [a,b])

theorem first_reject {L : Labels} (h : EqInvariant L) {R : Relation} {p q r : Edge}
    (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2) (hr : RowConstant L)
    (pq : val L p ≠ val L q) (pr : val L p ≠ val L r) : ¬ law L R p q r := by
  intro law'
  have no := mt (fst_mode h hr po qo).2 pq
  have notC : ¬ ColConstant L := fun x => no (.inr x)
  have sepQ : q.1 ≠ p.1 := fun eq => no (.inl eq.symm)
  have sepR : r.1 ≠ p.1 := fun eq => pr ((fst_mode h hr po ro).2 (.inl eq.symm))
  let v := bump p.1
  have mod (s : Edge) (hs : s.1 < s.2) :
      val L (lift dbl s) = val L (lift v s) ↔ dbl s.1 = v s.1 ∨ ColConstant L :=
    fst_mode h hr (dbl_inc hs) (bump_inc _ hs)
  have same := unchanged law' dbl_inc (bump_inc p.1)
    ((mod q qo).2 (.inl (by simp [v,dbl,bump,sepQ])))
    ((mod r ro).2 (.inl (by simp [v,dbl,bump,sepR])))
  have bad := ((mod p po).1 same).resolve_right notC
  simp [dbl,v,bump] at bad

theorem last_reject {L : Labels} (h : EqInvariant L) {R : Relation} {p q r : Edge}
    (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2) (hc : ColConstant L)
    (pq : val L p ≠ val L q) (pr : val L p ≠ val L r) : ¬ law L R p q r := by
  intro law'
  have no := mt (snd_mode h hc po qo).2 pq
  have notR : ¬ RowConstant L := fun x => no (.inr x)
  have sepQ : q.2 ≠ p.2 := fun eq => no (.inl eq.symm)
  have sepR : r.2 ≠ p.2 := fun eq => pr ((snd_mode h hc po ro).2 (.inl eq.symm))
  let v := bump p.2
  have mod (s : Edge) (hs : s.1 < s.2) :
      val L (lift dbl s) = val L (lift v s) ↔ dbl s.2 = v s.2 ∨ RowConstant L :=
    snd_mode h hc (dbl_inc hs) (bump_inc _ hs)
  have same := unchanged law' dbl_inc (bump_inc p.2)
    ((mod q qo).2 (.inl (by simp [v,dbl,bump,sepQ])))
    ((mod r ro).2 (.inl (by simp [v,dbl,bump,sepR])))
  have bad := ((mod p po).1 same).resolve_right notR
  simp [dbl,v,bump] at bad

end EdgeAvoidance
