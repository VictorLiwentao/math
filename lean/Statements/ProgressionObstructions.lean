module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

section

namespace ProjectiveIndiscernibles

open Set Function

/-- Infinite Ramsey for a fixed tuple length and a finite palette. Restricting
to increasing tuples gives a single colour on an infinite subset of any
prescribed infinite set of natural numbers. -/
theorem ramseyTuples {C : Type*} [Finite C] (n : ℕ) (color : (Fin n → ℕ) → C)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ c : C, ∀ t : Fin n → ℕ, StrictMono t → (∀ i, t i ∈ T) → color t = c := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨S,Set.Subset.rfl,hS,color Fin.elim0,fun t _ _ => congrArg color (funext fun j => j.elim0)⟩
  | succ n ih =>
    let Host := {s : Set ℕ // s.Infinite}
    let p (s : Host) := s.property.nonempty.choose
    have mem (s : Host) : p s ∈ s.val := s.property.nonempty.choose_spec
    have step (s : Host) : ∃ t : Host, (t.val ⊆ s.val ∧ ∀ z ∈ t.val, p s < z) ∧
        ∃ c : C, ∀ v : Fin n → ℕ, StrictMono v → (∀ i, v i ∈ t.val) → color (Fin.cons (p s) v) = c := by
      have tail := s.property.sdiff (Set.finite_Iic (p s))
      obtain ⟨T,ht,large,c,hc⟩ := ih (fun v => color (Fin.cons (p s) v)) _ tail
      exact ⟨⟨_,large⟩,⟨ht.trans Set.sdiff_subset,fun z hz => lt_of_not_ge (ht hz).2⟩,c,hc⟩
    choose next spec using step
    let set : ℕ → Host := Nat.rec ⟨S,hS⟩ (fun _ s => next s)
    let v (i : ℕ) := p (set i)
    have decrease : Antitone fun i => (set i).val := antitone_nat_of_succ_le fun i => (spec (set i)).1.1
    have strict : StrictMono v := strictMono_nat_of_lt_succ fun i => (spec (set i)).1.2 _ (mem (set (i+1)))
    let col (i : ℕ) := (spec (set i)).2.choose
    obtain ⟨c,large⟩ := Finite.exists_infinite_fiber col
    let idx := {i | col i = c}
    have inf : idx.Infinite := Set.infinite_coe_iff.mp large
    refine ⟨v '' idx, ?_, inf.image strict.injective.injOn,c,?_⟩
    · rintro _ ⟨j,_,rfl⟩
      exact decrease (Nat.zero_le j) (mem (set j))
    · intro t mono inside
      choose pos hpos ep using inside
      let j := pos 0
      have eq (i : Fin n) : t i.succ ∈ (set (j+1)).val := by
        have lt : j < pos i.succ := strict.lt_iff_lt.mp (by rw [show v j = t 0 from ep 0, ep]; exact mono (Fin.succ_pos i))
        rw [← ep i.succ]
        exact decrease (Nat.succ_le_of_lt lt) (mem (set _))
      have hom := (spec (set j)).2.choose_spec (Fin.tail t) (mono.comp (fun _ _ h => Nat.succ_lt_succ h)) eq
      have reassemble : Fin.cons (p (set j)) (Fin.tail t) = t := by rw [show p (set j) = t 0 from ep 0,Fin.cons_self_tail]
      exact ((congrArg color reassemble).symm.trans hom).trans (hpos 0)

end ProjectiveIndiscernibles

end

section

namespace EdgeAvoidance
open Set Function

/-- Every finite palette on six possibly repeated ordered entries becomes
invariant under all increasing substitutions on one infinite subsequence. -/
theorem six {C : Type*} [Finite C] (color : (Fin 6 → ℕ) → C) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ (p : Fin 6 → ℕ) (u v : ℕ → ℕ),
      StrictMono u → StrictMono v → color (t ∘ u ∘ p) = color (t ∘ v ∘ p) := by
  classical
  letI := Fintype.ofFinite C
  let table (s : Fin 6 → ℕ) := fun r : Fin 6 → Fin 6 => color (s ∘ r)
  obtain ⟨T,_,inf,c,hc⟩ :=
    ProjectiveIndiscernibles.ramseyTuples 6 table univ infinite_univ
  let t := Nat.nth (· ∈ T)
  have inc : StrictMono t := Nat.nth_strictMono inf
  have mem (n : ℕ) : t n ∈ T := Nat.nth_mem_of_infinite inf n
  refine ⟨t,inc,?_⟩
  intro p u v hu hv
  let s := Finset.univ.image p
  have card : s.card ≤ 6 := Finset.card_image_le.trans_eq (by simp)
  let big := s ∪ Finset.range 6
  have hit : 6 ≤ big.card := by
    simpa using Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := Finset.range 6))
  obtain ⟨d,sd,_,hd⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left (s₂ := Finset.range 6)) card hit
  let e := d.orderIsoOfFin hd
  let r (i : Fin 6) : Fin 6 := e.symm ⟨p i,sd (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let g (j : Fin 6) : ℕ := (e j).val
  have cut : g ∘ r = p := funext fun i => congrArg Subtype.val (e.apply_symm_apply _)
  have gs : StrictMono g := fun _ _ h => e.strictMono h
  have match' (f : ℕ → ℕ) (hf : StrictMono f) :
      color (t ∘ f ∘ p) = c r := by
    have eq := congrFun (hc (t ∘ f ∘ g) (inc.comp (hf.comp gs)) (fun _ => mem _)) r
    change color ((t ∘ f ∘ g) ∘ r) = c r at eq
    simpa only [Function.comp_assoc,cut] using eq
  exact (match' u hu).trans (match' v hv).symm

abbrev Edge := ℕ × ℕ
abbrev Labels := ℕ → ℕ → ℝ
def val (L : Labels) (p : Edge) := L p.1 p.2
def lift (u : ℕ → ℕ) (p : Edge) : Edge := (u p.1,u p.2)

structure Relation where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  total : a+b+c=0

def holds (L : Labels) (R : Relation) (p q r : Edge) :=
  R.a*val L p + R.b*val L q + R.c*val L r = 0

def law (L : Labels) (R : Relation) (p q r : Edge) :=
  ∀ u : ℕ → ℕ, StrictMono u → holds L R (lift u p) (lift u q) (lift u r)

def Invariant (L : Labels) (R : Relation) :=
  ∀ (p q r : Edge) (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    (holds L R (lift u p) (lift u q) (lift u r) ↔ holds L R (lift v p) (lift v q) (lift v r))

def EqInvariant (L : Labels) :=
  ∀ (p q : Edge) (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    (val L (lift u p) = val L (lift u q) ↔ val L (lift v p) = val L (lift v q))

theorem stabilize {n : ℕ} (f : Labels) (R : Fin n → Relation) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      let L := fun x y => f (t x) (t y)
      EqInvariant L ∧ ∀ i, Invariant L (R i) := by
  classical
  let col (z : Fin 6 → ℕ) := (decide (f (z 0) (z 1) = f (z 2) (z 3)),
    fun j : Fin n => decide (holds f (R j) (z 0,z 1) (z 2,z 3) (z 4,z 5)))
  obtain ⟨t,ht,stable⟩ := six col
  refine ⟨t,ht,?_,?_⟩
  · intro p q u v hu hv
    have h := congrArg Prod.fst (stable ![p.1,p.2,q.1,q.2,0,0] u v hu hv)
    apply decide_eq_decide.mp
    exact h
  · intro i p q r u v hu hv
    have eq := congrFun (congrArg Prod.snd (stable ![p.1,p.2,q.1,q.2,r.1,r.2] u v hu hv)) i
    apply decide_eq_decide.mp
    exact eq

end EdgeAvoidance

end

section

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

end

section

namespace EdgeAvoidance

def permute (R : Relation) : Relation := ⟨R.b,R.c,R.a,R.hb,R.hc,R.ha,by linarith [R.total]⟩
def flip (R : Relation) : Relation := ⟨R.a,R.c,R.b,R.ha,R.hc,R.hb,by linarith [R.total]⟩

theorem holds_perm (L : Labels) (R : Relation) (p q r : Edge) :
    holds L (permute R) q r p ↔ holds L R p q r := by
  dsimp [holds,permute]; constructor <;> intro h <;> linarith only [h]

theorem holds_flip (L : Labels) (R : Relation) (p q r : Edge) :
    holds L (flip R) p r q ↔ holds L R p q r := by
  dsimp [holds,flip]; constructor <;> intro h <;> linarith only [h]

def Bad (L : Labels) (p q r : Edge) :=
  ∃ R, Invariant L R ∧ holds L R p q r

theorem Bad.rot {L p q r} (bad : Bad L p q r) : Bad L q r p := by
  obtain ⟨R,inv,h⟩ := bad
  refine ⟨permute R,?_,(holds_perm ..).2 h⟩
  intro q' r' p' u v hu hv
  simpa only [holds_perm] using inv p' q' r' u v hu hv

theorem Bad.rev {L p q r} (bad : Bad L p q r) : Bad L p r q := by
  obtain ⟨R,inv,h⟩ := bad
  refine ⟨flip R,?_,(holds_flip ..).2 h⟩
  intro p' r' q' u v hu hv
  simpa only [holds_flip] using inv p' q' r' u v hu hv

theorem Invariant.spread {L : Labels} {R : Relation} (inv : Invariant L R)
    {p q r} (h : holds L R p q r) : law L R p q r :=
  fun u hu => (inv p q r id u strictMono_id hu).1 h

def outside (v : ℕ) (q r : Edge) := v ≠ q.1 ∧ v ≠ q.2 ∧ v ≠ r.1 ∧ v ≠ r.2
def leaf (p q r : Edge) := outside p.1 q r ∨ outside p.2 q r
def triangle (p q r : Edge) := p.1=q.1 ∧ p.2=r.1 ∧ q.2=r.2

theorem leaf_reject {L : Labels} (h : EqInvariant L) (nr : ¬ RowConstant L)
    (nc : ¬ ColConstant L) {p q r : Edge} (po : p.1 < p.2) (hl : leaf p q r) :
    ¬ Bad L p q r := by
  rintro ⟨R,inv,e⟩
  have fix (v : ℕ) (s : Edge) (h₁ : v ≠ s.1) (h₂ : v ≠ s.2) :
      lift (bump v) s = lift dbl s := by simp [lift,bump,dbl,h₁.symm,h₂.symm]
  have same (v : ℕ) (out : outside v q r) :
      val L (lift (bump v) p) = val L (lift dbl p) :=
    unchanged (inv.spread e) (bump_inc v) dbl_inc
      (congrArg (val L) (fix v q out.1 out.2.1))
      (congrArg (val L) (fix v r out.2.2.1 out.2.2.2))
  rcases hl with lf | rt
  · have eq := same _ lf
    have cmp := bump_inc p.1 po
    simp [bump,po.ne'] at cmp
    have diff : 2*p.1+1 = 2*p.1 ∨ ColConstant L := (col h cmp (dbl_inc po)).1 (by
      simpa [lift,val,dbl,bump,po.ne'] using eq)
    exact nc (diff.resolve_left (by omega))
  · have eq := same _ rt
    have cmp : dbl p.1 < 2*p.2+1 := by dsimp [dbl]; omega
    have diff : 2*p.2+1 = 2*p.2 ∨ RowConstant L := (row h cmp (dbl_inc po)).1 (by
      simpa [lift,val,dbl,bump,po.ne] using eq)
    exact nr (diff.resolve_left (by omega))

theorem triangle_reject {L : Labels} (h : EqInvariant L) (nr : ¬ RowConstant L)
    {p q r : Edge} (po : p.1 < p.2) (ro : r.1 < r.2) (tri : triangle p q r) :
    ¬ Bad L p q r := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,k⟩ := q
  obtain ⟨b,c⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := tri
  rintro ⟨R,inv,tr⟩
  have all (x y z : ℕ) (xy : x < y) (yz : y < z) :
      R.a*L x y+R.b*L x z+R.c*L y z=0 :=
    (inv (0,1) (0,2) (1,2) (triple i j k) (triple x y z) (triple_inc po ro)
      (triple_inc xy yz)).1 tr
  let D (v : ℕ) := L v 3 - L v 4
  have rel (v w : ℕ) (vw : v < w) (w3 : w < 3) : R.b*D v+R.c*D w=0 := by
    dsimp [D]
    linarith only [all v w 3 vw w3,all v w 4 vw (by omega)]
  have e₀ := rel 0 1 (by decide) (by decide)
  have e₁ := rel 0 2 (by decide) (by decide)
  have e₂ := rel 1 2 (by decide) (by decide)
  have eq : D 1 = D 2 := mul_left_cancel₀ R.hc (by linarith only [e₀,e₁])
  rw [eq] at e₂
  have prod : (R.b+R.c)*D 2=0 := by linarith only [e₂]
  have nz : R.b+R.c ≠ 0 := fun he => R.ha (by linarith [R.total])
  have zero := (mul_eq_zero.mp prod).resolve_left nz
  exact nr (((row h (i := 2) (j := 3) (k := 4) (by decide) (by decide)).1
    (sub_eq_zero.mp zero)).resolve_left (by decide))

theorem patterns {p q r : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    leaf p q r ∨ leaf q r p ∨ leaf r p q ∨
    triangle p q r ∨ triangle p r q ∨ triangle q p r ∨
    triangle q r p ∨ triangle r p q ∨ triangle r q p := by
  by_cases hp : leaf p q r
  · exact Or.inl hp
  by_cases hq : leaf q r p
  · exact Or.inr (Or.inl hq)
  by_cases hr : leaf r p q
  · exact Or.inr (Or.inr (Or.inl hr))
  apply Or.inr; apply Or.inr; apply Or.inr
  have tied {s t w : Edge} (so : s.1 < s.2) (to' : t.1 < t.2) (wo : w.1 < w.2)
      (st : s ≠ t) (fst : s.1 = t.1) (hs : ¬ leaf s t w) (ht : ¬ leaf t w s) :
      triangle s t w ∨ triangle t s w := by
    have last : s.2 ≠ t.2 := fun e => st (Prod.ext fst e)
    have es := fun z => hs (Or.inr z)
    have et := fun z => ht (Or.inr z)
    dsimp only [outside] at es et
    have a : s.2 = w.1 ∨ s.2 = w.2 := by
      by_contra! e
      exact es ⟨by omega,last,e.1,e.2⟩
    have b : t.2 = w.1 ∨ t.2 = w.2 := by
      by_contra! e
      exact et ⟨e.1,e.2,by omega,last.symm⟩
    dsimp [triangle]
    omega
  have first (s t w : Edge) (ts : s.1 < t.1) (ws : s.1 < w.1)
      (to' : t.1 < t.2) (wo : w.1 < w.2) : leaf s t w :=
    Or.inl ⟨ts.ne,(ts.trans to').ne,ws.ne,(ws.trans wo).ne⟩
  by_cases t : p.1 = q.1
  · rcases tied po qo ro pq t hp hq with a | a <;> simp [a]
  by_cases u : q.1 = r.1
  · rcases tied qo ro po qr u hq hr with a | a <;> simp [a]
  by_cases v : r.1 = p.1
  · rcases tied ro po qo pr.symm v hr hp with a | a <;> simp [a]
  exfalso
  by_cases a : p.1 < q.1
  · by_cases b : p.1 < r.1
    · exact hp (first _ _ _ a b qo ro)
    · exact hr (first _ _ _ (by omega) (by omega) po qo)
  · by_cases b : q.1 < r.1
    · exact hq (first _ _ _ b (by omega) ro po)
    · exact hr (first _ _ _ (by omega) (by omega) po qo)

theorem no_law {L : Labels} (eqI : EqInvariant L) {R : Relation} (inv : Invariant L R)
    {p q r : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2)
    (pq : val L p ≠ val L q) (pr : val L p ≠ val L r) (qr : val L q ≠ val L r) :
    ¬ holds L R p q r := by
  intro posed
  by_cases hr : RowConstant L
  · exact first_reject eqI po qo ro hr pq pr (inv.spread posed)
  by_cases hc : ColConstant L
  · exact last_reject eqI po qo ro hc pq pr (inv.spread posed)
  have b : Bad L p q r := ⟨R,inv,posed⟩
  rcases patterns po qo ro (fun e => pq (congrArg _ e)) (fun e => pr (congrArg _ e))
      (fun e => qr (congrArg _ e)) with l | l | l | tr | tr | tr | tr | tr | tr
  · exact leaf_reject eqI hr hc po l b
  · exact leaf_reject eqI hr hc qo l b.rot
  · exact leaf_reject eqI hr hc ro l b.rot.rot
  · exact triangle_reject eqI hr po ro tr b
  · exact triangle_reject eqI hr po qo tr b.rev
  · exact triangle_reject eqI hr qo ro tr b.rev.rot.rot
  · exact triangle_reject eqI hr qo po tr b.rot
  · exact triangle_reject eqI hr ro qo tr b.rot.rot
  · exact triangle_reject eqI hr ro po tr b.rev.rot

end EdgeAvoidance

end

section

namespace EdgeAvoidance
open Set

/-- Labels on unordered pairs, always read in increasing order. -/
def edgeImage (f : Labels) (B : Set ℕ) : Set ℝ :=
  {z | ∃ i ∈ B, ∃ j ∈ B, i < j ∧ f i j = z}

theorem avoid {n : ℕ} (f : Labels) (R : Fin n → Relation) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ s : Fin n, ∀ x ∈ edgeImage f B, ∀ y ∈ edgeImage f B,
      ∀ z ∈ edgeImage f B, x ≠ y → x ≠ z → y ≠ z →
      (R s).a*x + (R s).b*y + (R s).c*z ≠ 0 := by
  obtain ⟨t,ht,eqI,inv⟩ := stabilize f R
  refine ⟨range t, infinite_range_of_injective ht.injective, ?_⟩
  intro s x hx y hy z hz xy xz yz
  rcases hx with ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,ij,rfl⟩
  rcases hy with ⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,kl,rfl⟩
  rcases hz with ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,ab,rfl⟩
  exact no_law eqI (inv s) (p:=(i,j)) (q:=(k,l)) (r:=(a,b))
    (ht.lt_iff_lt.mp ij) (ht.lt_iff_lt.mp kl) (ht.lt_iff_lt.mp ab) xy xz yz

abbrev PairIndex := {p : ℕ × ℕ // p.1 < p.2}

def vdwSmall (S : Set ℕ) :=
  ∃ k : ℕ, ∀ a d : ℕ, 0 < d → ¬ ∀ j < k, a+j*d ∈ S

def ramseySmall (E : Set PairIndex) :=
  ¬ ∃ B : Set ℕ, B.Infinite ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ h : i < j, (⟨(i,j),h⟩ : PairIndex) ∈ E

def differenceSmall (D : Set ℕ) :=
  ¬ ∃ B : Set ℕ, B.Infinite ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → j-i ∈ D

def Katetov {α β : Type*} (I : Set α → Prop) (J : Set β → Prop) :=
  ∃ g : β → α, ∀ S, I S → J (g ⁻¹' S)

theorem avoidNat (g : PairIndex → ℕ) :
    ∃ (S B : Set ℕ), vdwSmall S ∧ B.Infinite ∧
      ∀ i ∈ B, ∀ j ∈ B, ∀ h : i < j, g ⟨(i,j),h⟩ ∈ S := by
  let f : Labels := fun i j => if h : i < j then (g ⟨(i,j),h⟩ : ℝ) else 0
  let R : Relation := ⟨1,-2,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨B,inf,free⟩ := avoid f (fun _ : Fin 1 => R)
  let S := {v : ℕ | (v : ℝ) ∈ edgeImage f B}
  refine ⟨S,B,⟨3,?_⟩,inf,?_⟩
  · intro a d pos ap
    have m (i : ℕ) (h : i < 3) : ((a+i*d:ℕ):ℝ) ∈ edgeImage f B := ap i h
    have e := free 0 _ (m 0 (by decide)) _ (m 1 (by decide)) _ (m 2 (by decide))
    have h₁ : a < a + d := by omega
    have h₂ : a + d < a + 2*d := by omega
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e
    apply e (by exact_mod_cast h₁.ne) (by exact_mod_cast (h₁.trans h₂).ne) (by exact_mod_cast h₂.ne)
    dsimp [R]
    push_cast
    ring
  · intro i hi j hj h
    exact ⟨i,hi,j,hj,h,by simp [f,h]⟩

theorem not_katetov_ramsey : ¬ Katetov vdwSmall ramseySmall := by
  rintro ⟨g,w⟩
  obtain ⟨S,B,small,inf,hit⟩ := avoidNat g
  exact w S small ⟨B,inf,hit⟩

theorem not_katetov_difference : ¬ Katetov vdwSmall differenceSmall := by
  rintro ⟨g,w⟩
  obtain ⟨S,B,small,inf,hit⟩ := avoidNat (fun p => g (p.val.2-p.val.1))
  exact w S small ⟨B,inf,hit⟩

end EdgeAvoidance

end
