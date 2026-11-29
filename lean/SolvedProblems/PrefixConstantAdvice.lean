module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.RE

@[expose] public section

section

namespace PrefixAdvice
open Finset

/-- A binary word has length n and its unsigned n-bit value a < 2^n.
The corresponding half-open binary cylinder is [a/2^n,(a+1)/2^n). -/
abbrev Program := ℕ×ℕ
def Valid (p : Program) := p.2<2^p.1
noncomputable def weight (n : ℕ) : ℝ := 1/(2:ℝ)^n
noncomputable def lo (p : Program) := (p.2:ℝ)*weight p.1
noncomputable def hi (p : Program) := ((p.2:ℝ)+1)*weight p.1
def Apart (p r : Program) := hi p≤lo r ∨ hi r≤lo p

theorem wt_pos (n) : 0<weight n := by unfold weight;positivity
theorem range_wt (p : Program) : hi p-lo p=weight p.1 := by unfold hi lo;ring
theorem low_nonneg (p : Program) : 0≤lo p := mul_nonneg (by positivity) (wt_pos _).le
theorem below (p : Program) : lo p<hi p := by have := range_wt p;linarith [wt_pos p.1]
theorem valid_iff (p : Program) : Valid p ↔ hi p≤1 := by
  unfold Valid hi weight
  rw [mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.succ_le_iff.symm : p.2<2^p.1 ↔ p.2+1≤2^p.1)

theorem pack {S : Finset Program} {bound : ℝ} (nonneg : 0≤bound)
    (inside : ∀ a∈S,hi a≤bound) (disjoint : ∀ a∈S,∀ b∈S,a≠b→Apart a b) :
    ∑ a∈S,weight a.1 ≤ bound := by
  classical
  induction S using Finset.strongInductionOn generalizing bound
  rename_i S recur
  all_goals
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simpa using nonneg
    obtain ⟨a,ha,great⟩ := S.exists_max_image hi ne
    have incl (x) (hx : x∈S.erase a) := (Finset.mem_erase.mp hx).2
    have smaller (x) (hx : x∈S.erase a) : hi x≤lo a := by
      rcases disjoint x (incl _ hx) a ha (Finset.mem_erase.mp hx).1 with l|bad
      · exact l
      · exact (not_lt_of_ge (great x (incl _ hx)) (bad.trans_lt (below x))).elim
    have sub := recur _ (Finset.erase_ssubset ha) (low_nonneg a) smaller
      (fun x hx y hy => disjoint x (incl _ hx) y (incl _ hy))
    rw [←Finset.sum_erase_add _ _ ha]
    have diff := range_wt a
    linarith [inside a ha]

/-- The c.e. graph presentation of a partial computable prefix decoder. -/
structure Decoder where
  enumerate : ℕ → Option (Program×ℕ)
  effective : Computable enumerate
  valid : ∀ i p y,enumerate i=some (p,y) → Valid p
  single : ∀ i j p x y,enumerate i=some (p,x) → enumerate j=some (p,y) → x=y
  separated : ∀ i j p r x y,enumerate i=some (p,x) → enumerate j=some (r,y) → p≠r → Apart p r

/-- An optimal prefix-free partial computable machine with a computable
time-bounded simulation. Once an output appears the bounded interpreter
retains it. Optimality is ordinary additive optimality over all c.e.
prefix decoder graphs. -/
structure Machine where
  sim : Program→ℕ→Option ℕ
  effective : Computable₂ sim
  stable : ∀ p t u y,t≤u → sim p t=some y → sim p u=some y
  valid : ∀ p t y,sim p t=some y → Valid p
  separated : ∀ p r t u x y,sim p t=some x → sim r u=some y → p≠r → Apart p r
  optimal : ∀ D : Decoder,∃ c,∀ i p y,D.enumerate i=some (p,y) →
    ∃ r t,r.1≤p.1+c ∧ sim r t=some y

def Halts (U : Machine) (p : Program) := ∃ t y,U.sim p t=some y
noncomputable def atLength (U : Machine) (n : ℕ) : Finset Program := by
  classical exact ((Finset.range (2^n)).image (fun i => (n,i))).filter (Halts U)

theorem in_atLength {U : Machine} {n p} : p∈atLength U n ↔ p.1=n ∧ Halts U p := by
  classical
  obtain ⟨m,j⟩ := p
  constructor
  · intro h
    obtain ⟨mem,run⟩ := Finset.mem_filter.mp h
    obtain ⟨i,lt,eq⟩ := Finset.mem_image.mp mem
    cases eq; exact ⟨rfl,run⟩
  · rintro ⟨rfl,run⟩
    obtain ⟨t,y,h⟩ := run
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (U.valid _ _ _ h),rfl⟩,⟨t,y,h⟩⟩

theorem kraft (U : Machine) (S : Finset Program) (h : ∀ p∈S,Halts U p) : ∑ p∈S,weight p.1≤1 := by
  apply pack (by norm_num)
  · intro p hp;obtain ⟨t,y,e⟩ := h _ hp;exact (valid_iff _).mp (U.valid _ _ _ e)
  · intro p hp r hr ne;obtain ⟨t,y,e⟩ := h _ hp;obtain ⟨s,z,e'⟩ := h _ hr
    exact U.separated _ _ _ _ _ _ e e' ne

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

variable {A : Type} [Primcodable A]

theorem effAdd {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a + g a) := Primrec.nat_add.to_comp.to₂.comp hf hg
theorem effMul {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a * g a) := Primrec.nat_mul.to_comp.to₂.comp hf hg
theorem effSub {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a - g a) := Primrec.nat_sub.to_comp.to₂.comp hf hg
theorem effDiv {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a / g a) := Primrec.nat_div.to_comp.to₂.comp hf hg
theorem effLe {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a≤g a)) := Primrec.nat_le.decide.to_comp.to₂.comp hf hg
theorem effLt {f g : A→ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a<g a)) := Primrec.nat_lt.decide.to_comp.to₂.comp hf hg

theorem effTwoPow : Computable (fun n : ℕ => 2^n) := by
  have step : Computable (fun x : ℕ×(ℕ×ℕ) => x.2.2*2) := effMul (Computable.snd.comp Computable.snd) (Computable.const 2)
  apply (Computable.nat_rec (α:=ℕ) Computable.id (Computable.const 1) step.to₂).of_eq
  intro n;change Nat.rec 1 (fun _ x => x*2) n=2^n
  induction n with | zero => rfl | succ n ih => simp [Nat.rec_add_one,ih,pow_succ]

def assign (cursor : Program) (len : ℕ) : Program := (len,cursor.2*2^len/2^cursor.1+1)
def finish (p : Program) : Program := (p.1,p.2+1)

theorem assign_eff : Computable₂ assign := by
  change Computable (fun x : Program×ℕ => (x.2,x.1.2*2^x.2/2^x.1.1+1))
  exact Computable.snd.pair (effAdd (effDiv (effMul (Computable.snd.comp Computable.fst) (effTwoPow.comp Computable.snd))
    (effTwoPow.comp (Computable.fst.comp Computable.fst))) (Computable.const 1))

theorem finish_eff : Computable finish :=
  Computable.fst.pair (Computable.succ.comp Computable.snd)

theorem finish_spec (p) : lo (finish p)=hi p := by simp [lo,hi,finish]

theorem assign_pos (c : Program) (l : ℕ) :
    lo c≤lo (assign c l) ∧ hi (assign c l)≤lo c+2*weight l := by
  let a := c.2*2^l
  let d := 2^c.1
  let j := a/d
  have hpos : 0<d := pow_pos (by decide) _
  have h1 : j*d≤a := Nat.div_mul_le_self ..
  have h2 : a<(j+1)*d := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
  have h3 : (j:ℝ)*(2:ℝ)^c.1≤(c.2:ℝ)*(2:ℝ)^l := by exact_mod_cast h1
  have h4 : (c.2:ℝ)*(2:ℝ)^l<((j:ℝ)+1)*(2:ℝ)^c.1 := by exact_mod_cast h2
  change (c.2:ℝ)*weight c.1 ≤ ((j+1:ℕ):ℝ)*weight l ∧ (((j+1:ℕ):ℝ)+1)*weight l ≤ (c.2:ℝ)*weight c.1+2*weight l
  unfold weight
  push_cast
  constructor <;> field_simp <;> linarith

abbrev Request := ℕ×ℕ
noncomputable def cost : Option Request→ℝ
  | none => 0
  | some (l,_) => weight l

def update (c : Program) (r : Option Request) : Program := Option.casesOn r c (fun p => finish (assign c p.1))

def cursor (req : ℕ→Option Request) : ℕ→Program
  | 0 => (0,0)
  | s+1 => update (cursor req s) (req s)

def codeAt (req : ℕ→Option Request) (s : ℕ) : Option (Program×ℕ) :=
  (req s).map (fun p => (assign (cursor req s) p.1,p.2))

theorem cursor_eff {req} (h : Computable req) : Computable (cursor req) := by
  let prev := @Computable.snd ℕ (ℕ×Program) _ _
  let clock := Computable.fst.comp prev
  let last := Computable.snd.comp prev
  have step : Computable (fun z : ℕ×(ℕ×Program) => update z.2.2 (req z.2.1)) :=
    Computable.option_casesOn (h.comp clock) last
      (finish_eff.comp (assign_eff.comp (last.comp Computable.fst) (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec (α:=ℕ) Computable.id (Computable.const (0,0)) step.to₂).of_eq
  intro n
  change Nat.rec (0,0) (fun i c => update c (req i)) n=cursor req n
  induction n with | zero => rfl | succ n ih => simp [Nat.rec_add_one,cursor,ih]

theorem codeAt_eff {req} (h : Computable req) : Computable (codeAt req) :=
  Computable.option_map h ((assign_eff.comp ((cursor_eff h).comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
    (Computable.snd.comp Computable.snd)).to₂

theorem cursor_order (req) : Monotone (fun s => lo (cursor req s)) := monotone_nat_of_le_succ fun s => by
  cases h : req s with
  | none => simp [cursor,update,h]
  | some r => simp only [cursor,update,h,Option.elim_some,finish_spec];exact (assign_pos ..).1.trans (below _).le

theorem spend (req) (s : ℕ) : lo (cursor req s)≤2*(∑ j∈range s,cost (req j)) := by
  induction s with
  | zero => simp [cursor,lo]
  | succ s ih =>
    rw [sum_range_succ,cursor]
    cases h : req s with
    | none => simpa [update,cost] using ih
    | some r =>
      obtain ⟨l,y⟩ := r
      change lo (finish (assign _ l))≤2*((∑ j∈range s,cost (req j))+weight l)
      rw [finish_spec]
      linarith [(assign_pos (cursor req s) l).2]

def budget (req : ℕ→Option Request) := ∀ s, 2*(∑ j∈range s,cost (req j))≤1

theorem right_of {req i j l u} (less : i<j) (x y) (atI : req i=some (l,x)) (atJ : req j=some (u,y)) :
    hi (assign (cursor req i) l)≤lo (assign (cursor req j) u) := by
  have m := cursor_order req less
  change lo (cursor req (i+1))≤lo (cursor req j) at m
  simpa [cursor,update,atI,finish_spec] using m.trans (assign_pos _ u).1

noncomputable def kraftDecoder (req : ℕ→Option Request) (h : Computable req) (hb : budget req) : Decoder where
  enumerate := codeAt req
  effective := codeAt_eff h
  valid i p y he := by
    obtain ⟨⟨l,x⟩,eq,e⟩ := Option.map_eq_some_iff.mp he
    cases e
    apply (valid_iff _).mpr
    simpa [cursor,update,eq,finish_spec] using (spend req (i+1)).trans (hb (i+1))
  single i j p x y hx hy := by
    obtain ⟨⟨l,u⟩,ei,ei'⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨⟨m,v⟩,ej,ej'⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨pi,ox⟩ := Prod.mk.inj ei'
    obtain ⟨pj,oy⟩ := Prod.mk.inj ej'
    rcases lt_trichotomy i j with lt|rfl|lt
    · have no := right_of lt _ _ ei ej;rw [pi,pj] at no;exact (not_le_of_gt (below _) no).elim
    · rw [ei] at ej;cases ej;exact ox.symm.trans oy
    · have no := right_of lt _ _ ej ei;rw [pi,pj] at no;exact (not_le_of_gt (below _) no).elim
  separated i j p r x y hx hy ne := by
    obtain ⟨⟨l,u⟩,ei,ei'⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨⟨m,v⟩,ej,ej'⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨pi,_⟩ := Prod.mk.inj ei'
    obtain ⟨pj,_⟩ := Prod.mk.inj ej'
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact Or.inl (pi ▸ pj ▸ right_of lt _ _ ei ej)
    · rw [ei] at ej;cases ej;exact (ne (pi.symm.trans pj)).elim
    · exact Or.inr (pi ▸ pj ▸ right_of lt _ _ ej ei)

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

theorem bounded_sum_eff {A : Type} [Primcodable A] {N : A→ℕ} {term : A→ℕ→ℕ}
    (hN : Computable N) (hc : Computable₂ term) : Computable (fun a => ∑ i∈range (N a),term a i) := by
  let val := @Computable.snd A (ℕ×ℕ) _ _
  have step := effAdd (Computable.snd.comp val) (hc.comp Computable.fst (Computable.fst.comp val))
  apply (Computable.nat_rec hN (Computable.const 0) step.to₂).of_eq
  intro a
  suffices ∀ n,Nat.rec 0 (fun i x => x+term a i) n=∑ i∈range n,term a i by apply this
  intro n;induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,←ih]

def flag (o : Option ℕ) : ℕ := Option.casesOn o 0 (fun _ => 1)
theorem flag_eff : Computable flag := Computable.option_casesOn Computable.id (Computable.const 0) (Computable.const 1).to₂
def countAt (U : Machine) (n t : ℕ) := ∑ i∈range (2^n),flag (U.sim (n,i) t)

theorem countAt_eff (U : Machine) : Computable₂ (countAt U) := by
  let a := @Computable.fst (ℕ×ℕ) ℕ _ _
  exact bounded_sum_eff (effTwoPow.comp Computable.fst)
    ((flag_eff.comp (U.effective.comp ((Computable.fst.comp a).pair Computable.snd) (Computable.snd.comp a))).to₂)

def subtotal (U : Machine) (l t : ℕ) := ∑ i∈range (2^l),(U.sim (l,i) t).getD 0
def fresh (U : Machine) (n t : ℕ) := (∑ l∈range (n+1),subtotal U l t)+1

theorem subtotal_eff (U : Machine) : Computable₂ (subtotal U) := by
  let a := @Computable.fst (ℕ×ℕ) ℕ _ _
  exact bounded_sum_eff (effTwoPow.comp Computable.fst)
    ((Computable.option_getD (U.effective.comp ((Computable.fst.comp a).pair Computable.snd) (Computable.snd.comp a)) (Computable.const 0)).to₂)

theorem fresh_eff (U : Machine) : Computable₂ (fresh U) := by
  let a := @Computable.fst (ℕ×ℕ) ℕ _ _
  exact effAdd (bounded_sum_eff (Computable.succ.comp Computable.fst)
    (((subtotal_eff U).comp Computable.snd (Computable.snd.comp a)).to₂)) (Computable.const 1)

theorem missing (U : Machine) (n t : ℕ) (p : Program) (len : p.1≤n) :
    U.sim p t≠some (fresh U n t) := by
  intro e
  have in1 : p.2∈range (2^p.1) := mem_range.mpr (U.valid _ _ _ e)
  have in2 : p.1∈range (n+1) := mem_range.mpr (by omega)
  have h1 := Finset.single_le_sum (f:=fun i => (U.sim (p.1,i) t).getD 0) (fun _ _ => Nat.zero_le _) in1
  have h2 := Finset.single_le_sum (f:=fun l => subtotal U l t) (fun _ _ => Nat.zero_le _) in2
  change (U.sim p t).getD 0 ≤ subtotal U p.1 t at h1
  rw [e] at h1
  change fresh U n t ≤ _ at h1
  unfold fresh at h1
  omega

theorem countAt_mono (U : Machine) (n : ℕ) : Monotone (countAt U n) := by
  intro s t h;apply Finset.sum_le_sum
  intro i _
  cases e : U.sim (n,i) s with
  | none => exact Nat.zero_le _
  | some y => rw [U.stable _ _ _ _ h e]

noncomputable def time (U : Machine) (p : Program) : ℕ := by
  classical exact if h : ∃ t,(U.sim p t).isSome then Nat.find h else 0

theorem time_exists {U : Machine} {p} (h : Halts U p) : ∃ y,U.sim p (time U p)=some y := by
  classical
  obtain ⟨s,y,e⟩ := h
  have ex : ∃ t,(U.sim p t).isSome := ⟨s,by rw [e];rfl⟩
  rw [time,dif_pos ex]
  exact Option.isSome_iff_exists.mp (Nat.find_spec ex)

theorem seen_iff {U : Machine} {p t} : (U.sim p t).isSome ↔ Halts U p ∧ time U p≤t := by
  classical
  constructor
  · intro yes;obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp yes
    have ex : ∃ t,(U.sim p t).isSome := ⟨_,yes⟩
    exact ⟨⟨_,_,h⟩,by rw [time,dif_pos ex];exact Nat.find_min' ex yes⟩
  · rintro ⟨h,le⟩;obtain ⟨y,e⟩ := time_exists h
    rw [U.stable _ _ _ _ le e];rfl

noncomputable def bb (U : Machine) (n : ℕ) := ((range (n+1)).biUnion (atLength U)).sup (time U)

theorem record_bound {U : Machine} {n p} (h : Halts U p) (len : p.1≤n) : time U p ≤ bb U n := by
  apply Finset.le_sup (f:=time U)
  exact Finset.mem_biUnion.mpr ⟨p.1,mem_range.mpr (by omega),in_atLength.mpr ⟨rfl,h⟩⟩

theorem after_fresh {U : Machine} {n t p s} (len : p.1≤n) (e : U.sim p s=some (fresh U n t)) : t < bb U n := by
  have halt : Halts U p := ⟨_,_,e⟩
  obtain ⟨y,hy⟩ := time_exists halt
  have eq : y=fresh U n t := Option.some.inj ((U.stable _ _ _ _ (le_max_left (time U p) s) hy).symm.trans
    (U.stable _ _ _ _ (le_max_right (time U p) s) e))
  subst y
  by_contra! le
  exact missing U n t p len (U.stable _ _ _ _ ((record_bound halt len).trans le) hy)

def codesSeen (U : Machine) (n t : ℕ) : Finset ℕ := (range (2^n)).filter fun i => (U.sim (n,i) t).isSome

theorem count_seen (U : Machine) (n t : ℕ) : countAt U n t=(codesSeen U n t).card := by
  classical
  rw [codesSeen,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _;cases U.sim (n,i) t <;> rfl

theorem seen_as_set (U : Machine) (n t : ℕ) :
    (codesSeen U n t).image (fun i => (n,i)) = (atLength U n).filter (fun p => time U p≤t) := by
  classical
  ext p;obtain ⟨l,i⟩ := p
  simp only [Finset.mem_image,Finset.mem_filter,in_atLength,Prod.mk.injEq,codesSeen,
    mem_range,seen_iff]
  constructor
  · rintro ⟨j,⟨lt,h1,h2⟩,rfl,rfl⟩;exact ⟨⟨rfl,h1⟩,h2⟩
  · rintro ⟨⟨rfl,h⟩,le⟩
    obtain ⟨s,y,e⟩ := h
    exact ⟨i,⟨U.valid _ _ _ e,⟨_,_,e⟩,le⟩,rfl,rfl⟩

theorem finite_seen (U : Machine) (n t : ℕ) : countAt U n t=((atLength U n).filter (fun p => time U p≤t)).card := by
  rw [←seen_as_set,count_seen,Finset.card_image_of_injective _ (fun _ _ eq => Prod.mk.inj eq |>.2)]

theorem at_record (U : Machine) (n : ℕ) : countAt U n (bb U n)=(atLength U n).card := by
  classical
  rw [finite_seen,Finset.filter_eq_self.mpr]
  intro p hp;obtain ⟨len,h⟩ := in_atLength.mp hp;exact record_bound h len.le

noncomputable def late (U : Machine) (n : ℕ) := ((atLength U (n+1)).filter fun p => bb U n<time U p).card

theorem partition (U : Machine) (n) : countAt U (n+1) (bb U n)+late U n=(atLength U (n+1)).card := by
  classical
  rw [finite_seen,late]
  simpa only [not_le] using (Finset.card_filter_add_card_filter_not (s:=atLength U (n+1)) (fun p => time U p≤bb U n))

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

abbrev Task := ℕ×ℕ×ℕ×ℕ
def job (i : ℕ) : Task := Denumerable.ofNat Task i
def nOf (i : ℕ) := (job i).1
def kOf (i : ℕ) := (job i).2.1
def jOf (i : ℕ) := (job i).2.2.1
def tOf (i : ℕ) := (job i).2.2.2
def batch (k : ℕ) := 2^(2*k+2)
def required (k j : ℕ) := batch k*(j+1)

def Crossed (U : Machine) (n k j t : ℕ) :=
  required k j ≤ countAt U (n+1) t ∧ (t=0 ∨ countAt U (n+1) (t-1)<required k j)
instance crossDec (U : Machine) (n k j t : ℕ) : Decidable (Crossed U n k j t) := by unfold Crossed;infer_instance
def Active (U : Machine) (i : ℕ) :=
  0<kOf i ∧ kOf i≤nOf i ∧ Crossed U (nOf i) (kOf i) (jOf i) (tOf i)
instance activeDec (U : Machine) (i : ℕ) : Decidable (Active U i) := by unfold Active;infer_instance

def requests (U : Machine) (i : ℕ) : Option Request :=
  if Active U i then some (nOf i-kOf i,fresh U (nOf i) (tOf i)) else none

theorem request_eff (U : Machine) : Computable (requests U) := by
  let arg := (Primrec.ofNat Task).to_comp
  have n : Computable nOf := Computable.fst.comp arg
  have k : Computable kOf := Computable.fst.comp (Computable.snd.comp arg)
  have j : Computable jOf := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp arg))
  have t : Computable tOf := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp arg))
  have b : Computable (fun i => batch (kOf i)) := effTwoPow.comp (effAdd (effMul (Computable.const 2) k) (Computable.const 2))
  have num := effMul b (effAdd j (Computable.const 1))
  let live := (countAt_eff U).comp (Computable.succ.comp n) t
  let previous := (countAt_eff U).comp (Computable.succ.comp n) (effSub t (Computable.const 1))
  let conj := Primrec.and.to_comp.to₂
  let disj := Primrec.or.to_comp.to₂
  have active : Computable (fun i => decide (Active U i)) := by
    apply (conj.comp (effLt (Computable.const 0) k) (conj.comp (effLe k n) (conj.comp (effLe num live)
      (disj.comp (effLe t (Computable.const 0)) (effLt previous num))))).of_eq
    intro i;apply Bool.eq_iff_iff.mpr;simp [Active,Crossed,required]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  apply (Computable.cond active (Primrec.option_some.to_comp.comp ((effSub n k).pair ((fresh_eff U).comp n t))) (Computable.const none)).of_eq
  intro i;by_cases h : Active U i <;> simp [requests,h]

theorem first_cross {U : Machine} {n k j a b} (first : Crossed U n k j a) (second : Crossed U n k j b) : a=b := by
  have forbid {s t} (saw : Crossed U n k j s) (next : Crossed U n k j t) (lt : s<t) : False := by
    rcases next.2 with e|prev
    · omega
    · exact (not_lt_of_ge (saw.1.trans (countAt_mono U _ (by omega : s≤t-1)))) prev
  rcases lt_trichotomy a b with l|e|g
  · exact (forbid first second l).elim
  · exact e
  · exact (forbid second first g).elim

theorem unique_active {U : Machine} {i j} (a : Active U i) (b : Active U j)
    (n : nOf i=nOf j) (k : kOf i=kOf j) (eq : jOf i=jOf j) : i=j := by
  have t := first_cross (U:=U) (n:=nOf j) (k:=kOf j) (j:=jOf j) (a:=tOf i) (b:=tOf j)
    (by simpa [←n,←k,←eq] using a.2.2) b.2.2
  have same : job i=job j := Prod.ext n (Prod.ext k (Prod.ext eq t))
  simpa only [job,Denumerable.encode_ofNat] using congrArg Encodable.encode same

theorem enough (U : Machine) {n k j t} (h : Crossed U n k j t) : required k j ≤ (atLength U (n+1)).card := by
  exact h.1.trans (by rw [finite_seen];exact Finset.card_filter_le ..)

theorem batch_capacity {U : Machine} {n k : ℕ} (S : Finset ℕ)
    (hs : ∀ i∈S,Active U i ∧ nOf i=n ∧ kOf i=k) : S.card*batch k ≤ (atLength U (n+1)).card := by
  let H := (atLength U (n+1)).card
  have pos : 0<batch k := pow_pos (by decide) _
  have inRange (i) (hi : i∈S) : jOf i∈range (H/batch k) := by
    obtain ⟨ok,r,s⟩ := hs i hi
    have bound := enough U ok.2.2
    rw [r,s,required] at bound
    exact mem_range.mpr ((Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using bound))
  have inj : Set.InjOn jOf (S : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨a,r,s⟩ := hs i hi
    obtain ⟨b,r',s'⟩ := hs j hj
    exact unique_active a b (r.trans r'.symm) (s.trans s'.symm) eq
  have le := Finset.card_le_card_of_injOn jOf inRange inj
  exact (Nat.le_div_iff_mul_le pos).mp (by simpa using le)

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

theorem length_kraft (U : Machine) (N : Finset ℕ) :
    ∑ n∈N,((atLength U (n+1)).card:ℝ)*weight (n+1)≤1 := by
  classical
  let A := fun n => atLength U (n+1)
  have packed := kraft U (N.biUnion A) (by
    intro p hp
    obtain ⟨n,_,mem⟩ := Finset.mem_biUnion.mp hp
    exact (in_atLength.mp mem).2)
  have separate : ∀ a∈N,∀ b∈N,a≠b→Disjoint (A a) (A b) := by
    intro a _ b _ ne;apply Finset.disjoint_left.mpr
    intro p pa pb;exact ne (Nat.succ.inj ((in_atLength.mp pa).1.symm.trans (in_atLength.mp pb).1))
  rw [sum_biUnion (fun a ha b hb ne => separate a ha b hb ne)] at packed
  convert packed using 1
  apply Finset.sum_congr rfl;intro n hn
  calc ((atLength U (n+1)).card:ℝ)*weight (n+1) = ∑ _p∈A n,weight (n+1) := by simp [A]
       _ = _ := Finset.sum_congr rfl (fun p hp => by rw [(in_atLength.mp hp).1])

theorem weight_conversion {n k : ℕ} (le : k≤n) :
    weight (n-k) = (batch k:ℝ) * weight (n+1) * (weight k/2) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [Nat.add_sub_cancel_left,weight,batch,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul,pow_succ]
  field_simp
  ring_nf
  push_cast
  rw [Nat.mul_comm k 2,pow_mul];norm_num

theorem one_length (U : Machine) (n k : ℕ) (S : Finset ℕ) (hs : ∀ i∈S,Active U i ∧ nOf i=n ∧ kOf i=k) :
    ∑ i∈S,weight (nOf i-kOf i) ≤ (weight k/2)*(((atLength U (n+1)).card:ℝ)*weight (n+1)) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp;exact mul_nonneg (by linarith [wt_pos k]) (mul_nonneg (by positivity) (wt_pos _).le)
  obtain ⟨act,ni,ki⟩ := hs i hi
  have ok := act.2.1
  rw [ni,ki] at ok
  have e : ∑ i∈S,weight (nOf i-kOf i)=S.card*weight (n-k) := by
    calc _ = ∑ _∈S,weight (n-k) := sum_congr rfl fun x h => by rw [(hs x h).2.1,(hs x h).2.2]
         _ = _ := by simp
  rw [e,weight_conversion ok]
  have b : (S.card:ℝ)*(batch k:ℝ)≤((atLength U (n+1)).card:ℝ) := by exact_mod_cast batch_capacity S hs
  have fin := mul_le_mul_of_nonneg_right b (mul_nonneg (wt_pos (n+1)).le (by linarith [wt_pos k]:0≤weight k/2))
  linarith

theorem one_scale (U : Machine) (k : ℕ) (S : Finset ℕ) (hs : ∀ i∈S,Active U i ∧ kOf i=k) :
    ∑ i∈S,weight (nOf i-kOf i) ≤ weight k/2 := by
  classical
  let N := S.image nOf
  have decom := sum_fiberwise_of_maps_to (t:=N) (fun i hi => mem_image_of_mem nOf hi) (fun i => weight (nOf i-kOf i))
  rw [←decom]
  have line (n) (hn : n∈N) := one_length U n k (S.filter (fun i => nOf i=n)) (by
    intro i hi;obtain ⟨h,eq⟩ := mem_filter.mp hi;exact ⟨(hs i h).1,eq,(hs i h).2⟩)
  have bound := Finset.sum_le_sum line
  rw [←mul_sum] at bound
  exact bound.trans (by simpa using mul_le_mul_of_nonneg_left (length_kraft U N) (show 0≤weight k/2 by linarith [wt_pos k]))

theorem dyadic_sum (n : ℕ) : ∑ j∈range n,weight (j+1)=1-weight n := by
  induction n with
  | zero => norm_num [weight]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold weight
    rw [pow_succ]
    field_simp;ring

theorem positive_weights (S : Finset ℕ) (good : ∀ k∈S,0<k) : ∑ k∈S,weight k≤1 := by
  let m := S.sup id
  have sub : S⊆(range m).image Nat.succ := by
    intro k hk;have h := good k hk;have le : k≤m := le_sup (f:=id) hk
    exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by omega⟩
  have le := sum_le_sum_of_subset_of_nonneg (f:=weight) sub (fun k _ _ => (wt_pos k).le)
  rw [sum_image (fun _ _ _ _ e => Nat.succ.inj e)] at le
  change _≤∑ j∈range m,weight (j+1) at le
  rw [dyadic_sum] at le
  linarith [wt_pos m]

theorem paid (U : Machine) : budget (requests U) := by
  classical
  intro s
  let S := (range s).filter (Active U)
  let K := S.image kOf
  have e : ∑ i∈range s,cost (requests U i) = ∑ i∈S,weight (nOf i-kOf i) := by
    rw [show S=(range s).filter (Active U) from rfl,Finset.sum_filter]
    apply sum_congr rfl;intro i _;by_cases h : Active U i <;> simp [requests,h,cost]
  rw [e]
  have decom := sum_fiberwise_of_maps_to (t:=K) (fun i hi => mem_image_of_mem kOf hi) (fun i => weight (nOf i-kOf i))
  rw [←decom]
  have line (k) (_hk : k∈K) := one_scale U k (S.filter (fun i => kOf i=k)) (by
    intro i hi;obtain ⟨h,eq⟩ := mem_filter.mp hi;exact ⟨(mem_filter.mp h).2,eq⟩)
  have hi := Finset.sum_le_sum line
  have kp := positive_weights K (by rintro k hk;obtain ⟨i,mem,rfl⟩ := mem_image.mp hk;exact ((mem_filter.mp mem).2).1)
  rw [←Finset.sum_div] at hi
  linarith

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

theorem cross_exists {U : Machine} {n k j} (le : required k j≤(atLength U (n+1)).card) :
    ∃ t,Crossed U n k j t := by
  classical
  have ex : ∃ s,required k j≤countAt U (n+1) s := ⟨bb U (n+1),by rwa [at_record]⟩
  let t := Nat.find ex
  refine ⟨t,Nat.find_spec ex,?_⟩
  by_cases z : t=0
  · exact Or.inl z
  · exact Or.inr (Nat.lt_of_not_ge (Nat.find_min ex (show t-1<t by omega)))

theorem request_at (U : Machine) {n k j t} (kpos : 0<k) (le : k≤n) (cross : Crossed U n k j t) :
    ∃ i, requests U i=some (n-k,fresh U n t) := by
  let i := Encodable.encode ((n,k,j,t) : Task)
  have eq : job i=(n,k,j,t) := by simp [i,job]
  have a : Active U i := by simpa [Active,nOf,kOf,jOf,tOf,eq,kpos,le] using cross
  exact ⟨i,by simp [requests,a,eq,nOf,kOf,tOf]⟩

theorem batch_deadline (U : Machine) : ∃ k,0<k ∧ ∀ n≥k,∀ j t,Crossed U n k j t → t<bb U n := by
  let D := kraftDecoder (requests U) (request_eff U) (paid U)
  obtain ⟨c,ok⟩ := U.optimal D
  refine ⟨c+1,Nat.succ_pos _,?_⟩
  intro n len j t crossed
  obtain ⟨i,h⟩ := request_at U (Nat.succ_pos _) len crossed
  let p := assign (cursor (requests U) i) (n-(c+1))
  have hit : D.enumerate i=some (p,fresh U n t) := by change codeAt _ i=_;simp [codeAt,h,p]
  obtain ⟨r,s,small,e⟩ := ok _ _ _ hit
  change r.1≤(n-(c+1))+c at small
  exact after_fresh (by omega) e

theorem length_count (U : Machine) (n) : (atLength U n).card≤2^n := by
  classical
  unfold atLength
  exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- A single constant, depending only on the fixed optimal prefix machine,
bounds how many programs of the next length can halt after the old record. -/
theorem bounded_late (U : Machine) : ∃ C, ∀ n,late U n≤C := by
  obtain ⟨k,kpos,dead⟩ := batch_deadline U
  refine ⟨batch k,fun n => ?_⟩
  by_cases small : n<k
  · exact (Finset.card_filter_le ..).trans ((length_count U _).trans
      (Nat.pow_le_pow_right (by decide) (show n+1≤2*k+2 by omega)))
  set H := (atLength U (n+1)).card
  set B := batch k
  have pos : 0<B := Nat.pow_pos (by decide)
  have rest := partition U n
  change countAt U (n+1) (bb U n)+late U n=H at rest
  by_contra! bad
  have full : 0<H/B := (Nat.div_pos (by omega) pos)
  let j := H/B-1
  have jf : j+1=H/B := by dsimp [j];omega
  have threshold : required k j=B*(H/B) := by rw [required,jf]
  have enough_ : required k j≤H := by rw [threshold,Nat.mul_comm];exact Nat.div_mul_le_self .. 
  obtain ⟨t,cross⟩ := cross_exists (U:=U) enough_
  have timeBound := (dead n (by omega) j t cross).le
  have h := cross.1.trans (countAt_mono U _ timeBound)
  rw [threshold] at h
  have div := Nat.mod_add_div H B
  have rem := Nat.mod_lt H pos
  change B<late U n at bad
  omega

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

def shortCode (n : ℕ) : Program := (n/2+2,2+(n-2*(n/2)))

theorem short_valid (n) : Valid (shortCode n) := by
  have h : 4≤2^(n/2+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤n/2+2)
  change 2+(n-2*(n/2))<2^(n/2+2);omega

theorem short_inj : Function.Injective shortCode := by
  intro i j e
  obtain ⟨f,s⟩ := Prod.mk.inj e
  change i/2+2=j/2+2 at f
  change 2+(i-2*(i/2))=2+(j-2*(j/2)) at s
  omega

theorem weight_succ (n) : weight (n+1)=weight n/2 := by unfold weight;rw [pow_succ];ring
theorem decreasing : Antitone weight := antitone_nat_of_succ_le fun n => by rw [weight_succ];linarith [wt_pos n]

theorem short_band (n : ℕ) : weight (n/2+1)≤lo (shortCode n) ∧ hi (shortCode n)≤weight (n/2) := by
  have low : (2:ℝ)≤((2+(n-2*(n/2)):ℕ):ℝ) := by exact_mod_cast (show 2≤2+(n-2*(n/2)) by omega)
  have high : ((2+(n-2*(n/2)):ℕ):ℝ)≤3 := by exact_mod_cast (show 2+(n-2*(n/2))≤3 by omega)
  have pos := wt_pos (n/2+2)
  change weight (n/2+1)≤_ * weight (n/2+2) ∧ (_+1)*weight (n/2+2)≤weight (n/2)
  have e := weight_succ (n/2+1)
  have e' := weight_succ (n/2)
  change weight (n/2+2)=_ at e
  dsimp only [shortCode,Prod.snd]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right low pos.le,mul_le_mul_of_nonneg_right high pos.le]

theorem short_apart {n m} (ne : n≠m) : Apart (shortCode n) (shortCode m) := by
  rcases lt_trichotomy (n/2) (m/2) with l|e|g
  · exact Or.inr ((short_band m).2.trans ((decreasing l).trans (short_band n).1))
  · have odd : n-2*(n/2)≠m-2*(m/2) := by omega
    unfold Apart hi lo shortCode
    simp only [e,Nat.cast_add,Nat.cast_ofNat]
    rcases lt_or_gt_of_ne odd with a|b
    · left;apply mul_le_mul_of_nonneg_right _ (wt_pos _).le;exact_mod_cast (show 2+(n-2*(m/2))+1≤2+(m-2*(m/2)) by omega)
    · right;apply mul_le_mul_of_nonneg_right _ (wt_pos _).le;exact_mod_cast (show 2+(m-2*(m/2))+1≤2+(n-2*(m/2)) by omega)
  · exact Or.inl ((short_band n).2.trans ((decreasing g).trans (short_band m).1))

def freshDecoder (U : Machine) : Decoder where
  enumerate i := some (shortCode i,fresh U i i)
  effective := by
    let half := effDiv (Computable.id (α:=ℕ)) (Computable.const 2)
    have code : Computable shortCode := (effAdd half (Computable.const 2)).pair (effAdd (Computable.const 2) (effSub Computable.id (effMul (Computable.const 2) half)))
    exact Primrec.option_some.to_comp.comp (code.pair ((fresh_eff U).comp Computable.id Computable.id))
  valid i p y h := by cases h;exact short_valid i
  single i j p x y a b := by cases a;obtain ⟨eq,he⟩ := Prod.mk.inj (Option.some.inj b);have := short_inj eq;subst j;exact he
  separated i j p r x y a b ne := by cases a;cases b;exact short_apart (fun e => ne (congrArg shortCode e))

theorem eventual_long (U : Machine) : ∃ N,∀ n≥N,n<bb U n := by
  obtain ⟨c,h⟩ := U.optimal (freshDecoder U)
  refine ⟨2*c+4,fun n hn => ?_⟩
  obtain ⟨p,t,le,e⟩ := h n (shortCode n) (fresh U n n) rfl
  change p.1≤n/2+2+c at le
  exact after_fresh (by omega) e

def begins (U : Machine) (p : Program) (t : ℕ) : Bool :=
  (U.sim p t).isSome && (decide (t=0) || !(U.sim p (t-1)).isSome)

theorem first_time_iff (U : Machine) (p : Program) (t : ℕ) :
    begins U p t=true ↔ Halts U p ∧ time U p=t := by
  unfold begins
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,seen_iff]
  constructor
  · rintro ⟨⟨h,le⟩,zero|prev⟩
    · exact ⟨h,by omega⟩
    · by_cases same : time U p=t
      · exact ⟨h,same⟩
      · exact (prev ⟨h,by omega⟩).elim
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h,le_rfl⟩,by by_cases z : time U p=0;exact Or.inl z;exact Or.inr (fun h => by omega)⟩

theorem begins_eff (U : Machine) : Computable₂ (begins U) := by
  have live : Computable (fun x : Program×ℕ => (U.sim x.1 x.2).isSome) := Primrec.option_isSome.to_comp.comp U.effective
  have prev : Computable (fun x : Program×ℕ => (U.sim x.1 (x.2-1)).isSome) := Primrec.option_isSome.to_comp.comp (U.effective.comp Computable.fst (effSub Computable.snd (Computable.const 1)))
  apply (Primrec.and.to_comp.to₂.comp live (Primrec.or.to_comp.to₂.comp (effLe Computable.snd (Computable.const 0)) (Primrec.not.to_comp.comp prev))).of_eq
  intro x;simp [begins]

def reading (i : ℕ) := Denumerable.ofNat (Program×ℕ) i
def clockEvent (U : Machine) (i : ℕ) : Option (Program×ℕ) :=
  if begins U (reading i).1 (reading i).2 then some ((reading i).1,fresh U (reading i).2 (reading i).2) else none

theorem clock_spec {U i p y} (h : clockEvent U i=some (p,y)) : Halts U p ∧ y=fresh U (time U p) (time U p) := by
  by_cases e : begins U (reading i).1 (reading i).2=true
  · simp only [clockEvent,e,ite_true,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨eq,rfl⟩ := h
    obtain ⟨yes,t⟩ := (first_time_iff ..).mp e
    rw [←eq];exact ⟨yes,by rw [t]⟩
  · simp [clockEvent,e] at h

def clockDecoder (U : Machine) : Decoder where
  enumerate := clockEvent U
  effective := by
    let arg := (Primrec.ofNat (Program×ℕ)).to_comp
    let p := Computable.fst.comp arg
    let t := Computable.snd.comp arg
    apply (Computable.cond ((begins_eff U).comp p t) (Primrec.option_some.to_comp.comp (p.pair ((fresh_eff U).comp t t))) (Computable.const none)).of_eq
    intro i;by_cases e : begins U (reading i).1 (reading i).2=true <;> simp [clockEvent,reading] at e ⊢ <;> simp [e]
  valid i p y e := by obtain ⟨s,v,he⟩ := (clock_spec e).1;exact U.valid _ _ _ he
  single i j p x y e f := (clock_spec e).2.trans (clock_spec f).2.symm
  separated i j p r x y e f ne := by
    obtain ⟨s,v,ha⟩ := (clock_spec e).1
    obtain ⟨t,w,hb⟩ := (clock_spec f).1
    exact U.separated _ _ _ _ _ _ ha hb ne

theorem record_witness_not_short (U : Machine) : ∃ c,∀ n, n≤bb U n → ∀ p,Halts U p →
    time U p=bb U n → n<p.1+c := by
  obtain ⟨c,h⟩ := U.optimal (clockDecoder U)
  refine ⟨c,fun n hn p halts timeeq => ?_⟩
  let t := bb U n
  let i := Encodable.encode (p,t)
  have starts := (first_time_iff U p t).mpr ⟨halts,timeeq⟩
  have emit : (clockDecoder U).enumerate i=some (p,fresh U t t) := by change clockEvent U i=_;simp only [clockEvent,reading,i,Denumerable.ofNat_encode,starts,ite_true]
  obtain ⟨r,s,rl,done⟩ := h _ _ _ emit
  by_contra! small
  have in_time := record_bound (n:=n) (show Halts U r from ⟨_,_,done⟩) (rl.trans small)
  obtain ⟨y,hy⟩ := time_exists (show Halts U r from ⟨_,_,done⟩)
  have eq : y=fresh U t t := Option.some.inj ((U.stable _ _ _ _ (le_max_left (time U r) s) hy).symm.trans
    (U.stable _ _ _ _ (le_max_right (time U r) s) done))
  exact missing U t t r ((rl.trans small).trans hn) (eq ▸ U.stable _ _ _ _ in_time hy)

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

def starts (U : Machine) (l t : ℕ) := ∑ i∈range (2^l), if begins U (l,i) t then 1 else 0

theorem starts_eff (U : Machine) : Computable₂ (starts U) := by
  let pair := @Computable.fst (ℕ×ℕ) ℕ _ _
  let p := (Computable.fst.comp pair).pair Computable.snd
  let t := Computable.snd.comp pair
  have test : Computable (fun x : (ℕ×ℕ)×ℕ => if begins U (x.1.1,x.2) x.1.2 then 1 else 0) := by
    apply (Computable.cond ((begins_eff U).comp p t) (Computable.const 1) (Computable.const 0)).of_eq
    intro x;cases begins U (x.1.1,x.2) x.1.2 <;> rfl
  exact bounded_sum_eff (effTwoPow.comp Computable.fst) test.to₂

theorem starts_pos {U : Machine} {l t} : 0<starts U l t ↔ ∃ p : Program,p.1=l ∧ Halts U p ∧ time U p=t := by
  classical
  constructor
  · intro yes
    by_contra no
    have e : starts U l t=0 := Finset.sum_eq_zero (fun i _ => by
      have n : begins U (l,i) t≠true := fun h => no ⟨_,rfl,(first_time_iff ..).mp h⟩
      simp [n])
    omega
  · rintro ⟨⟨m,i⟩,rfl,halt,eq⟩
    obtain ⟨s,y,hy⟩ := halt
    have hi : i∈range (2^m) := mem_range.mpr (U.valid _ _ _ hy)
    have le := Finset.single_le_sum (f:=fun i => if begins U (m,i) t then 1 else 0) (fun _ _ => Nat.zero_le _) hi
    have e := (first_time_iff U (m,i) t).mpr ⟨⟨_,_,hy⟩,eq⟩
    simp only [e,ite_true] at le
    exact le

def RankTest (U : Machine) (t l : ℕ) := l=t+1 ∨ (l≤t ∧ 0<starts U l t)
instance (U : Machine) (t l : ℕ) : Decidable (RankTest U t l) := by unfold RankTest;infer_instance
theorem rank_total (U : Machine) (t) : ∃ l,RankTest U t l := ⟨t+1,Or.inl rfl⟩
def rank (U : Machine) (t : ℕ) := Nat.find (rank_total U t)

theorem rank_eff (U : Machine) : Computable (rank U) := by
  apply Computable.find
  let t := @Computable.fst ℕ ℕ _ _
  let l := @Computable.snd ℕ ℕ _ _
  let eq := Primrec.eq.decide.to_comp.to₂.comp l (Computable.succ.comp t)
  have ok := Primrec.or.to_comp.to₂.comp eq
    (Primrec.and.to_comp.to₂.comp (effLe l t) (effLt (Computable.const 0) ((starts_eff U).comp l t)))
  refine ⟨inferInstance,ok.of_eq (fun x => ?_)⟩
  apply Bool.eq_iff_iff.mpr;simp [RankTest]

theorem acheives_record {U : Machine} {n} (pos : 0<bb U n) :
    ∃ p,p.1≤n ∧ Halts U p ∧ time U p=bb U n := by
  classical
  let F := (range (n+1)).biUnion (atLength U)
  have ne : F.Nonempty := by
    by_contra! e
    have eq : F=∅ := e
    change 0<F.sup (time U) at pos;rw [eq] at pos;simp at pos
  obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup F ne (time U)
  obtain ⟨l,lt,mem⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨len,halt⟩ := in_atLength.mp mem
  exact ⟨p,by rw [len];exact Nat.le_of_lt_succ (mem_range.mp lt),halt,e.symm⟩

theorem near_rank (U : Machine) : ∃ N c,∀ n≥N,rank U (bb U n)≤n ∧ n≤rank U (bb U n)+c := by
  obtain ⟨N,long⟩ := eventual_long U
  obtain ⟨c,shortest⟩ := record_witness_not_short U
  refine ⟨N,c,fun n hn => ?_⟩
  let t := bb U n
  have gt := long n hn
  obtain ⟨p,le,halt,time⟩ := acheives_record (Nat.zero_lt_of_lt gt)
  have bound : rank U t≤p.1 := Nat.find_min' (rank_total U t) (Or.inr ⟨le.trans gt.le,starts_pos.mpr ⟨_,rfl,halt,time⟩⟩)
  have upper := bound.trans le
  refine ⟨upper,?_⟩
  have r := Nat.find_spec (rank_total U t)
  change RankTest U t (rank U t) at r
  rcases r with no|⟨_,nonempty⟩
  · change n<t at gt;omega
  · obtain ⟨x,len,h,ends⟩ := starts_pos.mp nonempty
    have lower := shortest n gt.le x h ends
    rw [len] at lower;exact lower.le

end PrefixAdvice

end

section

namespace PrefixAdvice
open Finset

theorem record_mono (U : Machine) : Monotone (bb U) := by
  intro a b le;apply Finset.sup_mono
  intro p hp;obtain ⟨l,lt,mem⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr (by have := Finset.mem_range.mp lt;omega),mem⟩

theorem finished {U : Machine} {n t} (old : bb U n≤t) (all : (atLength U (n+1)).card ≤ countAt U (n+1) t) :
    bb U (n+1)≤t := by
  classical
  rw [finite_seen] at all
  have same := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) all
  apply Finset.sup_le
  intro p hp
  obtain ⟨l,lt,mem⟩ := Finset.mem_biUnion.mp hp
  have hl := Finset.mem_range.mp lt
  obtain ⟨eq,halt⟩ := in_atLength.mp mem
  by_cases last : l=n+1
  · rw [last,←same] at mem;exact (mem_filter.mp mem).2
  · exact (record_bound halt (by omega : p.1≤n)).trans old

abbrev Params := ℕ×ℕ×ℕ

/-- Run until all the advised additional programs have halted. An
inconsistent advice value is allowed to make the search diverge. -/
def advance (U : Machine) (v : Params) : Part ℕ :=
  let t := v.1
  let n := v.2.1
  let extra := v.2.2
  (Nat.rfind (fun s => Part.some (decide (countAt U (n+1) t+extra≤countAt U (n+1) (t+s))))).map (t+·)

theorem advance_partrec (U : Machine) : Partrec (advance U) := by
  let args := @Computable.fst Params ℕ _ _
  let t := Computable.fst.comp args
  let n := Computable.succ.comp (Computable.fst.comp (Computable.snd.comp args))
  let extra := Computable.snd.comp (Computable.snd.comp args)
  have test := effLe (effAdd ((countAt_eff U).comp n t) extra) ((countAt_eff U).comp n (effAdd t Computable.snd))
  let timing := Partrec.rfind test.partrec.to₂
  exact timing.map (effAdd t Computable.snd).to₂

theorem advance_correct (U : Machine) (n) : bb U (n+1)∈advance U (bb U n,n,late U n) := by
  classical
  let t := bb U n
  let u := bb U (n+1)
  have le : t≤u := record_mono U (Nat.le_succ n)
  have end_ : t+(u-t)=u := by omega
  apply (Part.mem_map_iff _).mpr
  refine ⟨u-t,?_,end_⟩
  apply Nat.mem_rfind.mpr
  simp only [Part.mem_some_iff]
  constructor
  · apply Eq.symm;apply decide_eq_true
    change countAt U (n+1) t+late U n≤countAt U (n+1) (t+(u-t))
    rw [end_,at_record];exact (partition U n).le
  · intro s less
    apply Eq.symm;apply decide_eq_false
    intro enough
    change countAt U (n+1) (bb U n)+late U n≤countAt U (n+1) (t+s) at enough
    rw [partition] at enough
    have hi : u≤t+s := finished (by change t≤_;omega) enough
    omega

def decodeLength (U : Machine) (t a : ℕ) : ℕ :=
  if a.unpair.1=0 then a.unpair.2.unpair.1 else rank U t + a.unpair.2.unpair.1

def driver (U : Machine) (t a : ℕ) := advance U (t,decodeLength U t a,a.unpair.2.unpair.2)

theorem driver_eff (U : Machine) : Partrec₂ (driver U) := by
  let t := @Computable.fst ℕ ℕ _ _
  let a := @Computable.snd ℕ ℕ _ _
  let pair := Primrec.unpair.to_comp.comp a
  let mode := Computable.fst.comp pair
  let pair' := Primrec.unpair.to_comp.comp (Computable.snd.comp pair)
  let offset := Computable.fst.comp pair'
  let count := Computable.snd.comp pair'
  have pick : Computable (fun x : ℕ×ℕ => decodeLength U x.1 x.2) := by
    apply (Computable.cond (effLe mode (Computable.const 0)) offset (effAdd ((rank_eff U).comp t) offset)).of_eq
    intro x;simp [decodeLength]
  exact (advance_partrec U).comp (t.pair (pick.pair count))

/-- The bit-based one-step Busy Beaver advice bound without the length as a
decoder input. The same partial computable conditional decoder serves every
n, and the bounded integer advice is a fixed-width binary string. -/
theorem constant_advice (U : Machine) : ∃ (b : ℕ) (D : ℕ→ℕ→Part ℕ),Partrec₂ D ∧
    ∀ n,∃ a<2^b,bb U (n+1)∈D (bb U n) a := by
  classical
  obtain ⟨N,c,near⟩ := near_rank U
  obtain ⟨C,limit⟩ := bounded_late U
  let values := ((range 2)×ˢ((range (max N c+1))×ˢ(range (C+1)))).image (fun p => Nat.pair p.1 (Nat.pair p.2.1 p.2.2))
  let b := values.sup id+1
  have fine {m h e : ℕ} (hm : m<2) (hh : h≤max N c) (he : e≤C) :
      Nat.pair m (Nat.pair h e)<2^b := by
    have member : Nat.pair m (Nat.pair h e)∈values := Finset.mem_image.mpr
      ⟨(m,h,e),by simp [hm,show h<max N c+1 by omega,show e<C+1 by omega],rfl⟩
    have bound := Finset.le_sup (f:=id) member
    exact (Nat.lt_succ_of_le bound).trans b.lt_two_pow_self
  refine ⟨b,driver U,driver_eff U,fun n => ?_⟩
  by_cases little : n<N
  · exact ⟨_,fine (m:=0) (by decide) (little.le.trans (le_max_left ..)) (limit n),
      by simpa [driver,decodeLength] using advance_correct U n⟩
  · obtain ⟨under,over⟩ := near n (by omega)
    let gap := n-rank U (bb U n)
    have low : gap≤max N c := (show gap≤c by dsimp [gap];omega).trans (le_max_right ..)
    have recover : rank U (bb U n)+gap=n := by dsimp [gap];omega
    exact ⟨_,fine (m:=1) (by decide) low (limit n),by simpa [driver,decodeLength,recover] using advance_correct U n⟩

end PrefixAdvice

end
