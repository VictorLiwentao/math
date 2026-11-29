module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finite.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

section

namespace BeaverTables
open Finset

/-- Drawing a symbol x and a replacement y uniformly, keep x if it belongs
to A, otherwise replace it with y. The output symbol is uniform on A. -/
def excludeSwap {X : Type} (A : X→Prop) [DecidablePred A] : X × Subtype A ≃ Subtype A × X where
  toFun p := if h : A p.1 then (⟨p.1,h⟩,p.2.val) else (p.2,p.1)
  invFun p := if h : A p.2 then (p.1.val,⟨p.2,h⟩) else (p.2,p.1)
  left_inv := by rintro ⟨x,y⟩;by_cases a : A x <;> simp [a,y.property]
  right_inv := by rintro ⟨y,x⟩;by_cases a : A x <;> simp [a,y.property]

def Hits {I X D : Type} (label : X→Option D) (B : Finset D) (f : I→X) :=
  ∀ d∈B,∃ i,label (f i)=some d

noncomputable def countHits {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq D] (label : X→Option D) (B : Finset D) : ℕ := by
  classical exact Fintype.card {f : I→X // Hits label B f}

theorem avoid_coupling {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq D]
    (label : X→Option D) (B : Finset D) (d : D) (hd : d∉B) :
    countHits (I:=I) label B * Fintype.card (I→{x : X // label x≠some d}) ≤
    countHits (I:=I) (fun x : {x : X // label x≠some d} => label x.val) B * Fintype.card (I→X) := by
  classical
  let C := {x : X // label x≠some d}
  let e := excludeSwap (fun x => label x≠some d)
  let fix_ (f : I→X) (g : I→C) := fun i => e (f i,g i)
  have fixed {f : I→X} (hf : Hits label B f) (g : I→C) :
      Hits (fun x : C => label x.val) B (fun i => (fix_ f g i).1) := by
    intro b hb;obtain ⟨i,eq⟩ := hf b hb
    have ok : label (f i)≠some d := by rw [eq];intro he;exact hd (Option.some.inj he ▸ hb)
    exact ⟨i,by simp [fix_,e,excludeSwap,eq,show b≠d from fun e => hd (e ▸ hb)]⟩
  let pack : {f : I→X // Hits label B f} × (I→C) →
      {f : I→C // Hits (fun x : C => label x.val) B f} × (I→X) :=
    fun (f,g) => (⟨fun i => (fix_ f.val g i).1,fixed f.property g⟩,fun i => (fix_ f.val g i).2)
  have inj : Function.Injective pack := by
    rintro ⟨⟨f,hf⟩,g⟩ ⟨⟨f',hf'⟩,g'⟩ eq
    have left := congrArg (fun p => Subtype.val (Prod.fst p)) eq
    have right := congrArg Prod.snd eq
    have each (i : I) : (f i,g i)=(f' i,g' i) := by
      apply e.injective; exact Prod.ext (congrFun left i) (congrFun right i)
    exact Prod.ext (Subtype.ext (funext (fun i => congrArg Prod.fst (each i)))) (funext (fun i => congrArg Prod.snd (each i)))
  simpa [countHits,C] using Fintype.card_le_of_injective pack inj

theorem split_hits {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq D] (label : X→Option D)
    (B : Finset D) (d : D) :
    countHits (I:=I) label (insert d B) +
      countHits (I:=I) (fun x : {x : X // label x≠some d} => label x.val) B =
    countHits (I:=I) label B := by
  classical
  let C := {x : X // label x≠some d}
  let yes := {f : I→X // Hits label (insert d B) f}
  let no := {f : I→C // Hits (fun x : C => label x.val) B f}
  let e : yes ⊕ no ≃ {f : I→X // Hits label B f} := {
    toFun := fun s => match s with
      | .inl f => ⟨f.val,fun b hb => f.property b (Finset.mem_insert_of_mem hb)⟩
      | .inr f => ⟨fun i => (f.val i).val,f.property⟩
    invFun := fun f => if h : ∃ i,label (f.val i)=some d then
        .inl ⟨f.val,by intro b hb;rcases Finset.mem_insert.mp hb with rfl|s;exact h;exact f.property _ s⟩
      else .inr ⟨fun i => ⟨f.val i,fun eq => h ⟨i,eq⟩⟩,f.property⟩
    left_inv := by
      rintro (f|f)
      · simp [f.property d (Finset.mem_insert_self ..)];rfl
      · have h : ¬ ∃ i,label (f.val i).val=some d := by rintro ⟨i,hi⟩;exact (f.val i).property hi
        simp [h]
    right_inv := by intro f;by_cases h : ∃ i,label (f.val i)=some d <;> simp [h] }
  simpa [yes,no,C,countHits] using Fintype.card_congr e

/-- Uniform upper bound for seeing every distinguished label. The only
hypothesis is a lower bound on the fraction of words avoiding each label. -/
theorem coupon_bound {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq D] [Nonempty X]
    (label : X→Option D) (p : ℝ) (hp : 0≤p)
    (absent : ∀ d : D,(1-p)*(Fintype.card (I→X) : ℝ) ≤
        (Fintype.card (I→{x : X // label x≠some d}) : ℝ)) (B : Finset D) :
    (countHits (I:=I) label B : ℝ) ≤ p^B.card * Fintype.card (I→X) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [countHits,Hits]
  | insert d B hd ih =>
    have h := avoid_coupling (I:=I) label B d hd
    have spl := split_hits (I:=I) label B d
    set M := (Fintype.card (I→X) : ℝ)
    set a := (countHits (I:=I) label B : ℝ)
    set b := (countHits (I:=I) label (insert d B) : ℝ)
    set c := (countHits (I:=I) (fun x : {x : X // label x≠some d} => label x.val) B : ℝ)
    have pos : 0<M := by dsimp [M];exact_mod_cast Fintype.card_pos
    have e : b+c=a := by dsimp [a,b,c];exact_mod_cast spl
    have prod : a * (Fintype.card (I→{x : X // label x≠some d}):ℝ) ≤ c*M := by dsimp [a,c,M];exact_mod_cast h
    have base := mul_le_mul_of_nonneg_left (absent d) (show 0≤a by positivity)
    change a*((1-p)*M)≤_ at base
    have em : b*M+c*M=a*M := by rw [←add_mul,e]
    have step : b ≤ p*a := by apply (le_of_mul_le_mul_right _ pos);nlinarith only [em,prod,base]
    rw [Finset.card_insert_of_notMem hd,pow_succ]
    exact step.trans (by simpa [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left ih hp)

end BeaverTables

end

section

namespace BeaverTables

abbrev States (n : ℕ) := Option (Fin n)
abbrev Move (Q : Type) := Option (Q × Bool × Bool)
abbrev Table (Q : Type) := Q → Bool → Move Q
abbrev Tape := ℤ → Bool
abbrev Config (Q : Type) := Q × ℤ × Tape

def mapMove {Q R} (f : Q→R) (o : Move Q) : Move R := o.map fun (q,w,d) => (f q,w,d)

def advance {Q} (M : Table Q) (cfg : Config Q) : Option (Config Q) :=
  let (q,i,t) := cfg
  (M q (t i)).map fun (r,w,d) => (r,if d then i+1 else i-1,Function.update t i w)

def run {Q} (M : Table Q) (q : Q) (x : Tape) : ℕ→ Option (Config Q)
  | 0 => some (q,0,x)
  | t+1 => (run M q x t).bind (advance M)

/-- Number of executed transitions, including the final halting transition,
with zero recording nontermination. The positive finite times are unchanged. -/
noncomputable def runtime {Q} (M : Table Q) (q : Q) (x : Tape) : ℕ := by
  classical exact if h : ∃ t,run M q x t=none then Nat.find h else 0

abbrev Profile := Tape → ℕ

def mapConfig {Q R} (f : Q→R) (x : Config Q) : Config R := (f x.1,x.2)

def Sim {Q R} (f : Q→R) (A : Table Q) (B : Table R) := ∀ q b,mapMove f (A q b)=B (f q) b

theorem step_sim {Q R} {f : Q→R} {A : Table Q} {B : Table R} (m : Sim f A B) (c : Config Q) :
    (advance A c).map (mapConfig f)=advance B (mapConfig f c) := by
  obtain ⟨q,i,t⟩ := c
  simp only [advance,mapConfig,←m q (t i)]
  cases h : A q (t i) with | none => rfl | some v => cases v;rfl

theorem run_sim {Q R} {f : Q→R} {A : Table Q} {B : Table R} (m : Sim f A B) (q : Q) (x : Tape) (n : ℕ) :
    (run A q x n).map (mapConfig f)=run B (f q) x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,←ih]
    cases run A q x n with
    | none => rfl
    | some c => exact step_sim m c

theorem runtime_sim {Q R} {f : Q→R} {A : Table Q} {B : Table R} (m : Sim f A B) (q : Q) :
    runtime A q=runtime B (f q) := by
  classical
  funext x
  have same (n) : run A q x n=none ↔ run B (f q) x n=none := by rw [←run_sim m];simp
  by_cases a : ∃ n,run A q x n=none
  · have b := (exists_congr same).mp a
    simp only [runtime,dif_pos a,dif_pos b]
    exact Nat.find_congr' (fun {n} => same n)
  · simp [runtime,a,show ¬∃ n,run B (f q) x n=none from fun h => a ((exists_congr same).mpr h)]

def relabel {Q R} (e : Q ≃ R) (M : Table Q) : Table R := fun q b => mapMove e (M (e.symm q) b)

theorem relabel_sim {Q R} (e : Q ≃ R) (M : Table Q) : Sim e M (relabel e M) := by intro q b;simp [relabel]

theorem relabel_identity {Q} (M : Table Q) : relabel (Equiv.refl Q) M=M := by
  funext q b;cases h : M q b with | none => simp [relabel,mapMove,h] | some v => obtain ⟨r,w,d⟩ := v;simp [relabel,mapMove,h]

theorem relabel_twice {Q R S} (e : Q ≃ R) (f : R ≃ S) (M : Table Q) :
    relabel f (relabel e M) = relabel (e.trans f) M := by
  funext q b
  unfold relabel
  have eq : (e.trans f).symm q=e.symm (f.symm q) := rfl
  rw [eq]
  cases M (e.symm (f.symm q)) b with | none => rfl | some x => cases x;rfl

def Arrow {Q} (M : Table Q) (q r : Q) := ∃ b w d, M q b=some (r,w,d)
def localReach {Q} (M : Table Q) (q : Q) := {r | Relation.ReflTransGen (Arrow M) q r}
def Accessible {Q} (M : Table Q) (q : Q) := ∀ r,r∈localReach M q

theorem reach_self {Q} (M : Table Q) (q : Q) : q∈localReach M q := Relation.ReflTransGen.refl

theorem reach_target {Q} {M : Table Q} {q a : Q} (ha : a∈localReach M q) {v : Q×Bool×Bool} {b : Bool}
    (he : M a b=some v) : v.1∈localReach M q := ha.tail ⟨b,v.2.1,v.2.2,he⟩

def trim {Q} (M : Table Q) (q : Q) : Table (localReach M q) := fun a b =>
  (M a.val b).attach.map (fun v => (⟨v.val.1,reach_target a.property v.property⟩,v.val.2))

theorem trim_sim {Q} (M : Table Q) (q : Q) : Sim Subtype.val (trim M q) M := by
  intro a b;unfold trim mapMove;rw [Option.map_map];exact Option.attach_map_subtype_val _

theorem trim_access {Q} (M : Table Q) (q : Q) : Accessible (trim M q) ⟨q,reach_self ..⟩ := by
  rintro ⟨r,h⟩
  induction h with
  | refl => exact reach_self ..
  | tail hx e ih =>
    rcases e with ⟨b,w,d,eq⟩
    exact ih.tail ⟨b,w,d,by simp [trim,eq]⟩

theorem sim_reach {Q R} {f : Q→R} {M : Table Q} {N : Table R} (sim : Sim f M N) {q r}
    (h : r ∈ localReach M q) : f r ∈ localReach N (f q) := by
  induction h with
  | refl => exact reach_self ..
  | tail hx edge ih =>
    rcases edge with ⟨b,w,d,eq⟩
    exact ih.tail ⟨b,w,d,by rw [←sim,eq];rfl⟩

theorem relabel_access {Q R} (e : Q ≃ R) {M : Table Q} {q : Q} (a : Accessible M q) :
    Accessible (relabel e M) (e q) := by
  intro r;obtain ⟨x,rfl⟩ := e.surjective r;exact sim_reach (relabel_sim e _) (a x)

/-- Rooted deterministic edge-labelled accessible graphs have trivial
automorphism group, since each prescribed path has just one destination. -/
theorem rigid {Q} (M : Table Q) (q : Q) {f : Q→Q} (sim : Sim f M M) (root : f q=q)
    (h : Accessible M q) : ∀ r,f r=r := by
  intro r
  induction h r with
  | refl => exact root
  | tail hx edge ih =>
    rcases edge with ⟨b,w,d,eq⟩
    rename_i start dest
    have he := sim start b
    rw [ih,eq] at he
    exact congrArg Prod.fst (Option.some.inj he)

end BeaverTables

end

section

namespace BeaverTables

def label {n} : Move (States n) → Option (Fin n)
  | none => none
  | some (q,_,_) => q

abbrev Slots (n : ℕ) := States n × Bool
def base (n : ℕ) := 4*(n+1)+1
def words (n : ℕ) := (base n)^(2*(n+1))

theorem slot_count (n : ℕ) : Fintype.card (Move (States n))=base n := by
  simp [base,Move,States,Fintype.card_option];ring

theorem input_count (n : ℕ) : Fintype.card (Slots n)=2*(n+1) := by simp [Slots,States,Fintype.card_option];ring

theorem words_count (n : ℕ) : Fintype.card (Slots n→Move (States n))=words n := by rw [Fintype.card_fun,slot_count,input_count];rfl

theorem table_count (n : ℕ) : Fintype.card (Table (States n))=words n := by
  simp only [Table,Fintype.card_fun,Fintype.card_bool,slot_count,←pow_mul]
  simp [words,States,Fintype.card_option]

def fiber (n) (d : Fin n) : {x : Move (States n) // label x=some d} ≃ Bool×Bool where
  toFun x := x.val.elim (false,false) Prod.snd
  invFun p := ⟨some (some d,p),rfl⟩
  left_inv := by
    rintro ⟨(_|⟨q,w,b⟩),h⟩
    · cases h
    · change q=some d at h;subst q;rfl
  right_inv := by intro p;rfl

theorem fewer (n) (d : Fin n) : Fintype.card {x : Move (States n) // label x≠some d}=base n-4 := by
  rw [Fintype.card_subtype_compl (fun x : Move (States n) => label x=some d),slot_count,Fintype.card_congr (fiber n d)];simp

noncomputable def seenWords (n : ℕ) := countHits (I:=Slots n) (label (n:=n)) Finset.univ
noncomputable def q : ℝ := 63/64

theorem qpos : 0<q := by norm_num [q]
theorem qlt : q<1 := by norm_num [q]

theorem unseen_fraction (n : ℕ) (large : 2≤n) (d : Fin n) :
    (1-q)*(Fintype.card (Slots n→Move (States n)) : ℝ) ≤
    (Fintype.card (Slots n→{x : Move (States n) // label x≠some d}) : ℝ) := by
  rw [words_count,Fintype.card_fun,input_count,fewer]
  have hbase : 4≤base n := by unfold base;omega
  let x : ℝ := (base n-4 : ℕ)/(base n : ℝ)
  have pos : 0<(base n : ℝ) := by exact_mod_cast (by omega : 0<base n)
  have xn : 0≤x := by dsimp [x];positivity
  have xle : x≤1 := by dsimp [x];apply (div_le_iff₀ pos).mpr;rw [one_mul];exact_mod_cast Nat.sub_le .. 
  let m := (n+1)/2
  have bm : 2*m≤n+1 := by dsimp [m];omega
  have ticks : 2*(n+1)≤6*m := by dsimp [m];omega
  have step := one_add_mul_sub_le_pow (a:=x) (by linarith) m
  have xx : x * (base n : ℝ) = (base n : ℝ)-4 := by
    rw [show x=(_ : ℝ)/(base n : ℝ) from rfl,div_mul_cancel₀ _ pos.ne',Nat.cast_sub hbase];norm_num
  have mult : (m:ℝ)*4 ≤ (base n : ℝ)/2 := by
    have h : m*8≤4*(n+1)+1 := by omega
    have hc : (m:ℝ)*8≤(base n:ℝ) := by exact_mod_cast h
    linarith
  have half : (1/2 : ℝ)≤x^m := by
    apply (le_of_mul_le_mul_right _ pos)
    have aux := mul_le_mul_of_nonneg_right step pos.le
    nlinarith [congrArg ((m:ℝ)*·) xx]
  have small : (1-q)≤x^(2*(n+1)) := by
    have six := pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) half 6
    rw [←pow_mul,mul_comm m 6] at six
    refine (show 1-q≤(1/2:ℝ)^6 by norm_num [q]).trans (six.trans ?_)
    exact pow_le_pow_of_le_one xn xle ticks
  have scaled := mul_le_mul_of_nonneg_right small (pow_nonneg pos.le (2*(n+1)))
  rw [←mul_pow,xx] at scaled
  unfold words
  push_cast [Nat.cast_sub hbase]
  exact scaled

theorem all_seen_bound (n) : (seenWords n : ℝ) ≤ 4*q^n*(words n : ℝ) := by
  classical
  by_cases large : 2≤n
  · have le := coupon_bound (I:=Slots n) (@label n) q qpos.le (unseen_fraction n large) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin,words_count] at le
    exact le.trans (by have h := mul_nonneg (pow_nonneg qpos.le n) (show 0≤(words n:ℝ) by positivity);nlinarith only [h])
  · have raw := Fintype.card_le_of_injective (fun f : {f : Slots n→Move (States n) // Hits label Finset.univ f} => f.val) Subtype.val_injective
    have le : seenWords n≤words n := by rw [words_count] at raw;exact raw
    have realLe : (seenWords n:ℝ)≤words n := by exact_mod_cast le
    exact realLe.trans (by interval_cases n <;> norm_num [q,words,base])

end BeaverTables

end

section

namespace BeaverTables

noncomputable def behaviors (n : ℕ) : Set Profile :=
  Set.range fun M : Table (States n) => runtime M none

noncomputable def reached (n : ℕ) : Set Profile :=
  Set.range fun M : {M : Table (States n) // Accessible M none} => runtime M.val none

theorem behaviors_finite (n) : (behaviors n).Finite := Set.finite_range _
theorem reached_finite (n) : (reached n).Finite := Set.finite_range _

theorem trim_behaviors {n} (v : Profile) (hv : v∈behaviors n) : ∃ k≤n,v∈reached k := by
  classical
  obtain ⟨M,rfl⟩ := hv
  let Q := localReach M none
  let root : Q := ⟨none,reach_self M none⟩
  letI : Fintype Q := Fintype.ofFinite _
  letI : Nonempty Q := ⟨root⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Q)).ne'
  have le : k≤n := by
    have h := Fintype.card_le_of_injective (fun a : Q => a.val) Subtype.val_injective
    simpa [hk,States,Fintype.card_option] using h
  let e0 : Q ≃ States k := Fintype.equivOfCardEq (by simpa [States,Fintype.card_option] using hk)
  let e := e0.trans (Equiv.swap (e0 root) (none : States k))
  have er : e root=none := by simp [e]
  have h := relabel_access e (trim_access M none)
  change Accessible _ (e root) at h
  rw [er] at h
  refine ⟨k,le,⟨_,h⟩,?_⟩
  have lhs := runtime_sim (relabel_sim e (trim M none)) root
  rw [er] at lhs
  exact lhs.symm.trans (runtime_sim (trim_sim M none) root)

theorem accessible_hits {n} {M : Table (States n)} (a : Accessible M none) :
    Hits label Finset.univ (fun p : Slots n => M p.1 p.2) := by
  intro d _
  have h := a (some d)
  cases h with
  | @tail start _ _ e =>
    obtain ⟨b,w,dir,eq⟩ := e
    exact ⟨(start,b),by change label (M start b)=_;rw [eq];rfl⟩

theorem same_maps {Q R} {M : Table Q} {N : Table R} {q : Q} (a : Accessible M q)
    {f g : Q→R} (hf : Sim f M N) (hg : Sim g M N) (hr : f q=g q) :
    ∀ x,f x=g x := by
  intro x
  induction a x with
  | refl => exact hr
  | @tail y z h edge ih =>
    rcases edge with ⟨b,w,d,eq⟩
    have left := hf y b
    have right := hg y b
    rw [eq,ih,←right,eq] at left
    exact congrArg Prod.fst (Option.some.inj left)

def rooted {n} (p : Equiv.Perm (Fin n)) : Equiv.Perm (States n) := p.optionCongr

theorem free_rename {n} {M : Table (States n)} (a : Accessible M none) {p p' : Equiv.Perm (Fin n)}
    (e : relabel (rooted p) M=relabel (rooted p') M) : p=p' := by
  have m := relabel_sim (rooted p) M
  rw [e] at m
  have eq := same_maps a m (relabel_sim (rooted p') M) (show rooted p none=rooted p' none from rfl)
  apply Equiv.ext;intro i;exact Option.some.inj (eq (some i))

theorem prof_rename {n} (p : Equiv.Perm (Fin n)) (M : Table (States n)) :
    runtime (relabel (rooted p) M) none=runtime M none := (runtime_sim (relabel_sim (rooted p) M) none).symm

theorem reached_bound (n : ℕ) : (reached n).ncard * n.factorial ≤ seenWords n := by
  classical
  letI := (reached_finite n).fintype
  let rep (v : reached n) := v.property.choose
  have rep_spec (v : reached n) : runtime (rep v).val none=v.val := v.property.choose_spec
  let rename (v : reached n) (p : Equiv.Perm (Fin n)) := relabel (rooted p) (rep v).val
  have acc (v : reached n) (p) : Accessible (rename v p) none := relabel_access (rooted p) (rep v).property
  let code (vp : reached n × Equiv.Perm (Fin n)) : {f : Slots n→Move (States n) // Hits label Finset.univ f} :=
    ⟨fun qb => rename vp.1 vp.2 qb.1 qb.2,accessible_hits (acc vp.1 vp.2)⟩
  have inj : Function.Injective code := by
    rintro ⟨v,p⟩ ⟨v',p'⟩ he
    have he' := congrArg Subtype.val he
    have mat : rename v p=rename v' p' := by funext q b;exact congrFun he' (q,b)
    have eq : v=v' := by
      apply Subtype.ext
      calc v.val = runtime (rename v p) none := (prof_rename p _ |>.trans (rep_spec v)).symm
           _ = runtime (rename v' p') none := by rw [mat]
           _ = v'.val := (prof_rename p' _).trans (rep_spec v')
    subst v'
    exact Prod.ext rfl (free_rename (rep v).property mat)
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at le
  simpa [seenWords,countHits] using le

end BeaverTables

end

section

namespace BeaverTables

def mirrorMove {Q} (s : Bool) (m : Move Q) : Move Q := m.map fun (q,w,b) => (q,w,b.xor s)

def mirror {Q} (s : Bool) (M : Table Q) : Table Q := fun q b => mirrorMove s (M q b)

def transform {n} (p : Equiv.Perm (Fin n)) (s : Bool) (M : Table (States n)) :=
  mirror s (relabel (rooted p) M)

theorem mirror_false {Q} (M : Table Q) : mirror false M=M := by
  funext q b;unfold mirror mirrorMove;cases M q b with | none => rfl | some v => obtain ⟨q,w,d⟩ := v;cases d <;> rfl

theorem mirror_join {Q} (s t : Bool) (M : Table Q) : mirror t (mirror s M)=mirror (s.xor t) M := by
  funext q b;unfold mirror mirrorMove;cases M q b with | none => rfl | some v => obtain ⟨q,w,d⟩ := v;cases s <;> cases t <;> cases d <;> rfl

theorem mirror_relabel {Q R} (e : Q≃R) (s : Bool) (M : Table Q) : relabel e (mirror s M)=mirror s (relabel e M) := by
  funext q b;simp only [relabel,mirror,mapMove,mirrorMove];cases M (e.symm q) b with | none => rfl | some v => cases v;rfl

theorem rooted_id (n) : rooted (Equiv.refl (Fin n))=Equiv.refl (States n) := by ext q;cases q <;> rfl

theorem rooted_trans {n} (p r : Equiv.Perm (Fin n)) : (rooted p).trans (rooted r)=rooted (p.trans r) := by
  ext q;cases q <;> rfl

theorem transform_id {n} (M : Table (States n)) : transform (Equiv.refl _) false M=M := by
  rw [transform,mirror_false,rooted_id,relabel_identity]

theorem transform_trans {n} (p r : Equiv.Perm (Fin n)) (s t : Bool) (M : Table (States n)) :
    transform r t (transform p s M)=transform (p.trans r) (s.xor t) M := by
  simp only [transform,mirror_relabel,mirror_join,relabel_twice,rooted_trans]

theorem reverse_transform {n} (p : Equiv.Perm (Fin n)) (s : Bool) (M : Table (States n)) :
    transform p.symm s (transform p s M)=M := by rw [transform_trans,Equiv.self_trans_symm];cases s <;> exact transform_id M

def orbit {n} (M : Table (States n)) := Set.range fun (a : Equiv.Perm (Fin n) × Bool) => transform a.1 a.2 M

theorem orbit_member {n} (M : Table (States n)) : M∈orbit M := ⟨(Equiv.refl _,false),transform_id M⟩

theorem orbit_subset {n} {M N : Table (States n)} (h : N∈orbit M) : orbit N⊆orbit M := by
  rintro x ⟨⟨r,t⟩,rfl⟩
  obtain ⟨⟨p,s⟩,rfl⟩ := h
  exact ⟨(p.trans r,s.xor t),(transform_trans ..).symm⟩

theorem orbit_iff {n} (M N : Table (States n)) :
    orbit M=orbit N ↔ ∃ p s,transform p s M=N := by
  constructor
  · intro eq
    obtain ⟨⟨p,s⟩,e⟩ : N∈orbit M := eq ▸ orbit_member N
    exact ⟨p,s,e⟩
  · rintro ⟨p,s,rfl⟩
    exact Set.Subset.antisymm (orbit_subset ⟨(p.symm,s),reverse_transform ..⟩) (orbit_subset ⟨(p,s),rfl⟩)

/-- D for n+1 working states, up to both rooted state renaming and global reflection. -/
noncomputable def classes (n : ℕ) := (Set.range (orbit (n:=n))).ncard

theorem label_bound (n : ℕ) : words n ≤ classes n * (n.factorial*2) := by
  classical
  let Class := Set.range (orbit (n:=n))
  letI : Fintype Class := (Set.finite_range _).fintype
  let rep (c : Class) := c.property.choose
  let draw : Class × (Equiv.Perm (Fin n)×Bool) → Table (States n) := fun (c,p,s) => transform p s (rep c)
  have covers : Function.Surjective draw := by
    intro M
    let c : Class := ⟨orbit M,⟨M,rfl⟩⟩
    have eq : orbit (rep c)=orbit M := c.property.choose_spec
    obtain ⟨p,s,e⟩ := (orbit_iff ..).mp eq
    exact ⟨(c,p,s),e⟩
  have h := Fintype.card_le_of_surjective draw covers
  rw [table_count,Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,Fintype.card_bool,Fintype.card_fin,←Nat.card_eq_fintype_card] at h
  exact h

theorem sum_bound (n) : (behaviors n).ncard ≤ ∑ k∈Finset.range (n+1),(reached k).ncard := by
  classical
  have inc : behaviors n⊆⋃ k∈Finset.range (n+1),reached k := by
    intro v hv;obtain ⟨k,le,hk⟩ := trim_behaviors v hv;exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),hk⟩
  exact (Set.ncard_le_ncard inc ((Finset.range (n+1)).finite_toSet.biUnion (fun k _ => reached_finite k))).trans
    ((Finset.range (n+1)).set_ncard_biUnion_le reached)

end BeaverTables

end

section

namespace BeaverTables
open Filter Finset Topology

noncomputable def mass (n : ℕ) : ℝ := (words n : ℝ)/(n.factorial : ℝ)

theorem mass_nonneg (n : ℕ) : 0≤mass n := by unfold mass;positivity

theorem mass_le_classes (n : ℕ) : mass n≤2*(classes n:ℝ) := by
  have h := label_bound n
  have hc : (words n:ℝ)≤(classes n:ℝ)*((n.factorial:ℝ)*2) := by exact_mod_cast h
  apply (div_le_iff₀ (show 0<(n.factorial:ℝ) by positivity)).mpr
  linarith

theorem double_mass (n : ℕ) : 2*mass n≤mass (n+1) := by
  have bigger : base n≤base (n+1) := by unfold base;omega
  have word_le : words n*(2*(n+1))≤words (n+1) := by
    have lower : 2*(n+1)≤(base (n+1))^2 := by unfold base;nlinarith
    unfold words
    rw [show 2*(n+1+1)=2*(n+1)+2 by omega,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left bigger _) lower
  have hc : (words n:ℝ)*(2*((n:ℝ)+1))≤(words (n+1):ℝ) := by exact_mod_cast word_le
  unfold mass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0≤(n.factorial:ℝ) by positivity)]

theorem mass_grows (k j : ℕ) : 2^j*mass k≤mass (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := double_mass (k+j)
    rw [pow_succ,Nat.add_succ];nlinarith

theorem one_count (n : ℕ) : ((reached n).ncard : ℝ) ≤ 4*q^n*mass n := by
  have le : ((reached n).ncard:ℝ)*(n.factorial:ℝ) ≤ (seenWords n:ℝ) := by exact_mod_cast reached_bound n
  rw [mass,←mul_div_assoc,le_div_iff₀ (show 0<(n.factorial:ℝ) by positivity)]
  exact le.trans (all_seen_bound n)

theorem shift (k j : ℕ) : q^k*mass k ≤ q^(k+j)*mass (k+j) := by
  have one : 1≤(q*2)^j := one_le_pow₀ (by norm_num [q]) 
  have scaled := mul_le_mul_of_nonneg_left (mass_grows k j) (pow_nonneg qpos.le (k+j))
  have h := mul_le_mul_of_nonneg_right one (mul_nonneg (pow_nonneg qpos.le k) (mass_nonneg k))
  rw [one_mul,mul_pow] at h
  rw [pow_add] at scaled ⊢
  nlinarith only [h,scaled]

theorem crude (n : ℕ) : ((behaviors n).ncard : ℝ) ≤ 8*((n:ℝ)+1)*q^n*(classes n:ℝ) := by
  have fin : ((behaviors n).ncard:ℝ) ≤ ∑ k∈range (n+1),((reached k).ncard:ℝ) := by exact_mod_cast sum_bound n
  have h (k : ℕ) (hk : k ∈ range (n+1)) : ((reached k).ncard:ℝ) ≤ 4*(q^n*mass n) := by
    have le := mem_range.mp hk
    have eq : k+(n-k)=n := by omega
    have b := shift k (n-k)
    rw [eq] at b
    exact (one_count k).trans (by linarith)
  have S := Finset.sum_le_sum h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at S
  have scale := mul_le_mul_of_nonneg_left (mass_le_classes n)
    (show 0≤4*((n:ℝ)+1)*q^n from mul_nonneg (by positivity) (pow_nonneg qpos.le n))
  nlinarith only [fin,S,scale]

theorem exponential_absorbs (c : ℝ) (hc : 0≤c) (d : ℕ) {r : ℝ} (rpos : 1<r) :
    ∀ᶠ n : ℕ in atTop, c*((n:ℝ)+1)^d<r^n := by
  have lim := (tendsto_const_nhds (x:=c*2^d)).mul (tendsto_pow_const_div_const_pow_of_one_lt d rpos)
  have e := lim.eventually (gt_mem_nhds (show (c*2^d:ℝ)*0<1 by simp))
  filter_upwards [e,eventually_ge_atTop 1] with n h hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have p := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) (show (n:ℝ)+1≤2*n by linarith) d
  rw [mul_pow] at p
  change c*2^d*((n:ℝ)^d/r^n)<1 at h
  rw [←mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans rpos) _),one_mul] at h
  exact (mul_le_mul_of_nonneg_left p hc).trans_lt (by linarith)

theorem profile_gap : ∃ r : ℝ,0<r ∧ r<1 ∧ ∀ᶠ n : ℕ in atTop,
    ((behaviors n).ncard:ℝ) ≤ r^n*(classes n:ℝ) := by
  let r : ℝ := 127/128
  refine ⟨r,by norm_num [r],by norm_num [r],?_⟩
  have e := exponential_absorbs 8 (by norm_num) 1 (r:=r/q) (by norm_num [r,q])
  filter_upwards [e] with n h
  simp only [pow_one,div_pow] at h
  have bound := (lt_div_iff₀ (pow_pos qpos n)).mp h
  exact (crude n).trans (mul_le_mul_of_nonneg_right bound.le (by positivity))

end BeaverTables

end

section

namespace BeaverTables
open Finset Filter

noncomputable def blankRuns (n : ℕ) : Finset ℕ := by
  classical exact (((behaviors_finite n).toFinset).image fun v => v (fun _ => false)).erase 0

theorem blankRun_spec (n t) : t∈blankRuns n ↔ t≠0 ∧ ∃ M : Table (States n),runtime M none (fun _ => false)=t := by
  classical
  simp only [blankRuns,Finset.mem_erase,Finset.mem_image,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨pos,_,⟨M,rfl⟩,eq⟩;exact ⟨pos,M,eq⟩
  · rintro ⟨pos,M,eq⟩;exact ⟨pos,_,⟨M,rfl⟩,eq⟩

theorem exists_missing (n : ℕ) : ∃ t,0<t ∧ t∉blankRuns n := by
  refine ⟨(blankRuns n).sup id+1,Nat.succ_pos _,?_⟩
  intro h
  have le := Finset.le_sup (f:=id) h
  exact Nat.not_succ_le_self _ le

noncomputable def lazy (n : ℕ) := Nat.find (exists_missing n)

theorem lower_chain (n : ℕ) : lazy n-1 ≤ (blankRuns n).card ∧ (blankRuns n).card ≤ (behaviors n).ncard := by
  classical
  have inc : (Finset.range (lazy n-1)).image Nat.succ⊆blankRuns n := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have small := Finset.mem_range.mp hi
    by_contra no
    exact Nat.find_min (exists_missing n) (show i+1<lazy n by omega) ⟨Nat.succ_pos _,no⟩
  refine ⟨by simpa [Finset.card_image_of_injective _ Nat.succ_injective] using Finset.card_le_card inc,?_⟩
  rw [Set.ncard_eq_toFinset_card _ (behaviors_finite n)]
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le

theorem positive_profiles (n : ℕ) : 0<(behaviors n).ncard := by
  apply (Set.ncard_pos (behaviors_finite n)).mpr
  exact ⟨_,(fun _ _ => none : Table (States n)),rfl⟩

theorem positive_classes (n : ℕ) : 0<classes n := by
  have h := label_bound n
  have pos : 0<words n := Nat.pow_pos (by unfold base;omega)
  by_contra! no
  rw [Nat.eq_zero_of_le_zero no,zero_mul] at h;omega

/-- Aaronson's published polynomial lower bound fails for every fixed
power. All-zero runtime has its usual positive step count. Parameter n
counts noninitial states, so these machines have n+1 working states. -/
theorem published_conjecture_false (d : ℕ) : ∀ᶠ n : ℕ in atTop,
    (lazy n : ℝ)*((n:ℝ)+1)^d < (classes n : ℝ) := by
  obtain ⟨r,pos,lt,estimate⟩ := profile_gap
  have qh : 1<1/r := (lt_div_iff₀ pos).mpr (by linarith)
  have poly := exponential_absorbs 2 (by norm_num) d qh
  filter_upwards [estimate,poly] with n he hp
  rw [one_div,inv_pow,←one_div,lt_div_iff₀ (pow_pos pos n)] at hp
  have hh := lower_chain n
  have lower := hh.1.trans hh.2
  have nonzero := positive_profiles n
  have lw : (lazy n:ℝ) ≤ 2*((behaviors n).ncard:ℝ) := by exact_mod_cast (show lazy n≤2*(behaviors n).ncard by omega)
  have h1 := mul_le_mul_of_nonneg_right lw (show 0≤((n:ℝ)+1)^d by positivity)
  have h2 := mul_le_mul_of_nonneg_right he (show 0≤2*((n:ℝ)+1)^d by positivity)
  have h3 := mul_lt_mul_of_pos_right hp (show 0<(classes n:ℝ) by exact_mod_cast positive_classes n)
  linarith only [h1,h2,h3]

end BeaverTables

end
