module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

@[expose] public section

section

namespace AutomataGeneration

open Set

abbrev Word := List Bool
abbrev Lang := Set Word

/-- The same output rule must give a fresh positive word for every consistent target. -/
def Generates (F : Set Lang) (m : ℕ) : Prop :=
  ∃ G : Finset Word → Word, ∀ S : Finset Word, m ≤ S.card → ∀ L ∈ F, (S : Set Word) ⊆ L → G S ∈ L ∧ G S ∉ S

/-- Padding unused states identifies the at-most-s class with machines on Fin s. -/
def family (s : ℕ) : Set Lang := {L | L.Infinite ∧ ∃ M : DFA Bool (Fin s), M.accepts=L}

noncomputable def complexity (s : ℕ) : ℕ := sInf {m | Generates (family s) m}

theorem bounded_mem {Q : Type} [Fintype Q] {s : ℕ} (le : Fintype.card Q ≤ s)
    (M : DFA Bool Q) (inf : M.accepts.Infinite) : M.accepts ∈ family s := by
  classical
  let e : Q ↪ Fin s := (Fintype.equivFin Q).toEmbedding.trans (Fin.castLEEmb le)
  let back (i : Fin s) := if h : ∃ q,e q=i then h.choose else M.start
  have inverse (q : Q) : back (e q)=q := by
    have h : ∃ r,e r=e q := ⟨q,rfl⟩
    exact (dite_eq_left h).trans (e.injective h.choose_spec)
  let P : DFA Bool (Fin s) := ⟨fun q a => e (M.step (back q) a),e M.start,back ⁻¹' M.accept⟩
  have run (q) (w : Word) : P.evalFrom (e q) w=e (M.evalFrom q w) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => change P.evalFrom (e (M.step (back (e q)) a)) w=_;rw [inverse];exact ih _
  refine ⟨inf,P,?_⟩
  ext w
  change back (P.evalFrom (e M.start) w) ∈ M.accept ↔ M.evalFrom M.start w ∈ M.accept
  rw [run,inverse]

def serial : Word → ℕ
  | [] => 1
  | a::w => 2*serial w+a.toNat

theorem serial_bounds (w : Word) : 0 < serial w ∧ serial w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp only [serial,Bool.toNat_false,Bool.toNat_true,List.length_cons,pow_succ] at * <;> omega

theorem serial_injective : Function.Injective serial := by
  intro x
  induction x with
  | nil => rintro (_|⟨a,w⟩) h;· rfl
           have hw := (serial_bounds w).1
           cases a <;> simp [serial] at h <;> omega
  | cons a x ih =>
    rintro (_|⟨b,y⟩) h
    · have hw := (serial_bounds x).1
      cases a <;> simp [serial] at h <;> omega
    · cases a <;> cases b <;> simp [serial] at h ⊢ <;> first | exact ih (by omega) | omega

theorem long_word (S : Finset Word) {t : ℕ} (big : 2^t ≤ S.card) : ∃ w∈S,t≤w.length := by
  classical
  by_contra! h
  let e : Word ↪ ℕ := ⟨serial,serial_injective⟩
  have sub : S.map e ⊆ Finset.Ico 1 (2^t) := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_Ico.mpr ⟨(serial_bounds w).1,(serial_bounds w).2.trans_le (Nat.pow_le_pow_right (by decide) (h w hw))⟩
  have bound := Finset.card_le_card sub
  simp only [Finset.card_map,Nat.card_Ico] at bound
  have pos : 0 < 2^t := Nat.two_pow_pos t
  omega

abbrev Code (s : ℕ) := (Fin s → Bool → Fin s) × Fin s × (Fin s → Bool)

def machine {s} (c : Code s) : DFA Bool (Fin s) := ⟨c.1,c.2.1,{q | c.2.2 q=true}⟩

noncomputable def encode {s} (M : DFA Bool (Fin s)) : Code s :=
  ⟨M.step,M.start,fun q => by classical exact decide (q∈M.accept)⟩

theorem decode_encode {s} (M : DFA Bool (Fin s)) : machine (encode M)=M := by
  cases M
  simp [encode,machine]

theorem code_card (s) : Fintype.card (Code s)=s^(2*s)*s*2^s := by
  simp [Code,Fintype.card_fun,← pow_mul,Nat.mul_assoc]

def joint (s : ℕ) (S : Finset Word) : DFA Bool (Code s → Fin s) where
  step q a c := (machine c).step (q c) a
  start c := c.2.1
  accept := {q | ∀ c : Code s, (machine c).accepts.Infinite → (S : Set Word)⊆(machine c).accepts → q c ∈ (machine c).accept}

theorem joint_run {s S} (q : Code s→Fin s) (w c) :
    ((joint s S).evalFrom q w) c = (machine c).evalFrom (q c) w := by
  induction w generalizing q with | nil => rfl | cons a w ih => exact ih _

theorem joint_spec (s S w) : w∈(joint s S).accepts ↔ ∀ L∈family s, (S:Set Word)⊆L → w∈L := by
  constructor
  · intro h L ⟨inf,M,eq⟩ sub
    subst L
    let c := encode M
    have eqc : machine c=M := decode_encode M
    have valid := h c (eqc ▸ inf) (eqc ▸ sub)
    change ((joint s S).evalFrom _ w) c∈(machine c).accept at valid
    rw [joint_run] at valid
    change w∈(machine c).accepts at valid
    change w ∈ M.accepts
    simpa only [eqc] using valid
  · intro h c inf sub
    change ((joint s S).evalFrom _ w) c ∈ (machine c).accept
    rw [joint_run]
    exact h _ ⟨inf,machine c,rfl⟩ sub

theorem pump_fresh {Q : Type} [Fintype Q] (M : DFA Bool Q) (S : Finset Word)
    (w : Word) (len : Fintype.card Q≤w.length) (hit : w∈M.accepts) :
    ∃ z, z∈M.accepts ∧ z∉S := by
  obtain ⟨q,a,b,c,eq,_,ne,ha,hb,hc⟩ := M.evalFrom_split len (rfl : M.evalFrom M.start w=M.evalFrom M.start w)
  let n := S.sup List.length+1
  have loop (j) : M.evalFrom q ((List.replicate j b).flatten)=q := by
    induction j with | zero => rfl | succ j ih => simp [List.replicate_succ,DFA.evalFrom_of_append,hb,ih]
  refine ⟨a++(List.replicate n b).flatten++c,?_,?_⟩
  · change M.evalFrom M.start _ ∈ M.accept
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,ha,loop,hc]
    exact hit
  · intro mem
    have bound := Finset.le_sup (f := List.length) mem
    have bl : 1≤b.length := List.length_pos_iff.mpr ne
    have grow := Nat.mul_le_mul_left n bl
    simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate_nat] at bound
    dsimp [n] at *;omega

/-- Direct upper bound for generation by the entire state-bounded binary class. -/
theorem uniform_upper (s : ℕ) : Generates (family s) (2^(s^(s^(2*s)*s*2^s))) := by
  classical
  let bound := 2^(s^(s^(2*s)*s*2^s))
  have fresh (S : Finset Word) (h : bound≤S.card) : ∃ z,z∈(joint s S).accepts ∧ z∉S := by
    obtain ⟨w,hw,len⟩ := long_word S h
    apply pump_fresh _ _ w
    · simpa only [Fintype.card_fun,Fintype.card_fin,code_card] using len
    · exact (joint_spec _ _ _).mpr (fun _ _ sub => sub hw)
  let G (S : Finset Word) := if h : bound≤S.card then (fresh S h).choose else []
  refine ⟨G,fun S h L hL sub => ?_⟩
  rw [show G S=(fresh S h).choose from dite_eq_left h]
  have ok := (fresh S h).choose_spec
  exact ⟨(joint_spec _ _ _).mp ok.1 L hL sub,ok.2⟩

theorem complexity_upper (s : ℕ) : complexity s ≤ 2^(s^(s^(2*s)*s*2^s)) :=
  Nat.sInf_le (uniform_upper s)

end AutomataGeneration

end

section

namespace AutomataGeneration

variable {A : Type} [LinearOrder A]

/-- A bit records whether the last test at this address still needs a smaller reset. -/
def gate (w : A) (b : Option Bool) (v : A) : Option Bool := b.bind fun old =>
  if v<w then some false else if v=w then (if old then none else some true) else some old

def next (q : A→Bool) (v w : A) : Bool := if w<v then q w else decide (w=v)

def Safe (q : A→Bool) : List A → Prop
  | [] => True
  | v::l => q v=false ∧ Safe (next q v) l

theorem gate_none (w : A) (l : List A) : l.foldl (gate w) none=none := by
  induction l with | nil => rfl | cons v l ih => exact ih

theorem gate_agrees (q : A→Bool) {v : A} (free : q v=false) (w : A) :
    gate w (some (q w)) v=some (next q v w) := by
  rcases lt_trichotomy w v with h|rfl|h
  · simp [gate,next,h,not_lt.mpr h.le,h.ne.symm]
  · simp [gate,next,free]
  · simp [gate,next,h,not_lt.mpr h.le,h.ne.symm]

theorem safe_iff (q : A→Bool) (l : List A) :
    Safe q l ↔ ∀ w, l.foldl (gate w) (some (q w)) ≠ none := by
  induction l generalizing q with
  | nil => simp [Safe]
  | cons v l ih =>
    constructor
    · rintro ⟨free,safe⟩ w
      rw [List.foldl_cons,gate_agrees q free]
      exact (ih _).mp safe w
    · intro h
      have free : q v=false := by
        by_contra! bad
        have eq : q v=true := by cases e : q v <;> simp_all
        exact h v (by simp [gate,eq,gate_none])
      refine ⟨free,(ih _).mpr (fun w => ?_)⟩
      simpa only [List.foldl_cons,gate_agrees q free] using h w

theorem safe_append (q : A→Bool) (l r : List A) :
    Safe q (l++r) ↔ Safe q l ∧ Safe (l.foldl next q) r := by
  induction l generalizing q with
  | nil => simp [Safe]
  | cons a l ih => simp only [List.cons_append,Safe,List.foldl_cons,ih,and_assoc]

theorem next_strict {v : A} (q : A→Bool) (free : q v=false) :
    toLex q < toLex (next q v) := by
  refine ⟨v,fun j hj => by simp [next,hj],?_⟩
  simp [next,free]

noncomputable def counterRank [Fintype A] (q : A→Bool) : Fin (Fintype.card (Lex (A→Bool))) :=
  (monoEquivOfFin (Lex (A→Bool)) rfl).symm (toLex q)

theorem length_bound [Fintype A] (q : A→Bool) {l : List A} (safe : Safe q l) :
    (counterRank q).val+l.length<Fintype.card (Lex (A→Bool)) := by
  induction l generalizing q with
  | nil => simpa using (counterRank q).isLt
  | cons v l ih =>
    have step : counterRank q<counterRank (next q v) :=
      (monoEquivOfFin (Lex (A→Bool)) rfl).symm.strictMono (next_strict q safe.1)
    have h := ih _ safe.2
    change (counterRank q).val < (counterRank _).val at step
    simp only [List.length_cons];omega

def tour : List A → List A
  | [] => []
  | v::l => tour l ++ v :: tour l

theorem tour_length (l : List A) : (tour l).length+1=2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tour,List.length_append,List.length_cons,pow_succ];omega

theorem tour_mem {v : A} (l : List A) : v∈tour l ↔ v∈l := by
  induction l with
  | nil => simp [tour]
  | cons a l ih => simp [tour,ih];tauto

theorem below_unchanged (q : A→Bool) (w : A) (l : List A) (low : ∀ a∈l,w<a) :
    (l.foldl next q) w = q w := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,ih _ (fun _ h => low _ (List.mem_cons_of_mem _ h))]
    simp [next,low _ List.mem_cons_self]

theorem tour_safe (l : List A) (sorted : l.Pairwise (·<·)) (q : A→Bool) (free : ∀ w∈l,q w=false) :
    Safe q (tour l) := by
  induction l generalizing q with
  | nil => trivial
  | cons v l ih =>
    obtain ⟨least,order⟩ := List.pairwise_cons.mp sorted
    rw [tour,safe_append]
    refine ⟨ih order q (fun w h => free _ (List.mem_cons_of_mem _ h)),?_,?_⟩
    · rw [below_unchanged _ _ _ (fun w h => least w ((tour_mem _).mp h))]
      exact free v List.mem_cons_self
    · apply ih order
      intro w hw
      have h := least w hw
      simp [next,not_lt.mpr h.le,h.ne.symm]

end AutomataGeneration

end

section

namespace AutomataGeneration

inductive Token where
  | tick | index | value | payload (b : Bool)
  deriving DecidableEq, Fintype

inductive Event (k : ℕ) where
  | index (i : Fin k) | value (j : Fin k) | payload (b : Bool)
  deriving DecidableEq, Fintype

variable {k : ℕ} [NeZero k]

def wireEvent : Event k → List Token
  | .index i => List.replicate i.val .tick ++ [.index]
  | .value j => List.replicate j.val .tick ++ [.value]
  | .payload b => [.payload b]

def wire (es : List (Event k)) := es.flatMap wireEvent

def rawStep (n : Fin k) : Token → Option (Fin k × Option (Event k))
  | .tick => if h : n.val+1<k then some (⟨n.val+1,h⟩,none) else none
  | .index => some (0,some (.index n))
  | .value => some (0,some (.value n))
  | .payload b => if n.val=0 then some (0,some (.payload b)) else none

def readRaw (n : Fin k) : List Token → Option (List (Event k) × Fin k)
  | [] => some ([],n)
  | t::ts => match rawStep n t with
    | none => none
    | some (m,none) => readRaw m ts
    | some (m,some e) => (readRaw m ts).map fun (es,j) => (e::es,j)

theorem raw_step_wire {n m : Fin k} {e t} (h : rawStep n t=some (m,e)) :
    List.replicate n.val Token.tick ++ [t]=wire e.toList ++ List.replicate m.val .tick := by
  cases t with
  | tick =>
    simp only [rawStep] at h
    split at h <;> cases h
    simp [wire,List.replicate_succ']
  | index => cases h;simp [wire,wireEvent]
  | value => cases h;simp [wire,wireEvent]
  | payload b =>
    simp only [rawStep] at h
    split at h <;> cases h
    simp_all [wire,wireEvent]

theorem raw_wire {n j : Fin k} (ts : List Token) {es} (read : readRaw n ts=some (es,j)) :
    List.replicate n.val Token.tick ++ ts=wire es ++ List.replicate j.val .tick := by
  induction ts generalizing n es with
  | nil => simp_all [readRaw,wire]
  | cons t ts ih =>
    cases h : rawStep n t with
    | none => simp [readRaw,h] at read
    | some p =>
      obtain ⟨m,e⟩ := p
      cases hx : readRaw m ts with
      | none => cases e <;> simp [readRaw,h,hx] at read
      | some p =>
        obtain ⟨xs,j'⟩ := p
        have out : e.toList++xs=es ∧ j'=j := by cases e <;> simpa [readRaw,h,hx] using read
        obtain ⟨rfl,rfl⟩ := out
        calc
          _ = (List.replicate n.val .tick ++ [t]) ++ ts := by simp
          _ = wire e.toList ++ (List.replicate m.val .tick ++ ts) := by rw [raw_step_wire h,List.append_assoc]
          _ = _ := by rw [ih hx];simp [wire]

theorem read_ticks (n : Fin k) (c : ℕ) (h : n.val+c<k) (ts : List Token) :
    readRaw n (List.replicate c .tick ++ ts)=readRaw ⟨n.val+c,h⟩ ts := by
  induction c generalizing n with
  | zero => simp
  | succ c ih =>
    have small : n.val+1<k := by omega
    rw [List.replicate_succ,List.cons_append]
    simp only [readRaw,rawStep,small,↓reduceDIte,Option.bind_some]
    rw [ih ⟨n.val+1,small⟩ (by dsimp;omega)]
    congr 1; apply Fin.ext;dsimp;omega

theorem read_wire (es : List (Event k)) : readRaw 0 (wire es)=some (es,0) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change readRaw 0 (wireEvent e ++ wire es)=_
    cases e with
    | index i =>
      unfold wireEvent;rw [List.append_assoc,read_ticks _ _ (by simpa using i.isLt)]
      simpa [readRaw,rawStep,ih]
    | value i =>
      unfold wireEvent;rw [List.append_assoc,read_ticks _ _ (by simpa using i.isLt)]
      simpa [readRaw,rawStep,ih]
    | payload b => simp [wireEvent,readRaw,rawStep,ih]

def feed {Q : Type} (D : DFA (Event k) Q) (q : Q) (e : Option (Event k)) : Q :=
  e.elim q (D.step q)

def lexical {Q : Type} (D : DFA (Event k) Q) : DFA Token (Option (Q × Fin k)) where
  step p t := p.bind fun (q,n) => (rawStep n t).map fun (m,e) => (feed D q e,m)
  start := some (D.start,0)
  accept := {p | ∃ q∈D.accept, p=some (q,0)}

theorem lexical_none {Q : Type} (D : DFA (Event k) Q) (ts) : (lexical D).evalFrom none ts=none := by
  induction ts with | nil => rfl | cons _ _ ih => exact ih

theorem lexical_run {Q : Type} (D : DFA (Event k) Q) (q : Q) (n : Fin k) (ts) :
    (lexical D).evalFrom (some (q,n)) ts = (readRaw n ts).map (fun (es,m) => (D.evalFrom q es,m)) := by
  induction ts generalizing q n with
  | nil => rfl
  | cons t ts ih =>
    cases h : rawStep n t with
    | none =>
      change (lexical D).evalFrom ((rawStep n t).map _) ts=_
      simpa [h,readRaw] using lexical_none D ts
    | some p =>
      obtain ⟨m,e⟩ := p
      change (lexical D).evalFrom ((rawStep n t).map _) ts=_
      rw [h,Option.map_some,ih]
      cases hx : readRaw m ts <;> cases e <;> simp [readRaw,h,hx,feed]

theorem lexical_spec {Q : Type} (D : DFA (Event k) Q) (ts) :
    ts∈(lexical D).accepts ↔ ∃ es, readRaw 0 ts=some (es,0) ∧ es∈D.accepts := by
  change (∃ q∈D.accept,(lexical D).evalFrom (some (D.start,0)) ts=some (q,0)) ↔ _
  rw [lexical_run]
  cases h : readRaw (0:Fin k) ts with
  | none => simp
  | some p => obtain ⟨es,n⟩ := p;simp [DFA.mem_accepts,DFA.eval,and_comm]

end AutomataGeneration

end

section

namespace AutomataGeneration

/-- The full decoder tracks the expected next index. Per-index checkers see
only whether the expected index is their distinguished one. -/
inductive Stage (X : Type) where
  | boundary | index (i : X) | value (next : Option X) | payload
  deriving DecidableEq, Fintype

variable {k : ℕ} [NeZero k]

def afterIndex (i : Fin k) : Option (Fin k) := if h : i.val+1<k then some ⟨_,h⟩ else none

def parseStep {X} [DecidableEq X] (p : Fin k→X) :
    Option (Stage X) → Event k → Option (Stage X)
  | some .boundary,.index a => if p a=p 0 then some (.value ((afterIndex a).map p)) else none
  | some (.index x),.index a => if p a=x then some (.value ((afterIndex a).map p)) else none
  | some (.value none),.value _ => some .payload
  | some (.value (some i)),.value _ => some (.index i)
  | some .payload,.payload _ => some .boundary
  | _,_ => none

def parser {X} [DecidableEq X] (p : Fin k→X) : DFA (Event k) (Option (Stage X)) where
  start := some .boundary
  step := parseStep p
  accept := {some .boundary}

def project {X} (p : Fin k→X) : Stage (Fin k)→Stage X
  | .boundary => .boundary
  | .index i => .index (p i)
  | .value i => .value (i.map p)
  | .payload => .payload

def distinguish (i : Fin k) := fun a : Fin k => decide (a=i)

theorem good_step {X} [DecidableEq X] (p : Fin k→X) (s t : Stage (Fin k)) (a : Event k)
    (h : parseStep id (some s) a=some t) :
    parseStep p (some (project p s)) a=some (project p t) := by
  cases s with
  | boundary | index _ =>
    cases a <;> simp [parseStep] at h
    rcases h with ⟨rfl,rfl⟩
    simp [parseStep,project]
  | payload => cases a <;> simp [parseStep] at h;subst t;rfl
  | value x => cases x <;> cases a <;> simp [parseStep] at h <;> subst t <;> rfl

theorem bad_step (s : Stage (Fin k)) (a : Event k) (h : parseStep id (some s) a=none) :
    ∃ i, parseStep (distinguish i) (some (project (distinguish i) s)) a=none := by
  cases s with
  | boundary =>
    cases a with
    | index a => exact ⟨0,by simpa [parseStep,distinguish,project] using h⟩
    | value | payload => exact ⟨0,rfl⟩
  | index x =>
    cases a with
    | index a => exact ⟨x,by simpa [parseStep,distinguish,project] using h⟩
    | value | payload => exact ⟨0,rfl⟩
  | value x => cases x <;> cases a <;> first | exact ⟨0,rfl⟩ | contradiction
  | payload => cases a <;> first | exact ⟨0,rfl⟩ | contradiction

theorem rejected {X} [DecidableEq X] (p : Fin k→X) (es : List (Event k)) :
    (parser p).evalFrom none es=none := by induction es with | nil => rfl | cons a es ih => exact ih

theorem good_run {X} [DecidableEq X] (p : Fin k→X) (s t : Stage (Fin k)) (es : List (Event k))
    (h : (parser id).evalFrom (some s) es=some t) :
    (parser p).evalFrom (some (project p s)) es=some (project p t) := by
  induction es generalizing s with
  | nil => cases h;rfl
  | cons a es ih =>
    change (parser id).evalFrom (parseStep id (some s) a) es=_ at h
    change (parser p).evalFrom (parseStep p _ a) es=_
    cases eq : parseStep id (some s) a with
    | none => rw [eq,rejected] at h;contradiction
    | some t' => rw [good_step p _ _ _ eq];exact ih _ (by rwa [eq] at h)

theorem bad_run (s : Stage (Fin k)) (es : List (Event k)) (h : (parser id).evalFrom (some s) es=none) :
    ∃ i,(parser (distinguish i)).evalFrom (some (project (distinguish i) s)) es=none := by
  induction es generalizing s with
  | nil => contradiction
  | cons a es ih =>
    change (parser id).evalFrom (parseStep id (some s) a) es=_ at h
    cases eq : parseStep id (some s) a with
    | none =>
      obtain ⟨i,hi⟩ := bad_step _ _ eq
      exact ⟨i,by change (parser _).evalFrom (parseStep _ _ _) es=_;rw [hi,rejected]⟩
    | some t =>
      obtain ⟨i,hi⟩ := ih t (by rwa [eq] at h)
      exact ⟨i,by change (parser _).evalFrom (parseStep _ _ _) es=_;rw [good_step _ _ _ _ eq];exact hi⟩

theorem distributed (es : List (Event k)) :
    es∈(parser id).accepts ↔ ∀ i, es∈(parser (distinguish i)).accepts := by
  change (parser id).evalFrom (some .boundary) es=some .boundary ↔ ∀ i,(parser (distinguish i)).evalFrom (some .boundary) es=some .boundary
  refine ⟨fun h i => good_run _ _ _ _ h,?_⟩
  intro h
  cases e : (parser id).evalFrom (some .boundary) es with
  | none =>
    obtain ⟨i,hi⟩ := bad_run _ _ e
    change (parser _).evalFrom (some .boundary) es=none at hi
    rw [h] at hi;contradiction
  | some t =>
    have one := good_run (distinguish 0) _ _ _ e
    change (parser _).evalFrom (some .boundary) es=some _ at one
    rw [h] at one
    cases t <;> simp_all [project]

end AutomataGeneration

end

section

namespace AutomataGeneration
variable {k : ℕ} [NeZero k]

def slots (k lo : ℕ) : ℕ → List (Fin k)
  | 0 => []
  | n+1 => if h : lo<k then ⟨_,h⟩::slots k (lo+1) n else []

theorem slot_values {lo n : ℕ} (h : lo+n≤k) :
    (slots k lo n).map Fin.val=List.range' lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [slots,dif_pos (show lo<k by omega),List.map_cons,List.range'_succ]
    rw [ih (by omega)]

def stageAt (k i : ℕ) : Stage (Fin k) := if h:i<k then .index ⟨_,h⟩ else .payload
def nextStage (o : Option (Fin k)) : Stage (Fin k) := o.elim .payload Stage.index

theorem stage_next (a : Fin k) : nextStage (afterIndex a)=stageAt k (a.val+1) := by
  by_cases h : a.val+1<k <;> simp [stageAt,nextStage,afterIndex,h]

def eventsFor (pairs : List (Fin k×Fin k)) : List (Event k) :=
  pairs.flatMap fun (i,j) => [.index i,.value j]

theorem read_value (a j : Fin k) :
    parseStep id (some (.value ((afterIndex a).map id))) (.value j)=some (stageAt k (a.val+1)) := by
  rw [←stage_next]
  cases afterIndex a <;> rfl

theorem peel (fuel lo : ℕ) (end_ : lo+fuel=k) (es : List (Event k))
    (h : (parser id).evalFrom (some (stageAt k lo)) es = some .boundary) :
    ∃ pairs b tail, es=eventsFor pairs++(.payload b::tail) ∧ pairs.map Prod.fst=slots k lo fuel ∧ tail∈(parser id).accepts := by
  induction fuel generalizing lo es with
  | zero =>
    have e : lo=k := by omega
    subst lo
    have s : stageAt k k=.payload := by simp [stageAt]
    rw [s] at h
    cases es with
    | nil => cases h
    | cons x es =>
      cases x with
      | index | value => change (parser id).evalFrom none es=_ at h;rw [rejected] at h;contradiction
      | payload b => exact ⟨[],b,es,rfl,rfl,h⟩
  | succ fuel ih =>
    have bl : lo<k := by omega
    let i : Fin k := ⟨lo,bl⟩
    have s : stageAt k lo=.index i := dif_pos bl
    rw [s] at h
    cases es with
    | nil => cases h
    | cons x es =>
      cases x with
      | value | payload => change (parser id).evalFrom none es=_ at h;rw [rejected] at h;contradiction
      | index a =>
        by_cases eq : a=i
        · subst a
          change (parser id).evalFrom (parseStep id (some (.index i)) (.index i)) es=_ at h
          simp only [parseStep,id_eq,ite_true,Option.map_id] at h
          cases es with
          | nil => cases h
          | cons y ys =>
            cases y with
            | index | payload =>
              cases e : afterIndex i <;> rw [e] at h <;> change (parser id).evalFrom none ys=_ at h <;> rw [rejected] at h <;> contradiction
            | value b =>
              change (parser id).evalFrom (parseStep id (some (.value (afterIndex i))) (.value b)) ys=_ at h
              have v := read_value i b
              simp only [Option.map_id,id_eq] at v
              rw [v] at h
              obtain ⟨ps,c,tail,body,keys,accept⟩ := ih (lo+1) (by omega) ys h
              exact ⟨(i,b)::ps,c,tail,by simp [eventsFor,body],by simp [slots,bl,keys,i],accept⟩
        · change (parser id).evalFrom (parseStep id (some (.index i)) (.index a)) es=_ at h
          simp only [parseStep,id_eq,ite_eq_right eq,rejected] at h
          contradiction

def recordsFor (f : Fin k→Fin k) := ((slots k 0 k).map fun i => (i,f i))
def instEvents (r : (Fin k→Fin k) × Bool) := eventsFor (recordsFor r.1) ++ [.payload r.2]

theorem pairs_table (ps : List (Fin k×Fin k)) (keys : ps.map Prod.fst = slots k 0 k) :
    ∃ f,ps=recordsFor f := by
  have nums : ps.map (fun p => p.1.val)=List.range' 0 k := by
    simpa [List.map_map,Function.comp_def,←keys] using (slot_values (k:=k) (lo:=0) (n:=k) (by omega))
  have len : ps.length=k := by simpa using congrArg List.length nums
  let f (i : Fin k) := (ps[i.val]'(by omega)).2
  refine ⟨f,?_⟩
  unfold recordsFor
  rw [←keys,List.map_map]
  apply List.ext_getElem
  · simp
  · intro n hn hm
    have low : n<k := by omega
    have val := congrArg (fun l : List ℕ => l[n]?) nums
    have num : ps[n].1.val=n := by simpa [List.getElem?_eq_getElem hn,List.getElem?_range',low] using val
    simp [f,Function.comp_def,num]

theorem event_parse (es : List (Event k)) (ok : es∈(parser id).accepts) :
    ∃ rs : List ((Fin k→Fin k)×Bool), es=rs.flatMap instEvents := by
  induction es using (measure List.length).wf.induction with
  | h es ih =>
    cases es with
    | nil => exact ⟨[],rfl⟩
    | cons a es =>
      have h : (parser id).evalFrom (some (stageAt k 0)) (a::es)=some .boundary := by
        change (parser id).evalFrom (some .boundary) (a::es)=some .boundary at ok
        have pos : 0<k := NeZero.pos _
        simp only [stageAt,dif_pos pos]
        cases a <;> exact ok
      obtain ⟨ps,b,tail,eq,keys,h⟩ := peel k 0 (by omega) _ h
      obtain ⟨f,rfl⟩ := pairs_table ps keys
      obtain ⟨rounds,body⟩ := ih tail (by change tail.length<(a::es).length;rw [eq];simp;omega) h
      exact ⟨(f,b)::rounds,by simpa [instEvents,List.append_assoc,body] using eq⟩

theorem consume_records (fuel lo : ℕ) (end_ : lo+fuel=k) (f : Fin k→Fin k) :
    (parser id).evalFrom (some (stageAt k lo))
      (eventsFor ((slots k lo fuel).map (fun i => (i,f i))))=some .payload := by
  induction fuel generalizing lo with
  | zero =>
    have e : lo=k := by omega
    subst lo;simp [eventsFor,slots,stageAt,DFA.evalFrom]
  | succ fuel ih =>
    have bl : lo<k := by omega
    let i : Fin k := ⟨lo,bl⟩
    simp only [stageAt,slots,dif_pos bl,List.map_cons]
    change (parser id).evalFrom (parseStep id (parseStep id (some (.index i)) (.index i)) (.value (f i)))
      (eventsFor ((slots k (lo+1) fuel).map (fun i => (i,f i))))=_
    have h : parseStep id (some (.index i)) (.index i) = some (.value ((afterIndex i).map id)) := by simp [parseStep]
    rw [h,read_value]
    exact ih (lo+1) (by omega)

theorem instruction_run (r : (Fin k→Fin k) × Bool) :
    (parser id).evalFrom (some .boundary) (instEvents r)=some .boundary := by
  obtain ⟨f,b⟩ := r
  have eq : (parser id).evalFrom (some .boundary) (eventsFor (recordsFor f))=
        (parser id).evalFrom (some (stageAt k 0)) (eventsFor (recordsFor f)) := by
    have pos : 0<k := NeZero.pos _
    cases k with
    | zero => omega
    | succ k =>
      simp only [recordsFor,slots, Nat.zero_lt_succ,dif_pos,List.map_cons,eventsFor,List.flatMap_cons,stageAt]
      rfl
  rw [instEvents,DFA.evalFrom_of_append,eq]
  change (parser id).evalFrom ((parser id).evalFrom _ (eventsFor ((slots k 0 k).map (fun i => (i,f i))))) [.payload b]=_
  rw [consume_records _ _ (by omega)]
  rfl

theorem parse_instructions (rs : List ((Fin k→Fin k)×Bool)) : rs.flatMap instEvents∈(parser id).accepts := by
  change (parser id).evalFrom (some .boundary) _=_
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons,DFA.evalFrom_of_append,instruction_run];exact ih

end AutomataGeneration

end

section

namespace AutomataGeneration
variable {k : ℕ} [NeZero k]

inductive Scan (k : ℕ) where
  | index (n : Fin k) | value (n : Option (Fin k))
  deriving DecidableEq, Fintype

abbrev Lookup (k : ℕ) := Option (Bool × Ordering × Scan k)

def remaining (n : Fin k) (j : ℕ) : Option (Fin k) :=
  if j≤n.val then some ⟨n.val-j,by omega⟩ else none

def down (x : Option (Fin k)) := x.bind fun n => remaining n 1

theorem down_remaining (n : Fin k) (j : ℕ) : down (remaining n j)=remaining n (j+1) := by
  unfold down remaining
  by_cases h : j≤n.val
  · simp only [ite_eq_left h,Option.bind_some]
    by_cases l : j+1≤n.val
    · rw [if_pos l,if_pos (show 1≤n.val-j by omega)]
      congr 2
    · rw [if_neg l,if_neg (show ¬1≤n.val-j by omega)]
  · simp [h,show ¬j+1≤n.val by omega]

def comparison : Option (Fin k) → Ordering
  | none => .gt
  | some n => if n.val=0 then .eq else .lt

theorem classify (n j : Fin k) : comparison (remaining n j) = compare j.val n.val := by
  rcases lt_trichotomy j.val n.val with l|e|l
  · simp [comparison,remaining,l.le,Nat.sub_ne_zero_of_lt l,compare_lt_iff_lt.mpr l]
  · simp [comparison,remaining,e]
  · simp [comparison,remaining,not_le.mpr l,compare_gt_iff_gt.mpr l]

def firstMismatch (old new : Ordering) := if old=.eq then new else old

def latch (flag : Bool) : Ordering → Option Bool
  | .lt => some false
  | .eq => if flag then none else some true
  | .gt => some flag

def lookupStep (table : Fin k → Fin k) (s : Lookup k) (t : Token) : Lookup k := s.bind fun (b,o,q) =>
  match q,t with
  | .index n,.tick => if h : n.val+1<k then some (b,o,.index ⟨_,h⟩) else none
  | .index n,.index => some (b,o,.value (some (table n)))
  | .value n,.tick => some (b,o,.value (down n))
  | .value n,.value => some (b,firstMismatch o (comparison n),.index 0)
  | .index _,.payload _ => (latch b o).map fun f => (f,.eq,.index 0)
  | _,_ => none

def lookupDFA (table : Fin k→Fin k) : DFA Token (Lookup k) where
  start := some (false,.eq,.index 0)
  step := lookupStep table
  accept := {s | s≠none}

theorem index_ticks (table : Fin k→Fin k) (b o) (i : Fin k) (j : ℕ) (h : i.val+j<k) :
    (lookupDFA table).evalFrom (some (b,o,.index i)) (List.replicate j .tick) =
      some (b,o,.index ⟨_,h⟩) := by
  induction j generalizing i with
  | zero => simp [DFA.evalFrom]
  | succ j ih =>
    rw [List.replicate_succ,DFA.evalFrom_cons]
    have small : i.val+1<k := by omega
    change (lookupDFA table).evalFrom (if h : i.val+1<k then some (b,o,.index ⟨_,h⟩) else none) _=_
    rw [dif_pos small,ih _ (by dsimp;omega)]
    simp [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1]

theorem value_ticks (table : Fin k→Fin k) (b o) (n : Fin k) (i j : ℕ) :
    (lookupDFA table).evalFrom (some (b,o,.value (remaining n i))) (List.replicate j .tick) =
      some (b,o,.value (remaining n (i+j))) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,DFA.evalFrom_cons]
    change (lookupDFA table).evalFrom (some (b,o,.value (down (remaining n i)))) _=_
    rw [down_remaining,ih];simp [Nat.add_assoc,Nat.add_comm 1]

def record (i j : Fin k) : List (Event k) := [.index i,.value j]

theorem lookup_record (table : Fin k→Fin k) (b o) (i j : Fin k) :
    (lookupDFA table).evalFrom (some (b,o,.index 0)) (wire (record i j)) =
      some (b,firstMismatch o (compare j.val (table i).val),.index 0) := by
  change (lookupDFA table).evalFrom _ ((List.replicate i.val .tick++[.index])++((List.replicate j.val .tick++[.value])++[]))=_
  rw [List.append_nil,DFA.evalFrom_of_append]
  have hidx : (lookupDFA table).evalFrom (some (b,o,.index 0)) (List.replicate i.val .tick++[.index])=some (b,o,.value (some (table i))) := by
    rw [DFA.evalFrom_of_append,index_ticks _ _ _ _ _ (by simpa using i.isLt)];simp [DFA.evalFrom,lookupDFA,lookupStep]
  rw [hidx]
  change (lookupDFA table).evalFrom (some (b,o,.value (some (table i)))) (List.replicate j.val .tick++[.value])=_
  have eq : remaining (table i) 0=some (table i) := by simp [remaining]
  rw [←eq,DFA.evalFrom_of_append,value_ticks]
  change some (b,firstMismatch o (comparison (remaining (table i) (0+j.val))),Scan.index 0)=_
  rw [Nat.zero_add,classify]

end AutomataGeneration

end

section

namespace AutomataGeneration

abbrev Address (k : ℕ) := {xs : List (Fin k) // xs.length=k}

def tableEquiv (k : ℕ) : (Fin k→Fin k) ≃ Address k where
  toFun f := ⟨List.ofFn f,List.length_ofFn⟩
  invFun x i := x.val[i.val]'(by rw [x.2];exact i.isLt)
  left_inv f := by funext i;simp
  right_inv x := by apply Subtype.ext; apply List.ext_getElem <;> simp [x.2]

instance (k : ℕ) : Fintype (Address k) := Fintype.ofEquiv _ (tableEquiv k)

theorem address_card (k : ℕ) : Fintype.card (Address k)=k^k := by
  rw [←Fintype.card_congr (tableEquiv k)];simp

variable {k : ℕ} [NeZero k]

theorem all_slots : slots k 0 k=List.finRange k := by
  apply List.map_injective_iff.mpr Fin.val_injective
  have z := slot_values (k:=k) (lo:=0) (n:=k) (by omega)
  rw [z]
  apply List.ext_getElem <;> simp

theorem accum (x y z : Ordering) :
    firstMismatch (firstMismatch x y) z=firstMismatch x (y.then z) := by cases x <;> cases y <;> rfl

theorem lookup_many (table addr : Fin k→Fin k) (b o) (indices : List (Fin k)) :
    (lookupDFA table).evalFrom (some (b,o,.index 0))
      (wire (eventsFor (indices.map (fun i => (i,addr i))))) =
      some (b,firstMismatch o (List.compareLex compare (indices.map addr) (indices.map table)),.index 0) := by
  induction indices generalizing o with
  | nil => cases o <;> rfl
  | cons i is ih =>
    have words : wire (eventsFor ((i::is).map (fun i => (i,addr i)))) =
        wire (record i (addr i))++wire (eventsFor (is.map (fun i => (i,addr i)))) := by simp [wire,eventsFor,record]
    rw [words,DFA.evalFrom_of_append,lookup_record,ih]
    simp only [List.map_cons,List.compareLex_cons_cons]
    have e : compare (addr i).val (table i).val=compare (addr i) (table i) := rfl
    rw [e,accum]

theorem cmp_self_list (xs : List (Fin k)) : List.compareLex compare xs xs=.eq := by
  induction xs with | nil => rfl | cons a xs ih => simp [List.compareLex_cons_cons,ih]

theorem cmp_less_list {u v : List (Fin k)} (lt : u<v) :
    List.compareLex compare u v=.lt ∧ List.compareLex compare v u=.gt := by
  induction u generalizing v with
  | nil => cases v with | nil => exact (lt_irrefl _ lt).elim | cons => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    cases v with
    | nil => cases lt
    | cons b v =>
      rcases List.cons_lt_cons_iff.mp lt with l|⟨rfl,rest⟩
      · have left : compare a b=.lt := by change compare a.val b.val=.lt;exact compare_lt_iff_lt.mpr l
        have right : compare b a=.gt := by change compare b.val a.val=.gt;exact compare_gt_iff_gt.mpr l
        simp [List.compareLex_cons_cons,left,right]
      · obtain ⟨l,r⟩ := ih rest
        simp [List.compareLex_cons_cons,l,r]

theorem order_gate (u v : Address k) (b : Bool) :
    latch b (List.compareLex compare u.val v.val)=gate v (some b) u := by
  rcases lt_trichotomy u v with low|rfl|high
  · rw [(cmp_less_list (show u.val<v.val from low)).1];simp [latch,gate,low]
  · simp [cmp_self_list,latch,gate]
  · rw [(cmp_less_list (show v.val<u.val from high)).2];simp [latch,gate,not_lt.mpr high.le,high.ne.symm]

theorem lookup_instruction (v : Address k) (a : (Fin k→Fin k)×Bool) (b : Bool) :
    (lookupDFA ((tableEquiv k).symm v)).evalFrom (some (b,.eq,.index 0)) (wire (instEvents a)) =
      (gate v (some b) (tableEquiv k a.1)).map fun f => (f,.eq,.index 0) := by
  have all (f : Fin k→Fin k) : (slots k 0 k).map f=(tableEquiv k f).val := by
    rw [all_slots];change (List.finRange k).map f=List.ofFn f
    apply List.ext_getElem <;> simp
  have parts : wire (instEvents a)=wire (eventsFor (recordsFor a.1))++[.payload a.2] := by simp [wire,instEvents,wireEvent]
  rw [parts,DFA.evalFrom_of_append]
  unfold recordsFor
  rw [lookup_many,all,all,Equiv.apply_symm_apply]
  change (latch b (List.compareLex compare _ _)).map _=_
  rw [order_gate]

theorem lookup_dead (v : Fin k→Fin k) (xs) : (lookupDFA v).evalFrom none xs=none := by
  induction xs with | nil => rfl | cons x xs ih => exact ih

theorem lookup_stream (v : Address k) (rs : List ((Fin k→Fin k)×Bool)) (flag : Option Bool) :
    (lookupDFA ((tableEquiv k).symm v)).evalFrom (flag.map (fun b => (b,.eq,.index 0))) (wire (rs.flatMap instEvents)) =
    (((rs.map (fun r => tableEquiv k r.1)).foldl (gate v) flag).map fun b => (b,.eq,.index 0)) := by
  induction rs generalizing flag with
  | nil => rfl
  | cons r rs ih =>
    have e : wire ((r::rs).flatMap instEvents) = wire (instEvents r)++wire (rs.flatMap instEvents) := by simp [wire]
    rw [e,DFA.evalFrom_of_append]
    cases flag with
    | none => simp [lookup_dead,gate_none,gate]
    | some b => rw [Option.map_some,lookup_instruction,ih];rfl

end AutomataGeneration

end

section

namespace AutomataGeneration

def number : Token ≃ Fin 5 where
  toFun | .tick=>0 | .index=>1 | .value=>2 | .payload false=>3 | .payload true=>4
  invFun i := match i.val with
    | 0 => .tick | 1 => .index | 2 => .value | 3 => .payload false | _ => .payload true
  left_inv := by intro t;cases t with | payload b => cases b <;> rfl | _ => rfl
  right_inv := by intro i;fin_cases i <;> rfl

def bitsFor (t : Token) : Word := List.replicate (number t).val false ++ [true]
def toBits (ts : List Token) : Word := ts.flatMap bitsFor

def bitsRead (i : Fin 5) : Word → Option (List Token × Fin 5)
  | [] => some ([],i)
  | true::w => (bitsRead 0 w).map (fun (xs,n) => (number.symm i::xs,n))
  | false::w => if h : i.val+1<5 then bitsRead ⟨_,h⟩ w else none

def bitsDFA {Q : Type} (D : DFA Token Q) : DFA Bool (Option (Q × Fin 5)) where
  start := some (D.start,0)
  step s b := s.bind fun (q,n) => if b then some (D.step q (number.symm n),0)
    else if h : n.val+1<5 then some (q,⟨_,h⟩) else none
  accept := {s | ∃ q∈D.accept,s=some (q,0)}

theorem bits_dead {Q} (D : DFA Token Q) (w : Word) : (bitsDFA D).evalFrom none w=none := by
  induction w with | nil => rfl | cons a w ih => exact ih

theorem bits_run {Q} (D : DFA Token Q) (q : Q) (i : Fin 5) (w : Word) :
    (bitsDFA D).evalFrom (some (q,i)) w=(bitsRead i w).map fun (xs,n) => (D.evalFrom q xs,n) := by
  induction w generalizing q i with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      by_cases h : i.val+1<5
      · simpa [bitsDFA,bitsRead,h] using ih q ⟨_,h⟩
      · have step : (bitsDFA D).step (some (q,i)) false=none := by simp [bitsDFA,h]
        rw [DFA.evalFrom_cons,step,bits_dead];simp [bitsRead,h]
    | true =>
      change (bitsDFA D).evalFrom (some (D.step q (number.symm i),0)) w=_
      rw [ih];cases hh : bitsRead 0 w <;> simp [bitsRead,hh]

theorem bits_accept {Q} (D : DFA Token Q) (w : Word) :
    w ∈ (bitsDFA D).accepts ↔ ∃ ts,bitsRead 0 w=some (ts,0) ∧ ts∈D.accepts := by
  change (∃ q∈D.accept,(bitsDFA D).evalFrom (some (D.start,0)) w=some (q,0)) ↔ _
  rw [bits_run]
  cases e : bitsRead 0 w with
  | none => simp
  | some p => obtain ⟨ts,i⟩ := p;simp [DFA.mem_accepts,DFA.eval,and_comm]

theorem read_zeros (i : Fin 5) (n : ℕ) (h : i.val+n<5) (w : Word) :
    bitsRead i (List.replicate n false++w)=bitsRead ⟨_,h⟩ w := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    have small : i.val+1<5 := by omega
    simp only [bitsRead,small,↓reduceDIte]
    rw [ih ⟨_,small⟩ (by dsimp;omega)]
    congr 1;apply Fin.ext;dsimp;omega

theorem bits_read_wire (ts : List Token) : bitsRead 0 (toBits ts)=some (ts,0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change bitsRead 0 ((List.replicate (number t).val false++[true])++toBits ts)=_
    rw [List.append_assoc,read_zeros 0 _ (by simpa using (number t).isLt)]
    simp [bitsRead,ih]

theorem bits_wire_read (w : Word) (i : Fin 5) {ts n} (h : bitsRead i w=some (ts,n)) :
    List.replicate i.val false++w=toBits ts++List.replicate n.val false := by
  induction w generalizing ts i with
  | nil => cases h;simp [toBits]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [bitsRead] at h
      split at h
      · rename_i l
        simpa [List.replicate_succ',List.append_assoc] using ih (⟨_,l⟩ : Fin 5) h
      · contradiction
    | true =>
      cases e : bitsRead 0 w with
      | none => simp [bitsRead,e] at h
      | some pair =>
        obtain ⟨ys,y⟩ := pair
        obtain ⟨rfl,rfl⟩ : number.symm i::ys=ts ∧ y=n := by simpa [bitsRead,e] using h
        have body := ih 0 e
        simpa [toBits,bitsFor,List.append_assoc] using congrArg (fun tail => List.replicate i.val false++true::tail) body

theorem binary_image {Q} (D : DFA Token Q) : (bitsDFA D).accepts = toBits '' D.accepts := by
  ext w;rw [bits_accept];constructor
  · rintro ⟨ts,h,yes⟩;exact ⟨ts,yes,by simpa using (bits_wire_read _ _ h).symm⟩
  · rintro ⟨ts,h,rfl⟩;exact ⟨ts,bits_read_wire ts,h⟩

theorem bits_inj : Function.Injective toBits := by
  intro ts rs eq
  have h := bits_read_wire ts
  rw [eq,bits_read_wire] at h
  simp_all

end AutomataGeneration

end

section

namespace AutomataGeneration
variable {k : ℕ} [NeZero k]

abbrev Round (k : ℕ) := (Fin k→Fin k)×Bool
def program (rs : List (Round k)) : Word := toBits (wire (rs.flatMap instEvents))
def addresses (rs : List (Round k)) := rs.map (fun r => tableEquiv k r.1)

def syntaxLang (i : Fin k) : Lang := (bitsDFA (lexical (parser (distinguish i)))).accepts
def keyLang (a : Address k) : Lang := (bitsDFA (lookupDFA ((tableEquiv k).symm a))).accepts
def collection (k : ℕ) [NeZero k] : Set Lang := Set.range (syntaxLang (k:=k)) ∪ Set.range (keyLang (k:=k))
def core (k : ℕ) [NeZero k] := {w : Word | ∀ L∈collection k,w∈L}

theorem wire_inj : Function.Injective (wire (k:=k)) := by
  intro xs ys e
  have h := read_wire xs
  rw [e,read_wire] at h;simp_all

theorem syntax_image (i : Fin k) : syntaxLang i=(fun es => toBits (wire es)) '' (parser (distinguish i)).accepts := by
  rw [syntaxLang,binary_image];ext w
  constructor
  · rintro ⟨ts,ok,rfl⟩
    obtain ⟨es,r,acc⟩ := (lexical_spec _ _).mp ok
    have eq : ts=wire es := by simpa using raw_wire ts r
    exact ⟨es,acc,by rw [eq]⟩
  · rintro ⟨es,h,rfl⟩
    exact ⟨_,(lexical_spec _ _).mpr ⟨_,read_wire es,h⟩,rfl⟩

theorem in_grammar (i : Fin k) (rs : List (Round k)) : program rs∈syntaxLang i := by
  rw [syntax_image];exact ⟨_,(distributed _).mp (parse_instructions rs) i,rfl⟩

theorem in_lookup (a : Address k) (rs : List (Round k)) :
    program rs∈keyLang a ↔ (addresses rs).foldl (gate a) (some false) ≠ none := by
  rw [keyLang,binary_image]
  change toBits _∈_ ↔ _
  have pull {S : Set (List Token)} {ts} : toBits ts∈toBits '' S ↔ ts∈S := by
    constructor
    · rintro ⟨ys,h,eq⟩;obtain rfl := bits_inj eq;exact h
    · exact fun h => ⟨_,h,rfl⟩
  refine pull.trans ?_
  change (lookupDFA _).evalFrom (some (false,.eq,.index 0)) _ ≠ none ↔ _
  have h := lookup_stream a rs (some false)
  simp only [Option.map_some] at h
  rw [h]
  simp [addresses]

theorem core_spec (w : Word) : w∈core k ↔
    ∃ rs : List (Round k),w=program rs ∧ Safe (fun _ => false) (addresses rs) := by
  constructor
  · intro h
    have grammar_ (i : Fin k) : w∈syntaxLang i := h _ (Or.inl ⟨i,rfl⟩)
    have init := grammar_ 0
    rw [syntax_image] at init
    obtain ⟨es,yes,rfl⟩ := init
    have all : ∀ i, es∈(parser (distinguish i)).accepts := by
      intro i
      have g := grammar_ i
      rw [syntax_image] at g
      obtain ⟨es',acc,eq⟩ := g
      obtain rfl := wire_inj (bits_inj eq)
      exact acc
    obtain ⟨rs,rfl⟩ := event_parse es ((distributed es).mpr all)
    exact ⟨rs,rfl,(safe_iff _ _).mpr (fun a => (in_lookup a rs).mp (h _ (Or.inr ⟨a,rfl⟩)))⟩
  · rintro ⟨rs,rfl,ok⟩ L (⟨i,rfl⟩|⟨a,rfl⟩)
    · exact in_grammar _ _
    · exact (in_lookup a rs).mpr ((safe_iff _ _).mp ok a)

theorem core_finite : (core k).Finite := by
  letI : DecidableEq (Address k) := LinearOrder.toDecidableEq
  refine ((List.finite_length_lt (Round k) (Fintype.card (Lex (Address k→Bool)))).image program).subset ?_
  intro w h;obtain ⟨rs,rfl,safe⟩ := (core_spec _).mp h
  have len := length_bound _ safe
  refine ⟨rs,?_,rfl⟩
  change rs.length<_
  simp only [addresses,List.length_map] at len
  have smaller := (Nat.le_add_left rs.length _).trans_lt len
  exact smaller

def eventBit : Event k→Option Bool
  | .payload b => some b
  | _ => none

theorem payloads (rs : List (Round k)) : (rs.flatMap instEvents).filterMap eventBit=rs.map Prod.snd := by
  have erase (xs : List (Fin k×Fin k)) : (eventsFor xs).filterMap eventBit=[] := by
    induction xs with | nil => rfl | cons p ps ih => cases p;simp [eventsFor,eventBit] at *;exact ih
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [instEvents,erase,ih,eventBit]

theorem bits_unique {rs ss : List (Round k)} (eq : program rs=program ss) : rs.map Prod.snd=ss.map Prod.snd := by
  simpa [payloads] using congrArg (List.filterMap eventBit) (wire_inj (bits_inj eq))

def repeatAddr (a : Address k) (n : ℕ) : List (Round k) := List.replicate n ((tableEquiv k).symm a,false)

theorem repeat_inj (a : Address k) : Function.Injective (fun n => program (repeatAddr a n)) := by
  intro i j eq;simpa [repeatAddr] using congrArg List.length (bits_unique eq)

theorem grammar_infinite (i : Fin k) : (syntaxLang i).Infinite := by
  let a := tableEquiv k (fun _ => 0)
  apply (Set.infinite_range_of_injective (repeat_inj a)).mono
  rintro _ ⟨n,rfl⟩;exact in_grammar i _

theorem repeat_key {a v : Address k} (neq : a≠v) (n : ℕ) : program (repeatAddr a n)∈keyLang v := by
  rw [in_lookup]
  have go (m : ℕ) : ((List.replicate m a).foldl (gate v) (some false))=some false := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.foldl_cons];by_cases l : a<v <;> simpa [gate,l,neq] using ih
  simp [addresses,repeatAddr,go]

theorem lookup_infinite (two : 2≤k) (v : Address k) : (keyLang v).Infinite := by
  have size : 1<Fintype.card (Address k) := by rw [address_card];exact lt_of_lt_of_le (by omega : 1<k) (Nat.le_self_pow (by omega) k)
  haveI := Fintype.one_lt_card_iff_nontrivial.mp size
  obtain ⟨a,neq⟩ := exists_ne v
  apply (Set.infinite_range_of_injective (repeat_inj a)).mono
  rintro _ ⟨n,rfl⟩;exact repeat_key neq n

theorem same_twice (a : Address k) : program (repeatAddr a 2) ∉ keyLang a := by
  rw [in_lookup];simp [repeatAddr,addresses,List.replicate_succ,gate]

theorem distinct_keys : Function.Injective (keyLang (k:=k)) := by
  intro a v eq
  by_contra ne
  exact same_twice a (eq ▸ repeat_key ne 2)

end AutomataGeneration

end

section

namespace AutomataGeneration

def scanEquiv (k : ℕ) : Scan k ≃ (Fin k ⊕ Option (Fin k)) where
  toFun | .index i => .inl i | .value n => .inr n
  invFun | .inl i => .index i | .inr n => .value n
  left_inv := by intro x;cases x <;> rfl
  right_inv := by intro x;cases x <;> rfl

variable {k : ℕ} [NeZero k]

theorem subset_bounded (two : 2≤k) : collection k ⊆ family (100*k) := by
  rintro L (⟨i,rfl⟩|⟨a,rfl⟩)
  · refine bounded_mem ?_ _ (grammar_infinite i)
    have eq : Fintype.card (Stage Bool)=7 := by decide
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,eq];omega
  · refine bounded_mem ?_ _ (lookup_infinite two a)
    change Fintype.card (Option ((Option (Bool × Ordering × Scan k))×Fin 5))≤_
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_option,Fintype.card_prod,Fintype.card_prod,Fintype.card_congr (scanEquiv k)]
    have eq : Fintype.card Ordering=3 := by decide
    simp [eq];omega

theorem collection_finite : (collection k).Finite := (Set.finite_range _).union (Set.finite_range _)

theorem collection_size : k^k≤(collection k).ncard ∧ (collection k).ncard≤k^k+k := by
  have keys : (Set.range (keyLang (k:=k))).ncard=k^k := by
    rw [Set.ncard_range_of_injective distinct_keys,Nat.card_eq_fintype_card,address_card]
  have upper : (Set.range (syntaxLang (k:=k))).ncard≤k := by
    have le := Set.ncard_image_le (f:=syntaxLang (k:=k)) (s:=Set.univ)
    simpa using le
  refine ⟨?_,?_⟩
  · rw [←keys];exact Set.ncard_le_ncard Set.subset_union_right collection_finite
  · have le := Set.ncard_union_le (Set.range (syntaxLang (k:=k))) (Set.range (keyLang (k:=k)))
    unfold collection;omega

def giveBits (xs : List (Address k)) (f : Fin xs.length→Bool) : List (Round k) :=
  List.ofFn (fun i => ((tableEquiv k).symm xs[i],f i))

theorem give_addrs (xs : List (Address k)) (f : Fin xs.length→Bool) : addresses (giveBits xs f)=xs := by
  simp [giveBits,addresses,List.map_ofFn,Function.comp_def]

theorem give_payload (xs : List (Address k)) (f : Fin xs.length→Bool) :
    (giveBits xs f).map Prod.snd=List.ofFn f := by simp [giveBits,List.map_ofFn,Function.comp_def]

theorem many_outputs : 2^(2^(k^k)-1) ≤ (core k).ncard := by
  classical
  let sorted := (Finset.univ : Finset (Address k)).sort (·≤·)
  let xs := tour sorted
  have order : sorted.Pairwise (·<·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have safe : Safe (fun _ => false) xs := tour_safe _ order _ (by simp)
  have len : xs.length+1=2^(k^k) := by simpa [xs,sorted,address_card] using tour_length sorted
  let vary := fun bits : Fin xs.length→Bool => program (giveBits xs bits)
  have inj : Function.Injective vary := by
    intro f g h
    have eq := bits_unique h
    simp only [give_payload] at eq
    exact List.ofFn_injective eq
  have inc : Set.range vary⊆core k := by
    rintro _ ⟨bits,rfl⟩
    exact (core_spec _).mpr ⟨_,rfl,by simpa [give_addrs] using safe⟩
  have le := Set.ncard_le_ncard inc core_finite
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card] at le
  simpa [show 2^(k^k)-1=xs.length by omega] using le

theorem sample_lower (two : 2≤k) : 2^(2^(k^k)-1)<complexity (100*k) := by
  classical
  have yes : Generates (family (100*k)) (complexity (100*k)) := Nat.sInf_mem (s:={m | Generates (family (100*k)) m}) ⟨_,uniform_upper _⟩
  obtain ⟨rule,good⟩ := yes
  let S := (core_finite (k:=k)).toFinset
  have card : S.card=(core k).ncard := (Set.ncard_eq_toFinset_card _ core_finite).symm
  by_contra! small
  have big : complexity (100*k)≤S.card := small.trans (card ▸ many_outputs)
  have inside (L) (h : L∈collection k) : (S : Set Word)⊆L :=
    fun w hx => (core_finite.mem_toFinset.mp hx) L h
  have all (L) (h : L∈collection k) := good S big L (subset_bounded two h) (inside L h)
  have fresh : rule S ∉ S := (all _ (Or.inl ⟨(0 : Fin k),rfl⟩)).2
  exact fresh (core_finite.mem_toFinset.mpr (fun L h => (all L h).1))

/-- Explicit two-sided complexity bounds and exponential-in-k-log-k
family size on a fixed binary alphabet. All members have at most 100k states. -/
theorem binary_family_scale (two : 2≤k) : ∃ F : Set Lang,
    F.Finite ∧ F ⊆ family (100*k) ∧ k^k ≤ F.ncard ∧ F.ncard≤k^k+k ∧
    {w : Word | ∀ L∈F,w∈L}.Finite ∧ 2^(2^(k^k)-1) ≤ {w : Word | ∀ L∈F,w∈L}.ncard :=
  ⟨collection k,collection_finite,subset_bounded two,collection_size.1,collection_size.2,core_finite,many_outputs⟩

end AutomataGeneration

end

section

namespace AutomataGeneration

theorem complexity_mono : Monotone complexity := by
  intro a b ab
  have sub : family a⊆family b := by
    rintro L ⟨inf,M,rfl⟩
    exact bounded_mem (by simpa using ab) M inf
  obtain ⟨rule,good⟩ := (Nat.sInf_mem (s:={m | Generates (family b) m}) ⟨_,uniform_upper b⟩)
  apply Nat.sInf_le
  exact ⟨rule,fun S big L h => good S big L (sub h)⟩

/-- Numeric form of the double-logarithmic asymptotic:
the double logarithm lies between s to a linear power and s to a
linear power. The family lower bound uses only two input letters. -/
theorem binary_complexity (s : ℕ) (large : 40000≤s) :
    2^(2^(s^(s/500))) ≤ complexity s ∧ complexity s ≤ 2^(2^(s^(5*s))) := by
  let k := s/100
  have two : 2≤k := by dsimp [k];omega
  haveI : NeZero k := ⟨by omega⟩
  have sq : s≤k^2 := by
    have cap : s≤100*k+99 := by dsimp [k];omega
    have lo : 400≤k := by dsimp [k];omega
    nlinarith [Nat.mul_le_mul_right k lo]
  have lt : 2*(s/500)<k := by dsimp [k];omega
  have exp : s^(s/500) < k^k := by
    calc s^(s/500) ≤ (k^2)^(s/500) := Nat.pow_le_pow_left sq _
         _ = k^(2*(s/500)) := (Nat.pow_mul ..).symm
         _ < k^k := Nat.pow_lt_pow_right (by omega) lt
  have ex2 : 2^(s^(s/500)) < 2^(k^k) := Nat.pow_lt_pow_right (by decide) exp
  refine ⟨?_,?_⟩
  · have mono := complexity_mono (show 100*k ≤ s by dsimp [k];omega)
    exact (Nat.pow_le_pow_right (by decide) (show 2^(s^(s/500)) ≤ 2^(k^k)-1 by omega)).trans ((sample_lower two).le.trans mono)
  · refine (complexity_upper s).trans (Nat.pow_le_pow_right (by decide) ?_)
    let D := s^(2*s)*s*2^s
    have own : s≤2^s := s.lt_two_pow_self.le
    have short : s*D≤s^(5*s) := by
      have twoPow := Nat.pow_le_pow_left (show 2≤s by omega) s
      calc
        s*D ≤ s*(s^(2*s)*s*s^s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ twoPow)
        _ = s^(2*s+2+s) := by rw [pow_add,pow_add,pow_two];ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc s^D ≤ (2^s)^D := Nat.pow_le_pow_left own _
         _ = 2^(s*D) := (Nat.pow_mul ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) short

theorem logMonotone : Monotone Nat.log2 := by
  intro x y le
  by_cases e : x=0
  · simp [e]
  · exact (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le e).trans le)

theorem binary_log_scale (s : ℕ) (large : 40000≤s) :
    s^(s/500) ≤ (complexity s).log2.log2 ∧ (complexity s).log2.log2 ≤ s^(5*s) ∧
    (s/500)*s.log2 ≤ (complexity s).log2.log2.log2 ∧
      (complexity s).log2.log2.log2 ≤ (5*s)*(s.log2+1) := by
  obtain ⟨low,high⟩ := binary_complexity s large
  have lower : s^(s/500) ≤ (complexity s).log2.log2 := by simpa only [Nat.log2_two_pow] using logMonotone (logMonotone low)
  have upper : (complexity s).log2.log2 ≤ s^(5*s) := by simpa only [Nat.log2_two_pow] using logMonotone (logMonotone high)
  have nz : s≠0 := by omega
  have l := Nat.pow_le_pow_left (Nat.log2_self_le nz) (s/500)
  have h := Nat.pow_le_pow_left ((Nat.log2_lt nz).mp (Nat.lt_succ_self s.log2)).le (5*s)
  rw [←Nat.pow_mul] at l h
  refine ⟨lower,upper,?_,?_⟩
  · simpa only [Nat.log2_two_pow,Nat.mul_comm s.log2] using logMonotone (l.trans lower)
  · simpa only [Nat.log2_two_pow,Nat.mul_comm (s.log2+1)] using logMonotone (upper.trans h)

end AutomataGeneration

end
