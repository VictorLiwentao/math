module

public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Iterate
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Denumerable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

section

namespace PushdownClock
abbrev Row := List Bool

/-- When an active mark is first seen, erase it. Every cell generates two
cells. One copy of every subsequent mark survives. -/
def expand : Bool → Row → Row
  | _,[] => []
  | past,b::r => (past && b)::false::expand (past || b) r

def step (w : Row) : Row :=
  if true ∈ w then (expand false w).reverse else List.replicate w.length true

theorem expand_length (p : Bool) (r : Row) : (expand p r).length = 2*r.length := by
  induction r generalizing p with
  | nil => rfl
  | cons b r ih => simp [expand,ih];omega

theorem expand_count (r : Row) (p : Bool) :
    (expand p r).count true = if p then r.count true else r.count true-1 := by
  induction r generalizing p with
  | nil => cases p <;> rfl
  | cons b r ih => cases p <;> cases b <;> simp [expand,ih,List.count_cons] <;> omega

def idle (r : Row) : Prop := true ∉ r
instance (r : Row) : Decidable (idle r) := inferInstanceAs (Decidable (true ∉ r))

theorem step_work {r : Row} (h : ¬ idle r) :
    (step r).length = 2*r.length ∧ (step r).count true + 1 = r.count true := by
  have yes : true ∈ r := Classical.not_not.mp h
  have pos : 0 < r.count true := List.count_pos_iff.mpr yes
  simp [step,yes,expand_length,expand_count]

theorem step_idle {r : Row} (h : idle r) :
    (step r).length=r.length ∧ (step r).count true=r.length := by simp [step,show true∉r from h]

theorem work_run (r : Row) (s : ℕ) (le : s ≤ r.count true) :
    (step^[s] r).length = 2^s*r.length ∧ (step^[s] r).count true + s = r.count true := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨len,mark⟩ := ih (Nat.le_of_succ_le le)
    have pos : 0 < (step^[s] r).count true := by omega
    obtain ⟨two,dec⟩ := step_work (show ¬ idle (step^[s] r) from fun no => no (List.count_pos_iff.mp pos))
    rw [Function.iterate_succ_apply']
    exact ⟨by rw [two,len,pow_succ];ring,by omega⟩

def initial : Row := [false,false]
def row (s : ℕ) := step^[s] initial

theorem row_add (i j : ℕ) : row (i+j) = step^[j] (row i) := by
  simp only [row,Nat.add_comm i j,Function.iterate_add_apply]

def tick : ℕ → ℕ
  | 0 => 0
  | j+1 => tick j + 1 + (row (tick j)).length

def size (j : ℕ) := (row (tick j)).length

theorem phase (j : ℕ) : idle (row (tick j)) ∧ 2 ≤ size j ∧
    size (j+1) = 2^(size j)*size j := by
  suffices raw : ∀ j, idle (row (tick j)) ∧ 2 ≤ size j by
    have start := (raw j).1
    have h := step_idle start
    have w := work_run (step (row (tick j))) (size j) h.2.ge
    have atEnd : row (tick (j+1)) = step^[size j] (step (row (tick j))) := by
      rw [tick,row_add,row_add];rfl
    exact ⟨start,(raw j).2,by change (row (tick (j+1))).length=_;rw [atEnd,w.1,h.1];rfl⟩
  intro i
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨no,lower⟩ := ih
    have h := step_idle no
    obtain ⟨len,mark⟩ := work_run (step (row (tick i))) (size i) h.2.ge
    have atEnd : row (tick (i+1)) = step^[size i] (step (row (tick i))) := by
      rw [tick,row_add,row_add];rfl
    have nzero : (step^[size i] (step (row (tick i)))).count true=0 := by
      have hmark : (step (row (tick i))).count true = size i := h.2
      omega
    refine ⟨?_,?_⟩
    · unfold idle;rw [atEnd];exact fun mem => Nat.ne_of_gt (List.count_pos_iff.mpr mem) nzero
    · change 2 ≤ (row (tick (i+1))).length
      rw [atEnd,len,h.1]
      exact lower.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem tick_grows : StrictMono tick := strictMono_nat_of_lt_succ (fun j => by rw [tick]; omega)

theorem size_grows : StrictMono size := strictMono_nat_of_lt_succ (fun j => by
  obtain ⟨_,low,eq⟩ := phase j
  rw [eq]
  have h : 2 ≤ 2^(size j) := by exact le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  nlinarith)

theorem idle_between (j k : ℕ) (hk : k < size j) : ¬ idle (row (tick j + 1 + k)) := by
  have h := step_idle (phase j).1
  have le : k ≤ (step (row (tick j))).count true := by rw [h.2];exact hk.le
  have w := (work_run _ k le).2
  rw [row_add,row_add]
  change ¬ idle (step^[k] (step (row (tick j))))
  intro no
  have z := List.count_eq_zero.mpr no
  have hmark : (step (row (tick j))).count true = size j := h.2
  omega

theorem idle_iff (s : ℕ) : idle (row s) ↔ ∃ j,tick j=s := by
  refine ⟨?_,fun ⟨j,eq⟩ => eq ▸ (phase j).1⟩
  intro h
  let j := Nat.find (show ∃ j,s < tick (j+1) from ⟨s,(Nat.lt_succ_self _).trans_le (tick_grows.id_le _)⟩)
  have end_ : s < tick (j+1) := Nat.find_spec (show ∃ j,s < tick (j+1) from ⟨s,(Nat.lt_succ_self _).trans_le (tick_grows.id_le _)⟩)
  have begin_ : tick j ≤ s := by
    cases e : j with
    | zero => simp [tick]
    | succ i =>
      have px : ¬ s < tick (i+1) := Nat.find_min
        (show ∃ j,s < tick (j+1) from ⟨s,(Nat.lt_succ_self _).trans_le (tick_grows.id_le _)⟩) (by change i<j;omega)
      omega
  refine ⟨j,?_⟩
  by_contra ne
  have e : tick j+1+(s-(tick j+1))=s := by omega
  have lt : s-(tick j+1)<size j := by change s<tick j+1+size j at end_; omega
  exact idle_between _ _ lt (by rwa [e])

end PushdownClock

end

section

namespace PushdownClock

inductive Cell | sleep | off | on deriving DecidableEq
instance : Fintype Cell := ⟨{.sleep,.off,.on},fun c => by cases c <;> simp⟩
abbrev Tok := Option Cell
abbrev Word := List Tok
def val : Cell → Bool := fun c => decide (c=Cell.on)
def wire (r : Row) := if idle r then List.replicate r.length Cell.sleep else r.map (fun b => bif b then Cell.on else Cell.off)
def chunk (r : List Cell) : Word := r.map some ++ [none]
def encode (xs : List (List Cell)) : Word := xs.flatMap chunk

theorem values (r : Row) : (wire r).map val = r := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    by_cases no : true∈r
    · simp [wire,idle,no] at *
      cases b <;> simp_all [val,List.map_map,Function.comp_def]
    · have eq : r = List.replicate r.length false := List.eq_replicate_of_mem (fun x hx => by cases x <;> simp_all)
      rw [eq]
      cases b <;> simp [wire,idle,val,List.replicate_succ]

theorem wire_length (r : Row) : (wire r).length=r.length := by unfold wire; split <;> simp

structure Shape where
  sleep : Bool
  off : Bool
  on_ : Bool
  len : Fin 4
  deriving DecidableEq, Fintype

def empty : Shape := ⟨false,false,false,0⟩
def shape (r : List Cell) : Shape :=
  ⟨decide (Cell.sleep∈r),decide (Cell.off∈r),decide (Cell.on∈r),⟨min 3 r.length,by omega⟩⟩

def addCell (s : Shape) (c : Cell) : Shape :=
  ⟨s.sleep || decide (c=.sleep),s.off || decide (c=.off),s.on_ || decide (c=.on),
    ⟨min 3 (s.len.val+1),by omega⟩⟩

theorem shape_append (r : List Cell) (c : Cell) : shape (r++[c]) = addCell (shape r) c := by
  cases c <;> simp [shape,addCell,Shape.mk.injEq,or_comm] <;> omega

def well (s : Shape) :=
  (s.sleep && !s.off && !s.on_) || (!s.sleep && s.on_)

theorem sound_row {r : List Cell} (h : well (shape r) = true) :
    r=wire (r.map val) ∧ (r.map val)≠[] ∧ ((shape r).sleep=true ↔ idle (r.map val)) := by
  by_cases rest : Cell.on ∈ r
  · have notSleep : Cell.sleep ∉ r := by simpa [well,shape,rest] using h
    have on : true ∈ r.map val := List.mem_map.mpr ⟨Cell.on,rest,rfl⟩
    have live : ¬ idle (r.map val) := fun no => no on
    refine ⟨?_,fun eq => by simp [eq] at on,by simp [shape,notSleep,live]⟩
    simp only [wire,ite_eq_right live,List.map_map]
    symm
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id r); intro c hc
    cases c <;> simp_all [val]
  · have both : Cell.sleep∈r ∧ Cell.off∉r := by simpa [well,shape,rest] using h
    have only : ∀ c∈r,c=Cell.sleep := by intro c hc; cases c <;> simp_all
    have eq := List.eq_replicate_of_mem only
    have idle' : idle (r.map val) := by
      intro mem
      obtain ⟨c,hr,hc⟩ := List.mem_map.mp mem
      simpa [only c hr,val] using hc
    refine ⟨by simpa [wire,idle'] using eq,?_,by simp [shape,both,idle']⟩
    intro e
    have n : r=[] := List.map_eq_nil_iff.mp e
    simp [n] at both

theorem well_wire (r : Row) (pos : r≠[]) : well (shape (wire r))=true := by
  by_cases no : idle r
  · have len : 0<r.length := List.length_pos_iff.mpr pos
    simp [well,shape,wire,no,List.mem_replicate,len.ne']
  · have h : true∈r := Classical.not_not.mp no
    have on : Cell.on ∈ wire r := by
      rw [wire,ite_eq_right no]; exact List.mem_map.mpr ⟨true,h,rfl⟩
    have never : Cell.sleep ∉ wire r := by
      rw [wire,ite_eq_right no]
      rintro hit
      obtain ⟨v,_,e⟩ := List.mem_map.mp hit
      cases v <;> contradiction
    simp [well,shape,on,never]

/-- Every word has a unique list of terminated rows followed by an unterminated tail. -/
theorem split_word (w : Word) : ∃ R : List (List Cell), ∃ r : List Cell,w=encode R++r.map some := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨R,r,rfl⟩ := ih
    cases x with
    | none => exact ⟨R++[r],[],by simp [encode,chunk,List.append_assoc]⟩
    | some c => exact ⟨R,r++[c],by simp [List.append_assoc]⟩

theorem read_a_row (r s : List Cell) {ys zs : Word} (h : chunk r++ys=chunk s++zs) : r=s ∧ ys=zs := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => simpa [chunk] using h
    | cons => simp [chunk] at h
  | cons c r ih =>
    cases s with
    | nil => simp [chunk] at h
    | cons d s =>
      obtain ⟨eq,e⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih s e
      exact ⟨by simp_all,rfl⟩

theorem encode_inj : Function.Injective encode := by
  intro rs ss e
  induction rs generalizing ss with
  | nil => cases ss with | nil => rfl | cons s xs => simp [encode,chunk] at e
  | cons r rs ih =>
    cases ss with
    | nil => simp [encode,chunk] at e
    | cons s ss =>
      obtain ⟨rfl,h⟩ := read_a_row r s (ys:=encode rs) (zs:=encode ss) e
      exact congrArg (r :: ·) (ih h)

end PushdownClock

end

section

namespace PushdownClock

def allowed (first : Bool) (s : Shape) := well s && (!first || (s.sleep && decide (s.len.val=2)))

def syntaxStep : Option (Bool × Bool × Shape) → Tok → Option (Bool × Bool × Shape)
  | none,_ => none
  | some (first,last,s),some c => some (first,last,addCell s c)
  | some (first,_,s),none => if allowed first s then some (false,s.sleep,empty) else none

def grammar : DFA Tok (Option (Bool × Bool × Shape)) where
  start := some (true,false,empty)
  step := syntaxStep
  accept := {some (false,true,empty)}

theorem syntax_digits (f l : Bool) (a r : List Cell) :
    grammar.evalFrom (some (f,l,shape a)) (r.map some) = some (f,l,shape (a++r)) := by
  induction r generalizing a with
  | nil => simp [DFA.evalFrom]
  | cons c r ih => simpa [List.append_assoc,shape_append,grammar,syntaxStep] using ih (a++[c])

theorem syntax_row (f l : Bool) (r : List Cell) :
    grammar.evalFrom (some (f,l,empty)) (chunk r) =
      if allowed f (shape r) then some (false,(shape r).sleep,empty) else none := by
  rw [chunk,DFA.evalFrom_of_append]
  change grammar.evalFrom (grammar.evalFrom (some (f,l,shape [])) _) [none] = _
  rw [syntax_digits,List.nil_append];rfl

theorem syntax_reject (w : Word) : grammar.evalFrom none w = none := by
  induction w with | nil => rfl | cons c w ih => cases c <;> exact ih

def syntaxRows (f l : Bool) : List (List Cell) → Prop
  | [] => f=false ∧ l=true
  | r::rs => allowed f (shape r)=true ∧ syntaxRows false (shape r).sleep rs

theorem syntax_word (f l : Bool) (xs : List (List Cell)) (end_ : List Cell) :
    grammar.evalFrom (some (f,l,empty)) (encode xs ++ end_.map some) ∈ grammar.accept ↔
      syntaxRows f l xs ∧ end_=[] := by
  induction xs generalizing f l with
  | nil =>
    change grammar.evalFrom (some (f,l,shape [])) (end_.map some) = some (false,true,empty) ↔ _
    rw [syntax_digits,List.nil_append]
    have eq : shape end_=empty ↔ end_=[] := by
      constructor
      · intro h
        have z := congrArg (fun s : Shape => s.len.val) h
        change min 3 end_.length = 0 at z
        exact List.length_eq_zero_iff.mp (by omega)
      · rintro rfl;rfl
    simp [syntaxRows,eq,and_assoc]
  | cons r xs ih =>
    change grammar.evalFrom _ ((chunk r++encode xs) ++ _) ∈ _ ↔ _
    rw [List.append_assoc,DFA.evalFrom_of_append,syntax_row]
    cases h : allowed f (shape r)
    · simp [h,syntaxRows,syntax_reject];simp [grammar]
    · simpa [h,syntaxRows] using ih false (shape r).sleep

theorem row_initial {r : List Cell} (ok : allowed true (shape r)=true) : r=wire initial := by
  have hh : well (shape r) = true ∧ (shape r).sleep=true ∧ (shape r).len.val=2 := by simpa [allowed] using ok
  obtain ⟨hw,_,hs⟩ := sound_row hh.1
  have idle' := hs.mp hh.2.1
  have len : r.length=2 := by have := hh.2.2; change min 3 r.length=2 at this; omega
  calc r = wire (r.map val) := hw
       _ = List.replicate 2 Cell.sleep := by simp [wire,idle',len]
       _ = wire initial := rfl

theorem wire_allowed (f : Bool) (r : Row) (pos : r≠[]) (init : f=true → r=initial) :
    allowed f (shape (wire r))=true := by
  cases f with
  | false => simp [allowed,well_wire r pos]
  | true => rw [init rfl];decide

end PushdownClock

end

section

namespace PushdownClock

inductive Op (Γ : Type)
  | keep | push (xs : List Γ) | pop (x : Γ) | empty

def perform {Γ : Type} [DecidableEq Γ] (s : List Γ) : Op Γ → Option (List Γ)
  | .keep => some s
  | .push xs => some (xs++s)
  | .pop x => s.head?.bind fun y => if x=y then some s.tail else none
  | .empty => if s=[] then some [] else none

/-- A real-time deterministic pushdown automaton. Each input symbol selects
a finite-control transition and a bounded stack operation. A failed pop or
empty-stack test rejects. Final-state acceptance allows nonempty stacks. -/
structure Machine (Q Γ : Type) where
  start : Q
  next : Q → Tok → Option (Q × Op Γ)
  accept : Set Q

def Machine.advance {Q Γ} [DecidableEq Γ] (M : Machine Q Γ) (c : Option (Q × List Γ)) (a : Tok) :=
  c.bind fun (q,s) => (M.next q a).bind fun (r,o) => (perform s o).map fun t => (r,t)

def Machine.run {Q Γ} [DecidableEq Γ] (M : Machine Q Γ) (w : Word) (c : Option (Q × List Γ)) :=
  w.foldl M.advance c

def Machine.lang {Q Γ} [DecidableEq Γ] (M : Machine Q Γ) : Set Word :=
  {w | ∃ q∈M.accept, ∃ s, M.run w (some (M.start,[]))=some (q,s)}

def DP (L : Set Word) := ∃ (Q Γ : Type), Nonempty (Fintype Q) ∧ Nonempty (Fintype Γ) ∧
  ∃ dec : DecidableEq Γ, ∃ M : Machine Q Γ, @Machine.lang Q Γ dec M=L

theorem dead {Q Γ} [DecidableEq Γ] (M : Machine Q Γ) (w : Word) : M.run w none=none := by
  induction w with | nil => rfl | cons x w ih => exact ih

def Machine.withDFA {Q Γ F} (M : Machine Q Γ) (D : DFA Tok F) : Machine (Q × F) Γ where
  start := (M.start,D.start)
  next q a := (M.next q.1 a).map fun (r,o) => ((r,D.step q.2 a),o)
  accept := {q | q.1∈M.accept ∧ q.2∈D.accept}

theorem product_run {Q Γ F} [DecidableEq Γ] (M : Machine Q Γ) (D : DFA Tok F) (w : Word)
    (q : Option (Q × List Γ)) (f : F) :
    (M.withDFA D).run w (q.map (fun (r,s) => ((r,f),s))) =
      (M.run w q).map (fun (r,s) => ((r,D.evalFrom f w),s)) := by
  induction w generalizing q f with
  | nil => rfl
  | cons a w ih =>
    cases q with
    | none => simp [dead]
    | some q =>
      obtain ⟨r,s⟩ := q
      have h := ih (M.advance (some (r,s)) a) (D.step f a)
      simpa [Machine.run,List.foldl_cons,DFA.evalFrom,Machine.advance,Machine.withDFA,Option.bind_map,Function.comp_def] using h

theorem product_lang {Q Γ F} [DecidableEq Γ] (M : Machine Q Γ) (D : DFA Tok F) :
    (M.withDFA D).lang = M.lang ∩ D.accepts := by
  ext w
  have eq := product_run M D w (some (M.start,[])) D.start
  change (M.withDFA D).run w (some ((M.start,D.start),[])) = _ at eq
  constructor
  · rintro ⟨⟨q,f⟩,⟨hq,hf⟩,s,hs⟩
    change (M.withDFA D).run w (some ((M.start,D.start),[]))=_ at hs
    rw [eq] at hs
    obtain ⟨⟨r,t⟩,e,h⟩ := Option.map_eq_some_iff.mp hs
    cases h
    exact ⟨⟨_,hq,_,e⟩,hf⟩
  · rintro ⟨⟨q,hq,s,eq'⟩,hd⟩
    exact ⟨(q,D.evalFrom D.start w),⟨hq,hd⟩,s,by change (M.withDFA D).run w (some ((M.start,D.start),[]))=_;simpa [eq'] using eq⟩

inductive Mode | save | test | skip deriving DecidableEq
instance : Fintype Mode := ⟨{.save,.test,.skip},fun c => by cases c <;> simp⟩

def emit (p : Bool) : Cell → List Bool
  | .sleep => [true]
  | .off => [false,false]
  | .on => [p,false]

def transduce (p : Bool) : List Cell → List Bool
  | [] => []
  | c::rs => emit p c ++ transduce (p || decide (c=.on)) rs

def parityMachine (initialMode : Mode) : Machine (Mode × Bool) Bool where
  start := (initialMode,false)
  next s t := some (match s.1,t with
    | .save,some c => ((.save,s.2 || decide (c=.on)),.push (emit s.2 c).reverse)
    | .test,some c => ((.test,false),.pop (val c))
    | .skip,some _ => ((.skip,false),.keep)
    | .save,none => ((.test,false),.keep)
    | .test,none => ((.save,false),.empty)
    | .skip,none => ((.save,false),.keep))
  accept := Set.univ

theorem cell_save (m : Mode) (r : List Cell) (s : List Bool) (p : Bool) :
    ∃ b, (parityMachine m).run (r.map some) (some ((.save,p),s)) =
      some ((.save,b),(transduce p r).reverse++s) := by
  induction r generalizing s p with
  | nil => exact ⟨p,rfl⟩
  | cons c r ih =>
    obtain ⟨b,h⟩ := ih ((emit p c).reverse++s) (p || decide (c=.on))
    refine ⟨b,?_⟩
    change (parityMachine m).run (r.map some) (some ((.save,p || decide (c=.on)),(emit p c).reverse++s))=_
    simpa [transduce,List.append_assoc] using h

theorem row_save (m : Mode) (r : List Cell) (s : List Bool) :
    (parityMachine m).run (chunk r) (some ((.save,false),s)) =
    some ((.test,false),(transduce false r).reverse++s) := by
  obtain ⟨b,h⟩ := cell_save m r s false
  simp only [Machine.run,chunk,List.foldl_append]
  change ([none] : Word).foldl _ ((parityMachine m).run (r.map some) (some ((.save,false),s))) = _
  rw [h];rfl

theorem row_test (m : Mode) (r : List Cell) (s : List Bool) :
    (parityMachine m).run (chunk r) (some ((.test,false),s)) =
    if r.map val=s then some ((.save,false),[]) else none := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons c r ih =>
    cases s with
    | nil =>
      change (parityMachine m).run (chunk r) none = _
      simp [dead]
    | cons b s =>
      by_cases e : val c=b
      · subst b
        have yes : (parityMachine m).advance (some ((.test,false),val c::s)) (some c)=some ((.test,false),s) := by simp [Machine.advance,parityMachine,perform]
        change (parityMachine m).run (chunk r) ((parityMachine m).advance _ _) = _
        rw [yes];simpa using ih s
      · have no : (parityMachine m).advance (some ((.test,false),b::s)) (some c)=none := by
          simp [Machine.advance,parityMachine,perform,e]
        change (parityMachine m).run (chunk r) ((parityMachine m).advance _ _) = _
        rw [no,dead];simp [e]

theorem row_skip (m : Mode) (r : List Cell) (s : List Bool) :
    (parityMachine m).run (chunk r) (some ((.skip,false),s))=some ((.save,false),s) := by
  induction r with | nil => rfl | cons c r ih => exact ih

def checks : Mode → List Bool → List (List Cell) → Prop
  | _,_,[] => True
  | .save,s,r::rs => checks .test ((transduce false r).reverse++s) rs
  | .test,s,r::rs => r.map val=s ∧ checks .save [] rs
  | .skip,s,r::rs => checks .save s rs

theorem machine_spec (m : Mode) (rs : List (List Cell)) (phase : Mode) (s : List Bool) :
    ((parityMachine m).run (encode rs) (some ((phase,false),s))).isSome = true ↔ checks phase s rs := by
  induction rs generalizing phase s with
  | nil => cases phase <;> simp [checks,Machine.run,encode]
  | cons r rs ih =>
    change Option.isSome ((chunk r++encode rs).foldl (parityMachine m).advance (some ((phase,false),s)))=true ↔ _
    rw [List.foldl_append]
    change ((parityMachine m).run _ ((parityMachine m).run (chunk r) _)).isSome=true ↔ _
    cases phase with
    | save => rw [row_save,ih];rfl
    | skip => rw [row_skip,ih];rfl
    | test =>
      rw [row_test]
      by_cases e : r.map val=s <;> simp [e,checks,ih,dead]

theorem parity_lang (m : Mode) (rs : List (List Cell)) :
    encode rs ∈ (parityMachine m).lang ↔ checks m [] rs := by
  rw [←machine_spec m rs]
  change (∃ q ∈ Set.univ, ∃ s, _=some (q,s)) ↔ _
  simp [Option.isSome_iff_exists,parityMachine]

end PushdownClock

end

section

namespace PushdownClock

theorem transduce_live (p : Bool) (r : Row) :
    transduce p (r.map (fun b => bif b then Cell.on else Cell.off)) = expand p r := by
  induction r generalizing p with
  | nil => rfl
  | cons b r ih => cases b <;> cases p <;> simp [transduce,emit,expand] <;> simpa using ih _

theorem transduce_sleep (n : ℕ) (p : Bool) : transduce p (List.replicate n .sleep) = List.replicate n true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,transduce,emit,ih]

theorem next_wire (r : Row) : (transduce false (wire r)).reverse=step r := by
  by_cases h : true∈r
  · simp [wire,idle,h,step];simpa using transduce_live false r
  · simp [wire,idle,h,transduce_sleep,step]

def adjacent : List (List Cell) → Prop
  | a::b::rs => b.map val=(transduce false a).reverse ∧ adjacent (b::rs)
  | _ => True

theorem partitions (rs : List (List Cell)) :
    checks .save [] rs ∧ checks .skip [] rs ↔ adjacent rs := by
  induction rs with
  | nil => simp [checks,adjacent]
  | cons a rs ih =>
    cases rs with
    | nil => simp [checks,adjacent]
    | cons b bs =>
      change (_=_ ∧ checks .save [] bs) ∧ checks .save [] (b::bs) ↔ _=_ ∧ adjacent (b::bs)
      rw [←ih]
      simp only [List.append_nil,checks]
      tauto

def lang (m : Mode) : Set Word := ((parityMachine m).withDFA grammar).lang
theorem deterministic (m : Mode) : DP (lang m) :=
  ⟨_,_,⟨inferInstance⟩,⟨inferInstance⟩,inferInstance,_,rfl⟩

theorem common (w : Word) : w∈lang .save ∩ lang .skip ↔
    ∃ rs, w=encode rs ∧ syntaxRows true false rs ∧ adjacent rs := by
  obtain ⟨rs,r,rfl⟩ := split_word w
  simp only [lang,product_lang,Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨h0,ok⟩,h1,_⟩
    obtain ⟨syn,rfl⟩ := (syntax_word true false rs r).mp ok
    simp only [List.map_nil,List.append_nil] at *
    exact ⟨rs,rfl,syn,(partitions rs).mp ⟨(parity_lang _ _).mp h0,(parity_lang _ _).mp h1⟩⟩
  · rintro ⟨xs,eq,syn,adj⟩
    rw [eq]
    obtain ⟨h0,h1⟩ := (partitions xs).mpr adj
    have ok : encode xs ∈ grammar.accepts := by
      change grammar.evalFrom (some (true,false,empty)) (encode xs) ∈ grammar.accept
      simpa using (syntax_word true false xs []).mpr ⟨syn,rfl⟩
    exact ⟨⟨(parity_lang _ _).mpr h0,ok⟩,(parity_lang _ _).mpr h1,ok⟩

theorem row_succ (i : ℕ) : row (i+1) = step (row i) := row_add i 1

theorem row_length_mono : Monotone (fun i => (row i).length) := monotone_nat_of_le_succ fun i => by
  rw [row_succ]; by_cases z : idle (row i)
  · exact (step_idle z).1.ge
  · rw [(step_work z).1];omega

theorem row_nonempty (i : ℕ) : row i ≠ [] := by
  have h := row_length_mono (Nat.zero_le i)
  change 2 ≤ (row i).length at h
  intro e;simp [e] at h

theorem sleep_wire (i : ℕ) : (shape (wire (row i))).sleep=true ↔ idle (row i) := by
  simpa [values] using (sound_row (well_wire _ (row_nonempty i))).2.2

/-- An inclusive length-n+1 prefix of the computation starting at row i. -/
def block (i : ℕ) : ℕ → List (List Cell)
  | 0 => [wire (row i)]
  | n+1 => wire (row i)::block (i+1) n

theorem block_ne (i n) : block i n≠[] := by cases n <;> simp [block]

theorem legal_from (xs : List (List Cell)) (i : ℕ) (f : Bool) (l : Bool)
    (syn : syntaxRows f l (wire (row i)::xs)) (adj : adjacent (wire (row i)::xs)) :
    wire (row i)::xs=block i xs.length ∧ idle (row (i+xs.length)) := by
  induction xs generalizing i f l with
  | nil =>
    exact ⟨rfl,by simpa using (sleep_wire i).mp syn.2.2⟩
  | cons a xs ih =>
    have ok : well (shape a)=true := by simpa [allowed] using syn.2.1
    have e : a=wire (row (i+1)) := by
      rw [(sound_row ok).1,adj.1,next_wire,row_succ]
    subst a
    obtain ⟨list,last⟩ := ih (i+1) false _ syn.2 adj.2
    exact ⟨congrArg (wire (row i)::·) list,by simpa [Nat.add_assoc,Nat.add_comm 1] using last⟩

theorem block_ok (i n : ℕ) (f l : Bool) (first : f=true → i=0) (last : idle (row (i+n))) :
    syntaxRows f l (block i n) ∧ adjacent (block i n) := by
  have ok := wire_allowed f (row i) (row_nonempty i) (fun h => by rw [first h];rfl)
  induction n generalizing i f l with
  | zero => exact ⟨⟨ok,rfl,(sleep_wire i).mpr (by simpa using last)⟩,trivial⟩
  | succ n ih =>
    have next : idle (row ((i+1)+n)) := by simpa [Nat.add_assoc,Nat.add_comm 1] using last
    obtain ⟨syn,adj⟩ := ih (i+1) false (shape (wire (row i))).sleep (by simp) next (wire_allowed false _ (row_nonempty _) (by simp))
    refine ⟨⟨ok,syn⟩,?_⟩
    have eq : (wire (row (i+1))).map val=(transduce false (wire (row i))).reverse := by rw [values,next_wire,row_succ]
    cases n <;> exact ⟨eq,adj⟩

def pulse (j : ℕ) : Word := encode (block 0 (tick j))

theorem common_exact : lang .save ∩ lang .skip = Set.range pulse := by
  ext w
  rw [common]
  constructor
  · rintro ⟨xs,rfl,syn,adj⟩
    cases xs with
    | nil => cases syn.1
    | cons a xs =>
      have e : a=wire (row 0) := row_initial syn.1
      subst a
      obtain ⟨he,hi⟩ := legal_from xs 0 true false syn adj
      obtain ⟨j,eq⟩ := (idle_iff xs.length).mp (by simpa using hi)
      exact ⟨j,by simp [pulse,eq,he]⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨syn,adj⟩ := block_ok 0 (tick j) true false (by simp) (by simpa using (phase j).1)
    exact ⟨_,rfl,syn,adj⟩

end PushdownClock

end

section

namespace PushdownClock
open Filter Topology

theorem exponential (c d : ℕ) : ∀ᶠ n : ℕ in atTop, c*n^d < 2^n := by
  have lim := (tendsto_const_nhds (x := (c : ℝ))).mul (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ)<2))
  have ev := lim.eventually (gt_mem_nhds (show (c : ℝ)*0 < 1 by simp))
  filter_upwards [ev] with n h
  change (c : ℝ)*((n : ℝ)^d/2^n)<1 at h
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem tick_le (j : ℕ) : tick j ≤ size j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨_,low,eq⟩ := phase j
    have four : 4 ≤ 2^(size j) := Nat.pow_le_pow_right (by decide : 0<2) low
    rw [eq]
    change tick j+1+size j ≤ _
    nlinarith

theorem block_last (i n) : (row (i+n)).length+1 ≤ (encode (block i n)).length := by
  induction n generalizing i with
  | zero => simp [encode,block,wire_length,chunk]
  | succ n ih =>
    have h := ih (i+1)
    change _ ≤ (chunk (wire (row i))++encode (block (i+1) n)).length
    rw [List.length_append]
    simpa [Nat.add_assoc,Nat.add_comm 1] using h.trans (Nat.le_add_left _ _)

theorem block_upper (i n) : (encode (block i n)).length ≤ (n+1)*((row (i+n)).length+1) := by
  induction n generalizing i with
  | zero => simp [block,encode,chunk,wire_length]
  | succ n ih =>
    have later := row_length_mono (Nat.le_add_right i (n+1))
    have previous :=  ih (i+1)
    change _ ≤ n.succ.succ*_ 
    change (chunk (wire (row i))++encode (block (i+1) n)).length ≤ _
    simp only [List.length_append,chunk,List.length_map,wire_length,List.length_singleton] 
    rw [Nat.succ_mul]
    have e : i+1+n=i+(n+1) := by omega
    rw [e] at previous
    change (row i).length ≤ (row (i+(n+1))).length at later
    omega

theorem pulse_upper (j) : (pulse j).length ≤ (size j+1)^2 := by
  have h := block_upper 0 (tick j)
  simpa [pulse,pow_two,size] using h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (tick_le j)))

theorem pulse_lower (j) : size j+1≤(pulse j).length := by simpa [pulse,size] using block_last 0 (tick j)

theorem block_length (i n) : (block i n).length=n+1 := by
  induction n generalizing i with | zero => rfl | succ n ih => simp [block,ih]

theorem pulse_inj : Function.Injective pulse := by
  intro i j h
  have e := congrArg List.length (encode_inj h)
  simp only [block_length,Nat.add_right_cancel_iff] at e
  exact tick_grows.injective e

theorem infinite_common : (lang .save ∩ lang .skip).Infinite := by rw [common_exact];exact Set.infinite_range_of_injective pulse_inj

def transcript (j : ℕ) := (List.range (j+1)).map pulse
def inputSize (h : List Word) := 1+(h.map fun w => w.length+1).sum

theorem size_transcript (j) : inputSize (transcript j) ≤ 16*(size j)^3 := by
  let k := size j
  have hk : 2≤k := (phase j).2.1
  have bound : ∀ i≤j, (pulse i).length+1 ≤ (k+1)^2+1 := fun i le =>
    Nat.succ_le_succ ((pulse_upper i).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (size_grows.monotone le)) _))
  have sum_bound : ∀ n≤j+1, ((List.range n).map (fun i => (pulse i).length+1)).sum ≤ n*((k+1)^2+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have z := bound n (by omega)
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul]
      exact Nat.add_le_add h z
  have z := sum_bound (j+1) le_rfl
  have jle : j≤k := size_grows.id_le j
  simp only [inputSize,transcript,List.map_map,Function.comp_def]
  have m := Nat.mul_le_mul_right ((k+1)^2+1) (Nat.succ_le_succ jle)
  change _ ≤ 16*k^3
  nlinarith [show k≤k^2 by nlinarith,show k^2≤k^3 by nlinarith [Nat.mul_le_mul_left (k*k) (show 1≤k by omega)]]

theorem polynomial_gap (c d : ℕ) : ∀ᶠ j : ℕ in atTop,
    ∀ k>j, c*(inputSize (transcript j))^d < (pulse k).length := by
  obtain ⟨N,hN⟩ := (eventually_atTop.1 (exponential (c*16^d) (3*d)))
  apply eventually_atTop.2 ⟨N,?_⟩
  intro j hj k hk
  have bound := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (size_transcript j) d)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc] at bound
  have exp := hN (size j) (hj.trans (size_grows.id_le _))
  have dom : 2^size j ≤ size (j+1) := by
    rw [(phase j).2.2]
    exact Nat.le_mul_of_pos_right _ (by have := (phase j).2.1; omega)
  exact bound.trans_lt (exp.trans_le
    ((dom.trans (size_grows.monotone hk)).trans ((Nat.le_succ _).trans (pulse_lower k))))

end PushdownClock

end

section

namespace PushdownClock
open Finset Filter
open scoped BigOperators

def Complete (L : Set Word) (x : ℕ → Word) := Function.Injective x ∧ Set.range x=L

theorem extend_prefix (L : Set Word) (sub : Set.range pulse⊆L) (T : ℕ) :
    ∃ x, Complete L x ∧ ∀ i<T, x i=pulse i := by
  classical
  let seen := pulse '' (Set.Iio T)
  let tail := L\seen
  have infiniteL : L.Infinite := (Set.infinite_range_of_injective pulse_inj).mono sub
  have inf : tail.Infinite := infiniteL.sdiff ((Set.finite_lt_nat T).image pulse)
  letI : Infinite tail := inf.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ tail) := nonempty_equiv_of_countable
  let x := fun i : ℕ => if i<T then pulse i else ((e (i-T) : tail) : Word)
  have early (i) (hi : i<T) : x i=pulse i := if_pos hi
  refine ⟨x,⟨?_,?_⟩,early⟩
  · intro i j eq
    by_cases a : i<T <;> by_cases b : j<T
    · exact pulse_inj (by simpa [x,a,b] using eq)
    · have he : pulse i=(e (j-T)).val := by simpa [x,a,b] using eq
      exact False.elim ((e (j-T)).property.2 (he ▸ (show pulse i∈seen from ⟨i,a,rfl⟩)))
    · have he : pulse j=(e (i-T)).val := by simpa [x,a,b] using eq.symm
      exact False.elim ((e (i-T)).property.2 (he ▸ (show pulse j∈seen from ⟨j,b,rfl⟩)))
    · have hh : i-T=j-T := e.injective (Subtype.ext (by simpa [x,a,b] using eq))
      omega
  · ext w
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : i<T
      · rw [early i h];exact sub ⟨_,rfl⟩
      · simpa [x,h] using (e (i-T)).property.1
    · intro h
      by_cases s : w∈seen
      · obtain ⟨i,hi,rfl⟩ := s
        exact ⟨_,early i hi⟩
      · let a : tail := ⟨w,h,s⟩
        obtain ⟨i,hi⟩ := e.surjective a
        exact ⟨i+T,by simp [x,show ¬i+T<T by omega,hi,a]⟩

def prefixOf (x : ℕ → Word) (j : ℕ) := (List.range (j+1)).map x

noncomputable def bad (L : Set Word) (h : List Word) (y : Word) : ℚ := by
  classical exact if y∈h ∨ y∉L then 1 else 0

theorem nonnegative (L h y) : 0≤bad L h y := by unfold bad;split <;> norm_num

/-- A bounded fair-coin computation on a fixed transcript unrolls to a
function of a uniformly chosen bit string. Unused final bits can be ignored. -/
abbrev Output (bits : List Word → ℕ) := (h : List Word) → Fin (2^bits h) → Word

noncomputable def cost {bits} (g : Output bits) (L : Set Word) (h : List Word) :=
  (∑ ω : Fin (2^bits h), bad L h (g h ω)) / (2 : ℚ)^(bits h)

noncomputable def mistakes {bits} (g : Output bits) (L : Set Word) (x : ℕ → Word) (T : ℕ) :=
  ∑ j∈range T, cost g L (prefixOf x j)

theorem one_mistake {j : ℕ} (y : Word) (bound : ∀ k>j,y.length<(pulse k).length) :
    1≤ bad (lang .save) (transcript j) y + bad (lang .skip) (transcript j) y := by
  classical
  by_cases hs : y ∈ transcript j
  · simp [bad,hs]
  by_cases s : y∈lang .save
  · have n : y∉lang .skip := by
      intro e
      have mem : y∈Set.range pulse := common_exact ▸ (show y∈lang .save ∩ lang .skip from ⟨s,e⟩)
      obtain ⟨k,rfl⟩ := mem
      have le : k≤j := by by_contra! h;exact (Nat.lt_irrefl _) (bound k h)
      exact hs (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)
    simp [bad,hs,s,n]
  · by_cases t : y ∈ lang .skip <;> simp [bad,hs,s,t]

theorem cost_nonnegative {bits} (g : Output bits) (L h) : 0≤cost g L h :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => nonnegative ..)) (by positivity)

theorem expected_mistake {bits} (g : Output bits) {j} (bound : ∀ ω, ∀ k>j,(g (transcript j) ω).length<(pulse k).length) :
    1 ≤ cost g (lang .save) (transcript j) + cost g (lang .skip) (transcript j) := by
  unfold cost
  rw [←add_div,le_div_iff₀ (by positivity),one_mul,←Finset.sum_add_distrib]
  have e := Finset.sum_le_sum (s:=univ) (fun ω _ => one_mistake _ (bound ω))
  simpa using e

theorem copy_prefix {bits} (g : Output bits) (L : Set Word) {T} (x : ℕ → Word)
    (hx : ∀ i<T,x i=pulse i) : mistakes g L x T=mistakes g L pulse T := by
  apply Finset.sum_congr rfl
  intro j hj
  have lt := Finset.mem_range.mp hj
  have eq : prefixOf x j=prefixOf pulse j := List.map_congr_left (fun i hi => hx i (by have := List.mem_range.mp hi;omega))
  rw [eq]

/-- The same two real-time deterministic context-free languages work for
every polynomial output clock and every randomized generator. -/
theorem fixed_pair : ∃ L₀ L₁ : Set Word, DP L₀ ∧ DP L₁ ∧ (L₀∩L₁).Infinite ∧
    ∀ (bits : List Word → ℕ) (g : Output bits) (c d : ℕ),
    (∀ h ω,(g h ω).length≤c*(inputSize h)^d) → ∃ N, ∀ T,
      ∃ L∈({L₀,L₁} : Set (Set Word)), ∃ x, Complete L x ∧
        ((T-N : ℕ) : ℚ)/2 ≤ mistakes g L x T := by
  classical
  refine ⟨lang .save,lang .skip,deterministic _,deterministic _,infinite_common,?_⟩
  intro bits g c d clock
  obtain ⟨N,hn⟩ := eventually_atTop.1 (polynomial_gap c d)
  refine ⟨N, fun T => ?_⟩
  have lower (j) : (if N≤j then (1:ℚ) else 0) ≤ cost g (lang .save) (transcript j)+cost g (lang .skip) (transcript j) := by
    split
    · rename_i h
      exact expected_mistake g (fun ω k lt => (clock _ ω).trans_lt (hn j h k lt))
    · exact add_nonneg (cost_nonnegative ..) (cost_nonnegative ..)
  have total := Finset.sum_le_sum (s:=range T) (fun j _ => lower j)
  have card : (∑ j∈range T,if N≤j then (1:ℚ) else 0) = ((T-N : ℕ) : ℚ) := by
    clear total
    induction T with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ,ih]
      by_cases he : N≤t
      · rw [if_pos he,show t+1-N=(t-N)+1 by omega];push_cast;rfl
      · simp [he,show t+1-N=0 by omega,show t-N=0 by omega]
  rw [card,Finset.sum_add_distrib] at total
  change _ ≤ mistakes g (lang .save) pulse T+mistakes g (lang .skip) pulse T at total
  have extend (m : Mode) (hm : m=.save ∨ m=.skip) :
      ∃ x,Complete (lang m) x ∧ ∀ i<T,x i=pulse i := by
    apply extend_prefix
    rw [←common_exact]
    rcases hm with rfl|rfl
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  by_cases h : ((T-N:ℕ):ℚ)/2 ≤ mistakes g (lang .save) pulse T
  · obtain ⟨x,hx,e⟩ := extend _ (Or.inl rfl)
    exact ⟨_,by simp,x,hx,by rwa [copy_prefix g _ x e]⟩
  · obtain ⟨x,hx,e⟩ := extend _ (Or.inr rfl)
    exact ⟨lang .skip,by simp,x,hx,by rw [copy_prefix g _ x e];linarith⟩

end PushdownClock

end
