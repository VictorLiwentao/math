module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.WellFounded

@[expose] public section
noncomputable section
namespace HypergraphCodes
open MeasureTheory MeasurableSpace Set Classical
abbrev C := ℕ → ℕ
abbrev Node := List ℕ
variable [CountablyGenerated C]

inductive Expr where
  | empty
  | base (n : ℕ)
  | neg (e : Expr)
  | join (f : ℕ → Expr)

def Expr.denote : Expr → Set C
  | .empty => ∅
  | .base n => natGeneratingSequence C n
  | .neg e => e.denoteᶜ
  | .join f => ⋃ n,(f n).denote

theorem borel_expression {S : Set C} (hS : MeasurableSet S) : ∃ e : Expr,e.denote=S := by
  rw [←generateFrom_natGeneratingSequence C] at hS
  refine generateFrom_induction (range (natGeneratingSequence C)) _ ?_ ?_ ?_ ?_ S hS
  · rintro _ ⟨n,rfl⟩ _; exact ⟨.base n,rfl⟩
  · exact ⟨.empty,rfl⟩
  · rintro s _ ⟨e,rfl⟩; exact ⟨.neg e,rfl⟩
  · intro s _ h; choose e he using h
    exact ⟨.join e,by simp [Expr.denote,he]⟩

def Expr.tag : Expr → ℕ
  | .empty => 0
  | .neg _ => 1
  | .join _ => 2
  | .base n => n+3

def Expr.child : Expr → ℕ → Expr
  | .neg e,0 => e
  | .join f,n => f n
  | _,_ => .empty

def Expr.atNode (e : Expr) : Node → Expr
  | [] => e
  | i::q => (e.child i).atNode q

theorem Expr.atNode_snoc (e : Expr) (q : Node) (i : ℕ) :
    e.atNode (q++[i]) = (e.atNode q).child i := by
  induction q generalizing e with
  | nil => rfl
  | cons n q ih => exact ih _

def Direct (s t : Expr) : Prop :=
  (∃ a,t=.neg a ∧ s=a) ∨ (∃ f,t=.join f ∧ ∃ n,s=f n)

theorem expr_accessible (e : Expr) : Acc Direct e := by
  induction e with
  | empty => exact .intro _ (fun _ h => by rcases h with ⟨_,h,_⟩|⟨_,h,_⟩ <;> cases h)
  | base n => exact .intro _ (fun _ h => by rcases h with ⟨_,h,_⟩|⟨_,h,_⟩ <;> cases h)
  | neg e ih =>
    apply Acc.intro; rintro s (⟨_,h,rfl⟩|⟨_,h,_⟩) <;> cases h
    exact ih
  | join f ih =>
    apply Acc.intro; rintro s (⟨_,h,_⟩|⟨_,h,i,rfl⟩) <;> cases h
    exact ih i

def label (c : C) (q : Node) := c (Encodable.encode q)
def pack (e : Expr) : C := fun n => ((Encodable.decode (α:=Node) n).map (fun q => (e.atNode q).tag)).getD 0

theorem label_pack (e : Expr) (q : Node) : label (pack e) q = (e.atNode q).tag := by simp [label,pack]

def Child (c : C) (s t : Node) : Prop :=
  (label c t=1 ∧ s=t++[0]) ∨ (label c t=2 ∧ ∃ i,s=t++[i])

theorem wf_pack (e : Expr) : WellFounded (Child (pack e)) := by
  apply Subrelation.wf (r:=InvImage Direct e.atNode) _ ((InvImage.wf _ ⟨expr_accessible⟩))
  rintro s t (⟨h,rfl⟩|⟨h,i,rfl⟩) <;> rw [label_pack] at h <;> change Direct _ _
  · rw [Expr.atNode_snoc]
    cases hq : e.atNode t with
    | neg a => exact Or.inl ⟨a,rfl,rfl⟩
    | _ => simp [hq,Expr.tag] at h
  · rw [Expr.atNode_snoc]
    cases hq : e.atNode t with
    | join f => exact Or.inr ⟨f,rfl,i,rfl⟩
    | _ => simp [hq,Expr.tag] at h

abbrev Transcript := Node → Bool

def Answer (c x : C) (v : Transcript) (q : Node) : Prop :=
  (label c q=1 ∧ v (q++[0])=false) ∨
  (label c q=2 ∧ ∃ i,v (q++[i])=true) ∨
  ∃ k,label c q=k+3 ∧ x ∈ natGeneratingSequence C k

def Matches (c x : C) (v : Transcript) := ∀ q,v q=true ↔ Answer c x v q

theorem answer_congr {c x : C} {v w : Transcript} {q : Node}
    (eq : ∀ p,Child c p q → v p=w p) : Answer c x v q ↔ Answer c x w q := by
  unfold Answer
  have h₁ (h : label c q=1) := eq (q++[0]) (Or.inl ⟨h,rfl⟩)
  have h₂ (h : label c q=2) (i : ℕ) := eq (q++[i]) (Or.inr ⟨h,i,rfl⟩)
  grind

theorem transcript_unique {c x : C} (wf : WellFounded (Child c)) {v w : Transcript}
    (hv : Matches c x v) (hw : Matches c x w) : v=w := by
  funext q
  induction q using wf.induction with
  | h q ih =>
    have eq := (hv q).trans ((answer_congr ih).trans (hw q).symm)
    simpa using eq

theorem transcript_exists (c x : C) (wf : WellFounded (Child c)) : ∃ v,Matches c x v := by
  let recVal (q : Node) (v : (p : Node) → Child c p q → Bool) : Bool :=
    decide (Answer c x (fun p => if h : Child c p q then v p h else false) q)
  let val := wf.fix recVal
  refine ⟨val,fun q => ?_⟩
  rw [show val q = recVal q (fun p _ => val p) from wf.fix_eq recVal q]
  simp only [recVal,decide_eq_true_eq]
  apply answer_congr
  intro p hp
  simp [hp]

theorem transcript_pack (e : Expr) (x : C) :
    Matches (pack e) x (fun q => decide (x ∈ (e.atNode q).denote)) := by
  intro q
  simp only [Answer,Expr.atNode_snoc,label_pack,decide_eq_true_eq,Bool.decide_eq_false]
  cases h : e.atNode q <;> simp [Expr.tag,Expr.child,Expr.denote]

/-- One real code simultaneously evaluates every bit of a Borel family of
predicates on Baire space, with a unique well-founded truth transcript. -/
theorem universal {f : C → ℕ → Bool} (hf : ∀ n,Measurable fun x => f x n) :
    ∃ c : C,WellFounded (Child c) ∧ ∀ x v,Matches c x v → ∀ n,v [n]=f x n := by
  choose e he using fun n => borel_expression ((hf n) (measurableSet_singleton true))
  let t := Expr.join e
  refine ⟨pack t,wf_pack t,fun x v hv n => ?_⟩
  have hv' := transcript_unique (wf_pack t) hv (transcript_pack t x)
  rw [hv']
  change decide (x ∈ (e n).denote) = f x n
  rw [he n]
  cases h : f x n <;> simp [h]

end HypergraphCodes
