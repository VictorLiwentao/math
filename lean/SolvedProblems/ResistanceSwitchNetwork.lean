module

public import SolvedProblems.ResistanceSoundness
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset Matrix ResistanceLifts

/-- Two terminals have identical connections to the interior. The flag controls their wire. -/
structure Network (I : Type) where
  wire : Bool
  port : I→Bool
  link : I→I→Bool
  symmetric : ∀ i j,link i j=link j i
  noLoops : ∀ i,link i i=false
abbrev Vertex (I : Type) := Bool ⊕ I

variable {I : Type} [Fintype I] [DecidableEq I]
def joined (N : Network I) : Vertex I→Vertex I→Bool
  | .inl s,.inl t => (s != t) && N.wire
  | .inl _,.inr j => N.port j
  | .inr i,.inl _ => N.port i
  | .inr i,.inr j => N.link i j
def Network.graph (N : Network I) : SimpleGraph (Vertex I) where
  Adj x y := joined N x y=true
  symm := ⟨by rintro (s|i) (t|j) h <;> simp_all [joined,bne_comm,N.symmetric]⟩
  loopless := ⟨by rintro (s|i) <;> simp [joined,N.noLoops]⟩
instance (N : Network I) : DecidableRel (N.graph).Adj := fun _ _=>inferInstanceAs (Decidable (_=true))

def bit (p : Bool) : ℝ := if p then 1 else 0
def dirac {A : Type} [DecidableEq A] (x z : A) : ℝ := if x=z then 1 else 0
def d (N : Network I) := ∑i,bit (N.port i)
def row (N : Network I) (v : Vertex I→ℝ) (x : Vertex I) :=
  ∑y,bit (joined N x y)*(v x-v y)
def innerRow (N : Network I) (v : I→ℝ) (i : I) :=
  ∑j,bit (N.link i j)*(v i-v j)

theorem lap_row (N : Network I) (v : Vertex I→ℝ) (x : Vertex I) :
    (N.graph.lapMatrix ℝ *ᵥ v) x=row N v x := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have e : N.graph.neighborFinset x=univ.filter (fun y=>joined N x y=true) := by
    ext y;rw [SimpleGraph.mem_neighborFinset,mem_filter];simp only [mem_univ,true_and];rfl
  rw [e,sum_filter];unfold row;apply sum_congr rfl;intro y _
  cases h : joined N x y <;> simp [bit,h]

theorem row_terminal (N : Network I) (v : Vertex I→ℝ) (s : Bool) :
    row N v (.inl s)=bit N.wire*(v (.inl s)-v (.inl (!s)))+
      ∑i,bit (N.port i)*(v (.inl s)-v (.inr i)) := by
  unfold row
  rw [Fintype.sum_sum_type]
  apply congrArg₂ HAdd.hAdd _ rfl
  cases s <;> simp [joined,Fintype.sum_bool,bit]

theorem row_interior (N : Network I) (v : Vertex I→ℝ) (i : I) :
    row N v (.inr i)=bit (N.port i)*(2*v (.inr i)-v (.inl false)-v (.inl true))+
      innerRow N (fun j=>v (.inr j)) i := by
  unfold row innerRow
  rw [Fintype.sum_sum_type];simp only [Fintype.sum_bool,joined];ring

/-- A grounded Green matrix, with the false terminal fixed at zero. -/
def green (K : I→I→ℝ) (r : ℝ) : Vertex I→Vertex I→ℝ
  | .inl s,.inl t => bit s*bit t*r
  | .inl s,.inr _ => bit s*(r/2)
  | .inr _,.inl t => bit t*(r/2)
  | .inr i,.inr j => K i j+r/4

structure Grounded (N : Network I) (K : I→I→ℝ) (r : ℝ) : Prop where
  inverse : ∀ i z,2*bit (N.port i)*K i z+innerRow N (fun j=>K j z) i=dirac i z
  column : ∀z,∑i,bit (N.port i)*K i z=1/2
  schur : (bit N.wire+d N/2)*r=1

theorem green_row {N : Network I} {K : I→I→ℝ} {r : ℝ} (valid : Grounded N K r) (x z : Vertex I) :
    row N (fun y=>green K r y z) x=dirac x z-dirac x (.inl false) := by
  have base:=valid.schur
  rcases x with s|i
  · rw [row_terminal];rcases z with t|j
    · cases s <;> cases t <;> simp only [green,bit,Bool.not_true,Bool.not_false,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_self,mul_zero,sum_const_zero,add_zero,sub_zero]
      all_goals try simp only [Sum.inl.injEq,Bool.true_eq_false,Bool.false_eq_true,ite_false]
      all_goals first | rfl | (simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul];unfold d bit at base;linarith)
    · have col:=valid.column j
      cases s <;> simp only [green,bit,Bool.not_true,Bool.not_false,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_self,mul_zero,sum_const_zero,add_zero,sub_zero]
      all_goals try simp only [Sum.inl.injEq,Bool.true_eq_false,Bool.false_eq_true,ite_false]
      all_goals simp only [bit] at base col;unfold d bit at base
      all_goals simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul] <;> linarith
  · rw [row_interior];rcases z with t|j
    · cases t <;> simp [green,innerRow,bit,dirac] <;> first | (ring <;> simp) | tauto
    · have eq:=valid.inverse i j
      simp only [green,bit,dirac,reduceCtorEq,if_true,if_false,Bool.false_eq_true,zero_mul,one_mul,sub_zero]
      simp only [Sum.inr.injEq] 
      unfold dirac bit at eq
      unfold innerRow at eq ⊢
      simp_rw [add_sub_add_right_eq_sub]
      convert eq using 1 <;> ring

theorem true_reading {N : Network I} {K : I→I→ℝ} {r : ℝ} (valid : Grounded N K r)
    (connected : N.graph.Connected) (x y : Vertex I) :
    resistance N.graph x y=green K r x x-green K r x y-(green K r y x-green K r y y) := by
  let a:=fun p=>green K r p x
  let b:=fun p=>green K r p y
  apply resistance_of_potential (connected x y) (u:=a-b)
  unfold UnitPotential
  rw [show (fun i j=>Classical.propDecidable ((N.graph).Adj i j))=(inferInstance : DecidableRel (N.graph).Adj) from Subsingleton.elim _ _,Matrix.mulVec_sub]
  ext p
  simp only [Pi.sub_apply,lap_row]
  rw [show row N a p=_ from green_row valid p x,show row N b p=_ from green_row valid p y]
  unfold dirac;ring
end ResistanceSwitch
