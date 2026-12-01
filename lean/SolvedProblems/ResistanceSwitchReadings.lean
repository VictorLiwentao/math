module
public import SolvedProblems.ResistanceSwitchCore
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open ResistanceLifts Finset

def coreIndex (i : Core) : Fin 5 := ⟨i.val/2,by have:=i.isLt;omega⟩
def coreSide (i : Core) := i.val%2 == 1
def packCore (p : Fin 5 × Bool) : Core := ⟨2*p.1.val+(if p.2 then 1 else 0),by
  have:=p.1.isLt;split_ifs <;> omega⟩
def coreEquiv : Core ≃ Fin 5 × Bool where
  toFun := fun i=>(coreIndex i,coreSide i)
  invFun := packCore
  left_inv := by decide +kernel
  right_inv := by decide +kernel

abbrev Slot (k : ℕ) := Fin 5 ⊕ Fin k
def slot {k : ℕ} : Interior k→Slot k
  | .inl i=>.inl (coreIndex i)
  | .inr p=>.inr p.1
def side {k : ℕ} : Interior k→Bool
  | .inl i=>coreSide i
  | .inr p=>p.2
def pairEquiv (k : ℕ) : Interior k ≃ Slot k × Bool where
  toFun := fun i=>(slot i,side i)
  invFun := fun p=>match p.1 with | .inl i=>.inl (packCore (i,p.2)) | .inr i=>.inr (i,p.2)
  left_inv := by
    rintro (i|⟨i,b⟩)
    · exact congrArg Sum.inl (coreEquiv.left_inv i)
    · rfl
  right_inv := by
    rintro ⟨i|i,b⟩
    · have h:=coreEquiv.right_inv (i,b)
      exact congrArg (fun p : Fin 5 × Bool=>(Sum.inl p.1,p.2)) h
    · rfl

theorem diagK (h : Bool) {k : ℕ} (i : Interior k) : kernel h k i i=3/8 := by
  rcases i with i|i <;> norm_num [kernel,kernelInt,kernelC]
theorem matchEntry : ∀i j : Core,kernelC false i j=if i=j then 9 else if coreIndex i=coreIndex j then 3 else 0 := by decide +kernel

theorem baseK {k : ℕ} (i j : Interior k) :
    kernel false k i j=if i=j then 3/8 else if slot i=slot j then 1/8 else 0 := by
  rcases i with i|⟨i,b⟩ <;> rcases j with j|⟨j,c⟩ <;>
    simp [kernel,kernelInt,slot,matchEntry,Prod.mk.injEq] <;> split_ifs <;> norm_num <;> tauto

def special {k : ℕ} : Vertex (Interior k)→Prop
  | .inr (.inl _) => True
  | _=>False

theorem entry_agrees {k : ℕ} (i j : Interior k) (outside : ¬(special (.inr i) ∧ special (.inr j))) :
    kernel true k i j=kernel false k i j := by
  rcases i with i|i <;> rcases j with j|j <;> simp_all [kernel,kernelInt,special]

def reading {k : ℕ} (x y : Vertex (Interior k)) : ℝ :=
  if x=y then 0 else match x,y with
    | .inl _,.inl _=>1/(k+5:ℝ)
    | .inr i,.inr j=>if slot i=slot j then 1/2 else 3/4
    | _,_=>3/8+1/(4*(k+5:ℝ))

theorem base_reading {k : ℕ} (x y : Vertex (Interior k)) : resistance (network false k).graph x y=reading x y := by
  rw [exact]
  rcases x with b|i <;> rcases y with c|j
  · cases b <;> cases c <;> simp [green,bit,reading] <;> ring
  · cases b <;> simp [green,reading,bit,diagK] <;> ring
  · cases c <;> simp [green,reading,bit,diagK] <;> ring
  · by_cases eq:i=j
    · subst j;simp [green,reading]
    · by_cases s:slot i=slot j <;> simp [green,reading,baseK,eq,Ne.symm eq,s,eq_comm (a:=slot j) (b:=slot i)] <;> ring

theorem switch_agrees {k : ℕ} (x y : Vertex (Interior k))
    (safe : x=y ∨ ¬(special x ∧ special y)) :
    resistance (network true k).graph x y=resistance (network false k).graph x y := by
  rw [exact,exact]
  rcases safe with rfl|out
  · ring
  · rcases x with b|i <;> rcases y with c|j <;> simp only [green,diagK]
    rw [entry_agrees i j out,entry_agrees j i (fun bad=>out ⟨bad.2,bad.1⟩)]

theorem terminals (h : Bool) (k : ℕ) :
    (network h k).graph.Adj (.inl false) (.inl true) ↔ h=true := by
  change ((false != true) && h)=true ↔ _;simp
end ResistanceSwitch
