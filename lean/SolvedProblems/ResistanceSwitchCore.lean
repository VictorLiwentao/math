module

public import SolvedProblems.ResistanceSwitchNetwork

@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset ResistanceLifts
abbrev Core := Fin 10
abbrev Interior (k : ℕ) := Core ⊕ (Fin k × Bool)

def center (i : Core) := i.val % 5  ==  0
def portC (h : Bool) (i : Core) := !h || !center i
def edgeC (h : Bool) (i j : Core) := i != j && (if h then i.val/5 == j.val/5 && (center i || center j) else i.val/2 == j.val/2)
def kernelC (h : Bool) (i j : Core) : ℤ :=
  if i=j then 9 else if edgeC h i j then 3 else if h && i.val/5 == j.val/5 then 1 else 0
def ind (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem ind_false : ind false=0 := rfl

theorem core_symm : ∀h i j,edgeC h i j=edgeC h j i := by decide +kernel
theorem core_noloops : ∀h i,edgeC h i i=false := by decide +kernel
theorem core_kernel : ∀ h i z,
    2*ind (portC h i)*kernelC h i z+
      ∑j,ind (edgeC h i j)*(kernelC h i z-kernelC h j z)=(if i=z then 24 else 0) := by decide +kernel
theorem core_columns : ∀h z,∑i,ind (portC h i)*kernelC h i z=12 := by decide +kernel
theorem core_ports : ∀h,∑i,ind (portC h i)=if h then 8 else 10 := by decide +kernel
theorem core_connection : ∀h i,portC h i=true ∨ ∃j,edgeC h i j=true ∧ portC h j=true := by decide +kernel

def port (h : Bool) : Interior k→Bool
  | .inl i => portC h i
  | .inr _ => true
def link (h : Bool) : Interior k→Interior k→Bool
  | .inl i,.inl j => edgeC h i j
  | .inr i,.inr j => (i.1 == j.1) && (i.2 != j.2)
  | _,_ => false
def network (h : Bool) (k : ℕ) : Network (Interior k) where
  wire := h
  port := port h
  link := link h
  symmetric := by rintro (i|i) (j|j) <;> simp [link,core_symm,Bool.beq_comm,bne_comm]
  noLoops := by rintro (i|i) <;> simp [link,core_noloops]

def kernelInt (h : Bool) : Interior k→Interior k→ℤ
  | .inl i,.inl j => kernelC h i j
  | .inr i,.inr j => if i.1=j.1 then if i.2=j.2 then 9 else 3 else 0
  | _,_ => 0

def kernel (h : Bool) (k : ℕ) (i j : Interior k) := (kernelInt h i j:ℝ)/24

theorem kernel_integer (h : Bool) {k : ℕ} (i z : Interior k) :
    2*ind (port h i)*kernelInt h i z+
      ∑j,ind (link h i j)*(kernelInt h i z-kernelInt h j z)=(if i=z then 24 else 0) := by
  rw [Fintype.sum_sum_type]
  rcases i with i|⟨i,b⟩ <;> rcases z with z|⟨z,c⟩
  · simpa only [port,link,kernelInt,ind_false,mul_zero,zero_mul,sum_const_zero,add_zero,Sum.inl.injEq] using core_kernel h i z
  · simp [port,link,kernelInt,ind]
  · simp [port,link,kernelInt,ind]
  · have eq (j : Fin k) :
        (∑ e : Bool,ind (link h (.inr (i,b)) (.inr (j,e)))*(kernelInt h (.inr (i,b)) (.inr (z,c))-kernelInt h (.inr (j,e)) (.inr (z,c))))=
        if j=i then kernelInt h (.inr (i,b)) (.inr (z,c))-kernelInt h (.inr (i,!b)) (.inr (z,c)) else 0 := by
      by_cases ji : j=i
      · subst j;cases b <;> simp [ind,link,Fintype.sum_bool]
      · simp [ind,link,ji,Ne.symm ji,Fintype.sum_bool]
    rw [Fintype.sum_prod_type];simp_rw [eq]
    by_cases e:i=z
    · subst z;cases b <;> cases c <;> norm_num [ind,port,link,kernelInt]
    · simp [ind,port,link,kernelInt,e]

theorem column_integer (h : Bool) {k : ℕ} (z : Interior k) : ∑i,ind (port h i)*kernelInt h i z=12 := by
  rw [Fintype.sum_sum_type];rcases z with z|⟨z,c⟩
  · simpa [port,kernelInt] using core_columns h z
  · have eq (j : Fin k) : (∑ b : Bool,ind (port h (.inr (j,b)))*kernelInt h (.inr (j,b)) (.inr (z,c)))=if j=z then 12 else 0 := by
      by_cases h:j=z <;> cases c <;> simp [ind,port,kernelInt,h,Fintype.sum_bool]
    rw [Fintype.sum_prod_type];simp_rw [eq];simp [kernelInt]

theorem bit_cast (b : Bool) : (ind b:ℝ)=bit b := by cases b <;> norm_num [bit,ind]

theorem port_count (h : Bool) (k : ℕ) : d (network h k)=(if h then 8 else 10)+2*(k:ℝ) := by
  have cast := congrArg (fun x:ℤ=>(x:ℝ)) (core_ports h)
  unfold d
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [network,port,Fintype.sum_bool]
  push_cast at cast
  simp_rw [bit_cast] at cast
  rw [cast];cases h <;> simp [bit] <;> ring

theorem grounded (h : Bool) (k : ℕ) : Grounded (network h k) (kernel h k) (1/(k+5:ℝ)) := by
  constructor
  · intro i z
    have eq:=congrArg (fun x:ℤ=>(x:ℝ)) (kernel_integer h i z)
    push_cast at eq
    simp_rw [bit_cast] at eq
    unfold innerRow kernel dirac
    change 2*bit (port h i)*((kernelInt h i z:ℝ)/24)+
      ∑j,bit (link h i j)*((kernelInt h i z:ℝ)/24-(kernelInt h j z:ℝ)/24)=_
    simp_rw [←sub_div,←mul_div_assoc,←sum_div]
    rw [←add_div,eq];split_ifs <;> norm_num
  · intro z
    have eq:=congrArg (fun x:ℤ=>(x:ℝ)) (column_integer h z)
    push_cast at eq;simp_rw [bit_cast] at eq
    unfold kernel;change (∑ i,bit (port h i)*((kernelInt h i z:ℝ)/24))=_
    simp only [←mul_div_assoc,←sum_div,eq];norm_num
  · rw [port_count];cases h <;> simp [network,bit] <;> field_simp <;> ring

theorem graph_connected (h : Bool) (k : ℕ) : (network h k).graph.Connected := by
  let G:=(network h k).graph
  let t : Vertex (Interior k):=.inl false
  have inT (j : Interior k) (hp : port h j=true) : G.Reachable (.inr j) t :=
    (show G.Adj (.inr j) t from hp).reachable
  have reach (x : Vertex (Interior k)) : G.Reachable x t := by
    rcases x with b|i
    · cases b
      · exact .refl _
      · have pp : portC h 1=true := by cases h <;> decide
        have q : G.Adj (.inl true) (.inr (.inl 1)):=pp
        exact q.reachable.trans (inT (.inl 1) pp)
    · rcases i with i|i
      · rcases core_connection h i with p|⟨j,hij,hp⟩
        · exact inT (.inl i) p
        · exact (show G.Adj (.inr (.inl i)) (.inr (.inl j)) from hij).reachable.trans (inT (.inl j) hp)
      · exact inT (.inr i) rfl
  exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

theorem exact (h : Bool) (k : ℕ) (x y : Vertex (Interior k)) :
    resistance (network h k).graph x y=green (kernel h k) (1/(k+5:ℝ)) x x-green (kernel h k) (1/(k+5:ℝ)) x y-
    (green (kernel h k) (1/(k+5:ℝ)) y x-green (kernel h k) (1/(k+5:ℝ)) y y) :=
  true_reading (grounded h k) (graph_connected h k) x y
end ResistanceSwitch
