module

public import SolvedProblems.ProfiniteGraphGroup

@[expose] public section
namespace ProfiniteGraph
variable {V I A : Type*} [AddCommGroup A]
def acted (χ : (V→Bool)→I→Bool) (b : V→Bool) (a : I→A) (i : I) := twist (χ b i) (a i)

def TwoImages (χ : (V→Bool)→I→Bool) (a : I→A) :=
  ∃ b,acted χ b a ≠ a ∧ ∀c,acted χ c a=a ∨ acted χ c a=acted χ b a

/-- Index two forces singleton support, even in the unrestricted direct product. -/
theorem twoImages_iff {χ : (V→Bool)→I→Bool} (flip : ∀i,∃ b,χ b i=true)
    (separate : ∀i j,i≠j→∃ b,χ b i=true ∧ χ b j=false)
    (odd : ∀ x : A,x≠0→ -x≠x) (a : I→A) :
    TwoImages χ a ↔ ∃ i,a i≠0 ∧ ∀j,j≠i→a j=0 := by
  classical
  constructor
  · rintro ⟨b,move,all⟩
    have ne : ∃ i,a i≠0 := by
      by_contra! zero
      exact move (funext fun i=>by simp [acted,zero i])
    obtain ⟨i,pi⟩:=ne
    refine ⟨i,pi,?_⟩
    intro j ji
    by_contra pj
    obtain ⟨c,ci,cj⟩:=separate i j ji.symm
    obtain ⟨d,dj,di⟩:=separate j i ji
    have cm : acted χ c a ≠ a := fun h=>(odd _ pi) (by simpa [acted,ci] using congrFun h i)
    have dm : acted χ d a ≠ a := fun h=>(odd _ pj) (by simpa [acted,dj] using congrFun h j)
    have eq:=((all c).resolve_left cm).trans ((all d).resolve_left dm).symm
    exact odd _ pi (by simpa [acted,ci,di] using congrFun eq i)
  · rintro ⟨i,pi,zero⟩
    obtain ⟨b,bi⟩:=flip i
    refine ⟨b,fun h=>odd _ pi (by simpa [acted,bi] using congrFun h i),?_⟩
    intro c
    cases ci : χ c i with
    | false =>
      left;funext j
      by_cases ji:j=i
      · subst j;simp [acted,ci]
      · simp [acted,zero j ji]
    | true =>
      right;funext j
      by_cases ji:j=i
      · subst j;simp [acted,ci,bi]
      · simp [acted,zero j ji]

section Bits
variable [LinearOrder V] {R : V→V→Prop}
def toggle (v : V) (w : V) : Bool := decide (w=v)
@[simp] theorem toggle_self (i : V) : toggle i i=true := by simp [toggle]

theorem edgeBit_toggle (v : V) (e : Edge R) : edgeBit (toggle v) e=true ↔ v=e.val.1 ∨ v=e.val.2 := by
  have ne:=e.property.1.ne
  by_cases h:v=e.val.1
  · subst v;simp [edgeBit,toggle,ne.symm]
  by_cases h':v=e.val.2
  · subst v;simp [edgeBit,toggle,ne]
  simp [edgeBit,toggle,h,h',Ne.symm h,Ne.symm h']

theorem edge_diff {e f : Edge R} (ne : e≠f) :
    ∃v,(v=e.val.1 ∨ v=e.val.2) ∧ ¬(v=f.val.1 ∨ v=f.val.2) := by
  by_contra! h
  have h1:=h e.val.1 (Or.inl rfl)
  have h2:=h e.val.2 (Or.inr rfl)
  have a:=e.property.1
  have b:=f.property.1
  apply ne
  apply Subtype.ext
  apply Prod.ext <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> order

theorem edge_separates (e f : Edge R) (ne : e≠f) :
    ∃ b,edgeBit b e=true ∧ edgeBit b f=false := by
  obtain ⟨v,ve,vf⟩:=edge_diff ne
  exact ⟨toggle v,(edgeBit_toggle ..).mpr ve,Bool.eq_false_iff.mpr (fun hf=>vf ((edgeBit_toggle ..).mp hf))⟩

theorem vertex_images (a : V→ZMod 5) :
    TwoImages (fun b i=>b i) a ↔ ∃i,a i≠0 ∧ ∀j,j≠i→a j=0 :=
  twoImages_iff (fun i=>⟨toggle i,toggle_self i⟩) (fun i j h=>⟨toggle i,toggle_self i,by simp [toggle,h.symm]⟩) (by decide) a

theorem edge_images (a : Edge R→ZMod 3) :
    TwoImages (fun b e=>edgeBit b e) a ↔ ∃i,a i≠0 ∧ ∀j,j≠i→a j=0 :=
  twoImages_iff (fun e=>⟨toggle e.val.1,(edgeBit_toggle ..).mpr (Or.inl rfl)⟩) edge_separates (by decide) a

end Bits
end ProfiniteGraph
