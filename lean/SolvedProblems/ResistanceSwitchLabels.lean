module
public import SolvedProblems.ResistanceSwitchReadings
public import SolvedProblems.ResistanceQueryIsometry
public import SolvedProblems.ResistanceMatchingOracle
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open ResistanceQuery Finset
open ResistanceLifts (resistance)

def permSide {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m × Bool) where
  toFun := fun ⟨i,b⟩=>(if b then σ i else i,b)
  invFun := fun ⟨i,b⟩=>(if b then σ.symm i else i,b)
  left_inv := by rintro ⟨i,b⟩;cases b <;> simp
  right_inv := by rintro ⟨i,b⟩;cases b <;> simp

def labels {k m : ℕ} (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) : Vertex (Interior k)≃Label m :=
  Equiv.sumCongr (Equiv.refl _) (((pairEquiv k).trans (e.prodCongr (Equiv.refl _))).trans (permSide σ))

def attach {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (b : Bool) : Label m := .inr (if b then σ i else i,b)
theorem mapped_interior {k m : ℕ} (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) (i : Interior k) :
    labels e σ (.inr i)=attach σ (e (slot i)) (side i) := rfl

theorem attach_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) (b c : Bool) :
    attach σ i b=attach σ j c ↔ i=j ∧ b=c := by cases b <;> cases c <;> simp [attach]

theorem attach_read {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) (b c : Bool) :
    base σ (attach σ i b,attach σ j c)=if i=j ∧ b=c then 0 else if i=j then 1/2 else 3/4 := by
  cases b <;> cases c <;> by_cases e:i=j <;> simp [base,ticket,miss,attach,e,Ne.symm,eq_comm (a:=j) (b:=i)] <;> tauto

theorem base_transport {k m : ℕ} (hm : k+5=m) (e : Slot k≃Fin m) (σ : Equiv.Perm (Fin m)) (x y : Vertex (Interior k)) :
    base σ (labels e σ x,labels e σ y)=reading x y := by
  subst m
  rcases x with b|i <;> rcases y with c|j
  · change base σ (.inl b,.inl c)=_;cases b <;> cases c <;> simp [base,ticket,miss,reading]
  · rw [mapped_interior];change base σ (.inl b,attach σ _ _)=_
    cases hb:side j <;> simp [base,ticket,miss,attach,reading]
  · rw [mapped_interior];change base σ (attach σ _ _,.inl c)=_
    cases hb:side i <;> simp [base,ticket,miss,attach,reading]
  · rw [mapped_interior,mapped_interior,attach_read]
    have id : slot i=slot j ∧ side i=side j ↔ i=j := by
      constructor
      · rintro ⟨h,s⟩;exact (pairEquiv k).injective (Prod.ext h s)
      · rintro rfl;exact ⟨rfl,rfl⟩
    simp [reading,e.injective.eq_iff,id]

theorem mark_attach {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (i : Fin m) (b : Bool) :
    marked σ S (attach σ i b) ↔ i∈S := by cases b <;> simp [marked,edgeIndex,attach]

def markLabels {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) : Slot (m-5)≃Fin m :=
  let l:=Finset.equivFinOfCardEq hs
  let r:=Finset.equivFinOfCardEq (s:=Sᶜ) (show (Sᶜ).card=m-5 by simp [card_compl,hs])
  let c : (Sᶜ:Finset (Fin m))≃{i : Fin m // i∉S} := Equiv.subtypeEquivRight (fun i=>by simp)
  ((l.symm).sumCongr (r.symm.trans c)).trans (Equiv.sumCompl (fun i=>i∈S))

theorem markLabels_left {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) (i : Fin 5) :
    markLabels S hs (.inl i)∈S := ((Finset.equivFinOfCardEq hs).symm i).property

theorem markLabels_right {m : ℕ} (S : Finset (Fin m)) (hs : S.card=5) (i : Fin (m-5)) :
    markLabels S hs (.inr i)∉S := by
  have hc : Sᶜ.card=m-5 := by simp [card_compl,hs]
  exact Finset.mem_compl.mp ((Finset.equivFinOfCardEq hc).symm i).property

theorem corresponds {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5)
    (x : Vertex (Interior (m-5))) : marked σ S (labels (markLabels S hs) σ x) ↔ special x := by
  rcases x with b|i
  · change marked σ S (.inl b) ↔ False;simp [marked,edgeIndex]
  · rw [mapped_interior,mark_attach];rcases i with i|i
    · exact iff_true_intro (markLabels_left S hs _)
    · exact iff_false_intro (markLabels_right S hs _)

def witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) : SimpleGraph (Label m) :=
  relabel (network h (m-5)).graph (labels (markLabels S hs) σ)

theorem witness_connected {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    (witness σ S hs h).Connected := (labelIso _ _).connected_iff.mp (graph_connected h _)

theorem witness_adj {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    (witness σ S hs h).Adj (.inl false) (.inl true) ↔ h=true := terminals h _

def readingOracle {m : ℕ} (G : SimpleGraph (Label m)) (x : Request m) := resistance G x.1 x.2

theorem base_witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) :
    readingOracle (witness σ S hs false)=base σ := by
  let e:=labels (markLabels S hs) σ
  have hm : m-5+5=m := Nat.sub_add_cancel (by have := S.card_le_univ;simpa [hs] using this)
  funext ⟨x,y⟩
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  exact (resistance_iso (labelIso (network false (m-5)).graph e) (graph_connected false _) x y).trans
    ((base_reading x y).trans (base_transport hm _ _ x y).symm)

theorem switch_witness {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) :
    Agreement σ S (readingOracle (witness σ S hs true)) := by
  let e:=labels (markLabels S hs) σ
  intro ⟨x,y⟩ safe
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  rw [←base_witness σ S hs]
  change resistance _ (e x) (e y)=resistance _ (e x) (e y)
  rw [show resistance (witness σ S hs true) (e x) (e y)=_ from resistance_iso (labelIso _ e) (graph_connected true _) x y,
      show resistance (witness σ S hs false) (e x) (e y)=_ from resistance_iso (labelIso _ e) (graph_connected false _) x y]
  apply switch_agrees
  rcases safe with same|black
  · exact Or.inl (e.injective same)
  · exact Or.inr (fun q=>black ⟨(corresponds σ S hs x).mpr q.1,(corresponds σ S hs y).mpr q.2⟩)
end ResistanceSwitch
