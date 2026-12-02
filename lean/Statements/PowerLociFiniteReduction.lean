module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Hom.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.BoundedOrder.Lattice

@[expose] public section

noncomputable section
namespace PowerLoci
open Finset Function
variable {B C D : Type*} [PartialOrder B] [PartialOrder C] [PartialOrder D]
/-- A mass-preserving order isomorphism of event algebras. -/
structure Iso (μ : B→ℝ) (ν : C→ℝ) where
  toOrderIso : B ≃o C
  mass : ∀ x,ν (toOrderIso x)=μ x
instance {μ : B→ℝ} {ν : C→ℝ} : CoeFun (Iso μ ν) (fun _ => B→C) := ⟨fun e => e.toOrderIso⟩
abbrev Aut (μ : B→ℝ) := Iso μ μ
def reflIso (μ : B→ℝ) : Aut μ := ⟨OrderIso.refl _,fun _ => rfl⟩
def Iso.reverse {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) : Iso ν μ :=
  ⟨e.toOrderIso.symm,fun y => by simpa using (e.mass (e.toOrderIso.symm y)).symm⟩
def Iso.thenIso {μ : B→ℝ} {ν : C→ℝ} {ρ : D→ℝ} (e : Iso μ ν) (f : Iso ν ρ) : Iso μ ρ :=
  ⟨e.toOrderIso.trans f.toOrderIso,fun x => (f.mass (e x)).trans (e.mass x)⟩
@[simp] theorem Iso.reverse_apply {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) (x : B) :
    e.reverse (e x)=x := e.toOrderIso.symm_apply_apply x
@[simp] theorem Iso.apply_reverse {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) (y : C) :
    e (e.reverse y)=y := e.toOrderIso.apply_symm_apply y
def Intertwines {μ : B→ℝ} {ν : C→ℝ} (f : B→C) (T : Aut μ) (U : Aut ν) := ∀ x,f (T x)=U (f x)
def Conjugate {μ : B→ℝ} {ν : C→ℝ} (T : Aut μ) (U : Aut ν) := ∃ e : Iso μ ν,Intertwines e T U
def HasRoot {μ : B→ℝ} (n : ℕ) (T : Aut μ) := ∃ r : Aut μ,∀ x,(r : B→B)^[n] x=T x
def Ergodic {μ : B→ℝ} [BoundedOrder B] (T : Aut μ) := ∀ x,T x=x → x=⊥ ∨ x=⊤
theorem inter_reverse {μ : B→ℝ} {ν : C→ℝ} {T : Aut μ} {U : Aut ν} {e : Iso μ ν}
    (h : Intertwines e T U) : Intertwines e.reverse U T := by
  intro y; apply e.toOrderIso.injective
  change e (e.reverse (U y))=e (T (e.reverse y)); rw [h,e.apply_reverse,e.apply_reverse]
theorem inter_iter {α β : Type*} {f : α→β} {s : α→α} {t : β→β} (h : ∀ x,f (s x)=t (f x)) (n : ℕ) (x : α) :
    f (s^[n] x)=t^[n] (f x) := (show Semiconj f s t from h).iterate_right n x
theorem root_commute {α : Type*} {f t : α→α} {n : ℕ} (h : ∀ x,f^[n] x=t x) (x : α) :
    f (t x)=t (f x) := by
  rw [←h,←h]
  exact (Function.Commute.self_iterate f n) x
def meanMass {ι : Type*} [Fintype ι] (μ : B→ℝ) (f : ι→B) := (Fintype.card ι:ℝ)⁻¹ * ∑ i,μ (f i)
def remap {ι : Type*} [Fintype ι] {μ : B→ℝ} {ν : C→ℝ} (π : Equiv.Perm ι) (e : ι→Iso μ ν) :
    Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν) where
  toOrderIso := {
    toFun f i := e i (f (π i))
    invFun g i := (e (π.symm i)).reverse (g (π.symm i))
    left_inv f := by funext i; simp
    right_inv g := by funext i; simp
    map_rel_iff' := by
      intro f g
      constructor
      · intro h i
        have eq := (e (π.symm i)).toOrderIso.le_iff_le.mp (h (π.symm i))
        simpa using eq
      · intro h i; exact (e i).toOrderIso.monotone (h (π i)) }
  mass := by
    intro f
    change (Fintype.card ι:ℝ)⁻¹ * (∑ i,ν (e i (f (π i))))=_
    simp only [Iso.mass]
    exact congrArg (fun t : ℝ => (Fintype.card ι:ℝ)⁻¹ * t) (Equiv.sum_comp π (fun i => μ (f i)))
def diagonal {ι : Type*} [Fintype ι] {μ : B→ℝ} (T : ι→Aut μ) : Aut (meanMass (ι:=ι) μ) :=
  remap (Equiv.refl _) T
theorem remap_apply {ι : Type*} [Fintype ι] {μ : B→ℝ} {ν : C→ℝ} (π : Equiv.Perm ι)
    (e : ι→Iso μ ν) (f : ι→B) (i : ι) : remap π e f i=e i (f (π i)) := rfl
theorem diag_apply {ι : Type*} [Fintype ι] {μ : B→ℝ} (T : ι→Aut μ) (f : ι→B) (i : ι) :
    diagonal T f i=T i (f i) := rfl
end PowerLoci
end

noncomputable section
namespace PowerLoci
open Function
variable {B : Type*} [PartialOrder B] {μ : B→ℝ}
def tower (k : ℕ) (T : Aut μ) : Aut (meanMass (ι:=Fin (k+1)) μ) :=
  remap (finRotate (k+1)) (fun i => if i=Fin.last k then T else reflIso μ)
theorem tower_step (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) (i : Fin (k+1)) :
    tower k T f i = if i=Fin.last k then T (f (finRotate _ i)) else f (finRotate _ i) := by
  rw [tower,remap_apply]
  split <;> rfl
theorem iterate_at_zero (k : ℕ) (T : Aut μ) (j : ℕ) (lt : j<k+1) (f : Fin (k+1)→B) :
    (tower k T : (Fin (k+1)→B)→_)^[j] f 0 = f ⟨j,lt⟩ := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have jk : j<k := by omega
    have ne : (⟨j,by omega⟩ : Fin (k+1)) ≠ Fin.last k := by intro eq; have := congrArg Fin.val eq; simpa [jk.ne] using this
    rw [iterate_succ_apply,ih (by omega),tower_step,if_neg ne,finRotate_of_lt jk]
theorem tower_power (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) (i : Fin (k+1)) :
    (tower k T : (Fin (k+1)→B)→_)^[k+1] f i = T (f i) := by
  let F := (tower k T : (Fin (k+1)→B)→_)
  have zero (g : Fin (k+1)→B) : F^[k+1] g 0=T (g 0) := by
    change (tower k T : (Fin (k+1)→B)→_)^[k+1] g 0=_
    rw [iterate_succ_apply,iterate_at_zero k T k (by omega)]
    change tower k T g (Fin.last k)=_
    rw [tower_step,if_pos (rfl : Fin.last k=Fin.last k),finRotate_last]
  calc F^[k+1] f i = F^[i.val] (F^[k+1] f) 0 := (iterate_at_zero k T i.val i.isLt _).symm
       _ = F^[k+1] (F^[i.val] f) 0 := congrFun ((Commute.iterate_iterate_self F i.val (k+1)) f) 0
       _ = T (f i) := by rw [zero,iterate_at_zero k T i.val i.isLt]
theorem tower_ergodic [BoundedOrder B] {T : Aut μ} (h : Ergodic T) (k : ℕ) : Ergodic (tower k T) := by
  intro f fixed
  have same (i : Fin (k+1)) : f i=f 0 := (iterate_at_zero k T i.val i.isLt _).symm.trans
    (congrFun (iterate_fixed fixed _) 0)
  have root : T (f 0)=f 0 := (tower_power k T f 0).symm.trans (congrFun (iterate_fixed fixed _) 0)
  rcases h _ root with hb | ht
  · exact Or.inl (funext fun i => (same i).trans hb)
  · exact Or.inr (funext fun i => (same i).trans ht)
theorem tower_congr {C : Type*} [PartialOrder C] {ν : C→ℝ} {T : Aut μ} {U : Aut ν}
    {e : Iso μ ν} (inter : Intertwines e T U) (k : ℕ) :
    Intertwines (remap (Equiv.refl (Fin (k+1))) (fun _ => e)) (tower k T) (tower k U) := by
  intro f
  funext i
  change e (tower k T f i)=tower k U (fun j => e (f j)) i
  rw [tower_step,tower_step]
  split
  · exact inter _
  · rfl
theorem no_root_of_rotation (k : ℕ) (σ : Fin (k+2)→Fin (k+2)) :
    ¬∀ i,σ^[k+2] i=(finRotate (k+2)).symm i := by
  intro power
  let ρ := finRotate (k+2)
  have comm (i : Fin (k+2)) : σ (ρ i)=ρ (σ i) := by
    apply ρ.symm.injective
    have h := root_commute power (ρ i)
    simpa [ρ] using h.symm
  have transl (i : Fin (k+2)) : σ i = σ 0+i := by
    have h := inter_iter comm i.val 0
    rw [← finCycle_eq_finRotate_iterate (k:=i)] at h
    simpa [finCycle_apply,add_comm] using h
  have natstep (n : ℕ) : σ^[n] 0=n • σ 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',transl,ih,succ_nsmul]; exact add_comm _ _
  have bot : σ^[k+2] 0=0 := by
    rw [natstep]; simpa only [Fintype.card_fin] using (card_nsmul_eq_zero : Fintype.card (Fin (k+2)) • σ 0 = 0)
  have last : (ρ.symm 0 : Fin (k+2))=Fin.last (k+1) := ρ.symm_apply_eq.mpr finRotate_last.symm
  have eq := bot.symm.trans ((power 0).trans last)
  have num := congrArg Fin.val eq
  simp at num
end PowerLoci
end

noncomputable section
namespace PowerLoci
open Function Classical Finset
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [PartialOrder C] [BoundedOrder C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : B→ℝ} {ν : C→ℝ}
def single (i : ι) (x : B) : ι→B := fun j => if j=i then x else ⊥
@[simp] theorem single_at (i : ι) (x : B) : single i x i=x := by simp [single]
@[simp] theorem single_off {i j : ι} (ne : j≠i) (x : B) : single i x j=⊥ := by simp [single,ne]
theorem single_mono (i : ι) {x y : B} (h : x≤y) : single i x ≤ single i y := by intro j; by_cases eq : j=i <;> simp [single,eq,h]
theorem single_le_at (i : ι) (f : ι→B) : single i (f i) ≤ f := by intro j; by_cases e : j=i <;> simp [single,e]
theorem le_single_iff {i : ι} {f : ι→B} (h : f≤single i ⊤) : f=single i (f i) := by
  funext j
  by_cases e : j=i
  · simp [single,e]
  · have le : f j≤⊥ := by simpa [single,e] using h j
    simpa [single,e] using le_antisymm le bot_le
theorem single_mass (μ0 : μ ⊥=0) (i : ι) (x : B) : meanMass μ (single i x)=(Fintype.card ι:ℝ)⁻¹*μ x := by
  simp [meanMass,single,apply_ite μ,μ0]
def FixedAtom (T : B→B) (a : B) := a≠⊥ ∧ T a=a ∧ ∀ b,T b=b → b≤a → b=⊥ ∨ b=a
theorem map_fixed_atom {T : B→B} {U : C→C} (e : Iso μ ν) (inter : ∀ x,e (T x)=U (e x))
    {a : B} (atom : FixedAtom T a) : FixedAtom U (e a) := by
  refine ⟨fun h => atom.1 (e.toOrderIso.injective (h.trans e.toOrderIso.map_bot.symm)),by rw [←inter,atom.2.1],?_⟩
  intro b hb le
  have fx : T (e.reverse b)=e.reverse b := by
    apply e.toOrderIso.injective
    change e (T (e.reverse b))=e (e.reverse b); rw [inter,e.apply_reverse,hb]
  have below : e.reverse b≤a := e.toOrderIso.le_iff_le.mp (by simpa using le)
  rcases atom.2.2 _ fx below with eq | eq
  · left; rw [←e.apply_reverse b,eq]; exact e.toOrderIso.map_bot
  · right; rw [←e.apply_reverse b,eq]
theorem diagonal_single (F : ι→Aut μ) (i : ι) (x : B) : diagonal F (single i x)=single i (F i x) := by
  funext j; rw [diag_apply]
  by_cases eq : j=i
  · subst j; simp
  · simp only [single_off eq]; exact (F j).toOrderIso.map_bot
theorem canonical_atom [Nontrivial B] (F : ι→Aut μ) (erg : ∀ i,Ergodic (F i)) (i : ι) :
    FixedAtom (diagonal F) (single i ⊤) := by
  refine ⟨fun eq => top_ne_bot (α:=B) (by simpa using congrFun eq i),?_,?_⟩
  · rw [diagonal_single]; change single i ((F i).toOrderIso ⊤)=_; rw [(F i).toOrderIso.map_top]
  · intro b fixed le
    have shape := le_single_iff le
    rcases erg i (b i) (congrFun fixed i) with h | h
    · left; rw [shape,h]; funext j; simp [single]
    · right; rw [shape,h]
theorem all_atoms [Nontrivial B] (F : ι→Aut μ) (erg : ∀ i,Ergodic (F i)) {a : ι→B}
    (ha : FixedAtom (diagonal F) a) : ∃ i,a=single i ⊤ := by
  obtain ⟨i,hi⟩ : ∃ i,a i≠⊥ := by
    by_contra! none; exact ha.1 (funext none)
  have top := (erg i (a i) (congrFun ha.2.1 i)).resolve_left hi
  have ci := canonical_atom F erg i
  have le := single_le_at i a
  rw [top] at le
  exact ⟨i,((ha.2.2 _ ci.2.1 le).resolve_left ci.1).symm⟩
theorem single_index_injective [Nontrivial B] : Injective (fun i : ι => single i (⊤:B)) := by
  intro i j h
  by_contra ne
  have eq := congrFun h i
  simpa [single,ne] using eq
end PowerLoci
end

noncomputable section
namespace PowerLoci
open Function Classical
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [PartialOrder C] [BoundedOrder C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : B→ℝ} {ν : C→ℝ}
def componentMap (e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)) (i j : ι) (x : B) : C := e (single i x) j
theorem map_single {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) (x : B) : e (single i x)=single j (componentMap e i j x) := by
  apply le_single_iff
  rw [←h]
  exact e.toOrderIso.monotone (single_mono _ le_top)
theorem symm_atom {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) : e.reverse (single j ⊤)=single i ⊤ := by rw [←h,e.reverse_apply]
theorem component_rev {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) (x : B) :
    componentMap e.reverse j i (componentMap e i j x)=x := by
  change e.reverse (single j (componentMap e i j x)) i=x
  rw [←map_single h x,e.reverse_apply,single_at]
def restricted {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) (h : e (single i ⊤)=single j ⊤) : Iso μ ν where
  toOrderIso := {
    toFun := componentMap e i j
    invFun := componentMap e.reverse j i
    left_inv := component_rev h
    right_inv := component_rev (symm_atom h)
    map_rel_iff' := by
      intro a b
      constructor
      · intro le
        have below : e (single i a) ≤ e (single i b) := by rw [map_single h a,map_single h b]; exact single_mono j le
        simpa using (e.toOrderIso.le_iff_le.mp below) i
      · intro le; exact e.toOrderIso.monotone (single_mono i le) j }
  mass := by
    intro x
    letI : Nonempty ι := ⟨i⟩
    have eq := e.mass (single i x)
    change meanMass ν (e (single i x)) = meanMass μ (single i x) at eq
    rw [map_single h,single_mass μ0,single_mass ν0] at eq
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) eq
theorem restricted_intertwines {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)}
    {F : ι→Aut μ} {G : ι→Aut ν} (inter : Intertwines e (diagonal F) (diagonal G))
    (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) {i j : ι} (h : e (single i ⊤)=single j ⊤) :
    Intertwines (restricted μ0 ν0 h) (F i) (G j) := by
  intro x
  have eq := congrFun (inter (single i x)) j
  rw [diagonal_single,diag_apply] at eq
  exact eq
theorem restricted_power {r : Aut (meanMass (ι:=ι) μ)} (μ0 : μ ⊥=0) {i : ι}
    (stay : r (single i ⊤)=single i ⊤) (n : ℕ) (F : ι→Aut μ)
    (root : ∀ x,(r : (ι→B)→_)^[n] x=diagonal F x) : HasRoot n (F i) := by
  let q := restricted μ0 μ0 stay
  refine ⟨q,fun x => ?_⟩
  have inter (x : B) : single i (q x)=r (single i x) := (map_single stay x).symm
  have eq := congrFun (inter_iter inter n x) i
  simpa only [single_at,root,diagonal_single] using eq
end PowerLoci
end

noncomputable section
namespace PowerLoci
open Function Classical
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [Nontrivial B] [PartialOrder C] [BoundedOrder C] [Nontrivial C]
variable {μ : B→ℝ} {ν : C→ℝ}
theorem tower_single_top (k : ℕ) (T : Aut μ) (i : Fin (k+1)) :
    tower k T (single i ⊤)=single ((finRotate _).symm i) ⊤ := by
  funext j
  rw [tower_step]
  by_cases eq : finRotate (k+1) j=i
  · have h := (finRotate (k+1)).eq_symm_apply.mpr eq
    rw [eq,single_at,show single ((finRotate (k+1)).symm i) (⊤:B) j=⊤ from by simp [single,h]]
    split
    · exact T.toOrderIso.map_top
    · rfl
  · have h : j≠(finRotate _).symm i := fun a => eq ((finRotate _).eq_symm_apply.mp a)
    rw [single_off eq,single_off h]
    split
    · exact T.toOrderIso.map_bot
    · rfl
theorem power_diagonal (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) :
    (tower k T : (Fin (k+1)→B)→_)^[k+1] f = diagonal (fun _ => T) f :=
  funext (tower_power k T f)
theorem tower_has_no_internal_root {T : Aut μ} (erg : Ergodic T) (k : ℕ) :
    ¬HasRoot (k+2) (tower (k+1) T) := by
  rintro ⟨r,root⟩
  let F := tower (k+1) T
  let base := diagonal (fun _ : Fin (k+2) => T)
  have comm : Intertwines r F F := root_commute root
  have baseComm : Intertwines r base base := by
    intro f
    exact (power_diagonal (k+1) T f) ▸ (power_diagonal (k+1) T (r f)) ▸ inter_iter comm (k+2) f
  have choice (i : Fin (k+2)) : ∃ j,r (single i ⊤)=single j ⊤ := all_atoms (fun _ => T) (fun _ => erg)
    (map_fixed_atom r baseComm (canonical_atom (fun _ => T) (fun _ => erg) i))
  choose σ eq using choice
  apply no_root_of_rotation k σ
  intro i
  apply single_index_injective (B:=B)
  calc single (σ^[k+2] i) ⊤ = (r : (Fin (k+2)→B)→_)^[k+2] (single i ⊤) := inter_iter (f:=fun i : Fin (k+2) => single i (⊤:B)) (s:=σ) (t:=(r : (Fin (k+2)→B)→_)) (fun i => (eq i).symm) _ i
       _ = F (single i ⊤) := root _
       _ = _ := tower_single_top _ _ _
theorem tower_conjugate_iff (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) {T : Aut μ} {U : Aut ν} (et : Ergodic T) (eu : Ergodic U)
    (k : ℕ) : Conjugate (tower k T) (tower k U) ↔ Conjugate T U := by
  constructor
  · rintro ⟨e,inter⟩
    let F := fun _ : Fin (k+1) => T
    let G := fun _ : Fin (k+1) => U
    have inter' : Intertwines e (diagonal F) (diagonal G) := by
      intro f
      rw [←power_diagonal k T f,←power_diagonal k U (e f)]; exact inter_iter inter _ f
    obtain ⟨j,move⟩ := all_atoms G (fun _ => eu) (map_fixed_atom e inter' (canonical_atom F (fun _ => et) 0))
    exact ⟨restricted μ0 ν0 move,restricted_intertwines inter' μ0 ν0 move⟩
  · rintro ⟨e,inter⟩; exact ⟨_,tower_congr inter k⟩
end PowerLoci
end

noncomputable section
namespace PowerLoci
open Function Classical Finset
variable {B : Type*} [PartialOrder B] [BoundedOrder B] [Nontrivial B] {μ : B→ℝ}
def types (n : ℕ) (T U : Aut μ) (i : Fin (n+1)) := if i=0 then T else U
def unionAction (n : ℕ) (T U : Aut μ) := diagonal (types n T U)
theorem copies_ergodic (n : ℕ) {T U : Aut μ} (et : Ergodic T) (eu : Ergodic U) (i : Fin (n+1)) :
    Ergodic (types n T U i) := by by_cases eq : i=0 <;> simp [types,eq,et,eu]
theorem union_root_iff (μ0 : μ ⊥=0) {T U : Aut μ} (et : Ergodic T) (eu : Ergodic U)
    (k : ℕ) (noroot : ¬HasRoot (k+1) T) : HasRoot (k+1) (unionAction k T U) ↔ Conjugate T U := by
  let F := types k T U
  have erg : ∀ i,Ergodic (F i) := copies_ergodic k et eu
  constructor
  · rintro ⟨r,root⟩
    have comm : Intertwines r (diagonal F) (diagonal F) := root_commute root
    obtain ⟨j,move⟩ := all_atoms F erg (map_fixed_atom r comm (canonical_atom F erg 0))
    by_cases eq : j=0
    · subst j
      have rr := restricted_power μ0 move (k+1) F root
      exact (noroot (by simpa [F,types] using rr)).elim
    · have ii := restricted_intertwines comm μ0 μ0 move
      exact ⟨restricted μ0 μ0 move,by simpa [F,types,eq] using ii⟩
  · rintro ⟨e,inter⟩
    let J : Fin (k+1)→Aut μ := fun i => if i=0 then reflIso μ else e
    let A := remap (Equiv.refl _) J
    have fixed (i : Fin (k+1)) : Intertwines (J i) T (F i) := by
      by_cases eq : i=0 <;> simp only [J,F,types,eq,ite_true,ite_false]
      · exact fun _ => rfl
      · exact inter
    have along : Intertwines A (diagonal fun _ => T) (diagonal F) := by
      intro f; funext i; exact fixed i (f i)
    let H := (A.reverse.thenIso (tower k T)).thenIso A
    have transport (f : Fin (k+1)→B) : A (tower k T f)=H (A f) := by
      change A (tower k T f)=A (tower k T (A.reverse (A f))); rw [A.reverse_apply]
    refine ⟨H,fun f => ?_⟩
    obtain ⟨g,rfl⟩ := A.toOrderIso.surjective f
    calc (H : (Fin (k+1)→B)→_)^[k+1] (A g) = A ((tower k T : (Fin (k+1)→B)→_)^[k+1] g) :=
           (inter_iter (f:=(A : (Fin (k+1)→B)→_)) transport _ _).symm
         _ = unionAction k T U (A g) := by rw [power_diagonal]; exact along g
theorem mean_constant {ι : Type*} [Fintype ι] [Nonempty ι] (μ : B→ℝ) (x : B) :
    meanMass μ (fun _ : ι => x)=μ x := by
  simp [meanMass,nsmul_eq_mul,←mul_assoc,Fintype.card_ne_zero]
def reduction (k : ℕ) (T U : Aut μ) := unionAction (k+1) (tower (k+1) T) (tower (k+1) U)
/-- Diagram of fixed finite levels for every exponent n≥2. It keeps one tower
over T and n−1 over U. Roots and conjugacies range over all mass-preserving
order automorphisms of the indicated event algebras. -/
theorem power_reduction_iff (μ0 : μ ⊥=0) (k : ℕ) (T U : Aut μ) (et : Ergodic T) (eu : Ergodic U) :
    HasRoot (k+2) (reduction k T U) ↔ Conjugate T U := by
  have zero : meanMass μ (⊥ : Fin (k+2)→B)=0 := (mean_constant (ι:=Fin (k+2)) μ ⊥).trans μ0
  exact (union_root_iff zero (tower_ergodic et _) (tower_ergodic eu _) (k+1) (tower_has_no_internal_root et k)).trans
    (tower_conjugate_iff μ0 μ0 et eu (k+1))
theorem reduction_components (μ0 : μ ⊥=0) (μ1 : μ ⊤=1) (k : ℕ) (T U : Aut μ) (et : Ergodic T) (eu : Ergodic U) :
    (Nonempty (Fin (k+2) ≃ {a // FixedAtom (reduction k T U) a})) ∧
      ∀ a,FixedAtom (reduction k T U) a → meanMass (meanMass μ) a = (k+2:ℝ)⁻¹ := by
  let F := types (k+1) (tower (k+1) T) (tower (k+1) U)
  have erg : ∀ i,Ergodic (F i) := copies_ergodic (k+1) (tower_ergodic et (k+1)) (tower_ergodic eu (k+1))
  let f (i : Fin (k+2)) : {a // FixedAtom (reduction k T U) a} := ⟨single i ⊤,canonical_atom F erg i⟩
  have onto : Surjective f := by
    rintro ⟨a,h⟩
    obtain ⟨i,eq⟩ := all_atoms F erg h
    exact ⟨i,Subtype.ext eq.symm⟩
  refine ⟨⟨Equiv.ofBijective f ⟨fun _ _ h => single_index_injective (congrArg Subtype.val h),onto⟩⟩,?_⟩
  intro a h
  obtain ⟨i,rfl⟩ := all_atoms F erg h
  have zero : meanMass μ (⊥ : Fin (k+2)→B)=0 := (mean_constant (ι:=Fin (k+2)) μ ⊥).trans μ0
  rw [single_mass zero]
  have one : meanMass μ (⊤ : Fin (k+2)→B)=1 := (mean_constant (ι:=Fin (k+2)) μ ⊤).trans μ1
  simp [one,add_assoc]
end PowerLoci
end
