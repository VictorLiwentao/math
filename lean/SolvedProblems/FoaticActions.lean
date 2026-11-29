module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

set_option backward.proofsInPublic true

section

namespace Foatic

abbrev P (n : ℕ) := Equiv.Perm (Fin (n+1))

def top {n} (w : P n) (i : Fin (n+1)) := (Finset.univ.filter (· ≤ i)).sup w

theorem before_le {n} (w : P n) {a b : Fin (n+1)} (h : a≤b) : w a ≤ top w b :=
  Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem top_le {n} (w : P n) {b x : Fin (n+1)} (h : ∀ a ≤ b, w a ≤ x) : top w b ≤ x :=
  Finset.sup_le (fun a ha => h a (Finset.mem_filter.mp ha).2)

theorem top_zero {n} (w : P n) : top w 0 = w 0 :=
  le_antisymm (top_le _ (fun a ha => by obtain rfl : a=0 := le_antisymm ha (Fin.zero_le _); rfl)) (before_le _ le_rfl)

theorem top_last {n} (w : P n) : top w (Fin.last n) = Fin.last n := by
  apply le_antisymm (Fin.le_last _)
  simpa using before_le w (Fin.le_last (w.symm (Fin.last n)))

theorem top_mono {n} (w : P n) {i j : Fin (n+1)} (h : i≤j) : top w i ≤ top w j :=
  top_le w (fun _ ha => before_le w (ha.trans h))

def top_step {n} (w : P n) {a b : Fin (n+1)} (h : a.val+1=b.val) :
    top w b = max (top w a) (w b) := by
  apply le_antisymm
  · apply top_le
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|hlt
    · exact le_max_right _ _
    · exact (before_le w (b := a) (by omega)).trans (le_max_left _ _)
  · exact max_le (top_mono w (by omega)) (before_le w le_rfl)

/-- The graph of the fundamental bijection. Closing a cycle sends its last
entry back to its maximum; every new left-to-right maximum starts a cycle. -/
def Foata {n} (p w : P n) := (∀ a b : Fin (n+1), a.val+1=b.val →
  p (w a) = if top w a < w b then top w a else w b) ∧ p (w (Fin.last n))=Fin.last n

theorem right_low {n} {p w : P n} (h : Foata p w) {a b : Fin (n+1)} (e : a.val+1=b.val)
    (lo : w b ≤ top w a) : p (w a)=w b := by rw [h.1 a b e,if_neg lo.not_gt]

theorem right_high {n} {p w : P n} (h : Foata p w) {a b : Fin (n+1)} (e : a.val+1=b.val)
    (hi : top w a < w b) : p (w a)=top w a := by rw [h.1 a b e,if_pos hi]

theorem below_edge {n} {p w : P n} (h : Foata p w) {a b : Fin (n+1)} :
    (p a=b ∧ b<a) ↔ ∃ i j : Fin (n+1), i.val+1=j.val ∧ w i=a ∧ w j=b ∧ w j<w i := by
  constructor
  · rintro ⟨eq,lt⟩
    let i := w.symm a
    have wi : w i=a := w.apply_symm_apply _
    have ne : i≠Fin.last n := by
      intro ei
      have hh : p (w i)=Fin.last n := (congrArg (fun k => p (w k)) ei).trans h.2
      rw [wi,eq] at hh
      rw [hh] at lt
      exact (Fin.le_last a).not_gt lt
    let j : Fin (n+1) := ⟨i.val+1,by have hi := i.isLt; have nv := Fin.val_ne_of_ne ne; change i.val≠n at nv; omega⟩
    have st := h.1 i j rfl
    have v := before_le w (a:=i) le_rfl
    rw [wi,eq] at st
    rw [wi] at v
    split at st
    · omega
    · exact ⟨i,j,rfl,wi,st.symm,by omega⟩
  · rintro ⟨i,j,e,rfl,rfl,lt⟩
    exact ⟨right_low h e (lt.le.trans (before_le _ le_rfl)),lt⟩

theorem front_min {n} {p w : P n} (h : Foata p w) : w 0=0 ↔ p 0=0 := by
  constructor
  · intro at0
    by_cases hn : 0<n
    · let j : Fin (n+1) := ⟨1,by omega⟩
      have ne : w j≠w 0 := w.injective.ne (by intro e; have := congrArg Fin.val e; dsimp [j] at this; omega)
      rw [at0] at ne
      have gt : top w 0 < w j := by rw [top_zero,at0]; exact Fin.pos_iff_ne_zero.mpr ne
      simpa [top_zero,at0] using right_high h (show (0 : Fin (n+1)).val+1=j.val by rfl) gt
    · obtain rfl : n=0 := by omega
      exact Fin.ext (by have := (p 0).isLt; change (p 0).val=0; omega)
  · intro fix
    let j := w.symm 0
    have wj : w j=0 := w.apply_symm_apply _
    by_contra wrong
    have pos : 0<j.val := by
      by_contra! l
      apply wrong
      have ej : (0:Fin (n+1))=j := Fin.ext (by change 0=j.val; omega)
      exact (congrArg w ej).trans wj
    let i : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
    have edge := right_low h (show i.val+1=j.val by dsimp [i]; omega) (show w j ≤ top w i by rw [wj]; exact bot_le)
    have eq := w.injective (show w i=w j from (p.injective ((edge.trans wj).trans fix.symm)).trans wj.symm)
    have := congrArg Fin.val eq
    dsimp [i] at this
    omega

theorem back_max {n} {p w : P n} (h : Foata p w) : w (Fin.last n)=Fin.last n ↔ p (Fin.last n)=Fin.last n := by
  constructor
  · intro e; simpa [e] using h.2
  · intro e; exact p.injective (h.2.trans e.symm)

theorem back_min {n} {p w : P n} (h : Foata p w) : w (Fin.last n)=0 ↔ p 0=Fin.last n := by
  constructor
  · intro e; simpa [e] using h.2
  · intro e; exact p.injective (h.2.trans e.symm)

end Foatic

end

section

namespace Foatic

def out {n} (w : P n) (a : Fin (n+1)) : Fin (n+1) :=
  if h : a.val+1<n+1 then min (top w a) (w ⟨a.val+1,h⟩) else Fin.last n

theorem out_step {n} (w : P n) {a b : Fin (n+1)} (e : a.val+1=b.val) :
    out w a = min (top w a) (w b) := by
  have h : a.val+1<n+1 := e ▸ b.isLt
  simp only [out,dif_pos h]
  congr 2
  exact Fin.ext e

theorem out_last {n} (w : P n) : out w (Fin.last n) = Fin.last n := by simp [out]

def prefix_covered {n} (w : P n) (b : Fin (n+1)) :
    ∀ j ≤ b, w j = top w b ∨ ∃ a < b, out w a = w j := by
  induction b using Fin.induction with
  | zero =>
    intro j hj
    have : j=0 := le_antisymm hj (Fin.zero_le _)
    rw [this]; exact Or.inl (top_zero _).symm
  | succ i ih =>
    let a : Fin (n+1) := i.castSucc
    let b : Fin (n+1) := i.succ
    have e : a.val+1=b.val := rfl
    have ab : a < b := Fin.castSucc_lt_succ
    intro j hj
    change w j=top w b ∨ ∃ k<b, out w k=w j
    have cases' (h : w j=top w a ∨ w j=w b) : w j=top w b ∨ ∃ k<b, out w k=w j := by
      rw [top_step _ e]
      by_cases cmp : top w a ≤ w b
      · rw [max_eq_right cmp]
        rcases h with h|h
        · exact Or.inr ⟨a,ab,(out_step w e).trans ((min_eq_left cmp).trans h.symm)⟩
        · exact Or.inl h
      · rw [max_eq_left (le_of_not_ge cmp)]
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr ⟨a,ab,(out_step w e).trans ((min_eq_right (le_of_not_ge cmp)).trans h.symm)⟩
    rcases eq_or_lt_of_le hj with rfl|lt
    · exact cases' (Or.inr rfl)
    · have ja : j≤a := by change j.val≤a.val; change j.val<b.val at lt; omega
      rcases ih j ja with prev|⟨k,hk,hout⟩
      · exact cases' (Or.inl prev)
      · exact Or.inr ⟨k,lt_trans hk ab,hout⟩

theorem out_surj {n} (w : P n) : Function.Surjective (out w) := by
  intro y
  rcases prefix_covered w (Fin.last n) (w.symm y) (Fin.le_last _) with fixed|⟨k,_,hk⟩
  · exact ⟨Fin.last n,by simpa [out_last,top_last] using fixed.symm⟩
  · exact ⟨k,by simpa using hk⟩

noncomputable def undo {n} (w : P n) : P n :=
  w.symm.trans (Equiv.ofBijective (out w) ⟨Finite.injective_iff_surjective.mpr (out_surj w),out_surj w⟩)

theorem undo_apply {n} (w : P n) (i) : undo w (w i)=out w i := by change out w (w.symm (w i))=out w i; rw [w.symm_apply_apply]

theorem undo_graph {n} (w : P n) : Foata (undo w) w := by
  refine ⟨?_,(undo_apply w _).trans (out_last w)⟩
  intro a b e
  rw [undo_apply,out_step _ e]
  split
  · rename_i h; exact min_eq_left h.le
  · rename_i h; exact min_eq_right (le_of_not_gt h)

def shared_top {n} {w v : P n} {i : Fin (n+1)}
    (suf : ∀ j>i, w j=v j) : top w i=top v i := by
  have bound (f g : P n) (s : ∀ j>i, f j=g j) : top f i ≤ top g i := by
    apply top_le
    intro j hj
    obtain ⟨k,hk⟩ := g.surjective (f j)
    have ki : k≤i := by
      by_contra! lt
      have eq := f.injective ((s k lt).trans hk)
      omega
    exact hk ▸ before_le g ki
  exact le_antisymm (bound w v suf) (bound v w (fun _ h => (suf _ h).symm))

def graph_word_unique {n} {p w v : P n} (hw : Foata p w) (hv : Foata p v) : w=v := by
  apply Equiv.ext
  intro i
  have suf : ∀ d (i : Fin (n+1)), n-i.val≤d → w i=v i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have ei : i=Fin.last n := Fin.ext (by have := i.isLt; change i.val=n; omega)
      exact ei ▸ p.injective (hw.2.trans hv.2.symm)
    | succ d ih =>
      intro i hi
      by_cases low : n-i.val≤d
      · exact ih i low
      · have small : i.val<n := by have := i.isLt; omega
        let j : Fin (n+1) := ⟨i.val+1,by omega⟩
        have e : i.val+1=j.val := rfl
        have st : top w i=top v i := shared_top (fun k hk => ih k (by change i.val<k.val at hk; omega))
        have sj := ih j (by dsimp [j]; omega)
        apply p.injective
        rw [hw.1 i j e,hv.1 i j e,st,sj]
  exact suf n i (by omega)

theorem undo_inj {n} : Function.Injective (undo (n:=n)) := fun w v h =>
  graph_word_unique (h ▸ undo_graph w) (undo_graph v)

noncomputable def F {n} : P n ≃ P n :=
  (Equiv.ofBijective undo ⟨undo_inj,Finite.injective_iff_surjective.mp undo_inj⟩).symm

theorem F_graph {n} (p : P n) : Foata p (F p) := by
  have eq : undo (F p)=p := (F (n:=n)).symm_apply_apply _
  have g := undo_graph (F p)
  rw [eq] at g
  exact g

end Foatic

end

section

namespace Foatic

def C {n} (p : P n) : P n := p.trans Fin.revPerm
def R {n} (p : P n) : P n := Fin.revPerm.trans p
def Q {n} (p : P n) : P n := C (R p)
def I {n} (p : P n) : P n := p.symm
def D {n} (p : P n) : P n := Q (I p)

@[simp] theorem Q_apply {n} (p : P n) (i) : Q p i=(p i.rev).rev := rfl
@[simp] theorem Q_Q {n} (p : P n) : Q (Q p)=p := by apply Equiv.ext; intro i; simp
theorem rev_step {n} {i j : Fin (n+1)} (e : i.val+1=j.val) : j.rev.val+1=i.rev.val := by
  have a := i.isLt
  have b := j.isLt
  change n+1-(j.val+1)+1=n+1-(i.val+1)
  omega

/-- A permutation has just one cycle exactly when it admits no proper nonempty
forward-invariant subset. This definition counts the singleton case. -/
def single {n} (p : P n) : Prop := ∀ S : Set (Fin (n+1)), S.Nonempty →
    (∀ x∈S, p x∈S) → ∀ x, x∈S

theorem single_Q {n} (p : P n) : single (Q p) ↔ single p := by
  have f (u : P n) (h : single u) : single (Q u) := by
    intro S ne stable x
    let T : Set (Fin (n+1)) := {v | v.rev ∈ S}
    obtain ⟨y,hy⟩ := ne
    have nt : T.Nonempty := ⟨y.rev,by simpa [T] using hy⟩
    have st : ∀ z∈T, u z∈T := by
      intro z hz
      simpa [T] using stable z.rev hz
    simpa [T] using h T nt st x.rev
  exact ⟨fun h => Q_Q p ▸ f (Q p) h,f p⟩

theorem front_max {n} {p w : P n} (h : Foata p w) : w 0=Fin.last n ↔ single p := by
  constructor
  · intro eq S ne st x
    have tt (i : Fin (n+1)) : top w i=Fin.last n :=
      le_antisymm (Fin.le_last _) (eq ▸ before_le w (Fin.zero_le i))
    have walk (a b : Fin (n+1)) (e : a.val+1=b.val) : p (w a)=w b :=
      right_low h e (by rw [tt]; exact Fin.le_last _)
    obtain ⟨y,hy⟩ := ne
    let a := w.symm y
    have wa : w a∈S := by simpa [a] using hy
    have walk_all (i j : Fin (n+1)) (hi : w i∈S) (ij : i≤j) : w j∈S := by
      have steps : ∀ d (k : Fin (n+1)), k.val=i.val+d → w k∈S := by
        intro d
        induction d with
        | zero => intro k hk; exact (Fin.ext (by omega) : k=i) ▸ hi
        | succ d ih =>
          intro k hk
          let b : Fin (n+1) := ⟨i.val+d,by have := k.isLt; omega⟩
          have e : b.val+1=k.val := by dsimp [b]; omega
          exact walk b k e ▸ st _ (ih b rfl)
      exact steps (j.val-i.val) j (by change i.val≤j.val at ij; omega)
    have hit := st _ (walk_all a (Fin.last n) wa (Fin.le_last _))
    rw [h.2,← eq] at hit
    simpa using walk_all 0 (w.symm x) hit (Fin.zero_le _)
  · intro trans
    by_contra ne
    let S : Set (Fin (n+1)) := {x | top w (w.symm x)=w 0}
    have ns : S.Nonempty := ⟨w 0,by simp [S,top_zero]⟩
    have st : ∀ x∈S, p x∈S := by
      intro x hx
      let i := w.symm x
      have wi : w i=x := w.apply_symm_apply _
      have ti : top w i=w 0 := hx
      have nl : i≠Fin.last n := by intro e; rw [e,top_last] at ti; exact ne ti.symm
      let j : Fin (n+1) := ⟨i.val+1,by have := i.isLt; have := Fin.val_ne_of_ne nl; change i.val≠n at this; omega⟩
      by_cases rise : top w i<w j
      · rw [← wi,right_high h (show i.val+1=j.val from rfl) rise,ti]
        simp [S,top_zero]
      · rw [← wi,right_low h (show i.val+1=j.val from rfl) (le_of_not_gt rise)]
        simp only [S,Set.mem_setOf_eq,Equiv.symm_apply_apply]
        rwa [top_step _ (show i.val+1=j.val from rfl),max_eq_left (le_of_not_gt rise)]
    have last := trans S ns st (w (Fin.last n))
    have z : Fin.last n=w 0 := by simpa [S,top_last] using last
    exact ne z.symm

theorem down_Q_forward {n} {p w u : P n} (h : Foata p w) (k : Foata u (Q w))
    {x y} (e : p x=y) (d : y<x) : u y.rev=x.rev := by
  obtain ⟨i,j,ij,wi,wj,lt⟩ := (below_edge h).mp ⟨e,d⟩
  exact ((below_edge k).2 ⟨j.rev,i.rev,rev_step ij,by simp [wj],by simp [wi],by simpa using lt⟩).1

end Foatic

end

section

namespace Foatic

def RMin {n} (p : P n) (x : Fin (n+1)) := ∀ z, x<z → p x<p z
def LMax {n} (p : P n) (x : Fin (n+1)) := ∀ z, z<x → p z<p x

noncomputable def count {n} (s : Fin (n+1) → Prop) : ℕ := by classical exact (Finset.univ.filter s).card

theorem count_equiv {n} {s t : Fin (n+1) → Prop} (g : P n) (h : ∀ x, s x ↔ t (g x)) :
    count s=count t := by
  classical
  exact Finset.card_equiv g (by simpa [count] using h)

theorem rmin_le {n} (p : P n) {x} (h : RMin p x) : p x ≤ x := by
  have f : Set.MapsTo p.symm (Finset.Iio (p x)) (Finset.Iio x) := by
    intro y hy
    have low : y<p x := Finset.mem_Iio.mp hy
    apply Finset.mem_Iio.mpr
    by_contra! bad
    rcases eq_or_lt_of_le bad with eq|lt
    · have a := congrArg p eq
      simp only [Equiv.apply_symm_apply] at a
      omega
    · have a := h _ lt
      simp only [Equiv.apply_symm_apply] at a
      omega
  have c := Finset.card_le_card_of_injOn p.symm f p.symm.injective.injOn
  simpa using c

def EdgeDual {n} (p u : P n) := ∀ x y, (p x=y ∧ y<x) ↔ (u y.rev=x.rev ∧ x.rev<y.rev)

theorem edge_dual {n} {p u w : P n} (hp : Foata p w) (hu : Foata u (Q w)) : EdgeDual p u := by
  intro x y
  constructor
  · rintro ⟨e,h⟩; exact ⟨down_Q_forward hp hu e h,Fin.rev_lt_rev.mpr h⟩
  · rintro ⟨e,h⟩
    have rw : Foata p (Q (Q w)) := by simpa using hp
    have back := down_Q_forward hu rw e h
    exact ⟨by simpa using back,Fin.rev_lt_rev.mp h⟩

theorem dual_symm {n} {p u : P n} (h : EdgeDual p u) : EdgeDual u p := by
  intro x y
  simpa using (h y.rev x.rev).symm

theorem fixed_rmin_iff {n} (p : P n) (x) : (p x=x ∧ RMin p x) ↔
    ∀ a b, p a=b → b<a → b≤x → x≤a → False := by
  constructor
  · rintro ⟨eq,rm⟩ a b edge lt lo hi
    rcases eq_or_lt_of_le hi with rfl|s
    · rw [eq] at edge; omega
    · have c := rm _ s; rw [eq,edge] at c; omega
  · intro h
    have gr : ∀ z, x<z → x<p z := by
      intro z l
      by_contra! bad
      exact h _ _ rfl (lt_of_le_of_lt bad l) bad l.le
    have low : x≤p x := le_of_not_gt (fun a => h _ _ rfl a a.le le_rfl)
    have pre : p.symm x ≤ x := by
      by_contra! bad
      have high := gr _ bad
      simp at high
    have eq : p x=x := by
      by_contra wrong
      have hsub : (Finset.Ioi x).image p ⊆ Finset.Ioi x := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_Ioi.mpr (gr _ (Finset.mem_Ioi.mp hz))
      have hset : (Finset.Ioi x).image p = Finset.Ioi x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ p.injective])
      have mem : p x∈(Finset.Ioi x).image p := by rw [hset]; exact Finset.mem_Ioi.mpr (lt_of_le_of_ne low (Ne.symm wrong))
      obtain ⟨z,hz,e⟩ := Finset.mem_image.mp mem
      exact (Finset.mem_Ioi.mp hz).ne (p.injective e).symm
    exact ⟨eq,fun z l => by rw [eq]; exact gr z l⟩

theorem dual_record {n} {p u : P n} (h : EdgeDual p u) {x} (rm : RMin p x) :
    u (p x).rev=x.rev ∧ RMin u (p x).rev := by
  rcases eq_or_lt_of_le (rmin_le p rm) with eq|lt
  · rw [eq]
    apply (fixed_rmin_iff u _).2
    intro a b ed low bl la
    have rev := (dual_symm h _ _).1 ⟨ed,low⟩
    exact (fixed_rmin_iff p _).1 ⟨eq,rm⟩ _ _ rev.1 rev.2
      (by simpa using Fin.rev_le_rev.mpr la) (by simpa using Fin.rev_le_rev.mpr bl)
  · have image := (h _ _).1 ⟨rfl,lt⟩
    refine ⟨image.1,?_⟩
    intro z hz
    rw [image.1]
    by_contra! bad
    have ne : u z≠x.rev := fun eq => hz.ne ((u.injective (image.1.trans eq.symm)))
    have b := lt_of_le_of_ne bad ne
    have dz : u z<z := b.trans (image.2.trans hz)
    have ed := ((dual_symm h) z (u z)).1 ⟨rfl,dz⟩
    have xz : x < (u z).rev := by simpa using Fin.rev_lt_rev.mpr b
    have ord := rm _ xz
    rw [ed.1] at ord
    have flip := Fin.rev_lt_rev.mpr hz
    simp only [Fin.rev_rev] at flip
    omega

theorem dual_records_count {n} {p u : P n} (h : EdgeDual p u) :
    count (RMin p)=count (RMin u) := by
  classical
  apply Finset.card_bij' (fun x _ => (p x).rev) (fun y _ => (u y).rev)
  · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dual_record h (Finset.mem_filter.mp hx).2).2⟩
  · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dual_record (dual_symm h) (Finset.mem_filter.mp hy).2).2⟩
  · intro x hx; simp [(dual_record h (Finset.mem_filter.mp hx).2).1]
  · intro y hy; simp [(dual_record (dual_symm h) (Finset.mem_filter.mp hy).2).1]

theorem inverse_records {n} (p : P n) : count (RMin p)=count (LMax (I p)) := by
  apply count_equiv p
  intro x
  constructor
  · intro h y hy
    change p.symm y<p.symm (p x)
    rw [p.symm_apply_apply]
    by_contra! bad
    rcases eq_or_lt_of_le bad with eq|s
    · have rel := congrArg p eq; simp at rel; omega
    · have rel := h _ s; simp at rel; omega
  · intro h y hy
    by_contra! bad
    rcases eq_or_lt_of_le bad with eq|s
    · exact hy.ne (p.injective eq).symm
    · have rel := h _ s
      change p.symm (p y)<p.symm (p x) at rel
      simp at rel
      omega

theorem Q_records {n} (p : P n) : count (RMin p)=count (LMax (Q p)) := by
  apply count_equiv Fin.revPerm
  intro x
  constructor
  · intro h y hy
    have ord := h y.rev (by simpa using Fin.rev_lt_rev.mpr hy)
    simpa using Fin.rev_lt_rev.mpr ord
  · intro h y hy
    have ord := h y.rev (Fin.rev_lt_rev.mpr hy)
    simpa using ord

end Foatic

end

section

namespace Foatic

noncomputable section

noncomputable def flag (P : Prop) : ℤ := by classical exact if P then 1 else 0
def a {n} (p : P n) := flag (p 0=0)
def b {n} (p : P n) := flag (p (Fin.last n)=Fin.last n)
def c {n} (p : P n) := flag (p 0=Fin.last n)
def d {n} (p : P n) := flag (p (Fin.last n)=0)
def e {n} (p : P n) := flag (single p)

noncomputable def turn {n} (A B : P n → P n) (p : P n) := B (undo (A (F p)))

@[simp] theorem a_C {n} (p : P n) : a (C p)=c p := by
  simp [a,c,C,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem b_C {n} (p : P n) : b (C p)=d p := by
  simp [b,d,C,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem c_C {n} (p : P n) : c (C p)=a p := by
  simp [c,a,C,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem d_C {n} (p : P n) : d (C p)=b p := by
  simp [d,b,C,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem a_R {n} (p : P n) : a (R p)=d p := by
  simp [a,d,R] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem b_R {n} (p : P n) : b (R p)=c p := by
  simp [b,c,R] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem c_R {n} (p : P n) : c (R p)=b p := by
  simp [c,b,R] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem d_R {n} (p : P n) : d (R p)=a p := by
  simp [d,a,R] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem a_Q {n} (p : P n) : a (Q p)=b p := by
  simp [a,b,Q_apply,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem b_Q {n} (p : P n) : b (Q p)=a p := by
  simp [b,a,Q_apply,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem c_Q {n} (p : P n) : c (Q p)=d p := by
  simp [c,d,Q_apply,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem d_Q {n} (p : P n) : d (Q p)=c p := by
  simp [d,c,Q_apply,Fin.rev_eq_iff] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem a_I {n} (p : P n) : a (I p)=a p := by
  simp [a,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem b_I {n} (p : P n) : b (I p)=b p := by
  simp [b,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem c_I {n} (p : P n) : c (I p)=d p := by
  simp [c,d,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem d_I {n} (p : P n) : d (I p)=c p := by
  simp [d,c,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem a_D {n} (p : P n) : a (D p)=b p := by
  simp [a,b,D,Q_apply,Fin.rev_eq_iff,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem b_D {n} (p : P n) : b (D p)=a p := by
  simp [b,a,D,Q_apply,Fin.rev_eq_iff,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem c_D {n} (p : P n) : c (D p)=c p := by
  simp [c,D,Q_apply,Fin.rev_eq_iff,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem d_D {n} (p : P n) : d (D p)=d p := by
  simp [d,D,Q_apply,Fin.rev_eq_iff,I,Equiv.symm_apply_eq] <;> exact congrArg flag (propext eq_comm)
@[simp] theorem a_F {n} (p : P n) : a (F p)=a p := congrArg flag (propext (front_min (F_graph p)))
@[simp] theorem a_undo {n} (w : P n) : a (undo w)=a w := (congrArg flag (propext (front_min (undo_graph w)))).symm
@[simp] theorem b_F {n} (p : P n) : b (F p)=b p := congrArg flag (propext (back_max (F_graph p)))
@[simp] theorem b_undo {n} (w : P n) : b (undo w)=b w := (congrArg flag (propext (back_max (undo_graph w)))).symm
@[simp] theorem c_F {n} (p : P n) : c (F p)=e p := congrArg flag (propext (front_max (F_graph p)))
@[simp] theorem e_undo {n} (w : P n) : e (undo w)=c w := (congrArg flag (propext (front_max (undo_graph w)))).symm
@[simp] theorem d_F {n} (p : P n) : d (F p)=c p := congrArg flag (propext (back_min (F_graph p)))
@[simp] theorem c_undo {n} (w : P n) : c (undo w)=d w := (congrArg flag (propext (back_min (undo_graph w)))).symm

@[simp] theorem e_Q {n} (p : P n) : e (Q p)=e p := congrArg flag (propext (single_Q p))

@[simp] theorem d_undo_Q {n} (p : P n) : d (undo (Q (F p)))=d p := by
  apply congrArg flag
  apply propext
  by_cases hn : 0<n
  · have dual := edge_dual (F_graph p) (undo_graph (Q (F p))) (Fin.last n) 0
    have pos : (0:Fin (n+1))<Fin.last n := hn
    simpa [pos] using dual.symm
  · obtain rfl : n=0 := by omega
    have uniq (v : Fin (0+1)) : v=0 := Fin.ext (by have := v.isLt; change v.val=0; omega)
    exact iff_of_true (uniq _) (uniq _)

def down {n} (p : P n) := count (fun x => p x<x)
def up {n} (p : P n) := count (fun x => x<p x)
def weak {n} (p : P n) := count (fun x => x≤p x)

theorem weak_down {n} (p : P n) : weak p+down p=n+1 := by
  classical
  unfold weak down count
  have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => x≤p x)
  convert h using 1
  · congr 1 <;> apply congrArg Finset.card <;> ext x <;> simp
  · simp

theorem dual_down {n} {p u : P n} (h : EdgeDual p u) : down p=down u := by
  apply count_equiv (p.trans Fin.revPerm)
  intro x
  change p x<x ↔ u (p x).rev<(p x).rev
  constructor
  · intro lo
    have ed := (h _ _).1 ⟨rfl,lo⟩
    rw [ed.1]
    exact ed.2
  · intro lo
    have ed := ((dual_symm h) _ _).1 ⟨rfl,lo⟩
    simp only [Fin.rev_rev] at ed
    have eq := p.injective ed.1
    rw [eq] at ed
    exact ed.2

theorem down_I {n} (p : P n) : down p=up (I p) := by
  apply count_equiv p
  intro x
  simp [I]

theorem down_Q {n} (p : P n) : down p=up (Q p) := by
  apply count_equiv Fin.revPerm
  intro x
  simp

/-- Rows 1–9 of Mao's Table 4.  Each paired equality is written as the
pointwise coboundary for precisely the indicated certificate. -/
theorem endpoint_certificates {n} (p : P n) :
    (a p-b p = a p-a (turn C C p)) ∧
    (a p-b p = -b p-(-b (turn R R p))) ∧
    (a p-b p = (-b p-d p)-(-b (turn Q C p)-d (turn Q C p))) ∧
    (a p-b p = (a p+d p)-(a (turn Q R p)+d (turn Q R p))) ∧
    (a p-b p = a p-a (turn I Q p)) ∧
    (a p-b p = a p-a (turn I D p)) ∧
    (a p-b p = a p-a (turn D I p)) ∧
    (a p-b p = (-b p-e p)-(-b (turn C Q p)-e (turn C Q p))) ∧
    (a p-b p = (a p+e p)-(a (turn R Q p)+e (turn R Q p))) := by
  simp only [turn,a_C,b_C,c_C,d_C,a_R,b_R,c_R,d_R,a_Q,b_Q,c_Q,d_Q,
    a_I,b_I,c_I,d_I,a_D,b_D,c_D,d_D,e_Q,a_undo,b_undo,c_undo,e_undo,
    a_F,b_F,c_F,d_F,d_undo_Q]
  repeat' apply And.intro
  all_goals first | trivial | omega

/-- Rows 10–11, including the specified additive constant, the permutation length. -/
theorem excedance_certificates {n} (p : P n) :
    (↑(weak p)+↑(up p) : ℤ) = (n+1 : ℕ)+(up p : ℤ)-up (turn Q I p) ∧
    (↑(weak p)+↑(up p) : ℤ) = (n+1 : ℕ)+(up p : ℤ)-up (turn Q Q p) := by
  have h := dual_down (edge_dual (F_graph p) (undo_graph (Q (F p))))
  have hI := down_I (undo (Q (F p)))
  have hQ := down_Q (undo (Q (F p)))
  have sz := weak_down p
  unfold turn
  omega

/-- Rows 12–13, including the right-to-left record identity under Foata
reverse-complementation used in the original paper. -/
theorem record_certificates {n} (p : P n) :
    (count (LMax p) : ℤ)-count (RMin p) = (count (LMax p):ℤ)-count (LMax (turn Q I p)) ∧
    (count (LMax p) : ℤ)-count (RMin p) = (count (LMax p):ℤ)-count (LMax (turn Q Q p)) := by
  have h := dual_records_count (edge_dual (F_graph p) (undo_graph (Q (F p))))
  have hI := inverse_records (undo (Q (F p)))
  have hQ := Q_records (undo (Q (F p)))
  unfold turn
  omega

/-- Summing any of these pointwise certificates around a closed orbit gives
the proposed average, expressed without division. -/
theorem closed_orbit_sum {X : Type*} (step : X → X) (s f : X → ℤ) (c : ℤ)
    (certificate : ∀ x, s x=f x-f (step x)+c) (x : X) (k : ℕ)
    (closed : step^[k] x=x) :
    ∑ j ∈ Finset.range k, s (step^[j] x) = (k:ℤ)*c := by
  have h (m : ℕ) : ∑ j ∈ Finset.range m, s (step^[j] x) =
      f x-f (step^[m] x)+(m:ℤ)*c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,certificate,Function.iterate_succ_apply']
      push_cast
      rw [Int.add_mul,Int.one_mul]
      omega
  simpa [closed] using h k

end

end Foatic

end
