module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LookupAffine

abbrev Bits (d : ℕ) := Fin d → Bool

/-- Precisely the output functions formed from coordinates, constants and XOR. -/
inductive Affine {d : ℕ} : (Bits d → Bool) → Prop where
  | const (v : Bool) : Affine (fun _ => v)
  | coord (i : Fin d) : Affine (fun x => x i)
  | xor {f g} : Affine f → Affine g → Affine (fun x => (f x).xor (g x))

theorem coordinate {d : ℕ} {a b : Bits d} (ne : a ≠ b) : ∃ i, a i ≠ b i := by
  classical
  by_contra! h
  exact ne (funext h)

theorem isolate {d : ℕ} {a b c : Bits d} (ab : a ≠ b) (ac : a ≠ c) :
    ∃ f, Affine f ∧ f a = true ∧ f b = false ∧ f c = false := by
  obtain ⟨i,hi⟩ := coordinate ab
  obtain ⟨j,hj⟩ := coordinate ac
  let f (x : Bits d) := (x i).xor (a i)
  let g (x : Bits d) := (x j).xor (a j)
  have af : Affine f := Affine.xor (.coord i) (.const _)
  have ag : Affine g := Affine.xor (.coord j) (.const _)
  have fa : f a = false := by simp [f]
  have ga : g a = false := by simp [g]
  have fb : f b = true := by dsimp [f]; cases ha : a i <;> cases hb : b i <;> simp_all
  have gc : g c = true := by dsimp [g]; cases ha : a j <;> cases hb : c j <;> simp_all
  suffices ∃ h, Affine h ∧ h a = false ∧ h b = true ∧ h c = true by
    obtain ⟨h,ah,ha,hb,hc⟩ := this
    exact ⟨_,Affine.xor ah (.const true),by simp [ha],by simp [hb],by simp [hc]⟩
  cases fc : f c with
  | true => exact ⟨f,af,fa,fb,fc⟩
  | false =>
    cases gb : g b with
    | true => exact ⟨g,ag,ga,gb,gc⟩
    | false => exact ⟨_,Affine.xor af ag,by simp [fa,ga],by simp [fb,gb],by simp [fc,gc]⟩

theorem two_agree {d : ℕ} (f : Bits d → Bool) (a b c : Bits d) (bc : f b = f c) :
    ∃ h, Affine h ∧ h a = f a ∧ h b = f b ∧ h c = f c := by
  by_cases ab : f a = f b
  · exact ⟨_,Affine.const (f a),rfl,ab,ab.trans bc⟩
  obtain ⟨g,ag,ga,gb,gc⟩ := isolate (fun e => ab (congrArg f e)) (fun e => ab ((congrArg f e).trans bc.symm))
  refine ⟨_,Affine.xor ag (.const (f b)),?_,by simp [gb],by simp [gc,bc]⟩
  rw [ga]
  cases ha : f a <;> cases hb : f b <;> simp_all

theorem triple {d : ℕ} (f : Bits d → Bool) (a b c : Bits d) :
    ∃ h, Affine h ∧ h a = f a ∧ h b = f b ∧ h c = f c := by
  by_cases bc : f b = f c
  · exact two_agree f a b c bc
  by_cases ac : f a = f c
  · obtain ⟨h,ah,hb,ha,hc⟩ := two_agree f b a c ac
    exact ⟨h,ah,ha,hb,hc⟩
  have ab : f a = f b := by cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp_all
  obtain ⟨h,ah,hc,ha,hb⟩ := two_agree f c a b ab
  exact ⟨h,ah,ha,hb,hc⟩

/-- Any existing arbitrary decoder on a column of size at most three can
be replaced by an affine one without changing its encoder or its width. -/
theorem sparse_decoder {V : Type*} {d : ℕ} (D : Finset V) (small : D.card ≤ 3)
    (z : V → Bits d) (f : Bits d → Bool) :
    ∃ h, Affine h ∧ ∀ x ∈ D, h (z x) = f (z x) := by
  classical
  have cas : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
  rcases cas with zero | one | two | three
  · obtain rfl := Finset.card_eq_zero.mp zero
    exact ⟨_,Affine.const false,by simp⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨_,Affine.const (f (z x)),by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp two
    obtain ⟨h,ah,hx,hy,_⟩ := triple f (z x) (z y) (z y)
    exact ⟨h,ah,by simpa using And.intro hx hy⟩
  · obtain ⟨x,y,w,_,_,_,rfl⟩ := Finset.card_eq_three.mp three
    obtain ⟨h,ah,hx,hy,hw⟩ := triple f (z x) (z y) (z w)
    exact ⟨h,ah,by simpa using And.intro hx (And.intro hy hw)⟩

/-- All four-address truth tables, with one column per labeling. -/
def AllLabels (d : ℕ) (decoder : (Bits d → Bool) → Prop) : Prop :=
  ∃ z : Bits 2 → Bits d, ∀ f : Bits 2 → Bool, ∃ h, decoder h ∧ ∀ x, h (z x) = f x

def corner (a b : Bool) : Bits 2 := fun i => if i = 0 then a else b

theorem even_square {f : Bits 2 → Bool} (h : Affine f) :
    ((f (corner false false)).xor (f (corner true false))) =
      ((f (corner false true)).xor (f (corner true true))) := by
  induction h with
  | const => rfl
  | coord i => fin_cases i <;> rfl
  | @xor f g hf hg ih jh =>
    have shuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    change ((f _ ^^ g _) ^^ (f _ ^^ g _)) = ((f _ ^^ g _) ^^ (f _ ^^ g _))
    calc _ = ((f (corner false false) ^^ f (corner true false)) ^^
          (g (corner false false) ^^ g (corner true false))) := shuffle ..
         _ = _ := by rw [ih,jh]; exact shuffle ..

theorem four_breakpoint : AllLabels 2 (fun _ => True) ∧ ¬ AllLabels 2 Affine ∧ AllLabels 3 Affine := by
  constructor
  · exact ⟨id,fun f => ⟨f,trivial,fun _ => rfl⟩⟩
  constructor
  · rintro ⟨z,dec⟩
    have inj : Function.Injective z := by
      intro x y eq
      obtain ⟨h,_,hh⟩ := dec (fun i => decide (i=x))
      have same := (hh y).symm.trans ((congrArg h eq.symm).trans (hh x))
      exact (of_decide_eq_true (same.trans (by simp))).symm
    have surj := (Finite.injective_iff_surjective.mp inj)
    let andGate (x : Bits 2) := x 0 && x 1
    obtain ⟨h,ah,hh⟩ := dec (fun x => andGate (z x))
    have eq : h = andGate := funext fun v => by obtain ⟨x,rfl⟩ := surj v; exact hh x
    subst h
    exact (by decide : ((andGate (corner false false)).xor (andGate (corner true false))) ≠
      ((andGate (corner false true)).xor (andGate (corner true true)))) (even_square ah)
  · let enc (x : Bits 2) : Bits 3 := fun i => if i=0 then (!x 0 && x 1)
        else if i=1 then (x 0 && !x 1) else (x 0 && x 1)
    refine ⟨enc,fun f => ?_⟩
    let mask (i : Fin 3) (v : Bool) : Bits 3 → Bool := fun x => if v then x i else false
    have maskAff (i : Fin 3) (v : Bool) : Affine (mask i v) := by
      cases v
      · exact .const false
      · exact .coord i
    let base := f (corner false false)
    let code (a b : Bool) := (f (corner a b)).xor base
    refine ⟨_,Affine.xor (Affine.xor (Affine.xor (.const base) (maskAff 0 (code false true)))
      (maskAff 1 (code true false))) (maskAff 2 (code true true)),fun x => ?_⟩
    have repr : x = corner (x 0) (x 1) := by funext i; fin_cases i <;> rfl
    generalize ha : x 0 = a at repr
    generalize hb : x 1 = b at repr
    subst x
    have c0 (u v : Bool) : corner u v 0 = u := rfl
    have c1 (u v : Bool) : corner u v 1 = v := rfl
    have trans (u v : Bool) : (u ^^ (v ^^ u)) = v := by cases u <;> cases v <;> rfl
    cases a <;> cases b <;> simp [enc,mask,code,base,c0,c1] <;> apply trans

end LookupAffine
