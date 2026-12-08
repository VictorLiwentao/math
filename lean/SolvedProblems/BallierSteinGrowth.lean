module
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace BallierStein.Growth
open Function

variable {K : Type*} [Group K] (C D : Subgroup K) (θ : C ≃* D)

/-- The regular actions of two isomorphic subgroups of a finite group are intertwined
by a permutation of the ambient group: match their right transversals. -/
theorem intertwiner [Finite K] :
    ∃ e : Equiv.Perm K, ∀ c : C, ∀ x : K, e (c*x) = (θ c : K)*e x := by
  classical
  obtain ⟨S,hs,_⟩ := C.exists_isComplement_right 1
  obtain ⟨T,ht,_⟩ := D.exists_isComplement_right 1
  have card : Nat.card S = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := C))
    calc
      _ = Nat.card K := hs.card_mul_card
      _ = Nat.card D * Nat.card T := ht.card_mul_card.symm
      _ = _ := by rw [Nat.card_congr θ.toEquiv]
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let b : S ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  let e := hs.equiv.trans ((θ.toEquiv.prodCongr b).trans ht.equiv.symm)
  refine ⟨e,fun c x => ?_⟩
  change ((θ (hs.equiv (c*x)).1 : D) : K) * (b (hs.equiv (c*x)).2 : K) =
    (θ c : K) * ((θ (hs.equiv x).1 : K) * (b (hs.equiv x).2 : K))
  rw [hs.equiv_mul_left c x]
  simp [mul_assoc]

/-- Left regular action on two independent copies of the underlying set. -/
def regular (K : Type*) [Group K] : K →* Equiv.Perm (K × Bool) where
  toFun k := (Equiv.mulLeft k).prodCongr (Equiv.refl _)
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [mul_assoc]

theorem regular_injective : Injective (regular K) := by
  intro a b h
  have := congrArg (fun e : Equiv.Perm (K × Bool) => (e (1,false)).1) h
  simpa [regular] using this

noncomputable def flipCoset (C : Subgroup K) : Equiv.Perm (K × Bool) := by
  classical
  let f (p : K × Bool) := (p.1,if p.1 ∈ C then !p.2 else p.2)
  exact ⟨f,f,fun p=>by cases p; simp [f]; split <;> simp,fun p=>by cases p; simp [f]; split <;> simp⟩

noncomputable def time (C : Subgroup K) (e : Equiv.Perm K) : Equiv.Perm (K × Bool) :=
  (flipCoset C).trans (e.prodCongr (Equiv.refl _))

theorem time_apply (e : Equiv.Perm K) (x : K) (b : Bool) :
    time C e (x,b) = (e x,by classical exact if x ∈ C then !b else b) := rfl

/-- Twisting the intertwiner between the two copies on the coset C forces genuine growth.
In this finite quotient the old base is faithful, and the conjugate of some base element
does not belong to the image of the base. -/
theorem finite_growth_witness [Finite K] (proper : C ≠ ⊤) :
    ∃ ρ : HNNExtension K C D θ →* Equiv.Perm (K × Bool),
      Injective (ρ.comp HNNExtension.of) ∧
      ∃ k : K, ρ (HNNExtension.t * HNNExtension.of k * HNNExtension.t⁻¹) ∉
        (ρ.comp HNNExtension.of).range := by
  classical
  obtain ⟨e,he⟩ := intertwiner C D θ
  let T := time C e
  have rel (c : C) : T * regular K (c:K) = regular K (θ c : K) * T := by
    ext ⟨x,b⟩ : 1
    change time C e ((c:K)*x,b) = ((θ c : K)*(time C e (x,b)).1,(time C e (x,b)).2)
    simp only [time_apply,he]
    rw [C.mul_mem_cancel_left c.2]
  let ρ := HNNExtension.lift (regular K) T rel
  have base : ρ.comp HNNExtension.of = regular K := by ext k : 1; simp [ρ]
  obtain ⟨k,hk⟩ : ∃ k : K, k ∉ C := by
    by_contra! h
    exact proper (eq_top_iff.mpr (fun x _ => h x))
  refine ⟨ρ,base ▸ regular_injective,k,?_⟩
  rw [base]
  rintro ⟨l,hl⟩
  simp [ρ,map_mul] at hl
  have ht : regular K l * T = T * regular K k := by rw [hl]; simp [mul_assoc]
  have h := congrArg (fun z : Equiv.Perm (K × Bool) => (z (1,false)).2) ht
  change (time C e (1,false)).2 = (time C e (k*1,false)).2 at h
  simp [time_apply,hk] at h

universe u

/-- A finite-base HNN with proper associated subgroup. -/
structure Stage where
  K : Type u
  [groupK : Group K]
  [finiteK : Finite K]
  C : Subgroup K
  D : Subgroup K
  theta : C ≃* D
  proper : C ≠ ⊤

attribute [instance] Stage.groupK Stage.finiteK

abbrev Stage.H (s : Stage) := HNNExtension s.K s.C s.D s.theta
abbrev Stage.base (s : Stage) : s.K →* s.H := HNNExtension.of
abbrev Stage.t (s : Stage) : s.H := HNNExtension.t

/-- The newly retained quotient remembers the whole next base, as well as the
marked input quotient. This formulation can be iterated with a product of
the preceding quotient and a new tiling witness. -/
structure Extension (s : Stage.{u}) {P : Type u} [Group P] (h : s.H →* P) where
  next : Stage.{u}
  step : s.H →* next.H
  onto : Surjective step
  embed : s.K →* next.K
  faithful : Injective embed
  base_comm : step.comp s.base = next.base.comp embed
  stable_letter : step s.t = next.t
  conj_base : ∀ x : s.K, next.t * next.base (embed x) * next.t⁻¹ ∈ next.base.range
  grow : Nat.card s.K < Nat.card next.K
  Q : Type u
  [groupQ : Group Q]
  [finiteQ : Finite Q]
  quotient : next.H →* Q
  quotient_onto : Surjective quotient
  separates : Injective (quotient.comp next.base)
  project : Q →* P
  retained : (project.comp quotient).comp step = h

/-- Constructively invert an injective homomorphism over its image. -/
def rangeEquiv {G V : Type*} [Group G] [Group V] [Fintype G] [DecidableEq V]
    (f : G →* V) (hi : Injective f) : G ≃* f.range where
  toFun := f.rangeRestrict
  invFun := hi.invOfMemRange
  left_inv := hi.right_inv_of_invOfMemRange
  right_inv x := Subtype.ext (hi.left_inv_of_invOfMemRange x)
  map_mul' := map_mul _

/-- Assemble the successor from the finite growth permutation and a map to the
quotient to be retained. Its group operations and its new edge isomorphism
are executable, with the finite witness supplied as data. -/
def assemble (s : Stage.{u}) {P : Type u} [Group P] [Finite P] [DecidableEq P]
    [Fintype s.K] [DecidableEq s.K] (h : s.H →* P)
    (σ : s.H →* Equiv.Perm (s.K × Bool)) (inj : Injective (σ.comp s.base))
    (escapes : ∃ k : s.K, σ (s.t * s.base k * s.t⁻¹) ∉ (σ.comp s.base).range) : Extension s h := by
  let ρ := σ.prod h
  let U := ρ.range
  let r : s.H →* U := ρ.rangeRestrict
  let f := r.comp s.base
  let τ := r s.t
  let g := (MulAut.conj τ).toMonoidHom.comp f
  have fi : Injective f := by
    intro a b e
    exact inj (congrArg (fun z : U => z.val.1) e)
  have gi : Injective g := (MulAut.conj τ).injective.comp fi
  let B := f.range ⊔ g.range
  let F := f.codRestrict B (fun x=>(le_sup_left : f.range ≤ B) ⟨x,rfl⟩)
  let T := g.codRestrict B (fun x=>(le_sup_right : g.range ≤ B) ⟨x,rfl⟩)
  have Fi : Injective F := fun a b e => fi (congrArg Subtype.val e)
  have Ti : Injective T := fun a b e => gi (congrArg Subtype.val e)
  let _ : DecidableEq U := fun x y=>decidable_of_iff (x.val=y.val) Subtype.ext_iff.symm
  let _ : DecidableEq B := fun x y=>decidable_of_iff (x.val=y.val) Subtype.ext_iff.symm
  let eF : s.K ≃* F.range := rangeEquiv F Fi
  let eT : s.K ≃* T.range := rangeEquiv T Ti
  let iso := eF.symm.trans eT
  have isoF (x : s.K) : ((iso (eF x) : T.range) : B) = T x := by simp only [iso,MulEquiv.trans_apply,eF.symm_apply_apply]; rfl
  have grow : Nat.card s.K < Nat.card B := by
    obtain ⟨k,hk⟩ := escapes
    have out : g k ∉ f.range := by
      rintro ⟨l,eq⟩
      apply hk
      refine ⟨l,?_⟩
      have q := congrArg (fun z : U => z.val.1) eq
      change σ (s.base l) = σ s.t * σ (s.base k) * (σ s.t)⁻¹ at q
      simpa only [map_mul,map_inv,MonoidHom.comp_apply] using q
    have lt : f.range < B := lt_of_le_not_ge le_sup_left
      (fun z=>out (z ((le_sup_right : g.range ≤ B) ⟨k,rfl⟩)))
    exact (Nat.card_congr (MonoidHom.ofInjective fi).toEquiv) ▸ Subgroup.card_lt_of_lt lt
  have prop : F.range ≠ ⊤ := by
    intro top
    have onto := MonoidHom.range_eq_top.mp top
    have q := Nat.card_congr (Equiv.ofBijective F ⟨Fi,onto⟩)
    omega
  let s' : Stage := ⟨B,F.range,T.range,iso,prop⟩
  let base' : B →* s'.H := HNNExtension.of
  let t' : s'.H := HNNExtension.t
  have shift (x : s.K) : t' * base' (F x) = base' (T x) * t' := by
    have y := HNNExtension.t_mul_of (φ := iso) (eF x)
    rw [isoF] at y
    exact y
  have compat (c : s.C) : T c = F (s.theta c) := by
    apply Subtype.ext
    change r s.t * r (s.base c) * (r s.t)⁻¹ = r (s.base (s.theta c))
    rw [←map_inv,←map_mul,←map_mul,←HNNExtension.equiv_eq_conj]
  let step := HNNExtension.lift (φ := s.theta) (base'.comp F) t'
    (fun c : s.C => (shift c).trans (by rw [compat c]; rfl))
  have sb (x : s.K) : step (s.base x) = base' (F x) := by simp [step]
  have st : step s.t=t' := HNNExtension.lift_t ..
  have onto : Surjective step := by
    have tmem : t' ∈ step.range := ⟨s.t,st⟩
    have Fmem (x : s.K) : base' (F x) ∈ step.range := ⟨s.base x,sb x⟩
    have Tmem (x : s.K) : base' (T x) ∈ step.range := by
      rw [show base' (T x) = t' * base' (F x) * t'⁻¹ from by rw [shift]; simp]
      exact step.range.mul_mem (step.range.mul_mem tmem (Fmem x)) (step.range.inv_mem tmem)
    let M := (step.range.comap base').map B.subtype
    have contain : B ≤ M := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x,rfl⟩
        exact ⟨F x,Fmem x,rfl⟩
      · rintro _ ⟨x,rfl⟩
        exact ⟨T x,Tmem x,rfl⟩
    intro z
    change z∈step.range
    induction z using HNNExtension.induction_on with
    | of x =>
      obtain ⟨y,hy,eq⟩ := contain x.property
      exact (Subtype.ext eq : y=x) ▸ hy
    | t => exact tmem
    | mul x y hx hy => exact step.range.mul_mem hx hy
    | inv x hx => exact step.range.inv_mem hx
  let incl := B.subtype
  have rel' (v : F.range) : τ * incl v = incl (iso v) * τ := by
    obtain ⟨x,rfl⟩ := eF.surjective v
    rw [isoF]
    change τ*f x=(τ*f x*τ⁻¹)*τ
    simp [mul_assoc]
  let quotient := HNNExtension.lift incl τ rel'
  have composite : quotient.comp step = r := HNNExtension.hom_ext
    (MonoidHom.ext fun x => by change quotient (step (s.base x)) = _; rw [sb]; exact HNNExtension.lift_of ..)
    (by change quotient (step s.t) = _; rw [st]; exact HNNExtension.lift_t ..)
  have qonto : Surjective quotient := by
    intro x
    obtain ⟨w,hw⟩ := ρ.rangeRestrict_surjective x
    exact ⟨step w,by change (quotient.comp step) w = _; rwa [composite]⟩
  let project : U →* P := (MonoidHom.snd _ _).comp U.subtype
  refine ⟨s',step,onto,F,Fi,MonoidHom.ext sb,st,?_,grow,U,quotient,qonto,?_,project,?_⟩
  · intro x
    exact ⟨T x,by change base' (T x) = t' * base' (F x) * t'⁻¹; rw [shift]; simp⟩
  · intro x y e
    change quotient (base' x) = quotient (base' y) at e
    simpa [quotient,base',incl] using e
  · rw [MonoidHom.comp_assoc,composite]
    rfl

theorem extend (s : Stage.{u}) {P : Type u} [Group P] [Finite P] (h : s.H →* P) :
    Nonempty (Extension s h) := by
  classical
  let _ := Fintype.ofFinite s.K
  obtain ⟨σ,i,w⟩ := finite_growth_witness s.C s.D s.theta s.proper
  exact ⟨assemble s h σ i w⟩

end BallierStein.Growth
