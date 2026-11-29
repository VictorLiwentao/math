module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

section

namespace HaltingColors
open Nat.Partrec.Code

/-- The ordinary universal halting problem on a natural-number coding of a program and input. -/
def K (x : ℕ) : Prop := (eval (Denumerable.ofNat Nat.Partrec.Code x.unpair.1) x.unpair.2).Dom

def coordinate (w : ℕ) (i : ℕ) : ℕ :=
  let tail := Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i
  tail.unpair.1

theorem comp_coordinate : Computable₂ coordinate := by
  let next := Computable.snd.comp (Computable.unpair.comp (@Computable.snd ℕ ℕ _ _))
  have tail := Computable.nat_rec (α := ℕ × ℕ) Computable.snd Computable.fst
    (next.comp (@Computable.snd (ℕ × ℕ) (ℕ × ℕ) _ _)).to₂
  exact Computable.fst.comp (Computable.unpair.comp tail)

theorem coordinate_zero (x w) : coordinate (Nat.pair x w) 0 = x := by simp [coordinate]
theorem coordinate_succ (x w i) : coordinate (Nat.pair x w) (i+1) = coordinate w i := by
  have step : Nat.rec (motive := fun _ => ℕ) (Nat.pair x w) (fun _ z => z.unpair.2) (i+1) =
      Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i := by
    induction i with
    | zero => simp
    | succ i ih => exact congrArg (fun z : ℕ => z.unpair.2) ih
  exact congrArg (fun z : ℕ => z.unpair.1) step

/-- One self-referential computable family queries the entry specified by the color
of the actual compiled description. No injectivity or padding of the compiler is needed. -/
theorem control {H : ℕ → Prop} (compiles : K ≤₀ H) {color : ℕ → ℕ} (c : Computable color) :
    ∃ P : ℕ → ℕ, Computable P ∧ ∀ z, H (P z) ↔ K (coordinate z (color (P z))) := by
  obtain ⟨compile,cc,rep⟩ := compiles
  let arg (a : Nat.Partrec.Code) (z : ℕ) :=
    coordinate z (color (compile (Nat.pair (Encodable.encode a) z)))
  have ac : Computable₂ arg := comp_coordinate.comp Computable.snd
    (c.comp (cc.comp (Primrec₂.natPair.to_comp.to₂.comp
      (Primrec.encode.to_comp.comp Computable.fst) Computable.snd)))
  let run (a : Nat.Partrec.Code) (z : ℕ) :=
    eval (Denumerable.ofNat Nat.Partrec.Code (arg a z).unpair.1) (arg a z).unpair.2
  have hr : Partrec₂ run := eval_part.comp
    ((Computable.ofNat _).comp (Computable.fst.comp (Computable.unpair.comp ac)))
    (Computable.snd.comp (Computable.unpair.comp ac))
  obtain ⟨e,he⟩ := fixed_point₂ hr
  refine ⟨fun z => compile (Nat.pair (Encodable.encode e) z),
    cc.comp (Primrec₂.natPair.to_comp.to₂.comp (Computable.const _) Computable.id),?_⟩
  intro z
  rw [← rep]
  simp only [K,Nat.unpair_pair,Denumerable.ofNat_encode,he]
  rfl

theorem searchable {p : ℕ → ℕ → Bool} (hp : Computable₂ p) (total : ∀ x, ∃ y,p x y = true) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x,p x (f x) = true := by
  classical
  let f x := Nat.find (total x)
  refine ⟨f,(Partrec.rfind hp.partrec₂).of_eq_tot ?_,fun x => Nat.find_spec (total x)⟩
  intro x
  exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (total x)).symm,
    fun {y} hy => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (total x) hy)).symm⟩

theorem select_color {H : ℕ → Prop} {color : ℕ → ℕ} (hc : Computable color) (r o : ℕ)
    (P : ℕ → ℕ) (hp : Computable P)
    (in_range : ∀ z, o ≤ color (P z) ∧ color (P z) < o+r)
    (rule : ∀ z, H (P z) ↔ K (coordinate z (color (P z)-o))) :
    ∃ i : ℕ, o ≤ i ∧ i < o+r ∧ K ≤₀ fun w => H w ∧ color w=i := by
  classical
  induction r generalizing o P with
  | zero => have contradiction := in_range 0; omega
  | succ r ih =>
    by_cases all : ∀ x, ∃ y, color (P (Nat.pair x y)) = o
    · let pred x y := decide (color (P (Nat.pair x y))=o)
      have cp : Computable₂ pred := Primrec.eq.decide.to_comp.to₂.comp
        (hc.comp (hp.comp Primrec₂.natPair.to_comp)) (Computable.const o)
      have hits : ∀ x, ∃ y,pred x y=true := fun x => (all x).imp (fun y h => decide_eq_true h)
      obtain ⟨f,cf,ok⟩ := searchable cp hits
      refine ⟨o,le_rfl,by omega,fun x => P (Nat.pair x (f x)),
        hp.comp (Primrec₂.natPair.to_comp.to₂.comp Computable.id cf),?_⟩
      intro x
      have eq : color (P (Nat.pair x (f x))) = o := of_decide_eq_true (ok x)
      change K x ↔ H (P (Nat.pair x (f x))) ∧ _
      rw [rule,eq,Nat.sub_self,coordinate_zero]
      simp
    · obtain ⟨x,skip⟩ := not_forall.mp all
      let Q w := P (Nat.pair x w)
      have rangeQ (w) : o+1 ≤ color (Q w) ∧ color (Q w) < (o+1)+r := by
        have h := in_range (Nat.pair x w)
        have n : color (Q w) ≠ o := fun e => skip ⟨w,e⟩
        change o+1 ≤ color (P _) ∧ color (P _) < _
        dsimp [Q] at n
        omega
      have ruleQ (w) : H (Q w) ↔ K (coordinate w (color (Q w)-(o+1))) := by
        have ge := (rangeQ w).1
        have ar : color (Q w)-o = (color (Q w)-(o+1))+1 := by omega
        change H (P (Nat.pair x w)) ↔ _
        rw [rule]
        change K (coordinate (Nat.pair x w) (color (Q w)-o)) ↔ _
        rw [ar,coordinate_succ]
      obtain ⟨i,lo,hi,ans⟩ := ih (o+1) Q
        (hp.comp (Primrec₂.natPair.to_comp.to₂.comp (Computable.const _) Computable.id)) rangeQ ruleQ
      exact ⟨i,by omega,by omega,ans⟩

/-- Lachlan nonsplittability in every programming system admitting an effective
translation of the universal halting problem. A total computable finite coloring
has a single color whose halting problem is many-one complete. -/
theorem nonsplittability {H : ℕ → Prop} (compiles : K ≤₀ H)
    (r : ℕ) (color : ℕ → ℕ) (hc : Computable color) (finite : ∀ z, color z < r) :
    ∃ i < r, K ≤₀ fun w => H w ∧ color w=i := by
  obtain ⟨P,hp,rule⟩ := control compiles hc
  obtain ⟨i,_,hi,full⟩ := select_color hc r 0 P hp (fun z => ⟨Nat.zero_le _,by simpa using finite (P z)⟩)
    (by simpa using rule)
  exact ⟨i,by simpa using hi,full⟩

end HaltingColors

end

section

namespace MemorylessOracle

open Set
open Nat.Partrec.Code
open scoped Computability

def Intersection (L : ℕ → Set ℕ) (x : ℕ) : Set ℕ :=
  {y | ∀ i, x ∈ L i → y ∈ L i}

/-- Each queried datum determines the whole output set. A complete text
can enumerate its language in any order with arbitrarily many repeats. -/
def Successful (L G : ℕ → Set ℕ) : Prop :=
  (∀ x, (G x).Infinite) ∧ ∀ i (text : ℕ → ℕ), range text = L i →
    ∃ n, ∀ t ≥ n, G (text t) ⊆ L i

theorem semantic (L G : ℕ → Set ℕ) :
    Successful L G ↔ (∀ x, (G x).Infinite) ∧ ∀ x, G x ⊆ Intersection L x := by
  classical
  constructor
  · rintro ⟨inf,ok⟩
    refine ⟨inf,fun x y hy i hx => ?_⟩
    let e (n : ℕ) := if n%2=0 then x else if n/2 ∈ L i then n/2 else x
    have complete : range e = L i := by
      ext v
      constructor
      · rintro ⟨n,rfl⟩
        dsimp [e]
        split
        · exact hx
        · split <;> assumption
      · intro hv
        exact ⟨v*2+1,by simp [e,hv,show (v*2+1)/2=v by omega]⟩
    obtain ⟨n,hn⟩ := ok i e complete
    have late := hn (2*n) (by omega)
    exact late (show y ∈ G (e (2*n)) by simpa [e] using hy)
  · rintro ⟨inf,sub⟩
    exact ⟨inf,fun i e eq => ⟨0,fun t _ y hy => sub _ hy i (eq ▸ mem_range_self t)⟩⟩

/-- A total oracle stream enumerates each requested infinite output set. A
single function takes the pair of the datum and the output index. -/
def Implements (O : ℕ →. ℕ) (L : ℕ → Set ℕ) : Prop :=
  ∃ e : ℕ → ℕ, (e : ℕ →. ℕ) ≤ᵀ O ∧ Successful L (fun x => range (fun n => e (Nat.pair x n)))

def DecidablePresentation (L : ℕ → Set ℕ) : Prop :=
  ∃ m : ℕ → Bool, Computable m ∧ ∀ i x, x ∈ L i ↔ m (Nat.pair i x) = true

def Universal (O : ℕ →. ℕ) : Prop :=
  ∀ L : ℕ → Set ℕ, DecidablePresentation L → (∀ i, (L i).Infinite) →
    (∃ G, Successful L G) → Implements O L

noncomputable def halts (q : ℕ) : ℕ := by
  classical
  exact if (eval (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).Dom then 1 else 0

/-- Natural-number total functions computable relative to one partial oracle. -/
abbrev Rel (O : ℕ →. ℕ) (f : ℕ → ℕ) : Prop := Nat.RecursiveIn {O} f

theorem rel_iff (O : ℕ →. ℕ) (f : ℕ → ℕ) : Rel O f ↔ (f : ℕ →. ℕ) ≤ᵀ O :=
  RecursiveIn.iff_nat.symm

theorem rel_comp {O : ℕ →. ℕ} {f g : ℕ → ℕ} (hf : Rel O f) (hg : Rel O g) :
    Rel O (fun n => f (g n)) := (hf.comp hg).of_eq fun _ => Part.bind_some ..

theorem rel_pair {O : ℕ →. ℕ} {f g : ℕ → ℕ} (hf : Rel O f) (hg : Rel O g) :
    Rel O (fun n => Nat.pair (f n) (g n)) := (hf.pair hg).of_eq fun n => by
  change (Nat.pair <$> (pure (f n) : Part ℕ) <*> pure (g n)) = pure _
  simp only [map_pure,pure_seq]

theorem rel_of_comp {O : ℕ →. ℕ} {f : ℕ → ℕ} (hf : Computable f) : Rel O f :=
  (Partrec.nat_iff.mp hf.partrec).recursiveIn

theorem rel_search {O : ℕ →. ℕ} {test : ℕ → ℕ} (h : Rel O test)
    (fin : ∀ n, ∃ t, test (Nat.pair n t) = 0) :
    Rel O (fun n => Nat.find (fin n)) := by
  apply h.rfind.of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  constructor
  · change true ∈ Part.some (decide (test (Nat.pair n (Nat.find (fin n))) = 0))
    simp [Nat.find_spec (fin n)]
  · intro t ht
    change false ∈ Part.some (decide (test (Nat.pair n t) = 0))
    simp [Nat.find_min (fin n) ht]

end MemorylessOracle

end

section

namespace HaltingColors
open MemorylessOracle Nat.Partrec.Code Classical
open scoped Computability

def Halts (seen : ℕ → ℕ → Bool) (x : ℕ) := ∃ t,seen t x = true

noncomputable def runtime (seen : ℕ → ℕ → Bool) (x : ℕ) (halts : Halts seen x) :=
  Nat.find halts

/-- Bounding each halting runtime at its size is equivalent to bounding all
the color records at size n when the bound is evaluated on every n ≥ size. -/
def BoundsRecord (seen : ℕ → ℕ → Bool) (size color : ℕ → ℕ) (i : ℕ) (u : ℕ → ℕ) :=
  ∀ x, ∀ run : Halts seen x, color x = i → ∀ n ≥ size x, runtime seen x run ≤ u n

theorem record_recovery {seen : ℕ → ℕ → Bool} (cs : Computable₂ seen)
    (later : ∀ {s t}, s ≤ t → ∀ x, seen s x = true → seen t x = true)
    {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    {i} (hard : K ≤₀ fun x => Halts seen x ∧ color x = i) (u : ℕ → ℕ)
    (bound : BoundsRecord seen size color i u) : (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  obtain ⟨f,cf,reduces⟩ := hard
  let check (n : ℕ) :=
    bif (decide (color n.unpair.1=i) && seen n.unpair.2 n.unpair.1) then 1 else 0
  let fst := Computable.fst.comp Computable.unpair
  let snd := Computable.snd.comp Computable.unpair
  have pred := (Primrec.to_comp Primrec.eq.decide).to₂.comp (cc.comp fst) (Computable.const i)
  have computableCheck : Computable check := Computable.cond
    ((Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂.comp pred (cs.comp snd fst))
    (Computable.const 1) (Computable.const 0)
  have self : Rel (u : ℕ →. ℕ) u := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have out := rel_comp (rel_of_comp (O := (u : ℕ →. ℕ)) computableCheck)
    (rel_pair (rel_of_comp cf) (rel_comp self (rel_of_comp (sz.comp cf))))
  apply (rel_iff ..).mp
  apply out.of_eq
  intro x
  change Part.some (check (Nat.pair (f x) (u (size (f x))))) = Part.some (halts x)
  have test : (color (f x)=i ∧ seen (u (size (f x))) (f x)=true) ↔ K x := by
    rw [reduces x]
    constructor
    · rintro ⟨ci,hi⟩
      exact ⟨⟨_,hi⟩,ci⟩
    · rintro ⟨hx,ci⟩
      exact ⟨ci,later (bound _ hx ci _ le_rfl) _ (Nat.find_spec hx)⟩
  simp only [check,Nat.unpair_pair,halts]
  change Part.some (bif _ then 1 else 0) = Part.some (if K x then 1 else 0)
  by_cases ok : K x
  · obtain ⟨eq,h⟩ := test.mpr ok
    simp [ok,eq,h]
  · have no := mt test.mp ok
    by_cases eq : color (f x)=i
    · have falseBit : seen (u (size (f x))) (f x)=false :=
        Bool.eq_false_iff.mpr (fun e => no ⟨eq,e⟩)
      simp [ok,eq,falseBit]
    · simp [ok,eq]

/-- Nonsplittability of the runtime records of any effectively universal machine
system with computable bounded simulation and a computable size function. -/
theorem finite_color_obstruction {seen : ℕ → ℕ → Bool} (cs : Computable₂ seen)
    (later : ∀ {s t}, s ≤ t → ∀ x, seen s x = true → seen t x = true)
    (compile : K ≤₀ Halts seen) {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    (r : ℕ) (colors : ∀ x,color x < r) : ∃ i < r,
      (K ≤₀ fun w => Halts seen w ∧ color w=i) ∧ ∀ u, BoundsRecord seen size color i u →
        (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  obtain ⟨i,hi,hard⟩ := nonsplittability compile r color cc colors
  exact ⟨i,hi,hard,record_recovery cs later sz cc hard⟩

def seenBy (s q : ℕ) :=
  (evaln s (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).isSome

theorem universal_clock (q : ℕ) : Halts seenBy q ↔ K q := by
  constructor
  · rintro ⟨s,ok⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
    exact Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩
  · intro h
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s,hs⟩ := evaln_complete.mp hv
    exact ⟨s,Option.isSome_iff_exists.mpr ⟨v,hs⟩⟩

/-- Concrete instance for Mathlib's universal partial-recursive interpreter. -/
theorem universal_records {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    (r : ℕ) (colors : ∀ x,color x < r) :
    ∃ i < r, (K ≤₀ fun w => Halts seenBy w ∧ color w=i) ∧
      ∀ u, BoundsRecord seenBy size color i u → (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  let xy := Computable.unpair.comp (@Computable.snd ℕ ℕ _ _)
  have code := (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp xy)
  have v := primrec_evaln.to_comp.comp ((Computable.fst.pair code).pair (Computable.snd.comp xy))
  apply finite_color_obstruction (seen := seenBy) (Primrec.option_isSome.to_comp.comp v) _ ⟨id,Computable.id,fun x => (universal_clock x).symm⟩
    sz cc r colors
  intro s t st x hit
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono st hv⟩

end HaltingColors

end
