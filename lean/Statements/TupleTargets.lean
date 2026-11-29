module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

section

namespace TupleGrid

theorem mono_axis (C : Type) [Fintype C] (w : ℕ) (f : Fin (Fintype.card C*w+1) → C) :
    ∃ (u : Fin w ↪o Fin (Fintype.card C*w+1)) (c : C), ∀ i, f (u i) = c := by
  classical
  let s (c : C) := Finset.univ.filter fun i => f i=c
  have hsum : ∑ c, (s c).card = Fintype.card C*w+1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    simpa [s,Fintype.card_sigma,Fintype.card_subtype] using h
  have many : ∃ c, w ≤ (s c).card := by
    by_contra! h
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun c hc => (h c).le)
    rw [hsum] at hle
    simp at hle
  obtain ⟨c,hc⟩ := many
  obtain ⟨u,sub,card⟩ := Finset.exists_subset_card_eq hc
  exact ⟨u.orderEmbOfFin card,c,fun i => (Finset.mem_filter.mp (sub (u.orderEmbOfFin_mem card i))).2⟩

theorem rectangle (d w : ℕ) : ∀ (C : Type) [Fintype C],
    ∃ N, ∀ f : (Fin d → Fin N) → C, ∃ (u : Fin d → Fin w ↪o Fin N) (c : C),
      ∀ x : Fin d → Fin w, f (fun i => u i (x i)) = c := by
  induction d with
  | zero =>
    intro C inst
    exact ⟨0,fun f => ⟨Fin.elim0, f Fin.elim0, fun x => congrArg f (funext (fun t => Fin.elim0 t))⟩⟩
  | succ d ih =>
    intro C inst
    let m := Fintype.card C*w+1
    obtain ⟨r,hr⟩ := ih (Fin m → C)
    let N := max m r
    let l : Fin m ↪o Fin N := Fin.castLEOrderEmb (le_max_left m r)
    let h : Fin r ↪o Fin N := Fin.castLEOrderEmb (le_max_right m r)
    refine ⟨N,fun f => ?_⟩
    let g : (Fin d → Fin r) → Fin m → C := fun ys i => f (Fin.cons (l i) (fun j => h (ys j)))
    obtain ⟨us,c,hc⟩ := hr g
    obtain ⟨u,k,hk⟩ := mono_axis C w c
    refine ⟨Fin.cons (u.trans l) (fun j => (us j).trans h),k,fun x => ?_⟩
    have eq := congrFun (hc (fun j => x j.succ)) (u (x 0))
    rw [hk] at eq
    refine Eq.trans (congrArg f (funext ?_)) eq
    apply Fin.cases
    · simp [g]
    · intro j; simp [g]

end TupleGrid

end

section

namespace TupleDigraph

structure Digraph (V : Type) where
  arc : V → V → Prop
  loopless : ∀ v, ¬arc v v

/-- On a finite digraph topological ranks give the usual notion of an
acyclic induced subdigraph. -/
def Acyclic {V : Type} (G : Digraph V) (s : Set V) :=
  ∃ r : V → ℕ, ∀ a ∈ s, ∀ b ∈ s, G.arc a b → r a < r b

abbrev Types (n k : ℕ) := {B : Finset (Fin n) // B.card=k}

def Colourable {V : Type} (n k : ℕ) (G : Digraph V) :=
  ∃ g : V → Types n k, ∀ i, Acyclic G {v | i ∈ (g v).val}

def Hom {V W : Type} (G : Digraph V) (K : Digraph W) (f : V → W) :=
  (∀ a b, G.arc a b → f a = f b ∨ K.arc (f a) (f b)) ∧
    ∀ w, Acyclic G {v | f v=w}

def Target {W : Type} (n k : ℕ) (K : Digraph W) := ∀ (V : Type) [Fintype V] (G : Digraph V),
  Colourable n k G ↔ ∃ f, Hom G K f

theorem id_hom {W : Type} (K : Digraph W) : Hom K K id :=
  ⟨fun _ _ h => Or.inr h, fun w => ⟨fun _ => 0, by
    rintro a (rfl : a=w) b (rfl : b=a) h
    exact False.elim ((K.loopless _) h)⟩⟩

def grid (n k N : ℕ) : Digraph (Types n k × (Fin n → Fin N)) where
  arc a b := a≠b ∧ ∀ i ∈ a.1.val, i ∈ b.1.val → a.2 i < b.2 i
  loopless := fun _ h => h.1 rfl

theorem grid_colours (n k N : ℕ) : Colourable n k (grid n k N) :=
  ⟨Prod.fst,fun i => ⟨fun a => (a.2 i).val,fun _ ha _ hb e => e.2 i ha hb⟩⟩

def next {t : ℕ} (j : Fin t) : Fin t :=
  if h : j.val+1<t then ⟨j.val+1,h⟩ else ⟨0,by have := j.isLt; omega⟩

def dist {t : ℕ} (p j : Fin t) : Fin t := if h : p.val≤j.val then
  ⟨j.val-p.val,by have := j.isLt; omega⟩ else ⟨j.val+t-p.val,by have := p.isLt; omega⟩

theorem next_ne {t : ℕ} (ht : 1<t) (j : Fin t) : next j ≠ j := by
  intro e
  have := congrArg Fin.val e
  unfold next at this
  split at this <;> dsimp at this <;> omega

theorem dist_lt_next {t : ℕ} (j p : Fin t) (h : next j ≠ p) :
    dist p j < dist p (next j) := by
  have ne := Fin.val_ne_of_ne h
  have hj := j.isLt
  have hp := p.isLt
  have hn : (next j).val = if j.val+1<t then j.val+1 else 0 := by
    unfold next; split <;> simp_all
  have val (v : Fin t) : (dist p v).val = if p.val≤v.val then v.val-p.val else v.val+t-p.val := by
    unfold dist; split <;> simp_all
  change (dist p j).val < (dist p (next j)).val
  rw [val,val,hn]
  rw [hn] at ne
  split at ne <;> split <;> split <;> simp_all <;> omega

/-- If all points for a family of types have the same image on a product
subgrid, some coordinate belongs to every type in that family. Otherwise
a cycle can be drawn by starting each coordinate at a type omitting it. -/
theorem common_coordinate {n k w N : ℕ} {W : Type} {K : Digraph W}
    (f : Types n k × (Fin n → Fin N) → W) (hom : Hom (grid n k N) K f)
    (u : Fin n → Fin w ↪o Fin N) (v : Types n k → W)
    (uniform : ∀ x : Fin n → Fin w, ∀ B, f (B,fun i => u i (x i)) = v B)
    (hk : 0<k) (hw : Fintype.card (Types n k) ≤ w) (r : Set.range v) :
    ∃ i : Fin n, ∀ B, v B=r.val → i∈B.val := by
  classical
  by_contra! miss
  let S := {B : Types n k // v B=r.val}
  let t := Fintype.card S
  let E : Fin t ≃ S := (Fintype.equivFin S).symm
  have hw' : t ≤ w := (Fintype.card_subtype_le _).trans hw
  obtain ⟨B,hB⟩ := r.property
  have notSingle : 1<t := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<B.val.card by rwa [B.property])
    obtain ⟨C,hC,ni⟩ := miss i
    let b : S := ⟨B,hB⟩
    let c : S := ⟨C,hC⟩
    have neq : b≠c := by
      intro h
      have e : B=C := congrArg Subtype.val h
      exact ni (e ▸ hi)
    exact Fintype.one_lt_card_iff.mpr ⟨b,c,neq⟩
  have missing (i : Fin n) : ∃ j : Fin t, i ∉ (E j).val.val := by
    obtain ⟨C,hC,ni⟩ := miss i
    exact ⟨E.symm ⟨C,hC⟩,by simpa using ni⟩
  choose pivot omitted using missing
  let coord (j : Fin t) (i : Fin n) := (dist (pivot i) j).castLE hw'
  let point (j : Fin t) : Types n k × (Fin n → Fin N) :=
    ((E j).val,fun i => u i (coord j i))
  have monochrome (j) : f (point j) = r.val := (uniform (coord j) _).trans (E j).property
  obtain ⟨rank,hRank⟩ := hom.2 r.val
  have rises (j : Fin t) : rank (point j) < rank (point (next j)) := by
    apply hRank _ (monochrome j) _ (monochrome (next j))
    refine ⟨fun eq => (next_ne notSingle j) ((E.injective (Subtype.ext (congrArg Prod.fst eq))).symm),?_⟩
    intro i _ hi
    apply (u i).strictMono
    change (dist (pivot i) j).val < (dist (pivot i) (next j)).val
    apply dist_lt_next
    intro eq
    exact omitted i (eq ▸ hi)
  obtain ⟨j,_,largest⟩ := Finset.exists_max_image Finset.univ (fun j => rank (point j))
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  exact (rises j).not_ge (largest (next j) (Finset.mem_univ _))

end TupleDigraph

end

section

namespace TupleDigraph

def full (n : ℕ) : Digraph (Fin n) := ⟨(·≠·),fun _ h => h rfl⟩

theorem one_colour_target (n : ℕ) : Target n 1 (full n) := by
  intro V inst G
  constructor
  · rintro ⟨g,hg⟩
    have hs (v : V) := Finset.card_eq_one.mp (g v).property
    choose f hf using hs
    refine ⟨f,fun _ _ _ => eq_or_ne _ _,fun c => ?_⟩
    obtain ⟨rank,hr⟩ := hg c
    exact ⟨rank,fun a ha b hb e => hr _ (by simp [hf,show f a=c from ha])
      _ (by simp [hf,show f b=c from hb]) e⟩
  · rintro ⟨f,_,fib⟩
    exact ⟨fun v => ⟨{f v},Finset.card_singleton _⟩,fun c => by simpa [eq_comm] using fib c⟩

def point : Digraph Unit := ⟨fun _ _ => False,fun _ => id⟩

theorem all_colours_target (n : ℕ) (hn : 0<n) : Target n n point := by
  intro V inst G
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨rank,hr⟩ := hg ⟨0,hn⟩
    have all (v : V) : (g v).val = Finset.univ := Finset.eq_univ_of_card _ (by simpa using (g v).property)
    refine ⟨fun _ => (),fun _ _ _ => Or.inl rfl,fun _ => ⟨rank,?_⟩⟩
    exact fun a _ b _ e => hr _ (by simp [all]) _ (by simp [all]) e
  · rintro ⟨f,_,fib⟩
    obtain ⟨rank,hr⟩ := fib ()
    refine ⟨fun _ => ⟨Finset.univ,by simp⟩,fun _ => ⟨rank,?_⟩⟩
    exact fun a _ b _ e => hr a (Subsingleton.elim _ _) b (Subsingleton.elim _ _) e

theorem distinct_images {n k N w} {W : Type} {K : Digraph W}
    (f : Types n k × (Fin n → Fin N) → W) (hom : Hom (grid n k N) K f)
    (u : Fin n → Fin w ↪o Fin N) (v : Types n k → W)
    (uniform : ∀ x : Fin n → Fin w, ∀ B, f (B,fun i => u i (x i))=v B) (hw : 1<w)
    {B C : Types n k} (h : v B≠v C) : K.arc (v B) (v C) := by
  let zero : Fin w := ⟨0,by omega⟩
  let one : Fin w := ⟨1,hw⟩
  have edge : (grid n k N).arc (B,fun i => u i zero) (C,fun i => u i one) :=
    ⟨fun eq => h (congrArg v (congrArg Prod.fst eq)),fun i _ _ => (u i).strictMono (by decide : (0:ℕ)<1)⟩
  have he := hom.1 _ _ edge
  rw [uniform (fun _ => zero),uniform (fun _ => one)] at he
  exact he.resolve_left h

theorem no_target {n k} (large : 1<k) (proper : k<n) {W : Type} [Fintype W] (K : Digraph W) :
    ¬Target n k K := by
  classical
  intro target
  obtain ⟨g,hg⟩ := (target W K).mpr ⟨id,id_hom K⟩
  let w := Fintype.card (Types n k)+2
  obtain ⟨N,box⟩ := TupleGrid.rectangle n w (Types n k → W)
  obtain ⟨f,hf⟩ := (target _ (grid n k N)).mp (grid_colours n k N)
  obtain ⟨u,v,hu⟩ := box (fun x B => f (B,x))
  have uni (x : Fin n → Fin w) (B) := congrFun (hu x) B
  let R := Set.range v
  have disj {a b : R} (ne : a≠b) : Disjoint (g a.val).val (g b.val).val := by
    obtain ⟨A,ha⟩ := a.property
    obtain ⟨B,hb⟩ := b.property
    have neq : v A ≠ v B := fun e => ne (Subtype.ext (ha.symm.trans (e.trans hb)))
    have ab := distinct_images f hf u v uni (show 1<w by dsimp [w]; omega) neq
    have ba := distinct_images f hf u v uni (show 1<w by dsimp [w]; omega) neq.symm
    rw [ha,hb] at ab ba
    apply Finset.disjoint_left.mpr
    intro i ia ib
    obtain ⟨rank,hr⟩ := hg i
    exact (hr _ ia _ ib ab).not_gt (hr _ ib _ ia ba)
  let pick (a : R) : Fin k ≃ ↥(g a.val).val :=
    (Fintype.equivFinOfCardEq (by simp [(g a.val).property])).symm
  let inject (p : R × Fin k) : Fin n := (pick p.1 p.2).val
  have inj : Function.Injective inject := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have ab : a=b := by
      by_contra ne
      exact Finset.disjoint_left.mp (disj ne) (pick a i).property (by change (pick a i).val ∈ (g b.val).val; rw [show (pick a i).val=(pick b j).val from e]; exact (pick b j).property)
    subst b
    exact Prod.ext rfl ((pick a).injective (Subtype.ext e))
  have upper := Fintype.card_le_of_injective inject inj
  simp only [Fintype.card_prod,Fintype.card_fin] at upper
  obtain ⟨dk,hdk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨rest,hrest⟩ := Nat.exists_eq_add_of_le proper.le
  have bound : Fintype.card R ≤ n-k := by
    by_contra! bad
    have hbad : rest+1 ≤ Fintype.card R := by omega
    have z := (Nat.mul_le_mul_right k hbad).trans upper
    have hz : 0<rest*dk := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have common (r : R) := common_coordinate f hf u v uni (by omega) (show _≤w by dsimp [w]; omega) r
  choose a ha using common
  let support := Finset.univ.image a
  have small : support.card ≤ n-k := Finset.card_image_le.trans (by simpa using bound)
  have enough : k ≤ (supportᶜ : Finset (Fin n)).card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨b,hb,nb⟩ := Finset.exists_subset_card_eq enough
  let B : Types n k := ⟨b,nb⟩
  let r : R := ⟨v B,B,rfl⟩
  have inB := ha r B rfl
  have avoid := Finset.mem_compl.mp (hb inB)
  exact avoid (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)

/-- Exact classification allowing an arbitrary finite target digraph. -/
theorem acyclic_classification {n k} (hp : 0<k) (hn : k≤n) :
    (∃ (W : Type) (_ : Fintype W) (K : Digraph W), Target n k K) ↔ k=1 ∨ k=n := by
  constructor
  · rintro ⟨W,inst,K,hK⟩
    by_contra! outside
    exact no_target (by omega) (by omega) K hK
  · rintro (rfl|rfl)
    · exact ⟨Fin n,inferInstance,full n,one_colour_target n⟩
    · exact ⟨Unit,inferInstance,point,all_colours_target _ hp⟩

end TupleDigraph

end
