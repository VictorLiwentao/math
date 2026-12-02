module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Relation

/-! An incidence graph with one vertical integer column per vertex or edge.
Vertex columns use diagonal pairs, edge columns use increasing endpoint pairs.
All unused pairs carry only their vertical arrows. -/

@[expose] public section
namespace DirectedGrowthSection
open MeasureTheory Set

/-- Vertices reachable using at most r arrows. -/
def Ball {V : Type*} (R : V → V → Prop) (x : V) : ℕ → Set V
  | 0 => {x}
  | r+1 => Ball R x r ∪ {y | ∃ z ∈ Ball R x r, R z y}

/-- A finite cardinal bound, including finiteness of the set being bounded. -/
def SizeAtMost {V : Type*} (s : Set V) (m : ℕ) :=
  ∃ A : Finset V, A.card ≤ m ∧ s ⊆ ↑A

def Connected {V : Type*} (R : V → V → Prop) :=
  Relation.ReflTransGen fun x y => R x y ∨ R y x

abbrev Vertex (X : Type*) := (X × X) × ℤ

def sectionMap {X : Type*} (x : X) : Vertex X := ((x,x),0)

private def Inc {X : Type*} (f : X → ℝ) (H : X → X → Prop) (u e : X × X) :=
  u.1 = u.2 ∧ f e.1 < f e.2 ∧ H e.1 e.2 ∧ (u.1 = e.1 ∨ u.1 = e.2)

private def Lift {Y : Type*} (I : Y → Y → Prop) (s : ℤ) (a b : Y × ℤ) :=
  (b.1 = a.1 ∧ b.2 = a.2+s) ∨ (I a.1 b.1 ∧ b.2 = a.2)

private theorem coordinates {Y : Type*} (I : Y → Y → Prop) (s : ℤ)
    (hI : ∀ a b c, I a b → I b c → False) (a : Y × ℤ) (r : ℕ)
    (b : Y × ℤ) (hb : b ∈ Ball (Lift I s) a r) :
    (b.1 = a.1 ∨ I a.1 b.1) ∧ ∃ j ≤ r, b.2 = a.2 + j * s := by
  induction r generalizing b with
  | zero =>
    obtain rfl : b = a := hb
    exact ⟨Or.inl rfl, 0, by simp, by simp⟩
  | succ r ih =>
    rcases hb with h | ⟨z,hz,step⟩
    · obtain ⟨hc,j,hj,he⟩ := ih _ h
      exact ⟨hc,j,by omega,he⟩
    obtain ⟨hc,j,hj,he⟩ := ih _ hz
    rcases step with ⟨hc',ht⟩ | ⟨edge,ht⟩
    · rw [hc']
      exact ⟨hc,j+1,by omega,by rw [ht, he]; push_cast; ring⟩
    · refine ⟨?_,j,by omega,ht.trans he⟩
      rcases hc with h | h
      · exact Or.inr (h ▸ edge)
      · exact (hI _ _ _ h edge).elim

private theorem bounded {Y : Type*} (I : Y → Y → Prop) (s : ℤ)
    (hI : ∀ a b c, I a b → I b c → False) (D : ℕ)
    (cap : ∀ a, SizeAtMost {b | I a b} D) (a : Y × ℤ) :
    (SizeAtMost {b | Lift I s a b} (D+1)) ∧
    ∀ r, SizeAtMost (Ball (Lift I s) a r) ((D+1)*(r+1)) := by
  classical
  obtain ⟨cols,hcard,hcols⟩ := cap a.1
  constructor
  · let horizontal := cols.image fun c => (c,a.2)
    refine ⟨insert (a.1,a.2+s) horizontal, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans hcard) _)
    · rintro ⟨b,t⟩ (⟨rfl,rfl⟩|⟨h,rfl⟩)
      · exact Finset.mem_insert_self .. 
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hcols h))
  · intro r
    let heights := (Finset.range (r+1)).image fun j : ℕ => a.2 + j*s
    refine ⟨(insert a.1 cols) ×ˢ heights, ?_, ?_⟩
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Finset.card_insert_le ..).trans (Nat.add_le_add_right hcard _))
        (Finset.card_image_le.trans (by simp))
    · intro b hb
      obtain ⟨hc,j,hj,he⟩ := coordinates I s hI a r b hb
      refine Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (hc.imp_right (fun h => hcols h)), ?_⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),he.symm⟩

private theorem no_chain {X : Type*} (f : X → ℝ) (H : X → X → Prop)
    (a b c : X × X) (h : Inc f H a b) (k : Inc f H b c) : False :=
  (ne_of_lt h.2.1) (congrArg f k.1)

private noncomputable def endpoints {X : Type*} (f : X → ℝ) (x y : X) :=
  if f x < f y then (x,y) else (y,x)

private theorem out_bound {X : Type*} (f : X → ℝ) (H : X → X → Prop)
    (sym : ∀ ⦃x y⦄, H x y → H y x) (d : ℕ) (bound : ∀ x, SizeAtMost {y | H x y} d)
    (a : X × X) : SizeAtMost {b | Inc f H a b} (max d 2) := by
  classical
  obtain ⟨S, hs, hS⟩ := bound a.1
  refine ⟨S.image (endpoints f a.1), Finset.card_image_le.trans (hs.trans (le_max_left ..)), ?_⟩
  rintro ⟨u,v⟩ ⟨_,lt,hadj,hu|hv⟩
  · exact Finset.mem_image.mpr ⟨v,hS (hu ▸ hadj),by simp [endpoints,hu,lt]⟩
  · exact Finset.mem_image.mpr ⟨u,hS (hv ▸ sym hadj),by simp [endpoints,hv,not_lt.mpr lt.le]⟩

private theorem in_bound {X : Type*} (f : X → ℝ) (H : X → X → Prop)
    (d : ℕ) (a : X × X) : SizeAtMost {b | Inc f H b a} (max d 2) := by
  classical
  refine ⟨{(a.1,a.1),(a.2,a.2)}, (Finset.card_le_two.trans (le_max_right ..)), ?_⟩
  rintro ⟨x,y⟩ ⟨h,_,_,h'|h'⟩ <;> simp_all

private theorem borel_lift {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (f : X → ℝ) (hf : Measurable f) (H : X → X → Prop)
    (hH : MeasurableSet {p : X × X | H p.1 p.2}) :
    MeasurableSet {p : Vertex X × Vertex X | Lift (Inc f H) 1 p.1 p.2} := by
  apply measurableSet_setOfPred.mpr
  have mh : Measurable (fun p : X × X => H p.1 p.2) := measurableSet_setOfPred.mp hH
  unfold Lift Inc
  fun_prop (disch := assumption)

private theorem section_conn {X : Type*} (f : X → ℝ) (hf : Function.Injective f)
    (H : X → X → Prop) (sym : ∀ ⦃x y⦄, H x y → H y x) (irr : ∀ x, ¬ H x x)
    (x y : X) :
    Connected (Lift (Inc f H) 1) (sectionMap x) (sectionMap y) ↔ Relation.ReflTransGen H x y := by
  let S := Lift (Inc f H) 1
  have project {a b : Vertex X} (h : S a b) : a.1.1 = b.1.1 ∨ H a.1.1 b.1.1 := by
    rcases h with ⟨hc,_⟩ | ⟨⟨_,_,he,ha|ha⟩,_⟩
    · exact Or.inl (congrArg Prod.fst hc.symm)
    · exact Or.inl ha
    · exact Or.inr (ha ▸ sym he)
  constructor
  · intro h
    exact Relation.ReflTransGen.lift' (r := fun a b => S a b ∨ S b a) (p := H) (fun a : Vertex X => a.1.1) (by
      intro a b hab
      change Relation.ReflTransGen H a.1.1 b.1.1
      rcases hab with h | h
      · rcases project h with he | he
        · rw [he]
        · exact .single he
      · rcases project h with he | he
        · rw [he]
        · exact .single (sym he)) _ _ h
  · have link (u v : X) (huv : H u v) (hlt : f u < f v) :
        S (sectionMap u) ((u,v),0) ∧ S (sectionMap v) ((u,v),0) :=
      ⟨Or.inr ⟨⟨rfl,hlt,huv,Or.inl rfl⟩,rfl⟩, Or.inr ⟨⟨rfl,hlt,huv,Or.inr rfl⟩,rfl⟩⟩
    apply Relation.ReflTransGen.lift' sectionMap
    intro a b h
    have ne : f a ≠ f b := fun eq => irr b (hf eq ▸ h)
    rcases lt_or_gt_of_ne ne with hab | hba
    · obtain ⟨l,r⟩ := link a b h hab
      exact Relation.ReflTransGen.tail (r := fun x y => S x y ∨ S y x) (.single (Or.inl l)) (Or.inr r)
    · obtain ⟨r,l⟩ := link b a (sym h) hba
      exact Relation.ReflTransGen.tail (r := fun x y => S x y ∨ S y x) (.single (Or.inl l)) (Or.inr r)

/-- A bounded-degree simple Borel graph is recovered on a Borel section of a
directed Borel graph having linear forward and backward ball growth, bounded
in- and out-degree and no sources or sinks. -/
theorem directed_section {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (H : X → X → Prop) (hH : MeasurableSet {p : X × X | H p.1 p.2})
    (sym : ∀ ⦃x y⦄, H x y → H y x) (irr : ∀ x, ¬ H x x)
    (d : ℕ) (degree : ∀ x, SizeAtMost {y | H x y} d) :
    ∃ R : Vertex X → Vertex X → Prop,
      MeasurableSet {p : Vertex X × Vertex X | R p.1 p.2} ∧
      MeasurableEmbedding (sectionMap (X := X)) ∧
      (∀ x y, Connected R (sectionMap x) (sectionMap y) ↔ Relation.ReflTransGen H x y) ∧
      ∀ a, (∃ b, R a b) ∧ (∃ b, R b a) ∧
        SizeAtMost {b | R a b} (max d 2+1) ∧ SizeAtMost {b | R b a} (max d 2+1) ∧
        ∀ r, SizeAtMost (Ball R a r) ((max d 2+1)*(r+1)) ∧
          SizeAtMost (Ball (fun x y => R y x) a r) ((max d 2+1)*(r+1)) := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real X
  let I := Inc f H
  let J := fun x y => I y x
  let R := Lift I 1
  have rev : (fun x y => R y x) = Lift J (-1) := by
    funext x y
    apply propext
    change (_ = _ ∧ _ = _+1 ∨ _ ∧ _ = _) ↔ (_ = _ ∧ _ = _+(-1) ∨ _ ∧ _ = _)
    constructor <;> rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact Or.inl ⟨h₁.symm,by omega⟩
    · exact Or.inr ⟨h₁,h₂.symm⟩
    · exact Or.inl ⟨h₁.symm,by omega⟩
    · exact Or.inr ⟨h₁,h₂.symm⟩
  refine ⟨R,borel_lift f hf.measurable H hH,?_,section_conn f hf.injective H sym irr,?_⟩
  · apply Measurable.measurableEmbedding
    · unfold sectionMap; fun_prop
    · intro a b e
      exact congrArg (fun p : Vertex X => p.1.1) e
  · intro a
    have pos := bounded I 1 (no_chain f H) (max d 2) (out_bound f H sym d degree) a
    have neg := bounded J (-1) (fun x y z h k => no_chain f H z y x k h) (max d 2)
      (in_bound f H d) a
    have neg1 : SizeAtMost {b | R b a} (max d 2+1) := by
      change SizeAtMost {b | (fun x y => R y x) a b} _
      rw [rev]
      exact neg.1
    refine ⟨⟨(a.1,a.2+1),Or.inl ⟨rfl,rfl⟩⟩,⟨(a.1,a.2-1),Or.inl ⟨rfl,by dsimp; omega⟩⟩,
      pos.1,neg1,fun r => ⟨pos.2 r,?_⟩⟩
    rw [rev]
    exact neg.2 r


/-- Exhaustion by an increasing sequence of finite-class Borel equivalence relations. -/
def Hyperfinite {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :=
  ∃ Q : ℕ → Setoid X,
    (∀ n, MeasurableSet {p : X × X | (Q n).r p.1 p.2}) ∧
    (∀ n x, {y | (Q n).r x y}.Finite) ∧
    (∀ n x y, (Q n).r x y → (Q (n+1)).r x y) ∧
    ∀ x y, E x y ↔ ∃ n, (Q n).r x y

/-- Restriction to an injectively embedded Borel section preserves hyperfiniteness.
In particular the construction above preserves failure of hyperfiniteness. -/
theorem hyperfinite_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (g : X → Y) (hg : MeasurableEmbedding g)
    (equiv : ∀ x y, F (g x) (g y) ↔ E x y) (h : Hyperfinite F) : Hyperfinite E := by
  obtain ⟨Q,borel,finite,inc,exhaust⟩ := h
  refine ⟨fun n => Setoid.comap g (Q n), ?_, ?_, ?_, ?_⟩
  · intro n
    exact (borel n).preimage
      ((hg.measurable.comp measurable_fst).prodMk (hg.measurable.comp measurable_snd))
  · intro n x
    exact (finite n (g x)).preimage hg.injective.injOn
  · intro n x y hxy
    exact inc n (g x) (g y) hxy
  · intro x y
    exact (equiv x y).symm.trans (exhaust (g x) (g y))

end DirectedGrowthSection
