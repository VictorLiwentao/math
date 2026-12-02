module

public import SolvedProblems.EmpiricalEntropyTuples
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset

def unordered (I N : ℕ) := (ordered I N).image parts

theorem parts_card {I : ℕ} (t : Fin I → ℕ) : (parts t).card=I := by simp [parts]
theorem parts_sum {I : ℕ} (t : Fin I → ℕ) : (parts t).sum=∑ i,t i := rfl

theorem enumerate_parts (T : Multiset ℕ) : ∃ t : Fin T.card → ℕ, parts t=T := by
  induction T using Quotient.inductionOn with
  | _ l =>
    refine ⟨l.get,?_⟩
    change (univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℕ)
    rw [Fin.univ_val_map,List.ofFn_get]

theorem mem_unordered {I N : ℕ} (T : Multiset ℕ) :
    T∈unordered I N ↔ T.card=I ∧ T.sum=N ∧ ∀ t∈T,0<t := by
  rw [unordered,mem_image]
  constructor
  · rintro ⟨t,ord,rfl⟩
    obtain ⟨s,pos⟩ := (mem_ordered t).1 ord
    exact ⟨parts_card t,(parts_sum t).trans s,fun a ha =>
      (parts_mem t a).1 ha |>.elim (fun i eq => eq ▸ pos i)⟩
  · rintro ⟨rfl,s,pos⟩
    obtain ⟨t,eq⟩ := enumerate_parts T
    refine ⟨t,(mem_ordered t).2 ⟨(parts_sum t).symm.trans ((congrArg Multiset.sum eq).trans s),?_⟩,eq⟩
    intro i
    exact pos _ (eq ▸ (parts_mem ..).2 ⟨i,rfl⟩)

def observed (N : ℕ) (T : Multiset ℕ) :=
  (T.map fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N)).sum

noncomputable def fixedSpectrum (I N : ℕ) : Finset ℝ := by classical exact (unordered I N).image (observed N)
def fixedCount (I N : ℕ) := (fixedSpectrum I N).card

noncomputable def ambiguous (I N : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (unordered I N).filter (fun T => ∃ U∈unordered I N, U≠T ∧ observed N U=observed N T)

theorem observed_iff {I N : ℕ} (hn : 0<N) {T U : Multiset ℕ}
    (a : T∈unordered I N) (b : U∈unordered I N) :
    observed N T=observed N U ↔ code T=code U := by
  have ta := (mem_unordered T).1 a
  have tb := (mem_unordered U).1 b
  exact entropy_eq_iff hn ⟨T,fun h => ta.2.2 _ h,ta.2.1⟩ ⟨U,fun h => tb.2.2 _ h,tb.2.1⟩

noncomputable def goodRows (I N k : ℕ) : Finset (Fin I → ℕ) := by
  classical
  exact (ordered I N).filter (Good k)

theorem parts_comp {I : ℕ} (t : Fin I → ℕ) (e : Equiv.Perm (Fin I)) : parts (t ∘ e)=parts t := by
  have eq := congrArg Finset.val (Finset.map_univ_equiv e)
  simpa only [parts,Finset.map_val,Equiv.coe_toEmbedding,Multiset.map_map] using congrArg (Multiset.map t) eq

theorem good_reorder {I k : ℕ} {t : Fin I → ℕ} (g : Good k t) (e : Equiv.Perm (Fin I)) :
    Good k (t ∘ e) :=
  ⟨fun i => g.rough _,fun i => g.square _,fun i j ne => g.alone (e i) (e j) (e.injective.ne ne)⟩

theorem good_fiber {I N k : ℕ} {t : Fin I → ℕ} (ht : t∈goodRows I N k) :
    ((goodRows I N k).filter fun u => parts u=parts t).card=I.factorial := by
  classical
  have gt := (mem_filter.mp ht).2
  let reorder (e : Equiv.Perm (Fin I)) := t ∘ e
  have eq : (goodRows I N k).filter (fun u => parts u=parts t) = univ.image reorder := by
    ext u
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hu,partsEq⟩
      have match_i (i : Fin I) : ∃ j, t j=u i :=
        (parts_mem ..).1 (partsEq ▸ (parts_mem u _).2 ⟨i,rfl⟩)
      choose f hf using match_i
      have inj : Function.Injective f := fun i j e =>
        good_distinct (mem_filter.mp hu).2 ((hf i).symm.trans ((congrArg t e).trans (hf j)))
      let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 inj)
      exact ⟨e,mem_univ _,funext hf⟩
    · rintro ⟨e,_,rfl⟩
      have pe := parts_comp t e
      have sum := congrArg Multiset.sum pe
      simp only [parts_sum] at sum
      have ord := (mem_ordered t).1 (mem_filter.mp ht).1
      exact ⟨mem_filter.mpr ⟨(mem_ordered _).2 ⟨sum.trans ord.1,fun i => ord.2 (e i)⟩,good_reorder gt e⟩,pe⟩
  have inj : Function.Injective reorder := fun _ _ eq => Equiv.ext (fun i => good_distinct gt (congrFun eq i))
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_fin]

theorem good_row_count (I N k : ℕ) :
    (goodRows I N k).card=((goodRows I N k).image parts).card*I.factorial := by
  rw [card_eq_sum_card_image parts (goodRows I N k)]
  calc
    _ = ∑ _ ∈ (goodRows I N k).image parts, I.factorial :=
      sum_congr rfl (fun _ h => by obtain ⟨t,ht,rfl⟩ := mem_image.mp h; exact good_fiber ht)
    _ = _ := by simp

theorem generic_collisions {α β : Type*} [DecidableEq α] [DecidableEq β] (G B : Finset α) (f : α → β)
    (inj : Set.InjOn f G) :
    ((G∪B).filter (fun x => ∃ y∈G∪B, y≠x ∧ f y=f x)).card ≤ 2*B.card := by
  classical
  let X := G.filter fun x => f x∈B.image f
  have bad : ((G∪B).filter (fun x => ∃ y∈G∪B, y≠x ∧ f y=f x)) ⊆ B∪X := by
    intro x hx
    obtain ⟨gx, y,gy,ne,eq⟩ := mem_filter.mp hx
    rcases mem_union.mp gx with xg|xb
    · apply mem_union_right
      refine mem_filter.mpr ⟨xg,?_⟩
      rcases mem_union.mp gy with yg|yb
      · exact (ne (inj yg xg eq)).elim
      · exact mem_image.mpr ⟨y,yb,eq⟩
    · exact mem_union_left _ xb
  have bx : X.card≤(B.image f).card := card_le_card_of_injOn f
    (fun x hx => (mem_filter.mp hx).2) (inj.mono (filter_subset ..))
  have e := (card_le_card bad).trans (card_union_le B X)
  have := bx.trans card_image_le; omega

end EmpiricalEntropy
