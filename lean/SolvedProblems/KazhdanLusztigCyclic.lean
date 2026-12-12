module
public import SolvedProblems.KazhdanLusztigProjectedBasis
public import SolvedProblems.KazhdanLusztigDistinct

/-! Commuting operators are determined by their columns on masks supported
away from the first scanned occurrence of each generator. With distinct generators the unit is cyclic. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

/-- First in the scan order, which reads the written expression backwards. -/
def First (w : Fin n → S) (i : Fin n) := ∀ j, j < i → w j ≠ w i

theorem walk_suffix (x : State w) (l : List (Fin n)) (labels : Fin n → List (Phase M w))
    (i : Fin n) (hl : ∀ j ∈ l, i < j) :
    ∀ z ∈ walk M w x l labels, ∀ j ≤ i, z.1.1 j = x.1 j := by
  induction l generalizing labels with
  | nil => simp [walk]
  | cons k l ih =>
    have h : ∀ j ∈ l, i < j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    intro z hz j hj
    rw [walk] at hz
    rcases List.mem_append.mp hz with e|e
    · exact ih _ h _ e j hj
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp e
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    change y.1.1 j = _
    split at hy
    · rcases List.mem_cons.mp hy with rfl|e
      · rfl
      exact ih _ h _ e j hj
    obtain rfl := List.mem_singleton.mp hy
    exact Function.update_of_ne (hj.trans_lt (hl k List.mem_cons_self)).ne _ _

theorem skip_prefix (x : State w) (l r : List (Fin n)) (labels : Fin n → List (Phase M w))
    (h : ∀ j ∈ l, labels j = []) :
    walk M w x (l ++ r) labels = walk M w x r labels := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.cons_append,walk]
    simp only [h j List.mem_cons_self,List.flatMap_nil,List.append_nil]
    exact ih fun k hk => h k (List.mem_cons_of_mem _ hk)

theorem kill_list (T : Module.End ℂ (Free w)) (l : List (State w × Phase M w))
    (h : ∀ z ∈ l, T (atom z.1) = 0) : T (collect l) = 0 := by
  induction l with
  | nil => simp [collect]
  | cons z l ih =>
    obtain ⟨x,a⟩ := z
    have hx : T (atom x) = 0 := h _ List.mem_cons_self
    rw [collect_cons,map_add,map_smul,hx,smul_zero,zero_add]
    exact ih fun k hk => h k (List.mem_cons_of_mem _ hk)

theorem pivot_step {T : Module.End ℂ (Free w)} (ht : Preserves M T)
    {i : Fin n} (hi : First w i) {a : Mask n} (ha : a i = false)
    (h : ∀ x : State w, (∀ j ≤ i, x.1 j = a j) → T (atom x) = 0) (μ : Letter w → ℕ) :
    T (atom (Function.update a i true,μ)) = 0 := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have hp := List.pairwise_lt_finRange n
  rw [e,List.pairwise_append,List.pairwise_cons] at hp
  let labels : Fin n → List (Phase M w) := fun j => if w j = w i then [0] else []
  have hl : ∀ j ∈ l, labels j = [] := fun j hj =>
    ite_eq_right (hi j (hp.2.2 j hj i List.mem_cons_self))
  let x : State w := (a,μ)
  have hr : T (collect (walk M w x r labels)) = 0 :=
    kill_list _ _ (fun z hz => h _ (walk_suffix x r labels i hp.2.1.1 z hz))
  let s : Letter w := ⟨w i,i,rfl⟩
  have he : T (letter M s (atom x)) = 0 := by
    rw [show T (letter M s (atom x)) = letter M s (T (atom x)) from
      LinearMap.congr_fun (ht.2.2 s).eq _,h x (fun _ _ => rfl),map_zero]
  rw [letter_atom] at he
  change T (collect (walk M w x (List.finRange n) labels)) = 0 at he
  rw [e,skip_prefix x l _ labels hl,walk] at he
  have hx : x.1 i = false := ha
  have hh : labels i = [0] := by simp [labels]
  simp only [hx,Bool.false_eq_true,ite_false,hh,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,zero_add,List.append_nil] at he
  have hc : T (collect (walk M w x r labels ++ [((Function.update a i true,μ),0)])) = 0 := he
  unfold collect at hr hc
  simpa [List.map_append,List.sum_append,hr] using hc

/-- One position for each generator can be omitted, even for nonreduced words.
The remaining test uses only undecorated columns. -/
theorem determined {T : Module.End ℂ (Free w)} (ht : Preserves M T)
    (h : ∀ a : Mask n, (∀ i, First w i → a i = false) → T (atom (a,0)) = 0) : T = 0 := by
  have hz (k : ℕ) (hk : k ≤ n) : ∀ x : State w,
      (∀ j : Fin n, j.val < k → First w j → x.1 j = false) → T (atom x) = 0 := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rintro ⟨a,μ⟩ ha
      have hg := h a (fun j => ha j j.isLt)
      have hv := LinearMap.congr_fun (ht.2.1 μ).eq (atom (a,0))
      simpa only [Module.End.mul_apply,hg,map_zero,translate_atom,shift,zero_add] using hv
    | of_succ k hk ih =>
      rintro ⟨a,μ⟩ ha
      let i : Fin n := ⟨k,hk⟩
      by_cases e : First w i ∧ a i = true
      · let b := Function.update a i false
        have he : Function.update b i true = a := by simp [b,←e.2]
        have h₁ : b i = false := Function.update_self _ _ _
        rw [←he]
        apply pivot_step ht e.1 h₁
        intro y hy
        apply ih
        intro j hj hfirst
        have hj' : j ≤ i := Nat.le_of_lt_succ hj
        rw [hy j hj']
        rcases hj'.eq_or_lt with rfl|lt
        · exact h₁
        rw [show b j = a j from Function.update_of_ne lt.ne _ _]
        exact ha j lt hfirst
      apply ih
      intro j hj hfirst
      rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · exact Bool.eq_false_iff.mpr (fun hh => e ⟨hfirst,hh⟩)
      exact ha j lt hfirst
  apply Finsupp.lhom_ext
  intro x c
  have eq : Finsupp.single x c = c • atom x := by simp [atom]
  rw [eq,map_smul,hz 0 (by omega) _ (by simp),smul_zero,map_smul,LinearMap.zero_apply,smul_zero]

def ZeroColumns (T : Module.End ℂ (Free w)) :=
  ∀ a : Mask n, (∀ i, First w i → a i = false) → T (atom (a,0)) = 0

theorem zero_columns {T : Module.End ℂ (Free w)} (ht : Preserves M T) :
    ZeroColumns T ↔ T = 0 := by
  refine ⟨determined ht,?_⟩
  rintro rfl _ _
  rfl

theorem Preserves.mul {T U : Module.End ℂ (Free w)} (ht : Preserves M T) (hu : Preserves M U) :
    Preserves M (T*U) :=
  ⟨fun d _ h => ht.1 d _ (hu.1 d _ h),
    fun μ => (ht.2.1 μ).mul_left (hu.2.1 μ),
    fun s => (ht.2.2 s).mul_left (hu.2.2 s)⟩

theorem scalar_columns [LinearOrder (Slot w)] (g : Choice M w)
    {p : Module.End ℂ (Free w)} (hp : BottomSummand M p) :
    ScalarTop M p ↔ ∀ x : Color w g → ℂ,
      let T := operator (slotMap g x)
      ZeroColumns (p*T) → ZeroColumns (T*p) → ZeroColumns (T*T) → ZeroColumns T := by
  rw [scalar_iff g hp,SquareZeroTest]
  apply forall_congr'
  intro x
  let T := operator (slotMap g x)
  have ht : Preserves M T := ((mem_colors g _).mp ⟨x,rfl⟩).1
  exact (by
    rw [zero_columns (hp.preserves.mul ht),zero_columns (ht.mul hp.preserves),
      zero_columns (ht.mul ht),zero_columns ht] :
      (p*T = 0 → T*p = 0 → T*T = 0 → T = 0) ↔
      (ZeroColumns (p*T) → ZeroColumns (T*p) → ZeroColumns (T*T) → ZeroColumns T))

theorem scalar_distinct (hw : Function.Injective w) {T : Module.End ℂ (Free w)}
    (ht : Preserves M T) : ∃ c : ℂ, T = c • (1 : Module.End ℂ (Free w)) := by
  obtain ⟨c,hc⟩ := on_bottom ht
  refine ⟨c,sub_eq_zero.mp (determined (ht.sub (Preserves.scalar M w c)) ?_)⟩
  intro a ha
  have he : a = fun _ => false := funext fun i => ha i (fun _ h e => h.ne (hw e))
  subst a
  change (T - c • 1) (atom (unitState w)) = 0
  rw [LinearMap.sub_apply,hc,LinearMap.smul_apply,Module.End.one_apply,sub_self]

theorem bottom_distinct (M : CoxeterMatrix S) (hw : Function.Injective w) :
    BottomSummand M (0 : Module.End ℂ (Free w)) ∧
      ScalarTop M (0 : Module.End ℂ (Free w)) := by
  obtain ⟨p,hp,_⟩ := exists_bottom M w
  have he : p = 0 := by
    apply determined hp.preserves
    intro a ha
    have e : a = fun _ => false := funext fun i => ha i (fun _ h e => h.ne (hw e))
    subst a
    exact hp.bottom
  subst p
  refine ⟨hp,fun T ht _ _ => ?_⟩
  obtain ⟨c,hc⟩ := scalar_distinct hw ht
  refine ⟨c,?_⟩
  refine hc.trans (congrArg (fun u : Module.End ℂ (Free w) => c • u) ?_)
  exact LinearMap.ext fun v => by rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]

variable {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : Fin n → S)
open Submodule

/-- For a word without repeated generators the full space is the bottom
summand. The single projection onto it is the identity. -/
theorem distinct_bases (hn : (Character.letters w).Nodup) [LinearOrder (Slot w)] (g : Choice M w) :
    BottomSummand M (0 : Module.End ℂ (Free w)) ∧
    ScalarTop M (0 : Module.End ℂ (Free w)) ∧
    ∀ u d, (maskPolynomial cs w g u).coeff d =
        Character.coefficient cs u (cs.wordProd (Character.letters w)) d ∧
      LinearIndepOn ℂ (projected cs w u d 0) {a | Chosen cs w g u d a} ∧
      span ℂ (projected cs w u d 0 '' {a | Chosen cs w g u d a}) =
        reducedImage cs w u d ⊤ := by
  have hw : Function.Injective w := List.nodup_ofFn.mp (List.nodup_reverse.mp hn)
  obtain ⟨hp,hs⟩ := bottom_distinct M hw
  obtain ⟨j,_,_,hk,hb⟩ := simultaneous_projected_bases cs g hp hs
  rw [LinearMap.ker_zero] at hk hb
  have hj := LinearMap.ker_eq_top.mp hk
  subst j
  exact ⟨hp,hs,fun u d => ⟨Character.distinct_identity cs w hn u g d,hb u d⟩⟩

end KLMasks.Moves
