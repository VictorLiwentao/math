module
public import Mathlib.Data.Finset.Interval
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
open Filter
open scoped Topology
namespace LabelledCompositions
/-- Multiplicities of the point colours in a block. Extending a valuation by
one set splits each old multiplicity into those outside and inside that set. -/
abbrev Counts (C : Type) := C → ℕ
abbrev Colour (C : Type) := C×Bool
abbrev Caps (C : Type) (k : ℕ) := C→Fin (k+1)
def clip {C : Type} (k : ℕ) (n : Counts C) : Caps C k := fun c => ⟨min k (n c),by have := min_le_left k (n c);omega⟩
def forget {C : Type} (n : Counts (Colour C)) : Counts C := fun c => n (c,false)+n (c,true)
def compatible {C : Type} (k : ℕ) (old : Caps C (2*k)) (ext : Caps (Colour C) k) :=
  ∀ c,∃ a b,min k a=(ext (c,false)).val ∧ min k b=(ext (c,true)).val ∧ min (2*k) (a+b)=(old c).val
theorem split_truncated (k s a b : ℕ) (h : min (2*k) (a+b)=min (2*k) s) :
    ∃ x y,x+y=s ∧ min k x=min k a ∧ min k y=min k b := by
  by_cases small : s<2*k
  · exact ⟨a,b,by omega,rfl,rfl⟩
  by_cases ba : a<k
  · exact ⟨a,s-a,by omega,rfl,by omega⟩
  by_cases bb : b<k
  · exact ⟨s-b,b,by omega,by omega,rfl⟩
  exact ⟨k,s-k,by omega,by omega,by omega⟩
theorem clip_extend {C : Type} (k : ℕ) (s : Counts C) (t : Caps (Colour C) k) :
    compatible k (clip (2*k) s) t ↔ ∃ e : Counts (Colour C),forget e=s ∧ clip k e=t := by
  classical
  constructor
  · intro h
    have each (c) : ∃ x y,x+y=s c ∧ min k x=(t (c,false)).val ∧ min k y=(t (c,true)).val := by
      obtain ⟨a,b,l,r,sum⟩ := h c
      obtain ⟨x,y,eq,hx,hy⟩ := split_truncated k (s c) a b sum
      exact ⟨x,y,eq,hx.trans l,hy.trans r⟩
    choose x y sums xs ys using each
    let e : Counts (Colour C) := fun (c,b) => if b then y c else x c
    refine ⟨e,funext (fun c => sums c),?_⟩
    funext a;rcases a with ⟨c,z⟩;cases z
    · exact Fin.ext (xs c)
    · exact Fin.ext (ys c)
  · rintro ⟨e,rfl,rfl⟩ c
    exact ⟨e (c,false),e (c,true),rfl,rfl,rfl⟩
structure Machine (L : Type) where
  S : Type
  fin : Fintype S
  start : S
  next : S → L → S
  accept : S → Prop
attribute [instance] Machine.fin
def Machine.run {L : Type} (D : Machine L) (s : D.S) (word : List L) := word.foldl D.next s
def Machine.reads {L : Type} (D : Machine L) (word : List L) := D.accept (D.run D.start word)
def Machine.compl {L : Type} (D : Machine L) : Machine L := {D with accept := fun s => ¬D.accept s}
def Machine.product {L : Type} (A B : Machine L) : Machine L where
  S := A.S×B.S
  fin := inferInstance
  start := (A.start,B.start)
  next p a := (A.next p.1 a,B.next p.2 a)
  accept p := A.accept p.1 ∧ B.accept p.2
theorem Machine.product_run {L : Type} (A B : Machine L) (p : A.S×B.S) (w : List L) :
    (A.product B).run p w=(A.run p.1 w,B.run p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (A.next p.1 a,B.next p.2 a)
def Machine.pull {L K : Type} (D : Machine K) (f : L→K) : Machine L where
  S := D.S
  fin := inferInstance
  start := D.start
  next s a := D.next s (f a)
  accept := D.accept
theorem Machine.pull_run {L K : Type} (D : Machine K) (f : L→K) (s : D.S) (w : List L) :
    (D.pull f).run s w=D.run s (w.map f) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (D.next s (f a))
noncomputable abbrev Machine.project {L K : Type} [Fintype K] (D : Machine K) (R : L→K→Prop) : Machine L := by
  classical
  exact {
    S := Finset D.S
    fin := inferInstance
    start := {D.start}
    next := fun states a => Finset.univ.filter (fun t => ∃ s∈states,∃ k,R a k ∧ D.next s k=t)
    accept := fun states => ∃ s∈states,D.accept s }
theorem Machine.project_run {L K : Type} [Fintype K] (D : Machine K) (R : L→K→Prop) (s : Finset D.S) (w : List L) (t : D.S) :
    t∈(show Finset D.S from (D.project R).run s w) ↔ ∃ u,w.Forall₂ R u ∧ ∃ z∈s,D.run z u=t := by
  classical
  induction w generalizing s with
  | nil => change t∈s ↔ _;simp [Machine.run,eq_comm]
  | cons a w ih =>
    rw [show (D.project R).run s (a::w)=(D.project R).run ((D.project R).next s a) w from rfl,ih]
    constructor
    · rintro ⟨u,rel,v,h,tie⟩
      obtain ⟨z,hz,k,hk,hv⟩ : ∃ z∈s,∃ k,R a k ∧ D.next z k=v := (Finset.mem_filter.mp h).2
      exact ⟨k::u,.cons hk rel,z,hz,by change D.run (D.next z k) u=t;rw [hv];exact tie⟩
    · rintro ⟨u,rel,z,hz,h⟩
      cases rel with
      | cons ra rel => exact ⟨_,rel,_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,_,ra,rfl⟩,h⟩
inductive Formula : Type → Type 1 where
  | block : (Caps C 2 → Prop) → Formula C
  | before : (Caps C 2 → Prop) → (Caps C 2 → Prop) → Formula C
  | conj : Formula C → Formula C → Formula C
  | neg : Formula C → Formula C
  | subsetExists : Formula (Colour C) → Formula C
def prior {X : Type} (P Q : X→Prop) : List X→Prop
  | [] => False
  | a::w => (P a ∧ ∃ b∈w,Q b) ∨ prior P Q w
def holds {C : Type} (φ : Formula C) (w : List (Counts C)) : Prop :=
  match φ with
  | .block P => ∃ b∈w,P (clip 2 b)
  | .before P Q => prior (P ∘ clip 2) (Q ∘ clip 2) w
  | .conj ψ χ => holds ψ w ∧ holds χ w
  | .neg ψ => ¬holds ψ w
  | .subsetExists ψ => ∃ u : List (Counts (Colour C)),u.map forget=w ∧ holds ψ u
noncomputable def seen {X : Type} (P : X→Prop) : Machine X := by
  classical
  exact ⟨Bool,inferInstance,false,fun s a => decide (s=true ∨ P a),fun s => s=true⟩
theorem seen_run {X : Type} (P : X→Prop) (s : Bool) (w : List X) :
    (seen P).run s w=true ↔ s=true ∨ ∃ a∈w,P a := by
  classical
  induction w generalizing s with
  | nil => change s=true ↔ _;simp
  | cons a w ih =>
    rw [show (seen P).run s (a::w)=(seen P).run (decide (s=true ∨ P a)) w from rfl,ih]
    simp [or_assoc]
noncomputable def pairSeen {X : Type} (P Q : X→Prop) : Machine X := by
  classical
  exact ⟨Bool×Bool,inferInstance,(false,false),fun (s,t) a => (decide (s=true ∨ P a),decide (t=true ∨ s=true ∧ Q a)),fun s => s.2=true⟩
theorem pairSeen_run {X : Type} (P Q : X→Prop) (s t : Bool) (w : List X) :
    ((pairSeen P Q).run (s,t) w).2=true ↔ t=true ∨ (s=true ∧ ∃ a∈w,Q a) ∨ prior P Q w := by
  classical
  induction w generalizing s t with
  | nil => change t=true ↔ _;simp [prior]
  | cons a w ih =>
    rw [show (pairSeen P Q).run (s,t) (a::w)=(pairSeen P Q).run (decide (s=true ∨ P a),decide (t=true ∨ s=true ∧ Q a)) w from rfl,ih]
    simp only [prior,decide_eq_true_eq,List.mem_cons,exists_eq_or_imp]
    generalize (∃ a∈w,Q a)=E
    tauto
theorem prior_map {A B : Type} (P Q : B→Prop) (f : A→B) (w : List A) :
    prior P Q (w.map f)↔prior (P ∘ f) (Q ∘ f) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [prior,ih,Function.comp_def]
def Recognizes {C : Type} (φ : Formula C) (k : ℕ) (D : Machine (Caps C k)) :=
  ∀ w,holds φ w ↔ D.reads (w.map (clip k))
def restrictCap {C : Type} (j k : ℕ) (s : Caps C k) : Caps C j := fun c => ⟨min j (s c).val,by have := min_le_left j (s c).val;omega⟩
theorem restrict_clip {C : Type} {j k : ℕ} (jk : j≤k) (s : Counts C) :
    restrictCap j k (clip k s)=clip j s := by
  funext c;apply Fin.ext;change min j (min k (s c))=min j (s c);omega
theorem clip_list_extend {C : Type} (k : ℕ) (w : List (Counts C)) (u : List (Caps (Colour C) k)) :
    (w.map (clip (2*k))).Forall₂ (compatible k) u ↔ ∃ t : List (Counts (Colour C)),t.map forget=w ∧ t.map (clip k)=u := by
  induction w generalizing u with
  | nil => cases u <;> simp
  | cons a w ih =>
    cases u with
    | nil => simp
    | cons b u =>
      constructor
      · intro rel
        obtain ⟨ab,rest⟩ := List.forall₂_cons.mp rel
        obtain ⟨x,hx,hb⟩ := (clip_extend k a b).mp ab
        obtain ⟨t,ht,hu⟩ := (ih u).mp rest
        exact ⟨x::t,by simp [hx,ht],by simp [hb,hu]⟩
      · rintro ⟨t,hf,ht⟩
        cases t with
        | nil => simp at hf
        | cons x t =>
          simp only [List.map_cons,List.cons.injEq] at hf ht
          exact .cons ((clip_extend ..).mpr ⟨x,hf.1,ht.1⟩) ((ih u).mpr ⟨t,hf.2,ht.2⟩)
theorem automaton {C : Type} (φ : Formula C) : ∀ [Fintype C],∃ k D,Recognizes φ k D := by
  classical
  induction φ with
  | block P =>
    intro inst
    refine ⟨2,seen P,fun w => ?_⟩
    change _ ↔ (seen P).run false _=true
    rw [seen_run];simp [holds]
  | before P Q =>
    intro inst
    refine ⟨2,pairSeen P Q,fun w => ?_⟩
    change _ ↔ ((pairSeen P Q).run (false,false) _).2=true
    rw [pairSeen_run,prior_map];simp [holds]
  | neg ψ ih =>
    intro inst
    obtain ⟨k,D,h⟩ := ih
    exact ⟨k,D.compl,fun w => not_congr (h w)⟩
  | conj ψ χ left right =>
    intro inst
    obtain ⟨j,A,a⟩ := left
    obtain ⟨k,B,b⟩ := right
    let t := max j k
    let X := A.pull (restrictCap j t)
    let Y := B.pull (restrictCap k t)
    refine ⟨t,X.product Y,fun w => ?_⟩
    change _ ↔ (A.accept ((X.product Y).run (A.start,B.start) _).1 ∧ B.accept ((X.product Y).run (A.start,B.start) _).2)
    rw [Machine.product_run]
    change _ ↔ A.accept (X.run A.start _) ∧ B.accept (Y.run B.start _)
    rw [show X.run A.start _=A.run A.start ((w.map (clip t)).map (restrictCap j t)) from Machine.pull_run ..,
        show Y.run B.start _=B.run B.start ((w.map (clip t)).map (restrictCap k t)) from Machine.pull_run ..]
    simpa only [holds,Machine.reads,List.map_map,Function.comp_def,restrict_clip (le_max_left j k),restrict_clip (le_max_right j k),t] using (and_congr (a w) (b w))
  | @subsetExists Cx ψ ih =>
    intro inst
    obtain ⟨k,D,h⟩ := ih
    refine ⟨2*k,D.project (compatible k),fun w => ?_⟩
    change (∃ t : List (Counts (Colour Cx)),t.map forget=w ∧ holds ψ t) ↔ ∃ s,s∈(show Finset D.S from (D.project (compatible k)).run {D.start} (w.map (clip (2*k)))) ∧ D.accept s
    simp_rw [Machine.project_run,clip_list_extend]
    constructor
    · rintro ⟨t,rfl,good⟩
      exact ⟨_,⟨_,⟨t,rfl,rfl⟩,D.start,Finset.mem_singleton_self _,rfl⟩,(h t).mp good⟩
    · rintro ⟨s,⟨u,⟨t,rfl,rfl⟩,z,hz,rfl⟩,good⟩
      obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨t,rfl,(h t).mpr good⟩
/-- We use positive jump lengths; the zero-index weight vanishes. -/
structure Recurrence (S : Type) where
  w : ℕ→ℝ
  w0 : w 0=0
  pos : ∀ j,0<j → 0<w j
  total : HasSum w 1
  step : S→ℕ→S
  cut : ℕ
  clipped : ∀ s j,cut≤j → step s j=step s cut
  val : S→ℕ→ℝ
  bounded : ∀ s n,val s n∈Set.Icc 0 1
  law : ∀ s n,0<n → val s n=∑ j∈Finset.range (n+1),w j*val (step s j) (n-j)
namespace Recurrence
variable {S : Type} (R : Recurrence S)
theorem weight_nn (j) : 0≤R.w j := by cases j with | zero => simp [R.w0] | succ j => exact (R.pos _ (by omega)).le
def tail (n : ℕ) := 1-∑ j∈Finset.range (n+1),R.w j
theorem tail_nn (n) : 0≤R.tail n := by
  apply sub_nonneg.mpr
  rw [←R.total.tsum_eq]
  exact R.total.summable.sum_le_tsum _ (fun j _ => R.weight_nn j)
/-- A long uniformly good window bounds all future values. The possible
losses are precisely the tails of jumps over that window. -/
theorem window (T : Set S) (closed : ∀ s∈T,∀ j,0<j → R.step s j∈T)
    (a k : ℕ) {L : ℝ} (lu : L≤1)
    (good : ∀ s∈T,∀ i≤k,L≤R.val s (a+i)) (t : ℕ) (s : S) (hs : s∈T) :
    L-(∑ j∈Finset.Ico k (t+1),R.tail j) ≤ R.val s (a+t) := by
  classical
  induction t using Nat.strong_induction_on generalizing s with | h t ih =>
    by_cases low : t≤k
    · exact (sub_le_self _ (Finset.sum_nonneg fun j _ => R.tail_nn j)).trans (good s hs t low)
    let loss := ∑ j∈Finset.Ico k t,R.tail j
    have prev {i : ℕ} (sm : i<t) (u : S) (hu : u∈T) : L-loss≤R.val u (a+i) := by
      have sub : Finset.Ico k (i+1)⊆Finset.Ico k t := Finset.Ico_subset_Ico_right (by omega)
      have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=R.tail) sub (fun j _ _ => R.tail_nn _)
      exact (sub_le_sub_left cmp L).trans (ih i sm u hu)
    have lpos : 0≤loss := Finset.sum_nonneg fun j _ => R.tail_nn j
    have lower (i) (hi : i∈Finset.range (t+1)) :
        R.w i*(L-loss)≤R.w i*R.val (R.step s i) (a+t-i) := by
      by_cases eq : i=0
      · simp [eq,R.w0]
      have ile : i≤t := by simpa using hi
      rw [show a+t-i=a+(t-i) by omega]
      exact mul_le_mul_of_nonneg_left (prev (by omega) _ (closed s hs i (by omega))) (R.weight_nn i)
    have sum := Finset.sum_le_sum lower
    rw [←Finset.sum_mul] at sum
    have more := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => R.w i*R.val (R.step s i) (a+t-i))
      (Finset.range_mono (show t+1≤a+t+1 by omega)) (fun i _ _ => mul_nonneg (R.weight_nn i) (R.bounded ..).1)
    rw [←R.law s (a+t) (by omega)] at more
    have htail := R.tail_nn t
    have sumW : (∑ i∈Finset.range (t+1),R.w i)=1-R.tail t := by simp [tail]
    rw [sumW] at sum
    rw [Finset.sum_Ico_succ_top (by omega : k≤t)]
    change L-(loss+R.tail t)≤_
    nlinarith [mul_nonneg htail (show 0≤1-(L-loss) by linarith)]
end Recurrence
end LabelledCompositions
namespace LabelledCompositions.Recurrence
variable {S : Type} (R : Recurrence S)
abbrev Profile (S : Type) := S→ℕ→ℝ
def Realized (h : Profile S) := ∃ n : ℕ→ℕ,StrictMono n ∧ ∀ s k,Tendsto (fun i => R.val s (n i-k)) atTop (𝓝 (h s k))
theorem extract [Fintype S] (s : S) {x : ℝ} (cluster : MapClusterPt x atTop (R.val s)) :
    ∃ h : Profile S,R.Realized h ∧ h s 0=x := by
  classical
  obtain ⟨a,am,al⟩ := cluster.tendsto_subseq
  let y (i : ℕ) (u : S) (k : ℕ) : Set.Icc (0:ℝ) 1 := ⟨R.val u (a i-k),R.bounded ..⟩
  obtain ⟨g,b,bm,bl⟩ := CompactSpace.tendsto_subseq y
  let h (u : S) (k : ℕ) : ℝ := g u k
  have conv (u : S) (k : ℕ) : Tendsto (fun i => R.val u (a (b i)-k)) atTop (𝓝 (h u k)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp bl u) k)
  exact ⟨h,⟨a ∘ b,am.comp bm,conv⟩,tendsto_nhds_unique (by simpa [Function.comp_def] using conv s 0) (al.comp bm.tendsto_atTop)⟩
theorem profile_bounds {h : Profile S} (H : R.Realized h) (s : S) (k : ℕ) :
    h s k∈Set.Icc (0:ℝ) 1 ∧ MapClusterPt (h s k) atTop (R.val s) := by
  obtain ⟨n,mono,conv⟩ := H
  refine ⟨isClosed_Icc.mem_of_tendsto (conv s k) (Eventually.of_forall (fun _ => R.bounded ..)),?_⟩
  apply (show MapClusterPt (h s k) (map (fun i => n i-k) atTop) (R.val s) from ?_).mono
    ((tendsto_sub_atTop_nat k).comp mono.tendsto_atTop)
  rw [MapClusterPt,Filter.map_map]
  exact ClusterPt.of_le_nhds (conv s k)
noncomputable def term (s : S) (n j : ℕ) := if j≤n then R.w j*R.val (R.step s j) (n-j) else 0
theorem term_tsum (s : S) (n : ℕ) (npos : 0<n) : ∑' j,R.term s n j=R.val s n := by
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (by intro j no;simp [term,show ¬j≤n by simpa using no]),R.law s n npos]
  exact Finset.sum_congr rfl (fun j mem => by simp [term,show j≤n by simpa using mem])
theorem harmonic {h : Profile S} (H : R.Realized h) (s : S) (k : ℕ) :
    h s k=∑' j,R.w j*h (R.step s j) (k+j) := by
  obtain ⟨a,am,conv⟩ := H
  have lim (j : ℕ) : Tendsto (fun i => R.term s (a i-k) j) atTop (𝓝 (R.w j*h (R.step s j) (k+j))) := by
    apply ((conv (R.step s j) (k+j)).const_mul (R.w j)).congr'
    filter_upwards [am.tendsto_atTop.eventually_ge_atTop (k+j)] with i hi
    simp [term,show j≤a i-k by omega,Nat.sub_sub]
  have bound : ∀ᶠ i in atTop,∀ j,‖R.term s (a i-k) j‖≤R.w j := by
    apply Eventually.of_forall; intro i j
    unfold term
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (R.weight_nn _) (R.bounded ..).1)]
      exact mul_le_of_le_one_right (R.weight_nn _) (R.bounded ..).2
    · simpa using R.weight_nn j
  have L := tendsto_tsum_of_dominated_convergence R.total.summable lim bound
  apply tendsto_nhds_unique (conv s k)
  apply L.congr'
  filter_upwards [am.tendsto_atTop.eventually_ge_atTop (k+1)] with i ge
  exact R.term_tsum s (a i-k) (by omega)
theorem harmonic_max {f : ℕ→ℝ} {U : ℝ} (bounded : ∀ (i : ℕ), (0 < i) → f i ≤ U) (absBound : ∀ i,‖f i‖≤1)
    (atMax : ∑' i,R.w i*f i=U) (j : ℕ) (pos : 0<j) : f j=U := by
  have sm : Summable (fun i => R.w i*f i) := R.total.summable.of_norm_bounded (fun i => by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (R.weight_nn _)]
    exact mul_le_of_le_one_right (R.weight_nn _) (absBound _))
  have sup := R.total.summable.mul_right U
  have diff := sup.sub sm
  have zero : ∑' i,(R.w i*U-R.w i*f i)=0 := by rw [sup.tsum_sub sm,R.total.summable.tsum_mul_right,R.total.tsum_eq,one_mul,atMax,sub_self]
  have non (i : ℕ) : 0≤R.w i*U-R.w i*f i := by
    by_cases no : i=0
    · simp [no,R.w0]
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (bounded i (by omega)) (R.weight_nn _))
  have cp := diff.sum_le_tsum ({j}:Finset ℕ) (fun i _ => non i)
  have cmp : R.w j*U-R.w j*f j ≤ ∑' i,(R.w i*U-R.w i*f i) := by simpa using cp
  rw [zero] at cmp
  exact le_antisymm (bounded _ pos) (le_of_mul_le_mul_left (by linarith : R.w j*U≤R.w j*f j) (R.pos _ pos))
end LabelledCompositions.Recurrence
namespace LabelledCompositions.Recurrence
variable {S : Type} (R : Recurrence S)
inductive Trav : S→ℕ→S→Prop
  | nil (u) : Trav u 0 u
  | next {u v k} (p : Trav u k v) (j : ℕ) (pos : 0<j) : Trav u (k+j) (R.step v j)
def Visit (u v : S) := ∃ k,R.Trav u k v
theorem Trav.concat {s t u : S} {k n : ℕ} (p : R.Trav s k t) (q : R.Trav t n u) : R.Trav s (k+n) u := by
  induction q with
  | nil => simpa using p
  | next path j pos ih => simpa only [Nat.add_assoc] using (Trav.next ih j pos)
theorem Visit.trans {s t u : S} (p : R.Visit s t) (q : R.Visit t u) : R.Visit s u := by
  obtain ⟨i,hi⟩ := p;obtain ⟨j,hj⟩ := q
  exact ⟨_,hi.concat R hj⟩
theorem terminal [Fintype S] (s : S) :
    ∃ v,R.Visit s v ∧ ∀ w,R.Visit v w → R.Visit w v := by
  classical
  let reach (u : S) := Finset.univ.filter (R.Visit u)
  have mem {u v : S} : v∈reach u ↔ R.Visit u v := by simp [reach]
  have non : (reach s).Nonempty := ⟨s,mem.mpr ⟨0,.nil _⟩⟩
  obtain ⟨v,sv,small⟩ := (reach s).exists_min_image (fun w => (reach w).card) non
  refine ⟨v,mem.mp sv,fun w vw => ?_⟩
  have sub : reach w⊆reach v := fun _ mx => mem.mpr (vw.trans R (mem.mp mx))
  have eq := Finset.eq_of_subset_of_card_le sub (small _ (mem.mpr ((mem.mp sv).trans R vw)))
  exact mem.mp (eq ▸ mem.mpr (show R.Visit v v from ⟨_,.nil _⟩))
/-- Within a closed communicating class, a single clipped letter has every
sufficiently large length, so every sufficiently long total cost reaches
every state in that class. -/
theorem all_costs [Fintype S] {v : S} (terminal : ∀ w,R.Visit v w → R.Visit w v) :
    ∃ K,∀ s,R.Visit v s → ∀ n≥K,R.Trav v n s := by
  classical
  let j := R.cut+1
  let z := R.step v j
  have start : R.Visit v z := ⟨j,by simpa [z] using Trav.next (Trav.nil (R:=R) v) j (by omega : 0<j)⟩
  have paths (s : {i | R.Visit v i}) : ∃ k,R.Trav z k s.val := (terminal z start).trans R s.property
  choose k route using paths
  let bound := Finset.univ.sup k
  refine ⟨bound+j,fun s sv n hn => ?_⟩
  let u : {i | R.Visit v i} := ⟨s,sv⟩
  have ku : k u≤bound := Finset.le_sup (f:=k) (Finset.mem_univ u)
  have enough : j≤n-k u := by omega
  have equal : R.step v (n-k u)=z :=
    (R.clipped v _ (by dsimp [j] at enough;omega)).trans (R.clipped v _ (by dsimp [j];omega)).symm
  have first : R.Trav v (n-k u) z := equal ▸ (by simpa using Trav.next (Trav.nil (R:=R) v) (n-k u) (by dsimp [j] at enough;omega))
  simpa only [Nat.sub_add_cancel (show k u≤n by omega)] using first.concat R (route u)
end LabelledCompositions.Recurrence
namespace LabelledCompositions.Recurrence
variable {S : Type} [Fintype S] (R : Recurrence S)
noncomputable def upper (s : S) := limsup (R.val s) atTop
noncomputable def lower (s : S) := liminf (R.val s) atTop
theorem uBound (s : S) : atTop.IsBoundedUnder (·≤·) (R.val s) := by
  use 1;change ∀ᶠ n : ℕ in atTop,R.val s n≤1;exact Eventually.of_forall fun n => (R.bounded s n).2
theorem lBound (s : S) : atTop.IsBoundedUnder (·≥·) (R.val s) := by
  use 0;change ∀ᶠ n : ℕ in atTop,0≤R.val s n;exact Eventually.of_forall fun n => (R.bounded s n).1
theorem oscillation_bounds {g : Profile S} (real : R.Realized g) (s : S) (k : ℕ) : R.lower s≤g s k ∧ g s k≤R.upper s :=
  ⟨(R.profile_bounds real s k).2.liminf_le (R.lBound s),(R.profile_bounds real s k).2.le_limsup (R.uBound s)⟩
theorem plateau {g : Profile S} (real : R.Realized g) (tail : Summable R.tail) {s : S} {H : ℝ} (K : ℕ)
    (high : ∀ v,R.Visit s v → ∀ n≥K,g v n=H) : H≤R.lower s := by
  classical
  apply (le_liminf_iff (R.uBound s).isCoboundedUnder_ge (R.lBound s)).mpr
  intro y yH
  obtain ⟨L,yL,LH⟩ := exists_between yH
  have Hle : H≤1 := (high s ⟨_,.nil _⟩ K le_rfl) ▸ (R.profile_bounds real s K).1.2
  obtain ⟨a,am,conv⟩ := real
  have tend := tail.hasSum.tendsto_sum_nat
  obtain ⟨k,hk⟩ := (tend.eventually_const_lt (show ∑' i,R.tail i-(L-y) < ∑' i,R.tail i by linarith)).exists
  have loss (t : ℕ) : (∑ j∈Finset.Ico k (t+1),R.tail j)<L-y := by
    by_cases kt : k≤t+1
    · have h := Finset.sum_range_add_sum_Ico R.tail kt
      have ub := tail.sum_le_tsum (Finset.range (t+1)) (fun i _ => R.tail_nn i)
      linarith
    · simp [Finset.Ico_eq_empty_of_le (by omega : t+1≤k),yL]
  let C : Set S := {v | R.Visit s v}
  have goodAt (v : C) (i : Fin (k+1)) : ∀ᶠ t in atTop,L<R.val v.val (a t-(K+k-i.val)) := by
    apply (conv _ _).eventually_const_lt
    rw [high _ v.property _ (by have := i.isLt;omega)];exact LH
  have all := eventually_all.mpr (fun v : C => eventually_all.mpr (goodAt v))
  obtain ⟨i,good,above⟩ := (all.and (am.tendsto_atTop.eventually_ge_atTop (K+k))).exists
  let start := a i-(K+k)
  have closed : ∀ v∈C,∀ j,0<j → R.step v j∈C := by
    rintro v ⟨n,path⟩ j pos;exact ⟨_,.next path j pos⟩
  have good' (v : S) (hv : v∈C) (j : ℕ) (h : j≤k) : L≤R.val v (start+j) := by
    have bound := (good ⟨v,hv⟩ ⟨j,by omega⟩).le
    simpa only [show start+j=a i-(K+k-j) by dsimp [start];omega] using bound
  apply eventually_atTop.mpr
  refine ⟨start,fun n hn => ?_⟩
  have val := R.window C closed start k (LH.le.trans Hle) good' (n-start) s ⟨_,.nil _⟩
  rw [show start+(n-start)=n by omega] at val
  linarith [loss (n-start)]
theorem conv [Nonempty S] (tail : Summable R.tail) (a : S) : ∃ x,Tendsto (R.val a) atTop (𝓝 x) := by
  classical
  let osc (s : S) := R.upper s-R.lower s
  obtain ⟨s,_,maximum⟩ := Finset.univ.exists_max_image osc Finset.univ_nonempty
  have max (u : S) : osc u≤osc s := maximum _ (Finset.mem_univ _)
  obtain ⟨f,F,top⟩ := R.extract s (MapClusterPt.limsup (R.lBound s).isCoboundedUnder_le (R.uBound s))
  obtain ⟨g,G,bot⟩ := R.extract s (MapClusterPt.liminf (R.uBound s).isCoboundedUnder_ge (R.lBound s))
  have df (u : S) (k : ℕ) : f u k-g u k≤osc s :=
    (sub_le_sub (R.oscillation_bounds F u k).2 (R.oscillation_bounds G u k).1).trans (max _)
  have prop {u : S} {k : ℕ} (atMax : f u k-g u k=osc s) (j : ℕ) (pos : 0<j) :
      f (R.step u j) (k+j)-g (R.step u j) (k+j)=osc s := by
    let r (h : Profile S) (i : ℕ) := h (R.step u i) (k+i)
    have vals (h) (good : R.Realized h) : Summable (fun i => R.w i*r h i) :=
      R.total.summable.of_norm_bounded (fun i => by
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (R.weight_nn _)]
        apply mul_le_of_le_one_right (R.weight_nn _)
        have range := (R.profile_bounds good (R.step u i) (k+i)).1
        simpa [r,Real.norm_eq_abs,abs_of_nonneg range.1] using range.2)
    apply R.harmonic_max (f:=fun i => r f i-r g i) (fun i _ => df _ _) _ _ j pos
    · intro i;rw [Real.norm_eq_abs,abs_le]
      have h := (R.profile_bounds F (R.step u i) (k+i)).1
      have h' := (R.profile_bounds G (R.step u i) (k+i)).1
      dsimp [r];constructor <;> linarith [h.1,h.2,h'.1,h'.2]
    · simp_rw [mul_sub]
      rw [(vals f F).tsum_sub (vals g G)]
      exact (R.harmonic F u k) ▸ (R.harmonic G u k) ▸ atMax
  have follows {u : S} {k : ℕ} (p : R.Trav s k u) : f u k-g u k=osc s := by
    induction p with
    | nil => rw [top,bot];rfl
    | next path j pos ih => exact prop ih j pos
  obtain ⟨v,sv,bottom⟩ := R.terminal s
  let C := Finset.univ.filter (R.Visit v)
  have mc (u : S) : u∈C ↔ R.Visit v u := by simp [C]
  have vn : C.Nonempty := ⟨v,mc v |>.mpr ⟨_,.nil _⟩⟩
  obtain ⟨w,wm,peak⟩ := C.exists_max_image R.upper vn
  have vw := (mc _).mp wm
  obtain ⟨k,path⟩ := sv.trans R vw
  have eq := follows path
  have fw : f w k=R.upper w := by
    have a := R.oscillation_bounds F w k
    have b := R.oscillation_bounds G w k
    have d := max w;dsimp [osc] at d eq;linarith [a.2,b.1]
  have allhigh {u : S} {t : ℕ} (p : R.Trav w t u) : f u (k+t)=R.upper w := by
    induction p with
    | nil => simpa using fw
    | @next z t p j pos ih =>
      rw [←Nat.add_assoc]
      apply R.harmonic_max (fun i hi => (R.oscillation_bounds F _ _).2.trans (peak _ ((mc _).mpr
        (vw.trans R ⟨_,.next p i hi⟩)))) _ _ j pos
      · intro i;have h := (R.profile_bounds F (R.step z i) (k+t+i)).1; simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
      · exact (R.harmonic F z (k+t)).symm.trans ih
  have term (u : S) (wu : R.Visit w u) : R.Visit u w := (bottom u (vw.trans R wu)).trans R vw
  obtain ⟨K,costs⟩ := R.all_costs term
  have plate := R.plateau F tail (s:=w) (k+K) (fun u wu n hn => by
    have h := allhigh (costs u wu (n-k) (by omega))
    simpa [show k+(n-k)=n by omega] using h)
  have gap := R.oscillation_bounds G w k
  have diff : osc s≤0 := by rw [←eq,fw];linarith [gap.1]
  have oa := (max a).trans diff
  exact ⟨_,tendsto_of_le_liminf_of_limsup_le (show R.upper a≤R.lower a by dsimp [osc] at oa;linarith) le_rfl (R.uBound a) (R.lBound a)⟩
end LabelledCompositions.Recurrence
namespace LabelledCompositions
/-- At each step choose a nonempty subset of the remaining labels as the
next block. Renumber the complement in increasing order. -/
abbrev Head (n : ℕ) := {s : Finset (Fin n) // s.Nonempty}
inductive Part : ℕ→Type
  | nil : Part 0
  | cons {n : ℕ} (h : Head (n+1)) (rest : Part (n+1-h.val.card)) : Part (n+1)
def Part.zeroEquiv : Part 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv v := by cases v;rfl
  right_inv _ := rfl
def Part.split (n : ℕ) : Part (n+1) ≃ Σ h : Head (n+1),Part (n+1-h.val.card) where
  toFun | .cons h t => ⟨h,t⟩
  invFun p := .cons p.1 p.2
  left_inv v := by cases v;rfl
  right_inv v := by cases v;rfl
instance finitePart (n : ℕ) : Finite (Part n) := by
  classical
  induction n using Nat.strong_induction_on with | h n ih =>
    cases n with
    | zero => exact Finite.of_equiv Unit Part.zeroEquiv.symm
    | succ n =>
      haveI (s : Head (n+1)) : Finite (Part (n+1-s.val.card)) := ih _ (by have h := Finset.card_pos.mpr s.property;omega)
      letI (s : Head (n+1)) := Fintype.ofFinite (Part (n+1-s.val.card))
      exact Finite.of_equiv _ (Part.split n).symm
noncomputable instance (n : ℕ) : Fintype (Part n) := Fintype.ofFinite _
def Part.sizes {n : ℕ} : Part n → List ℕ
  | .nil => []
  | .cons s p => s.val.card :: p.sizes
/-- Every arbitrary prescription of labels is recovered by repeatedly
taking the first block. The complement always has the canonical increasing
labelling inherited from the initial segment. -/
noncomputable def remaining {n : ℕ} (s : Finset (Fin n)) : Fin (n-s.card) ≃o {v : Fin n // v∉s} :=
  (Fintype.orderIsoFinOfCardEq _ (by classical simp [Fintype.card_subtype_compl])).symm.symm
noncomputable def Part.blocks {n : ℕ} : Part n → List (Finset (Fin n))
  | .nil => []
  | .cons s p => s.val :: p.blocks.map (fun t => t.map ((remaining s.val).toEmbedding.trans (Function.Embedding.subtype _)))
theorem Part.block_sizes {n : ℕ} (p : Part n) : p.blocks.map Finset.card=p.sizes := by
  induction p with
  | nil => rfl
  | cons s p ih => simp [Part.blocks,Part.sizes,List.map_map,Function.comp_def,ih]
noncomputable def num (D : Machine ℕ) (s : D.S) (n : ℕ) : ℕ := by
  classical exact ((Finset.univ : Finset (Part n)).filter fun p => D.accept (D.run s p.sizes)).card
open scoped Classical in
theorem num_zero (D : Machine ℕ) (s : D.S) : num D s 0 = (if D.accept s then 1 else 0) := by
  classical
  have uni : (Finset.univ : Finset (Part 0))={.nil} := by ext p;cases p;simp
  unfold num;rw [uni,Finset.filter_singleton];split <;> simp_all [Machine.run,Part.sizes]
theorem head_fiber (n k : ℕ) (pos : 0<k) :
    Nat.card {s : Head n // s.val.card=k} = n.choose k := by
  classical
  let e : {s : Head n // s.val.card=k} ≃ {s : Finset (Fin n) // s.card=k} := {
    toFun := fun s => ⟨s.val.val,s.property⟩
    invFun := fun s => ⟨⟨s.val,Finset.card_pos.mp (by rw [s.property];exact pos)⟩,s.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using Fintype.card_finset_len (α:=Fin n) k
theorem num_succ (D : Machine ℕ) (s : D.S) (n : ℕ) :
    num D s (n+1)=∑ j∈Finset.range (n+2),if j=0 then 0 else (n+1).choose j*num D (D.next s j) (n+1-j) := by
  classical
  let OK (N : ℕ) (q : D.S) := {p : Part N // D.accept (D.run q p.sizes)}
  have card (N : ℕ) (q : D.S) : Fintype.card (OK N q)=num D q N := by simp [OK,num,Fintype.card_subtype]
  let e : OK (n+1) s ≃ Σ h : Head (n+1),OK (n+1-h.val.card) (D.next s h.val.card) := {
    toFun := fun ⟨p,good⟩ => match p with | .cons h r => ⟨h,⟨r,good⟩⟩
    invFun := fun ⟨h,p⟩ => ⟨.cons h p.val,p.property⟩
    left_inv := by rintro ⟨p,hp⟩;cases p;rfl
    right_inv := by rintro ⟨h,p⟩;rfl }
  rw [←card,Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [card]
  let f (j : ℕ) := num D (D.next s j) (n+1-j)
  have maps : ((Finset.univ : Finset (Head (n+1))) : Set (Head (n+1))).MapsTo (fun h => h.val.card) (Finset.range (n+2)) := by
    intro h _;apply Finset.mem_range.mpr;change h.val.card<n+2;have := h.val.card_le_univ;simp at this;omega
  change (∑ h : Head (n+1),f h.val.card)=_
  rw [←Finset.sum_fiberwise_of_maps_to (g:=fun h : Head (n+1) => h.val.card) (fun _ h => maps h) (fun h => f h.val.card)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases zero : j=0
  · subst j
    have emp : (Finset.univ.filter (fun h : Head (n+1) => h.val.card=0))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr;intro h mem
      exact (Nat.ne_of_gt (Finset.card_pos.mpr h.property)) (Finset.mem_filter.mp mem).2
    simp [emp]
    rintro _ non rfl;exact (Finset.not_nonempty_empty non).elim
  · rw [if_neg zero]
    have count := head_fiber (n+1) j (by omega)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at count
    calc
      _ = ∑ _h∈Finset.univ.filter (fun h : Head (n+1) => h.val.card=j),f j := Finset.sum_congr rfl (fun h hh => congrArg f (Finset.mem_filter.mp hh).2)
      _ = _ := by simp [count,f]
noncomputable def rho := Real.log 2
theorem rho_pos : 0<rho := Real.log_pos (by norm_num)
theorem rho_lt_one : rho<1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr Real.exp_one_gt_two
noncomputable def coeff (n : ℕ) : ℝ := rho^n / n.factorial
noncomputable def weight (n : ℕ) : ℝ := if n=0 then 0 else coeff n
theorem coeff_pos (n : ℕ) : 0<coeff n := div_pos (pow_pos rho_pos _) (by positivity)
theorem mass_weight : HasSum weight 1 := by
  have h : HasSum coeff (2:ℝ) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp rho
  convert! hasSum_ite_sub_hasSum h 0 using 1 <;> norm_num [weight,coeff]
theorem weight_le (n : ℕ) : weight n≤rho^n := by
  unfold weight coeff
  split
  · exact pow_nonneg rho_pos.le _
  · exact div_le_self (pow_nonneg rho_pos.le _) (by exact_mod_cast Nat.factorial_pos n)
theorem tails_summable : Summable (fun n => 1-∑ j∈Finset.range (n+1),weight j) := by
  let t (n : ℕ) := 1-∑ j∈Finset.range (n+1),weight j
  have ge := summable_geometric_of_lt_one rho_pos.le rho_lt_one
  have zero (n : ℕ) : 0≤weight n := by cases n <;> simp [weight,coeff_pos,le_of_lt]
  have calcTail (n : ℕ) : t n=∑' j,weight (j+(n+1)) := by
    have m := mass_weight.summable.sum_add_tsum_nat_add (n+1)
    rw [mass_weight.tsum_eq] at m
    dsimp [t];linarith
  apply (ge.mul_right (rho/(1-rho))).of_norm_bounded
  intro n
  rw [show (1-∑ j∈Finset.range (n+1),weight j)=t n from rfl,calcTail,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun j => zero _)]
  calc
    _ ≤ ∑' j : ℕ,rho^(j+(n+1)) :=
      ((summable_nat_add_iff (n+1)).mpr mass_weight.summable).tsum_le_tsum (fun i => weight_le _) ((summable_nat_add_iff _).mpr ge)
    _ = _ := by simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one rho_pos.le rho_lt_one,pow_one];ring
noncomputable def scaled (D : Machine ℕ) (s : D.S) (n : ℕ) : ℝ := coeff n * num D s n
theorem coeff_split (n j : ℕ) (le : j≤n) :
    coeff n*(n.choose j : ℝ)=coeff j*coeff (n-j) := by
  have C : ((n.choose j : ℕ):ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ)=n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have combine : rho^j*rho^(n-j)=rho^n := by rw [←pow_add,Nat.add_sub_of_le le]
  unfold coeff
  field_simp
  linear_combination (rho^n)*C - (n.factorial:ℝ)*combine
theorem scaled_law (D : Machine ℕ) (s : D.S) (n : ℕ) (pos : 0<n) :
    scaled D s n=∑ j∈Finset.range (n+1),weight j*scaled D (D.next s j) (n-j) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold scaled
    rw [num_succ,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j mem
    by_cases eq : j=0
    · simp [eq,weight]
    · rw [if_neg eq,Nat.cast_mul,←mul_assoc,coeff_split _ j (by simp only [Finset.mem_range] at mem;omega)]
      simp [weight,eq,mul_assoc]
theorem scaled_bounded (D : Machine ℕ) (s : D.S) (n : ℕ) : scaled D s n∈Set.Icc 0 1 := by
  classical
  induction n using Nat.strong_induction_on generalizing s with | h n ih =>
    cases n with
    | zero => simp [scaled,num_zero,coeff];split <;> norm_num
    | succ n =>
      rw [scaled_law D s (n+1) (by omega)]
      have nn (j) : 0≤weight j := by unfold weight;split;exact le_rfl;exact (coeff_pos _).le
      constructor
      · apply Finset.sum_nonneg;intro j _
        apply mul_nonneg (nn _);exact mul_nonneg (coeff_pos _).le (Nat.cast_nonneg _)
      · calc
          _ ≤ ∑ j∈Finset.range (n+1+1),weight j := by
            apply Finset.sum_le_sum; intro j hj
            by_cases eq : j=0
            · simp [eq,weight]
            · exact mul_le_of_le_one_right (nn _) (ih _ (by omega) _).2
          _ ≤ _ := mass_weight.tsum_eq ▸ mass_weight.summable.sum_le_tsum _ (fun j _ => nn _)
noncomputable def recurrence (D : Machine ℕ) (k : ℕ) (clipped : ∀ s j,k≤j → D.next s j=D.next s k) : Recurrence D.S where
  w := weight
  w0 := by simp [weight]
  pos j hj := by simpa [weight,Nat.ne_of_gt hj] using coeff_pos j
  total := mass_weight
  step := D.next
  cut := k
  clipped := clipped
  val := scaled D
  bounded := scaled_bounded D
  law := scaled_law D
theorem scaled_converges (D : Machine ℕ) (k : ℕ) (clipped : ∀ s j,k≤j → D.next s j=D.next s k) (s : D.S) :
    ∃ x,Tendsto (scaled D s) atTop (𝓝 x) := by
  letI : Nonempty D.S := ⟨s⟩
  exact (recurrence D k clipped).conv tails_summable s
def allParts : Machine ℕ := ⟨Unit,inferInstance,(),fun _ _ => (),fun _ => True⟩
theorem num_all (n : ℕ) : num allParts () n=Fintype.card (Part n) := by
  classical
  unfold num
  have e : (Finset.univ.filter (fun v : Part n => allParts.accept (allParts.run () v.sizes)))=Finset.univ := by ext v;exact ⟨fun _ => Finset.mem_univ _,fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩⟩
  rw [e,Finset.card_univ]
instance nonemptyPart (n : ℕ) : Nonempty (Part n) := by
  cases n with
  | zero => exact ⟨.nil⟩
  | succ n =>
    let h : Head (n+1) := ⟨Finset.univ,Finset.univ_nonempty⟩
    exact ⟨.cons h (by simpa [h] using Part.nil)⟩
theorem normalizer_pos (n : ℕ) : 0<scaled allParts () n := by
  unfold scaled;rw [num_all]
  exact mul_pos (coeff_pos _) (by exact_mod_cast Fintype.card_pos)
theorem normalizer_lower : ∃ c>0,∀ n,c≤scaled allParts () n := by
  classical
  let R := recurrence allParts 0 (fun _ _ _ => rfl)
  have summ : Summable R.tail := tails_summable
  obtain ⟨k,hk⟩ := (summ.hasSum.tendsto_sum_nat.eventually_const_lt (show (∑' j,R.tail j)-1/2<∑' j,R.tail j by linarith)).exists
  let range := Finset.range (k+1)
  obtain ⟨j,jmem,jmin⟩ := range.exists_min_image (scaled allParts ()) ⟨0,by simp [range]⟩
  let c := scaled allParts () j
  have cp : 0<c := normalizer_pos j
  have loss (n : ℕ) : ∑ i∈Finset.Ico k (n+1),R.tail i<1/2 := by
    by_cases le : k≤n+1
    · have spl := Finset.sum_range_add_sum_Ico R.tail le
      have bound := summ.sum_le_tsum (Finset.range (n+1)) (fun i _ => R.tail_nn _)
      linarith
    · simp [Finset.Ico_eq_empty_of_le (by omega : n+1≤k)]
  have cert (n) : c*(1-∑ i∈Finset.Ico k (n+1),R.tail i)≤R.val () n := by
    induction n using Nat.strong_induction_on with | h n ih =>
      by_cases early : n≤k
      · apply le_trans _ (jmin _ (by simpa [range] using early))
        apply mul_le_of_le_one_right cp.le
        have h := Finset.sum_nonneg (s:=Finset.Ico k (n+1)) (fun j _ => R.tail_nn j)
        linarith
      let L := ∑ i∈Finset.Ico k n,R.tail i
      have Lnn : 0≤L := Finset.sum_nonneg (fun j _ => R.tail_nn j)
      have prev (t) (tn : t<n) : c*(1-L)≤R.val () t := by
        have plus := Finset.sum_le_sum_of_subset_of_nonneg (f:=R.tail) (Finset.Ico_subset_Ico_right (a:=k) (show t+1≤n by omega)) (fun j _ _ => R.tail_nn _)
        exact (mul_le_mul_of_nonneg_left (sub_le_sub_left plus _) cp.le).trans (ih t tn)
      have all (i) (_ : i∈Finset.range (n+1)) : R.w i*(c*(1-L))≤R.w i*R.val (R.step () i) (n-i) := by
        cases i with
        | zero => simp [R.w0]
        | succ i => exact mul_le_mul_of_nonneg_left (prev _ (by omega)) (R.weight_nn _)
      have bound := Finset.sum_le_sum all
      rw [←R.law () n (by omega),←Finset.sum_mul] at bound
      have sw : ∑ i∈Finset.range (n+1),R.w i=1-R.tail n := by simp [Recurrence.tail]
      rw [sw] at bound
      rw [Finset.sum_Ico_succ_top (by omega : k≤n)]
      change c*(1-(L+R.tail n))≤_
      nlinarith [mul_nonneg (mul_nonneg cp.le Lnn) (R.tail_nn n)]
  refine ⟨c/2,by positivity,fun n => ?_⟩
  apply le_trans _ (cert n)
  nlinarith [mul_lt_mul_of_pos_left (loss n) cp]
theorem probability_converges (D : Machine ℕ) (k : ℕ) (clip : ∀ s j,k≤j → D.next s j=D.next s k) :
    ∃ c : ℝ,Tendsto (fun n => (num D D.start n:ℝ)/Fintype.card (Part n)) atTop (𝓝 c) := by
  obtain ⟨x,xlim⟩ := scaled_converges D k clip D.start
  obtain ⟨z,zlim⟩ := scaled_converges allParts 0 (fun _ _ _ => rfl) ()
  obtain ⟨b,bpos,lower⟩ := normalizer_lower
  have zpos := bpos.trans_le (ge_of_tendsto' zlim lower)
  refine ⟨x/z,(xlim.div zlim zpos.ne').congr (fun n => ?_)⟩
  change (coeff n*num D D.start n)/(coeff n*num allParts () n)=_
  rw [num_all]
  exact mul_div_mul_left _ _ (coeff_pos n).ne'
noncomputable def tally {V C : Type} (colour : V→C) (S : Finset V) : Counts C := by
  classical exact fun c => (S.filter (fun v => colour v=c)).card
noncomputable def mark {V C : Type} (colour : V→C) (A : Set V) : V→Colour C := by
  classical exact fun v => (colour v,decide (v∈A))
theorem tally_same {V C : Type} {f g : V→C} (S : Finset V) (same : ∀ v∈S,f v=g v) :
    tally f S=tally g S := by
  classical
  funext c;unfold tally
  congr 1;apply Finset.filter_congr;intro v mem;rw [same v mem]
theorem tally_as {V C : Type} (f : V→C) (S : Finset V) (c : C) [DecidablePred (fun v => f v=c)] :
    tally f S c=(S.filter (fun v => f v=c)).card := by
  unfold tally;congr 1;ext v;simp
theorem tally_split {V C : Type} (f : V→C) (A : Set V) (S : Finset V) :
    forget (tally (mark f A) S)=tally f S := by
  classical
  funext c
  let T := S.filter (fun v => f v=c)
  have eq (b : Bool) : S.filter (fun v => mark f A v=(c,b))=T.filter (fun v => decide (v∈A)=b) := by
    ext v;simp [T,mark,and_assoc]
  change tally (mark f A) S (c,false)+tally (mark f A) S (c,true)=tally f S c
  rw [tally_as,tally_as,tally_as,eq,eq]
  have h := Finset.card_filter_add_card_filter_not (s:=T) (fun x => x∈A)
  simpa only [decide_eq_false_iff_not,decide_eq_true_eq,Nat.add_comm,T] using h
theorem realize_block {V C : Type} (f : V→C) (S : Finset V) (e : Counts (Colour C)) (sum : forget e=tally f S) :
    ∃ A : Set V,tally (mark f A) S=e := by
  classical
  let T (c : C) := S.filter (fun v => f v=c)
  have add (c : C) : e (c,false)+e (c,true)=(T c).card := congrFun sum c
  have pieces (c : C) : ∃ U⊆T c,U.card=e (c,true) := Finset.exists_subset_card_eq (by have := add c;omega)
  choose U sub card using pieces
  let A : Set V := {v | v∈U (f v)}
  have trueCount (c : C) : tally (mark f A) S (c,true)=e (c,true) := by
    have eq : S.filter (fun v => mark f A v=(c,true))=U c := by
      ext v
      constructor
      · intro mem
        obtain ⟨_,col,yes⟩ : v∈S ∧ f v=c ∧ v∈A := by simpa [mark] using mem
        change v∈U (f v) at yes;simpa [col] using yes
      · intro mem
        obtain ⟨hs,col⟩ := Finset.mem_filter.mp (sub c mem)
        have yes : v∈A := by change v∈U (f v);rwa [col]
        simp [mark,hs,col,yes]
    exact (tally_as ..).trans ((congrArg Finset.card eq).trans (card c))
  refine ⟨A,?_⟩
  funext z;rcases z with ⟨c,b⟩;cases b
  · have h := congrFun (tally_split f A S) c
    change tally (mark f A) S (c,false)+tally (mark f A) S (c,true)=(T c).card at h
    rw [trueCount] at h;have := add c;omega
  · exact trueCount c
theorem realize_list {V C : Type} (f : V→C) (blocks : List (Finset V)) (dis : blocks.Pairwise Disjoint)
    (u : List (Counts (Colour C))) (sum : u.map forget=blocks.map (tally f)) :
    ∃ A : Set V,blocks.map (tally (mark f A))=u := by
  classical
  induction blocks generalizing u with
  | nil => cases u <;> simp_all
  | cons S rest ih =>
    rcases u with _|⟨e,u⟩
    · simp at sum
    simp only [List.map_cons,List.cons.injEq] at sum
    obtain ⟨A,ha⟩ := realize_block f S e sum.1
    obtain ⟨B,hb⟩ := ih (List.pairwise_cons.mp dis).2 u sum.2
    let D : Set V := {v | if v∈S then v∈A else v∈B}
    refine ⟨D,?_⟩
    simp only [List.map_cons,List.cons.injEq]
    constructor
    · exact (tally_same S (fun v hv => by simp [mark,D,hv])).trans ha
    · apply Eq.trans _ hb
      apply List.map_congr_left
      intro T ht
      apply tally_same
      intro v hv
      have no : v∉S := fun yes => Finset.disjoint_left.mp ((List.pairwise_cons.mp dis).1 T ht) yes hv
      simp [mark,D,no]
/-- Quantifiers range over all actual subsets of the labelled domain. -/
def satisfies {V C : Type} (φ : Formula C) (blocks : List (Finset V)) (f : V→C) : Prop :=
  match φ with
  | .block P => ∃ S∈blocks,P (clip 2 (tally f S))
  | .before P Q => prior (P ∘ clip 2 ∘ tally f) (Q ∘ clip 2 ∘ tally f) blocks
  | .neg ψ => ¬satisfies ψ blocks f
  | .conj ψ χ => satisfies ψ blocks f ∧ satisfies χ blocks f
  | .subsetExists ψ => ∃ A : Set V,satisfies ψ blocks (mark f A)
theorem holds_tally {V C : Type} (φ : Formula C) (blocks : List (Finset V)) (dis : blocks.Pairwise Disjoint) (f : V→C) :
    holds φ (blocks.map (tally f)) ↔ satisfies φ blocks f := by
  induction φ with
  | block P => simp [holds,satisfies]
  | before P Q => exact prior_map _ _ _ _
  | conj ψ χ a b => exact and_congr (a f) (b f)
  | neg ψ a => exact not_congr (a f)
  | subsetExists ψ ih =>
    constructor
    · rintro ⟨u,eq,h⟩
      obtain ⟨A,rfl⟩ := realize_list f blocks dis u eq
      exact ⟨A,(ih _).mp h⟩
    · rintro ⟨A,h⟩
      exact ⟨_,by simp [List.map_map,Function.comp_def,tally_split],(ih _).mpr h⟩
theorem Part.disjoint {n : ℕ} (p : Part n) : p.blocks.Pairwise Disjoint := by
  classical
  induction p with
  | nil => simp [Part.blocks]
  | cons S p ih =>
    rw [Part.blocks,List.pairwise_cons]
    constructor
    · rintro _ mem
      obtain ⟨T,_,rfl⟩ := List.mem_map.mp mem
      apply Finset.disjoint_left.mpr
      intro v hv ht
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ht
      exact ((remaining S.val) x).property hv
    · rw [List.pairwise_map]
      exact ih.imp (fun h => (Finset.disjoint_map _).mpr h)
theorem Part.covers {n : ℕ} (p : Part n) (x : Fin n) : ∃ S∈p.blocks,x∈S := by
  classical
  induction p with
  | nil => exact Fin.elim0 x
  | cons S p ih =>
    by_cases mem : x∈S.val
    · exact ⟨S.val,List.mem_cons_self,mem⟩
    let z := (remaining S.val).symm ⟨x,mem⟩
    obtain ⟨U,hu,zu⟩ := ih z
    let emb := (remaining S.val).toEmbedding.trans (Function.Embedding.subtype _)
    exact ⟨U.map emb,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨U,hu,rfl⟩),Finset.mem_map.mpr ⟨z,zu,congrArg Subtype.val ((remaining S.val).apply_symm_apply ⟨x,mem⟩)⟩⟩
def hasColour {C : Type} (P : C→Prop) (cap : Caps C 2) := ∃ c,P c ∧ 0<(cap c).val
theorem has_at {C V : Type} (P : C→Prop) (f : V→C) (S : Finset V) :
    hasColour P (clip 2 (tally f S)) ↔ ∃ x∈S,P (f x) := by
  classical
  have present (c : C) : (0<(clip 2 (tally f S) c).val) ↔ ∃ x∈S, f x=c := by
    change 0<min 2 (tally f S c) ↔ _
    rw [lt_min_iff,tally_as,Finset.card_pos];simp [Finset.Nonempty]
  constructor
  · rintro ⟨c,h,p⟩;obtain ⟨x,m,rfl⟩ := (present c).mp p;exact ⟨x,m,h⟩
  · rintro ⟨x,m,h⟩;exact ⟨_,h,(present _).mpr ⟨x,m,rfl⟩⟩
def test {C : Type} (P : C→Prop) : Formula C := .block (hasColour P)
theorem test_iff {C V : Type} (P : C→Prop) (b : List (Finset V)) (cover : ∀ x,∃ S∈b,x∈S) (f : V→C) :
    satisfies (test P) b f ↔ ∃ x,P (f x) := by
  change (∃ S∈b,hasColour P (clip 2 (tally f S))) ↔ _
  simp_rw [has_at]
  constructor
  · rintro ⟨_,_,x,_,h⟩;exact ⟨x,h⟩
  · rintro ⟨x,h⟩;obtain ⟨S,hS,hx⟩ := cover x;exact ⟨S,hS,x,hx,h⟩
def one {C : Type} (P : C→Prop) : Formula C := .conj (test P) (.neg (.subsetExists
  (.conj (test (fun a => P a.1 ∧ a.2=true)) (test (fun a => P a.1 ∧ a.2=false)))))
theorem one_iff {C V : Type} (P : C→Prop) (b : List (Finset V)) (cover : ∀ x,∃ S∈b,x∈S) (f : V→C) :
    satisfies (one P) b f ↔ ∃ x,∀ y,P (f y) ↔ y=x := by
  classical
  change (satisfies (test P) b f ∧ ¬∃ A : Set V,satisfies (test _) b (mark f A) ∧ satisfies (test _) b (mark f A)) ↔ _
  simp_rw [test_iff _ b cover]
  simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨x,hx⟩,no⟩
    refine ⟨x,fun y => ⟨fun hy => ?_,fun h => h ▸ hx⟩⟩
    by_contra ne
    exact no ⟨{x},⟨x,hx,by simp⟩,⟨y,hy,by simpa using ne⟩⟩
  · rintro ⟨x,h⟩
    refine ⟨⟨x,(h x).mpr rfl⟩,?_⟩
    rintro ⟨A,⟨u,hu,ua⟩,v,hv,va⟩
    exact va (((h v).mp hv).symm ▸ ((h u).mp hu ▸ ua))
/-- Standard two-sorted monadic second-order syntax, with element equality,
membership, block equivalence, and strict precedence of blocks. -/
inductive Sentence : ℕ→ℕ→Type where
  | equal {p q} : Fin p→Fin p→Sentence p q
  | sameBlock {p q} : Fin p→Fin p→Sentence p q
  | precedes {p q} : Fin p→Fin p→Sentence p q
  | member {p q} : Fin p→Fin q→Sentence p q
  | conj {p q} : Sentence p q→Sentence p q→Sentence p q
  | neg {p q} : Sentence p q→Sentence p q
  | element {p q} : Sentence (p+1) q→Sentence p q
  | set {p q} : Sentence p (q+1)→Sentence p q
def models {V : Type} {p q : ℕ} (φ : Sentence p q) (b : List (Finset V)) (x : Fin p→V) (Y : Fin q→Set V) : Prop :=
  match φ with
  | .equal i j => x i=x j
  | .sameBlock i j => ∃ S∈b,x i∈S ∧ x j∈S
  | .precedes i j => prior (fun S => x i∈S) (fun S => x j∈S) b
  | .member i j => x i∈Y j
  | .conj ψ χ => models ψ b x Y ∧ models χ b x Y
  | .neg ψ => ¬models ψ b x Y
  | .element ψ => ∃ v,models ψ b (Fin.cases v x) Y
  | .set ψ => ∃ A,models ψ b x (Fin.cases A Y)
def translate {C : Type} {p q : ℕ} (φ : Sentence p q) (points : Fin p→C→Prop) (sets : Fin q→C→Prop) : Formula C :=
  match φ with
  | .equal i j => test (fun c => points i c ∧ points j c)
  | .sameBlock i j => .block (fun z => hasColour (points i) z ∧ hasColour (points j) z)
  | .precedes i j => .before (hasColour (points i)) (hasColour (points j))
  | .member i j => test (fun c => points i c ∧ sets j c)
  | .conj ψ χ => .conj (translate ψ points sets) (translate χ points sets)
  | .neg ψ => .neg (translate ψ points sets)
  | .element ψ => .subsetExists (.conj (one (fun c => c.2=true)) (translate ψ
      (Fin.cases (fun c => c.2=true) (fun i c => points i c.1)) (fun i c => sets i c.1)))
  | .set ψ => .subsetExists (translate ψ (fun i c => points i c.1)
      (Fin.cases (fun c => c.2=true) (fun i c => sets i c.1)))
theorem translation {C V : Type} {p q : ℕ} (φ : Sentence p q) (b : List (Finset V))
    (cover : ∀ v,∃ S∈b,v∈S) (points : Fin p→C→Prop) (sets : Fin q→C→Prop) (f : V→C)
    (x : Fin p→V) (Y : Fin q→Set V) (pt : ∀ i v,points i (f v) ↔ v=x i)
    (st : ∀ j v,sets j (f v) ↔ v∈Y j) :
    satisfies (translate φ points sets) b f ↔ models φ b x Y := by
  classical
  induction φ generalizing C with
  | equal i j => simpa [translate,models,test_iff _ b cover,pt]
  | member i j => simpa [translate,models,test_iff _ b cover,pt,st]
  | sameBlock i j =>
    change (∃ S∈b,hasColour (points i) (clip 2 (tally f S)) ∧ hasColour (points j) (clip 2 (tally f S))) ↔ _
    simp [has_at,pt,models]
  | precedes i j =>
    unfold translate satisfies models
    have eq (i) : hasColour (points i) ∘ clip 2 ∘ tally f = fun S => x i∈S := by
      funext S;apply propext;simp [Function.comp_def,has_at,pt]
    rw [eq,eq]
  | conj ψ χ left right => exact and_congr (left points sets f x Y pt st) (right points sets f x Y pt st)
  | neg ψ ih => exact not_congr (ih points sets f x Y pt st)
  | element ψ ih =>
    unfold translate satisfies models
    constructor
    · rintro ⟨A,h,body⟩
      obtain ⟨v,unique⟩ := (one_iff _ b cover _).mp h
      exact ⟨v,(ih _ _ (mark f A) (Fin.cases v x) Y (fun i => Fin.cases (fun u => unique u) (fun j u => pt j u) i) (fun j u => st j u)).mp body⟩
    · rintro ⟨v,body⟩
      let A : Set V := {v}
      have val (u : V) : (mark f A u).2=true ↔ u=v := by simp [mark,A]
      exact ⟨A,(one_iff _ b cover _).mpr ⟨v,val⟩,(ih _ _ (mark f A) (Fin.cases v x) Y (fun i => Fin.cases val (fun j u => pt j u) i) (fun j u => st j u)).mpr body⟩
  | set ψ ih =>
    unfold translate satisfies models
    apply exists_congr;intro A
    exact ih (fun i c => points i c.1) (Fin.cases (fun c => c.2=true) (fun i c => sets i c.1)) (mark f A) x (Fin.cases A Y) (fun i u => pt i u) (fun i => Fin.cases (fun u => by simp [mark]) (fun j u => st j u) i)
/-- Satisfaction in the ordered partition of the original finite label set. -/
def truth (φ : Sentence 0 0) {n : ℕ} (v : Part n) : Prop :=
  models φ v.blocks Fin.elim0 Fin.elim0
/-- Uniform probability over all ordered partitions of the labelled set Fin n. -/
noncomputable def probability (φ : Sentence 0 0) (n : ℕ) : ℝ :=
  (Nat.card {p : Part n // truth φ p}:ℝ)/Nat.card (Part n)
/-- An arbitrary monadic second-order sentence on labelled compositions
has a limiting probability. Element and set quantifiers range over points
and subsets of the labelled universe in the two-relation signature. -/
theorem labelled_limit (φ : Sentence 0 0) :
    ∃ c∈Set.Icc (0:ℝ) 1,Tendsto (probability φ) atTop (𝓝 c) := by
  classical
  let ψ : Formula Unit := translate φ Fin.elim0 Fin.elim0
  obtain ⟨k,D,recog⟩ := automaton ψ
  let letter (n : ℕ) : Caps Unit k := clip k (fun _ => n)
  let A := D.pull letter
  have clipped (s : A.S) (j : ℕ) (h : k≤j) : A.next s j=A.next s k := by
    have eq : letter j=letter k := by funext c;apply Fin.ext; simp [letter,clip,Nat.min_eq_left h]
    exact congrArg (D.next s) eq
  have fit {n : ℕ} (p : Part n) : truth φ p ↔ A.accept (A.run A.start p.sizes) := by
    let f : Fin n→Unit := fun _ => ()
    have t := translation φ p.blocks p.covers (C:=Unit) Fin.elim0 Fin.elim0 f Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have stat := holds_tally ψ p.blocks p.disjoint f
    have w := recog (p.blocks.map (tally f))
    have letters : (p.blocks.map (tally f)).map (clip k)=p.sizes.map letter := by
      rw [←p.block_sizes,List.map_map,List.map_map]
      apply List.map_congr_left
      intro S _
      funext z; apply Fin.ext
      change min k (tally f S z)=min k S.card
      rw [tally_as]
      have eq : S.filter (fun u => f u=z)=S := by ext u;simp [f]
      rw [eq]
    change models φ p.blocks Fin.elim0 Fin.elim0 ↔ D.accept (A.run D.start p.sizes)
    rw [show A.run D.start p.sizes=D.run D.start (p.sizes.map letter) from Machine.pull_run ..,←letters]
    exact t.symm.trans (stat.symm.trans w)
  have equal (n : ℕ) : probability φ n=(num A A.start n:ℝ)/Fintype.card (Part n) := by
    unfold probability num
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 2
    apply congrArg Finset.card;apply Finset.filter_congr;exact fun v _ => fit v
  obtain ⟨c,lim⟩ := probability_converges A k clipped
  have result : Tendsto (probability φ) atTop (𝓝 c) := lim.congr (fun n => (equal n).symm)
  refine ⟨c,?_,result⟩
  apply isClosed_Icc.mem_of_tendsto result
  apply Eventually.of_forall;intro n
  unfold probability
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  constructor
  · positivity
  · apply (div_le_one (by exact_mod_cast Fintype.card_pos (α:=Part n))).mpr
    exact_mod_cast Finset.card_le_univ _
end LabelledCompositions
