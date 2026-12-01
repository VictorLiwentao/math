module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
namespace LineMagnitude
open scoped List

/-- The contribution of a gap of length s, equivalently tanh (s/2). -/
def gap (s : ℝ) := (1 - Real.exp (-s)) / (1 + Real.exp (-s))

theorem gap_pos {s : ℝ} (h : 0 < s) : 0 < gap s := by
  apply div_pos _ (by positivity)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem gap_lt_one (s : ℝ) : gap s < 1 := by
  apply (div_lt_iff₀ (by positivity : 0 < 1+Real.exp (-s))).2
  linarith [Real.exp_pos (-s)]

theorem gap_mono : Monotone gap := by
  intro a b hab
  unfold gap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [Real.exp_le_exp.mpr (neg_le_neg hab)]

theorem gap_split (a b : ℝ) : gap a + gap b - gap (a+b) = gap a * gap b * gap (a+b) := by
  simp only [gap,neg_add,Real.exp_add]
  field_simp
  ring

def gaps : List ℝ → ℝ
  | [] | [_] => 0
  | a :: b :: xs => gap (b-a) + gaps (b :: xs)

/-- Magnitude by the ordered gap formula; the weighting theorem identifies it
with the total weight for the exponential similarity matrix. -/
def magnitude (s : Finset ℝ) := if s = ∅ then 0 else 1 + gaps s.sort

def Separated (T : Set ℝ) (δ : ℝ) := ∀ x∈T, ∀ y∈T, x≠y → δ ≤ |x-y|

theorem magnitude_list {l : List ℝ} (hl : l.Pairwise (· < ·)) (hn : l ≠ []) :
    magnitude l.toFinset = 1+gaps l := by
  have nod := hl.imp (fun h => ne_of_lt h)
  rw [magnitude, if_neg (by simpa using hn), (List.toFinset_sort _ nod).mpr (hl.imp le_of_lt)]

theorem gap_bounds {δ t : ℝ} (d : 0 < δ) (h : δ ≤ t) :
    (gap δ)^3 ≤ gap t ∧ gap t ≤ 1 := by
  have p := gap_pos d
  have q := gap_lt_one δ
  have m := gap_mono h
  constructor
  · have hq : gap δ * gap δ ≤ 1 := mul_le_one₀ q.le p.le q.le
    have H := mul_le_mul_of_nonneg_right hq p.le
    rw [one_mul] at H
    simpa [pow_succ] using H.trans m
  · exact (gap_lt_one t).le

theorem inner_bounds {δ a b : ℝ} (d : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    gap δ ^ 3 ≤ gap a + gap b - gap (a+b) ∧ gap a + gap b - gap (a+b) ≤ 1 := by
  rw [gap_split, pow_succ, pow_two]
  have p := (gap_pos d).le
  have A := gap_mono ha
  have B := gap_mono hb
  have C := gap_mono (show δ ≤ a+b by linarith)
  constructor
  · have hA := p.trans A
    have hB := p.trans B
    gcongr <;> positivity
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_one₀ (gap_lt_one _).le (p.trans B) (gap_lt_one _).le) (p.trans C)).trans
        (by simpa using (gap_lt_one (a+b)).le)

theorem gap_insert_list {δ : ℝ} (d : 0 < δ) (p q : List ℝ) (x : ℝ)
    (hs : (p ++ x :: q).Pairwise (fun a b => δ ≤ b-a)) (hne : p ++ q ≠ []) :
    gap δ ^ 3 ≤ gaps (p ++ x :: q) - gaps (p ++ q) ∧
      gaps (p ++ x :: q) - gaps (p ++ q) ≤ 1 := by
  induction p with
  | nil =>
    cases q with
    | nil => simp at hne
    | cons b q =>
      have hb := (List.pairwise_cons.mp hs).1 b (by simp)
      simpa [gaps] using gap_bounds d hb
  | cons a p ih =>
    cases p with
    | nil =>
      have ha := (List.pairwise_cons.mp hs).1 x (by simp)
      cases q with
      | nil => simpa [gaps] using gap_bounds d ha
      | cons b q =>
        have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b (by simp)
        have h := inner_bounds d ha hb
        dsimp [gaps] at *
        rw [show x-a+(b-x)=b-a by ring] at h
        constructor <;> linarith [h.1,h.2]
    | cons b t =>
      have h := ih (List.pairwise_cons.mp hs).2 (by simp)
      simpa [gaps, add_sub_add_left_eq_sub] using h

theorem insertion {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    {s : Finset ℝ} (ss : ↑s ⊆ T) (sn : s.Nonempty) {x : ℝ} (xt : x∈T) (xs : x∉s) :
    gap δ ^ 3 ≤ magnitude (insert x s) - magnitude s ∧ magnitude (insert x s) - magnitude s ≤ 1 := by
  let l := (insert x s).sort
  have lx : x∈l := by simp [l]
  obtain ⟨p,q,h⟩ := List.append_of_mem lx
  have prod : (p++x::q).toFinset = insert x s := by rw [←h]; simp [l]
  have sorted : (p++x::q).Pairwise (· < ·) := by rw [←h]; exact (insert x s).sortedLT_sort.pairwise
  have sub : p++q <+ p++x::q := (List.Sublist.cons x (List.Sublist.refl q)).append_left p
  have old : (p++q).toFinset = s := by
    ext z
    have neq : x ∉ p++q := by
      have nod := sorted.imp (fun h => ne_of_lt h)
      intro hm
      rcases List.mem_append.mp hm with hp|hq
      · exact (List.nodup_append.mp nod).2.2 x hp x (by simp) rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp nod).2.1).1 hq
    have all : z∈p++x::q ↔ z=x ∨ z∈s := by
      rw [←List.mem_toFinset,prod]; simp
    by_cases e : z=x
    · subst z; exact iff_of_false (fun h => neq (List.mem_toFinset.mp h)) xs
    · simpa [List.mem_append, e, or_assoc] using all
  have verts : ∀ z∈p++x::q, z∈T := by
    intro z hz
    have hz' : z∈insert x s := by rw [←prod]; exact List.mem_toFinset.mpr hz
    rcases Finset.mem_insert.mp hz' with rfl|h
    · exact xt
    · exact ss h
  have sep' : (p++x::q).Pairwise (fun a b => δ ≤ b-a) := by
    apply sorted.imp_of_mem
    intro a b ha hb hab
    simpa [abs_of_nonneg (sub_nonneg.mpr hab.le)] using sep b (verts _ hb) a (verts _ ha) hab.ne'
  have ne : p++q ≠ [] := by
    intro z
    rw [z] at old
    exact sn.ne_empty old.symm
  rw [←prod,←old,magnitude_list sorted (by simp),magnitude_list (sorted.sublist sub) ne]
  simpa only [add_sub_add_left_eq_sub] using gap_insert_list d p q x sep' ne

end LineMagnitude
end

noncomputable section
namespace LineMagnitude

def kernel (x y : ℝ) := Real.exp (-|x-y|)

theorem kernel_swap (x y : ℝ) : kernel x y = kernel y x := by simp [kernel,abs_sub_comm]

@[simp] theorem kernel_self (x : ℝ) : kernel x x = 1 := by simp [kernel]

theorem kernel_chain {a b x : ℝ} (ab : a ≤ b) (bx : b ≤ x) :
    kernel a x = Real.exp (-(b-a)) * kernel b x := by
  rw [kernel,kernel,abs_of_nonpos (by linarith : a-x ≤ 0),abs_of_nonpos (by linarith : b-x ≤ 0),
    ←Real.exp_add]
  congr 1
  ring

def atoms : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [x] => [(x,1)]
  | a::b::l =>
    let q := Real.exp (-(b-a))
    (a,(1+q)⁻¹)::(b,-q*(1+q)⁻¹)::atoms (b::l)

def mass : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => p.2 + mass ps

def potential (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => kernel x p.1 * p.2 + potential x ps

theorem atoms_mem : ∀ (l : List ℝ) (z : ℝ × ℝ), z ∈ atoms l → z.1∈l
  | [], _, h => by simp [atoms] at h
  | [a], z, h => by simpa [atoms] using congrArg Prod.fst (List.mem_singleton.mp h)
  | a::b::l, z, h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    rcases List.mem_cons.mp h with rfl|h
    · simp
    exact List.mem_cons_of_mem a (atoms_mem _ _ h)

theorem mass_atoms : ∀ a (l : List ℝ), mass (atoms (a::l)) = 1+gaps (a::l)
  | a, [] => by simp [atoms,mass,gaps]
  | a, b::l => by
    simp only [atoms,mass,gaps,mass_atoms b l,gap,div_eq_mul_inv]
    ring

theorem potential_left {a b : ℝ} (ab : a ≤ b) (w : List (ℝ × ℝ)) (hs : ∀ z∈w,b ≤ z.1) :
    potential a w = Real.exp (-(b-a)) * potential b w := by
  induction w with
  | nil => simp [potential]
  | cons z w ih =>
    simp only [potential,kernel_chain ab (hs z (by simp)),ih (fun t h => hs t (by simp [h]))]
    ring

theorem unit_potential : ∀ a (l : List ℝ), (a::l).Pairwise (· < ·) →
    ∀ x∈a::l, potential x (atoms (a::l)) = 1
  | a, [], _, x, hx => by simpa [List.mem_singleton.mp hx,atoms,potential]
  | a, b::l, sorted, x, hx => by
    have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have tail := (List.pairwise_cons.mp sorted).2
    have ge (z : ℝ) (hz : z∈b::l) : b ≤ z := by
      rcases List.mem_cons.mp hz with rfl|h
      · rfl
      · exact ((List.pairwise_cons.mp tail).1 z h).le
    let q := Real.exp (-(b-a))
    have pos : 0 < 1+q := by dsimp [q]; positivity
    rcases List.mem_cons.mp hx with rfl|hx
    · have prev := potential_left ab.le (atoms (b::l)) (fun z h => ge _ (atoms_mem _ _ h))
      rw [unit_potential b l tail b (by simp)] at prev
      have edge : kernel x b = q := by simpa [q] using (kernel_chain ab.le (le_refl b))
      change kernel x x * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [kernel_self,edge,prev]
      change 1 * (1+q)⁻¹ + (q * (-q*(1+q)⁻¹) + q*1)=1
      field_simp
      ring
    · have factor : kernel x a = q * kernel x b := by
        rw [kernel_swap x a,kernel_swap x b]
        exact kernel_chain ab.le (ge x hx)
      change kernel x a * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [unit_potential _ _ tail _ hx,factor]
      ring

/-- Weights carried at a site, adding together repeated contributions. -/
def weightAt (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => (if x=p.1 then p.2 else 0) + weightAt x ps

theorem sum_atoms (s : Finset ℝ) (v : ℝ → ℝ) (l : List (ℝ × ℝ)) (hs : ∀ z∈l,z.1∈s) :
    ∑ x∈s,v x * weightAt x l = (l.map fun p => v p.1 * p.2).sum := by
  induction l with
  | nil => simp [weightAt]
  | cons p l ih =>
    simp only [weightAt,mul_add,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun z h => hs z (by simp [h]))]
    congr 1
    simp_rw [mul_ite,mul_zero]
    simp [hs p (by simp)]

theorem mass_map (l : List (ℝ × ℝ)) : (l.map Prod.snd).sum=mass l := by
  induction l <;> simp_all [mass]

theorem potential_map (x : ℝ) (l : List (ℝ × ℝ)) :
    (l.map fun p => kernel x p.1 * p.2).sum=potential x l := by
  induction l <;> simp_all [potential]

def Weighting (s : Finset ℝ) (w : ℝ → ℝ) := ∀ y∈s, ∑ x∈s, kernel y x*w x=1

theorem weighting_exists (s : Finset ℝ) (sn : s.Nonempty) :
    ∃ w, Weighting s w ∧ ∑ x∈s,w x = magnitude s := by
  let l := s.sort
  have mem (z : ℝ × ℝ) (h : z∈atoms l) : z.1 ∈ s := by simpa [l] using atoms_mem l z h
  obtain ⟨a,t,eq⟩ : ∃ a t,l=a::t := by cases h : l with
    | nil => have := congrArg List.toFinset h; simp [l] at this; exact (sn.ne_empty this).elim
    | cons a t => exact ⟨a,t,rfl⟩
  refine ⟨fun x => weightAt x (atoms l), ?_, ?_⟩
  · intro y ys
    rw [sum_atoms _ _ _ mem,potential_map,eq]
    apply unit_potential
    · rw [←eq]; exact s.sortedLT_sort.pairwise
    · rw [←eq]; simpa [l] using ys
  · have h := sum_atoms s (fun _ => 1) (atoms l) mem
    simp only [one_mul] at h
    rw [h,mass_map,eq,mass_atoms,magnitude,if_neg sn.ne_empty]
    rw [←eq]

theorem magnitude_weighting {s : Finset ℝ} (sn : s.Nonempty) {w : ℝ → ℝ} (h : Weighting s w) :
    ∑ x∈s,w x = magnitude s := by
  obtain ⟨v,hv,ht⟩ := weighting_exists s sn
  rw [←ht]
  calc
    _ = ∑ x∈s, ∑ y∈s, (kernel x y*v y)*w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_mul,hv x hx,one_mul]
    _ = ∑ y∈s, ∑ x∈s, (kernel y x*w x)*v y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [kernel_swap]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [←Finset.sum_mul,h y hy,one_mul]

end LineMagnitude
end

noncomputable section
namespace SegmentMagnitude
open Set Finset Filter Topology
open scoped Classical
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Finite magnitudes, computed as total mass of a unit weighting for the
exponential similarity matrix. -/
def totals (K : Set X) : Set ℝ := {r | ∃(ι : Type) (fi : Fintype ι) (p : ι→X) (w : ι→ℝ),
    Function.Injective p ∧ (∀i,p i∈K) ∧
    (∀i,∑j,Real.exp (-dist (p i) (p j))*w j=1) ∧ r=∑i,w i}

def mag (K : Set X) : ℝ := sSup (totals K)

theorem totals_image {f : X→Y} (iso : Isometry f) (K : Set X) : totals (f '' K)=totals K := by
  ext r;constructor
  · rintro ⟨ι,fi,p,w,inj,mem,unit,eq⟩;letI:=fi
    choose u hu e using mem
    have ui : Function.Injective u:=by intro i j h;apply inj;rw [←e i,←e j,h]
    exact ⟨ι,fi,u,w,ui,hu,fun i=>by simpa only [←e,iso.dist_eq] using unit i,eq⟩
  · rintro ⟨ι,fi,p,w,inj,mem,unit,eq⟩;letI:=fi
    exact ⟨ι,fi,fun i=>f (p i),w,iso.injective.comp inj,fun i=>⟨p i,mem i,rfl⟩,fun i=>by simpa only [iso.dist_eq] using unit i,eq⟩

theorem totals_real (K : Set ℝ) : totals K={r|∃s : Finset ℝ,↑s⊆K ∧ r=LineMagnitude.magnitude s} := by
  ext r
  constructor
  · rintro ⟨ι,fi,p,w,inj,hp,row,rfl⟩;letI:=fi
    let s : Finset ℝ:=Finset.univ.image p
    let W (x : ℝ):=if h:∃i,p i=x then w h.choose else 0
    have ew (i : ι): W (p i)=w i := by
      have h : ∃j,p j=p i:=⟨i,rfl⟩
      simp only [W,dif_pos h,inj h.choose_spec]
    have sum_image (g : ℝ→ℝ) : ∑x∈s,g x=∑i,g (p i) := Finset.sum_image (fun _ _ _ _ h=>inj h)
    refine ⟨s,?_,?_⟩
    · intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx;exact hp i
    rcases isEmpty_or_nonempty ι with he|hn
    · letI:=he;simp [s,LineMagnitude.magnitude]
    · have valid : LineMagnitude.Weighting s W := by
        intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx
        rw [sum_image]
        simpa only [LineMagnitude.kernel,Real.dist_eq,ew] using row i
      have sn : s.Nonempty := ⟨p (Classical.choice hn),mem_image_of_mem _ (mem_univ _)⟩
      have mass:=LineMagnitude.magnitude_weighting sn valid
      rwa [sum_image,show (fun i=>W (p i))=w from funext ew] at mass
  · rintro ⟨s,hsub,rfl⟩
    rcases s.eq_empty_or_nonempty with rfl|sn
    · refine ⟨Fin 0,inferInstance,Fin.elim0,fun _=>0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
      simp [LineMagnitude.magnitude]
    obtain ⟨w,hw,hm⟩:=LineMagnitude.weighting_exists s sn
    refine ⟨s,inferInstance,Subtype.val,fun i=>w i,Subtype.val_injective,fun i=>hsub i.property,?_,?_⟩
    · intro i
      calc _=∑x∈s,LineMagnitude.kernel i.val x*w x:=Finset.sum_coe_sort s (fun x=>LineMagnitude.kernel i.val x*w x)
           _=1:=hw i.val i.property
    · exact hm.symm.trans (Finset.sum_coe_sort s w).symm

theorem gap_half {x : ℝ} (hx : 0≤x) : LineMagnitude.gap x≤x/2 := by
  let F (s : ℝ):=s/2-LineMagnitude.gap s
  have deriv (s : ℝ) : HasDerivAt F (1/2-2*Real.exp (-s)/(1+Real.exp (-s))^2) s := by
    have e : HasDerivAt (fun s : ℝ=>Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have q:=((hasDerivAt_const s (1:ℝ)).sub e).div ((hasDerivAt_const s (1:ℝ)).add e) (show 1+Real.exp (-s)≠0 by positivity)
    convert ((hasDerivAt_id s).div_const 2).sub q using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.sub_apply]
    field_simp
    <;> ring
  have mono : Monotone F := monotone_of_deriv_nonneg (fun s=>(deriv s).differentiableAt) (fun s=>by
    rw [(deriv s).deriv]
    have h:=sq_nonneg (1-Real.exp (-s))
    apply sub_nonneg.mpr;apply (div_le_iff₀ (by positivity)).mpr;nlinarith)
  have h:=mono hx
  simp [F,LineMagnitude.gap] at h ⊢
  linarith

theorem sum_gaps_bound {b x : ℝ} (xs : List ℝ) (ord : (x::xs).Pairwise (· < ·))
    (endp : ∀u∈x::xs,u≤b) : LineMagnitude.gaps (x::xs)≤(b-x)/2 := by
  induction xs generalizing x with
  | nil=>simp only [LineMagnitude.gaps];linarith [endp x (by simp)]
  | cons y ys ih=>
    have h:=List.pairwise_cons.mp ord
    have tail:=ih h.2 (fun u hu=>endp u (List.mem_cons_of_mem _ hu))
    change LineMagnitude.gap (y-x)+LineMagnitude.gaps (y::ys)≤_
    linarith [gap_half (sub_nonneg.mpr (h.1 y (by simp)).le)]

theorem finite_bound {a b : ℝ} (ab : a≤b) {s : Finset ℝ} (hs : ↑s⊆Icc a b) :
    LineMagnitude.magnitude s≤1+(b-a)/2 := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp [LineMagnitude.magnitude];linarith
  unfold LineMagnitude.magnitude;rw [if_neg hn.ne_empty]
  have sorted:=s.sortedLT_sort.pairwise
  rcases h:s.sort with _|⟨x,xs⟩
  · simp [h,LineMagnitude.gaps];linarith
  · rw [h] at sorted
    have inc (z) (hz:z∈x::xs) : z∈Icc a b:=hs ((Finset.mem_sort (·≤·)).mp (h.symm ▸ hz))
    rw [h]
    linarith [sum_gaps_bound xs sorted (fun u hu=>(inc _ hu).2),(inc x (by simp)).1]

end SegmentMagnitude
end

noncomputable section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def energyBound (S : Set X) (C : ℝ) := ∀ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) →
    energy (fun i j => dist (p i) (p j)) a≤C*(∑ i,a i)^2
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)
end FirstMagnitude
end

noncomputable section
namespace MovingMagnitude
open FirstMagnitude Filter Topology Set Metric
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

/-- The signed finite-test definition, with an extended value for unbounded
suprema. It agrees with the real-valued magnitude whenever that is finite. -/
def extended (K : Set X) (t : ℝ) : ℝ≥0∞ := ⨆r : ratios K t,ENNReal.ofReal r.val

theorem extended_agrees (K : Set X) (t : ℝ) (bd : BddAbove (ratios K t)) :
    extended K t=ENNReal.ofReal (magnitude K t) := by
  have ne : (ratios K t).Nonempty:=⟨0,Or.inl rfl⟩
  apply le_antisymm
  · apply iSup_le;intro r; exact ENNReal.ofReal_le_ofReal (le_csSup bd r.property)
  · rcases eq_or_ne (extended K t) ⊤ with e|fin
    · simp [e]
    rw [←ENNReal.ofReal_toReal fin]
    apply ENNReal.ofReal_le_ofReal
    apply csSup_le ne
    intro r hr
    by_cases rn : 0≤r
    · have h:=ENNReal.toReal_mono fin (le_iSup (fun r : ratios K t=>ENNReal.ofReal r.val) ⟨r,hr⟩)
      simpa [ENNReal.toReal_ofReal rn,extended] using h
    · exact (le_of_not_ge rn).trans ENNReal.toReal_nonneg

theorem approximate {S : ℕ→Set X} {K : Set X} (hK : IsCompact K) (ne : K.Nonempty)
    (hc : ∀j,IsCompact (S j)) (hn : ∀j,(S j).Nonempty)
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) {x : X} (hx : x∈K) :
    ∃y:ℕ→X,(∀j,y j∈S j) ∧ Tendsto y atTop (𝓝 x) := by
  choose y mem eq using fun j=>(hc j).exists_infDist_eq_dist (hn j) x
  refine ⟨y,mem,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _=>dist_nonneg) _ lim
  intro j;rw [dist_comm,←eq j,hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded ne (hn j) hK.isBounded (hc j).isBounded)

/-- Lower semicontinuity under simultaneous Hausdorff convergence of sets
and convergence of scales. Each finite signed test is approximated point by point. -/
theorem hausdorff_lower {S : ℕ→Set X} {K : Set X} (hK : IsCompact K) (ne : K.Nonempty)
    (hc : ∀j,IsCompact (S j)) (hn : ∀j,(S j).Nonempty)
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0))
    {t : ℝ} {scale : ℕ→ℝ} (st : Tendsto scale atTop (𝓝 t)) :
    extended K t≤liminf (fun j=>extended (S j) (scale j)) atTop := by
  classical
  apply iSup_le;intro r
  obtain ⟨r,eq|⟨n,p,a,hp,ha,pos,eq⟩⟩:=r
  · simp [eq]
  subst r
  choose y mem conv using (fun i=>approximate hK ne hc hn lim (hp i))
  let E (k : ℕ) := energy (fun i j=>Real.exp (-(scale k*dist (y i k) (y j k)))) a
  let F := energy (fun i j=>Real.exp (-(t*dist (p i) (p j)))) a
  have e : Tendsto E atTop (𝓝 F) := by
    dsimp [E,F,energy]
    apply tendsto_finsetSum;intro i _
    apply tendsto_finsetSum;intro j _
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ((st.mul ((conv i).dist (conv j))).neg))
  have limit : Tendsto (fun k=>ENNReal.ofReal (E k)⁻¹) atTop (𝓝 (ENNReal.ofReal F⁻¹)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (e.inv₀ pos.ne')
  have each : ∀ᶠ k in atTop,ENNReal.ofReal (E k)⁻¹≤extended (S k) (scale k) := by
    filter_upwards [e.eventually_const_lt pos] with k positive
    exact le_iSup (fun r : ratios (S k) (scale k)=>ENNReal.ofReal r.val)
      ⟨(E k)⁻¹,Or.inr ⟨n,fun i=>y i k,a,fun i=>mem i k,ha,positive,rfl⟩⟩
  exact limit.liminf_eq.symm.le.trans (liminf_le_liminf each)

end MovingMagnitude
end

noncomputable section
namespace MovingMagnitude
open Set Metric Filter Topology FirstMagnitude
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem ratios_image {f : X→Y} (iso : Isometry f) (K : Set X) (t : ℝ) :
    ratios (f '' K) t=ratios K t := by
  ext r
  constructor
  · rintro (h|⟨n,p,a,hp,ha,hE,eq⟩)
    · exact Or.inl h
    choose q hq same using hp
    have he : energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a =
        energy (fun i j=>Real.exp (-(t*dist (p i) (p j)))) a := by
      congr 1;funext i j;rw [←same i,←same j,iso.dist_eq]
    exact Or.inr ⟨n,q,a,hq,ha,he.symm ▸ hE,he.symm ▸ eq⟩
  · rintro (h|⟨n,p,a,hp,ha,hE,eq⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i=>f (p i),a,fun i=>⟨p i,hp i,rfl⟩,ha,
      by simpa only [iso.dist_eq] using hE,by simpa only [iso.dist_eq] using eq⟩

theorem magnitude_image {f : X→Y} (iso : Isometry f) (K : Set X) (t : ℝ) :
    magnitude (f '' K) t=magnitude K t := by rw [magnitude,magnitude,ratios_image iso]

def HasDiameter (K : Set X) (D : ℝ) := (∃ x∈K,∃y∈K,dist x y=D) ∧
  ∀x∈K,∀y∈K,dist x y≤D

theorem interval_diameter (f : ℝ→X) (iso : Isometry f) {a b : ℝ} (ab : a≤b) :
    HasDiameter (f '' Icc a b) (b-a) := by
  constructor
  · exact ⟨f a,⟨a,⟨le_rfl,ab⟩,rfl⟩,f b,⟨b,⟨ab,le_rfl⟩,rfl⟩,by rw [iso.dist_eq,Real.dist_eq,abs_of_nonpos (by linarith)];ring⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [iso.dist_eq,Real.dist_eq,abs_le]; exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem compare_diameters {K L : Set X} {C D : ℝ} (kc : IsCompact K) (lc : IsCompact L)
    (hk : HasDiameter K C) (hl : HasDiameter L D) :
    C≤D+2*hausdorffDist K L := by
  obtain ⟨x,hx,y,hy,eq⟩:=hk.1
  obtain ⟨p,hp,q,hq,_⟩:=hl.1
  have ne : L.Nonempty := ⟨p,hp⟩
  have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded (show K.Nonempty from ⟨x,hx⟩) ne kc.isBounded lc.isBounded
  obtain ⟨u,hu,eu⟩:=lc.exists_infDist_eq_dist ne x
  obtain ⟨v,hv,ev⟩:=lc.exists_infDist_eq_dist ne y
  have a:=infDist_le_hausdorffDist_of_mem hx fin
  have b:=infDist_le_hausdorffDist_of_mem hy fin
  rw [eu] at a;rw [ev,dist_comm y v] at b
  linarith [dist_triangle x u y,dist_triangle u v y,hl.2 u hu v hv]

theorem diameters_converge {K : Set X} {S : ℕ→Set X} {D : ℝ} {Ds : ℕ→ℝ}
    (kc : IsCompact K) (sc : ∀j,IsCompact (S j)) (hd : HasDiameter K D)
    (hs : ∀j,HasDiameter (S j) (Ds j))
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) :
    Tendsto Ds atTop (𝓝 D) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ (show Tendsto (fun j=>2*hausdorffDist (S j) K) atTop (𝓝 0) by
    simpa using lim.const_mul 2)
  intro j;rw [Real.dist_eq,abs_le]
  have a:=compare_diameters (sc j) kc (hs j) hd
  have b:=compare_diameters kc (sc j) hd (hs j)
  rw [hausdorffDist_comm] at b
  exact ⟨by linarith,by linarith⟩

end MovingMagnitude
end

noncomputable section
namespace SparseCube
open Finset Filter
open scoped Topology

def activity (s : ℝ) := (1-Real.exp (-s))/(1+Real.exp (-s))

theorem activity_nonneg {s : ℝ} (hs : 0≤s) : 0≤activity s := by
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

@[simp] theorem activity_zero : activity 0=0 := by simp [activity]

theorem deriv_activity : HasDerivAt activity (1/2) 0 := by
  have e := Real.hasDerivAt_exp (-(0:ℝ))
  have ne : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    simpa [Function.comp_def] using e.comp 0 (hasDerivAt_neg (0:ℝ))
  have h := ((hasDerivAt_const 0 (1:ℝ)).sub ne).div ((hasDerivAt_const 0 (1:ℝ)).add ne) (by norm_num)
  convert h using 1 <;> first | rfl | norm_num

theorem norm_limit (f : ℝ → ℝ) {d : ℝ} (h : HasDerivAt f d 0) (zero : f 0=0) {s : ℝ} (hs : 0<s) :
    Tendsto (fun n : ℕ => (n:ℝ)*f (s/n)) atTop (𝓝 (s*d)) := by
  have arg : Tendsto (fun n : ℕ => s/(n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul s
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact div_ne_zero hs.ne' nz
  have slope := (hasDerivAt_iff_tendsto_slope.mp h).comp arg
  apply (slope.const_mul s).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  simp [Function.comp_def,slope_def_field,zero,hs.ne',nz,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end SparseCube
end

noncomputable section
namespace SegmentMagnitude
open Set Finset Filter Topology
open scoped Classical

def grid (a h : ℝ) : ℕ→List ℝ
  | 0=>[a]
  | n+1=>a::grid (a+h) h n

theorem grid_bound (a h : ℝ) (pos : 0≤h) (n : ℕ) :
    ∀x∈grid a h n,a≤x ∧ x≤a+n*h := by
  induction n generalizing a with
  | zero=>simp [grid]
  | succ n ih=>
    intro x hx;rcases List.mem_cons.mp hx with rfl|mem
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    · have b:=ih (a+h) x mem;push_cast;constructor <;> linarith

theorem grid_order (a h : ℝ) (pos : 0<h) (n : ℕ) : (grid a h n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero=>simp [grid]
  | succ n ih=>
    apply List.pairwise_cons.mpr
    exact ⟨fun x hx=>lt_of_lt_of_le (by linarith : a<a+h) (grid_bound _ _ pos.le n _ hx).1,ih _⟩

theorem grid_gaps (a h : ℝ) (n : ℕ) : LineMagnitude.gaps (grid a h n)=n*LineMagnitude.gap h := by
  induction n generalizing a with
  | zero=>simp [grid,LineMagnitude.gaps]
  | succ n ih=>
    have first : LineMagnitude.gaps (grid a h (n+1))=LineMagnitude.gap h+LineMagnitude.gaps (grid (a+h) h n) := by
      cases n <;> simp only [grid,LineMagnitude.gaps,add_sub_cancel_left]
    rw [first,ih];push_cast;ring

theorem interval_mag {a b : ℝ} (ab : a≤b) : mag (Icc a b)=1+(b-a)/2 := by
  let K:=Icc a b
  have tne : (totals K).Nonempty := by
    rw [totals_real K]
    exact ⟨_,∅,by simp,rfl⟩
  have upper : ∀z∈totals K,z≤1+(b-a)/2 := by
    rw [totals_real];rintro z ⟨s,hs,rfl⟩;exact finite_bound ab hs
  have bd : BddAbove (totals K):=⟨_,upper⟩
  apply le_antisymm (csSup_le tne upper)
  rcases ab.eq_or_lt with rfl|lt
  · have mem : (1:ℝ)∈totals (Icc a a):=by rw [totals_real];exact ⟨{a},by simp,by simp [LineMagnitude.magnitude,LineMagnitude.gaps]⟩
    simpa using le_csSup bd mem
  have pos : 0<b-a:=by linarith
  have lim:=SparseCube.norm_limit LineMagnitude.gap (show HasDerivAt LineMagnitude.gap (1/2) 0 from SparseCube.deriv_activity)
    (by norm_num [LineMagnitude.gap]) pos
  have goalLim : Tendsto (fun n:ℕ=>1+n*LineMagnitude.gap ((b-a)/n)) atTop (𝓝 (1+(b-a)/2)) := by
    simpa [div_eq_mul_inv] using lim.const_add 1
  apply le_of_tendsto goalLim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  let h:=(b-a)/(n:ℝ)
  have hp : 0<h:=div_pos pos np
  let l:=grid a h n
  have inc : (l.toFinset : Set ℝ)⊆K:=by
    intro x hx;have bounds:=grid_bound a h hp.le n x (List.mem_toFinset.mp hx)
    have e : a+n*h=b:=by dsimp [h];field_simp;ring
    exact ⟨bounds.1,e ▸ bounds.2⟩
  have nz : l≠[]:=by cases n <;> simp [l,grid]
  have mass:=LineMagnitude.magnitude_list (grid_order a h hp n) nz
  rw [grid_gaps] at mass
  apply le_csSup bd
  rw [totals_real]
  exact ⟨l.toFinset,inc,mass.symm⟩

/-- Hausdorff continuity on moving line segments. Each segment may have a
different affine span, in an arbitrary real normed space or metric ambient. -/
theorem moving_segments {X : Type*} [MetricSpace X] (p : ℝ→X) (iso : Isometry p)
    (q : ℕ→ℝ→X) (iso' : ∀j,Isometry (q j)) {a b : ℝ} (ab : a≤b)
    {c d : ℕ→ℝ} (cd : ∀j,c j≤d j)
    (lim : Tendsto (fun j=>Metric.hausdorffDist (q j '' Icc (c j) (d j)) (p '' Icc a b)) atTop (𝓝 0)) :
    Tendsto (fun j=>mag (q j '' Icc (c j) (d j))) atTop (𝓝 (mag (p '' Icc a b))) := by
  have len:=MovingMagnitude.diameters_converge (isCompact_Icc.image iso.continuous)
    (fun j=>isCompact_Icc.image (iso' j).continuous) (MovingMagnitude.interval_diameter p iso ab)
    (fun j=>MovingMagnitude.interval_diameter (q j) (iso' j) (cd j)) lim
  have formula {f:ℝ→X} (hf:Isometry f) {u v:ℝ} (uv:u≤v) :
      mag (f '' Icc u v)=1+(v-u)/2 := by rw [mag,totals_image hf];exact interval_mag uv
  simp only [formula iso ab,formula (iso' _) (cd _)]
  exact (len.div_const 2).const_add 1

end SegmentMagnitude
end

noncomputable section
namespace SegmentMagnitude
open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mag_singleton (x : E) : mag ({x} : Set E)=1 := by
  classical
  have one : (1:ℝ)∈totals ({x}:Set E) := by
    refine ⟨Fin 1,inferInstance,fun _=>x,fun _=>1,fun _ _ _=>Subsingleton.elim _ _,by simp,by simp,by simp⟩
  have ub : ∀z∈totals ({x}:Set E),z≤1 := by
    rintro z ⟨ι,fi,p,w,_,mem,unit,rfl⟩
    letI:=fi
    cases isEmpty_or_nonempty ι with
    | inl h => letI:=h; simp
    | inr h =>
      have allx : ∀i,p i=x:=fun i=>mem i
      obtain ⟨i⟩:=h
      have := unit i
      simpa [allx] using this.le
  exact le_antisymm (csSup_le ⟨1,one⟩ ub) (le_csSup ⟨1,ub⟩ one)

/-- A compact convex subset of affine dimension at most one attains its
diameter, and its magnitude determines that diameter. -/
theorem collinear_diameter {K : Set E} (kc : IsCompact K) (kn : K.Nonempty)
    (cv : Convex ℝ K) (col : Collinear ℝ K) :
    MovingMagnitude.HasDiameter K (2*(mag K-1)) := by
  obtain ⟨p,v,line⟩:=(collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) K).mp col
  by_cases vz : v=0
  · have contained : ∀x∈K,x=p := by
      intro x hx
      obtain ⟨r,eq⟩:=line x hx
      simpa [vz] using eq
    obtain ⟨x,hx⟩:=kn
    have eqK : K={p}:=Set.Subset.antisymm (fun z hz=>contained z hz) (by simpa [contained x hx] using singleton_subset_iff.mpr hx)
    rw [eqK,mag_singleton]
    constructor
    · exact ⟨p,rfl,p,rfl,by simp⟩
    · intro a ha b hb
      simp_all
  let u:=‖v‖⁻¹ • v
  have vn : ‖v‖≠0:=norm_ne_zero_iff.mpr vz
  have un : ‖u‖=1:=by simp [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg v),vn]
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p (u+p)
  have fe : ∀t:ℝ,f t=t • u+p:=by intro t;simp [f,AffineMap.lineMap_apply_module']
  have iso : Isometry f:=by
    apply Isometry.of_dist_eq
    intro s t
    rw [fe,fe,dist_add_right,dist_eq_norm,←sub_smul,norm_smul,un,mul_one,Real.dist_eq,Real.norm_eq_abs]
  let J:=f ⁻¹' K
  have eqK : f '' J=K:=by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    obtain ⟨r,eq⟩:=line x hx
    have e : f (r*‖v‖)=x:=by
      rw [fe,eq]
      change (r*‖v‖) • (‖v‖⁻¹ • v)+p=r • v+p
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ vn,mul_one]
    exact ⟨_,show f (r*‖v‖)∈K from e.symm ▸ hx,e⟩
  have jn : J.Nonempty:=by
    obtain ⟨x,hx⟩:=kn
    have mem := eqK.symm ▸ hx
    obtain ⟨y,hy,_⟩ : x∈f '' J:=mem
    exact ⟨y,hy⟩
  have jc : IsCompact J:=iso.isClosedEmbedding.isCompact_preimage kc
  have ji : J=Icc (sInf J) (sSup J) := eq_Icc_of_connected_compact ((cv.affine_preimage f).isConnected jn) jc
  have order : sInf J≤sSup J:=nonempty_Icc.mp (ji ▸ jn)
  have form : mag K=1+(sSup J-sInf J)/2:=by
    rw [←eqK,mag,totals_image iso]
    change mag J=_
    exact (congrArg mag ji).trans (interval_mag order)
  rw [form,show 2*(1+(sSup J-sInf J)/2-1)=sSup J-sInf J by ring,←eqK]
  exact (congrArg (fun V : Set ℝ=>MovingMagnitude.HasDiameter (f '' V) (sSup J-sInf J)) ji).mpr (MovingMagnitude.interval_diameter f iso order)

theorem collinear_continuity {K : Set E} {S : ℕ→Set E}
    (kc : IsCompact K) (ne : K.Nonempty) (conv : Convex ℝ K) (col : Collinear ℝ K)
    (sc : ∀j,IsCompact (S j)) (sn : ∀j,(S j).Nonempty)
    (sv : ∀j,Convex ℝ (S j)) (sl : ∀j,Collinear ℝ (S j))
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) :
    Tendsto (fun j=>mag (S j)) atTop (𝓝 (mag K)) := by
  have bound:=MovingMagnitude.diameters_converge kc sc (collinear_diameter kc ne conv col)
    (fun j=>collinear_diameter (sc j) (sn j) (sv j) (sl j)) lim
  convert (bound.div_const 2).add_const 1 using 2 <;> ring

end SegmentMagnitude
end
