module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {d : ℕ}
abbrev Coords (d : ℕ) := Fin d→ℝ
def fiber (i : Fin d) (K : Set (Coords d)) (x : Coords d) := {s : ℝ | update x i s∈K}
def steiner (i : Fin d) (K : Set (Coords d)) := {x : Coords d | ∃ a∈fiber i K x, ∃ b∈fiber i K x, x i=(a-b)/2}

theorem coord_update_combo (i : Fin d) (x y : Coords d) (u v a b : ℝ) :
    update (u • x+v • y) i (u*a+v*b) = u • update x i a+v • update y i b := by
  ext j;by_cases h:j=i <;> simp [h,Pi.smul_apply,smul_eq_mul,Function.update_of_ne]

theorem steiner_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) : Convex ℝ (steiner i K) := by
  rintro x ⟨a,ha,b,hb,hi⟩ y ⟨c,hc',e,he,hj⟩ u v hu hv huv
  refine ⟨u*a+v*c,?_,u*b+v*e,?_,?_⟩
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc ha hc' hu hv huv
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc hb he hu hv huv
  · change u*x i+v*y i=_
    rw [hi,hj];ring

def agreeExcept (i : Fin d) (x y : Coords d) := ∀ j, j≠i→x j=y j

theorem agree_closed (i : Fin d) : IsClosed {p : Coords d×Coords d | agreeExcept i p.1 p.2} := by
  change IsClosed {p : Coords d×Coords d | ∀ j, j≠i→p.1 j=p.2 j}
  rw [show {p : Coords d×Coords d | ∀ j,j≠i→p.1 j=p.2 j}=⋂ j,{p : Coords d×Coords d | j≠i→p.1 j=p.2 j} by ext x;simp]
  apply isClosed_iInter;intro j
  by_cases h:j=i
  · simp [h]
  · simpa [h] using isClosed_eq ((continuous_apply j).comp continuous_fst) ((continuous_apply j).comp continuous_snd)

theorem steiner_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) : IsCompact (steiner i K) := by
  let L:=(K ×ˢ K) ∩ {p : Coords d×Coords d | agreeExcept i p.1 p.2}
  let mid:= fun p : Coords d×Coords d=>update p.1 i ((p.1 i-p.2 i)/2)
  have heq : steiner i K=mid '' L := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,hi⟩
      refine ⟨(update x i a,update x i b),⟨⟨ha,hb⟩,?_⟩,?_⟩
      · intro j hj;simp [hj,update_of_ne]
      · ext j;by_cases h:j=i
        · subst j;simp [mid,hi]
        · simp [mid,update_of_ne h]
    · rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,agreement⟩,rfl⟩
      refine ⟨p i,?_,q i,?_,?_⟩
      · simpa [fiber,mid] using hp
      · change update (update p i ((p i-q i)/2)) i (q i)∈K
        rw [update_idem]
        convert hq using 1
        ext j;by_cases h:j=i
        · simp [h]
        · exact (update_of_ne h ..).trans (agreement j h)
      · simp [mid]
  rw [heq]
  apply ((hk.prod hk).inter_right (agree_closed i)).image
  apply continuous_pi;intro j
  by_cases hj:j=i
  · subst j;simp [mid];fun_prop
  · simp [mid,update_of_ne hj];fun_prop

theorem fiber_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) (x : Coords d) :
    IsCompact (fiber i K x) := by
  let slice:=K ∩ {z : Coords d | agreeExcept i z x}
  have closed : IsClosed {z : Coords d | agreeExcept i z x} :=
    (agree_closed i).preimage (continuous_id.prodMk continuous_const)
  have eq : fiber i K x=(fun z : Coords d=>z i) '' slice := by
    ext s;constructor
    · intro hs
      exact ⟨update x i s,⟨hs,fun j hj=>update_of_ne hj ..⟩,update_self ..⟩
    · rintro ⟨z,⟨hz,eq⟩,rfl⟩
      change update x i (z i)∈K
      convert hz using 1
      ext j;by_cases h:j=i
      · simp [h]
      · simp [update_of_ne h,eq j h]
  rw [eq];exact (hk.inter_right closed).image (continuous_apply i)

theorem fiber_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) (x : Coords d) :
    Convex ℝ (fiber i K x) := by
  intro a ha b hb u v hu hv huv
  have sum : u • x+v • x=x := by rw [←add_smul,huv,one_smul]
  change update x i (u*a+v*b)∈K
  rw [←sum,coord_update_combo]
  exact hc ha hb hu hv huv

theorem fiber_steiner (i : Fin d) (K : Set (Coords d)) (x : Coords d) :
    fiber i (steiner i K) x = {s | ∃ a∈fiber i K x, ∃ b∈fiber i K x, s=(a-b)/2} := by
  ext s;simp [fiber,steiner]

theorem centered_interval (a b : ℝ) (hab : a≤b) :
    {s : ℝ | ∃ x∈Icc a b, ∃ y∈Icc a b, s=(x-y)/2}=Icc (-(b-a)/2) ((b-a)/2) := by
  ext s;constructor
  · rintro ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hs,hs'⟩
    by_cases pos : 0≤s
    · exact ⟨a+2*s,⟨by linarith,by linarith⟩,a,⟨le_rfl,hab⟩,by ring⟩
    · exact ⟨a,⟨le_rfl,hab⟩,a-2*s,⟨by linarith,by linarith⟩,by ring⟩

theorem fiber_volume {K : Set (Coords d)} (compact : IsCompact K) (conv : Convex ℝ K) (i : Fin d) (x : Coords d) :
    volume (fiber i (steiner i K) x)=volume (fiber i K x) := by
  rw [fiber_steiner]
  rcases (fiber i K x).eq_empty_or_nonempty with hempty|hne
  · simp [hempty]
  · have hI:=eq_Icc_of_connected_compact ⟨hne,(fiber_convex conv x).isPreconnected⟩ (fiber_compact compact x)
    have order:=csInf_le_csSup hne (fiber_compact compact x).bddBelow (fiber_compact compact x).bddAbove
    rw [hI,centered_interval _ _ order,Real.volume_Icc,Real.volume_Icc]
    congr 1;ring

end IsotropicRadius
