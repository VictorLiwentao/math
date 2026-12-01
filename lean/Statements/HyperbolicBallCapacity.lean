module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

section
namespace SurfaceBallCapacity
open Set SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [Nonempty (Fin n)] (p : Fin n→V)

/-- Score encoding shortest-path distance with ties resolved by the probe index. -/
def rankScore (G : SimpleGraph V) (p : Fin n→V) (u : V) (i : Fin n) :=
  (n+1)*G.dist u (p i)+i.val

def owner (G : SimpleGraph V) (p : Fin n→V) (u : V) : Fin n :=
  (Finite.exists_min (rankScore G p u)).choose

theorem owner_min (u : V) (j : Fin n) : rankScore G p u (owner G p u)≤rankScore G p u j :=
  (Finite.exists_min (rankScore G p u)).choose_spec j

theorem score_injective (u : V) : Function.Injective (rankScore G p u) := by
  intro i j eq
  apply Fin.ext
  have h := congrArg (fun k => k%(n+1)) eq
  simpa [rankScore,Nat.add_mod,Nat.mod_eq_of_lt (i.isLt.trans (Nat.lt_succ_self _)),
    Nat.mod_eq_of_lt (j.isLt.trans (Nat.lt_succ_self _))] using h

theorem nearest (u : V) (i : Fin n) : G.dist u (p (owner G p u))≤G.dist u (p i) := by
  have H := owner_min (G:=G) p u i
  by_contra! inner
  have cmp := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt inner)
  simp only [Nat.mul_succ] at cmp
  dsimp [rankScore] at H
  have lim := i.isLt
  omega

theorem owner_self (conn : G.Connected) (inj : Function.Injective p) (i : Fin n) : owner G p (p i)=i := by
  apply inj
  have ne := nearest (G:=G) p (p i) i
  rw [G.dist_self] at ne
  exact (conn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ne)).symm

theorem owner_geodesic (conn : G.Connected) (u w : V)
    (onPath : G.dist u (p (owner G p u))=G.dist u w+G.dist w (p (owner G p u))) :
    owner G p w=owner G p u := by
  apply score_injective p w
  apply le_antisymm (owner_min p w _)
  let i := owner G p u
  let j := owner G p w
  have cmp := owner_min (G:=G) p u j
  have tol := Nat.mul_le_mul_left (n+1) (conn.dist_triangle (u:=u) (v:=w) (w:=p j))
  simp only [Nat.mul_add] at tol
  dsimp [rankScore] at cmp ⊢
  rw [onPath,Nat.mul_add] at cmp
  dsimp [j] at cmp tol
  omega

theorem shortest_splits (conn : G.Connected) {u v w : V} (q : G.Walk u v)
    (short : q.length=G.dist u v) (hw : w∈q.support) :
    G.dist u v=G.dist u w+G.dist w v := by
  obtain ⟨a,b,eq⟩ := Walk.mem_support_iff_exists_append.mp hw
  have total : a.length+b.length=G.dist u v := by simpa [eq] using short
  exact le_antisymm conn.dist_triangle (by have A := G.dist_le a; have B := G.dist_le b; omega)

def cell (G : SimpleGraph V) (p : Fin n→V) (i : Fin n) := {v : V | owner G p v=i}

theorem cell_connected (conn : G.Connected) (inj : Function.Injective p) (i : Fin n) :
    (G.induce (cell G p i)).Connected := by
  let root : cell G p i := ⟨p i,owner_self p conn inj i⟩
  apply ((G.induce (cell G p i)).connected_iff_exists_forall_reachable).mpr
  refine ⟨root,fun v => ?_⟩
  obtain ⟨q,H⟩ := conn.exists_walk_length_eq_dist v.val (p i)
  have same (w : V) (hw : w∈q.support) : w∈cell G p i := by
    have split := shortest_splits conn q H hw
    have eq : owner G p v.val=i := v.property
    exact (owner_geodesic p conn _ _ (by simpa only [eq] using split)).trans eq
  exact (q.induce _ same).reachable.symm

theorem crossing {i j : Fin n} {u v : V} (ne : i≠j) (q : G.Walk u v)
    (start : owner G p u=i) (stop : owner G p v=j)
    (two : ∀ z∈q.support,owner G p z=i ∨ owner G p z=j) :
    ∃ a∈cell G p i,∃ b∈cell G p j,G.Adj a b := by
  induction q with
  | nil => exact False.elim (ne (start.symm.trans stop))
  | @cons u w v e q ih =>
    have atw := two w (by simp [q.start_mem_support])
    rcases atw with aw|aw
    · exact ih aw stop (fun z hz => two z (by simp [hz]))
    · exact ⟨u,start,w,aw,e⟩

/-- A complete-graph minor is witnessed by disjoint nonempty connected branch sets,
with a real graph edge between every two of them. -/
def CliqueModel (G : SimpleGraph V) (p : Fin n→V) (s : Fin n→Set V) :=
  (∀ i,p i∈s i) ∧ (∀ i,(G.induce (s i)).Connected) ∧
    ∀ i j,i≠j → Disjoint (s i) (s j) ∧ ∃ u∈s i,∃ v∈s j,G.Adj u v

/-- Pair traces of graph balls force a clique minor through the actual nearest-probe cells.
The radius and center may depend on the pair. -/
theorem pair_ball_clique (conn : G.Connected) (inj : Function.Injective p)
    (pairs : ∀ i j : Fin n,i≠j → ∃ c : V,∃ r : ℕ,∀ k,G.dist c (p k)<r ↔ k=i ∨ k=j) :
    CliqueModel G p (cell G p) := by
  refine ⟨owner_self p conn inj,cell_connected p conn inj,fun i j ne => ⟨?_,?_⟩⟩
  · exact Set.disjoint_left.mpr fun a ha hb => ne (ha.symm.trans hb)
  · obtain ⟨c,r,trace⟩ := pairs i j ne
    have pair_near {k : Fin n} (hk : k=i ∨ k=j) (q : G.Walk c (p k)) (short : q.length=G.dist c (p k))
        (z : V) (hz : z∈q.support) : owner G p z=i ∨ owner G p z=j := by
      apply (trace _).mp
      have close := (trace k).mpr hk
      have split := shortest_splits conn q short hz
      have near := nearest (G:=G) p z k
      have tri := conn.dist_triangle (u:=c) (v:=z) (w:=p (owner G p z))
      omega
    obtain ⟨a,sa⟩ := conn.exists_walk_length_eq_dist c (p i)
    obtain ⟨b,sb⟩ := conn.exists_walk_length_eq_dist c (p j)
    apply crossing p ne (a.reverse.append b) (owner_self p conn inj i) (owner_self p conn inj j)
    intro z hz
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
    exact hz.elim (pair_near (Or.inl rfl) a sa z) (pair_near (Or.inr rfl) b sb z)

end SurfaceBallCapacity
end

section
namespace SurfaceBallCapacity
open Set SimpleGraph Metric

/-- The finite incidence graph used for the degenerating-surface construction. -/
inductive Node (m : ℕ) where
  | probe (i : Fin m)
  | center (labels : Finset (Fin m))
  | hub
  deriving DecidableEq, Fintype

namespace Node
variable {m : ℕ}

def edge : Node m → Node m → Prop
  | probe i,center s | center s,probe i => i∈s
  | hub,probe _ | probe _,hub | hub,center _ | center _,hub => True
  | _,_ => False

def incidence (m : ℕ) : SimpleGraph (Node m) where
  Adj := edge
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

theorem to_hub (v : Node m) : (incidence m).Reachable v hub := by
  cases v with
  | hub => exact .refl _
  | probe _ => exact SimpleGraph.Adj.reachable (G:=incidence m) trivial
  | center _ => exact SimpleGraph.Adj.reachable (G:=incidence m) trivial

theorem connected (m : ℕ) : (incidence m).Connected := by
  letI : Nonempty (Node m) := ⟨hub⟩
  exact ⟨fun x y => (to_hub x).trans (to_hub y).symm⟩

/-- All the center-to-probe graph distances, including the empty and full traces. -/
theorem incidence_distance (s : Finset (Fin m)) (i : Fin m) :
    (incidence m).dist (center s) (probe i) = if i∈s then 1 else 2 := by
  by_cases hi : i∈s
  · rw [if_pos hi]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hi
  · rw [if_neg hi]
    have d : (incidence m).edist (center s) (probe i)=2 :=
      SimpleGraph.edist_eq_two_iff.mpr ⟨by simp,hi,hub,trivial,trivial⟩
    exact_mod_cast ((connected m _ _).coe_dist_eq_edist.trans d)

/-- The proof only needs additive error on one-edge connections and a noncontracting lower
estimate from the signed normal collar coordinate. The single radius works for all labelings. -/
theorem collar_transfer {X : Type*} [PseudoMetricSpace X] (v : Node m→X) {w C : ℝ}
    (pos : 0<w) (small : C<w)
    (upper : ∀ a b,(incidence m).Adj a b → dist (v a) (v b)≤2*w+C)
    (lower : ∀ a b,2*w*((incidence m).dist a b : ℝ)≤dist (v a) (v b)) :
    ∀ s : Finset (Fin m),∀ i : Fin m,
      (i∈s → dist (v (center s)) (v (probe i))<3*w) ∧
      (i∉s → 3*w<dist (v (center s)) (v (probe i))) := by
  intro s i
  constructor
  · intro hi
    have U := upper (center s) (probe i) hi
    linarith
  · intro hi
    have D := lower (center s) (probe i)
    rw [incidence_distance,if_neg hi] at D
    norm_num at D
    linarith

end Node
end SurfaceBallCapacity
end

section
namespace SurfaceBallCapacity
open Real Set Metric
open scoped UpperHalfPlane

/-- Signed normal coordinate to the geodesic imaginary axis in curvature -1. -/
def normalCoord (z : ℍ) : ℝ := arsinh (z.re/z.im)

theorem norm_sq (z : ℍ) : ‖(z:ℂ)‖^2=z.re^2+z.im^2 := by
  change ‖(z:ℂ)‖^2=(z:ℂ).re^2+(z:ℂ).im^2
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

theorem cosh_normal (z : ℍ) : cosh (normalCoord z)=‖(z:ℂ)‖/z.im := by
  rw [normalCoord,cosh_arsinh]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (norm_nonneg _) z.im_pos.le)).mp
  rw [sq_sqrt (by positivity),div_pow,div_pow,norm_sq]
  field_simp [z.im_ne_zero]
  ring

theorem normal_nonexpanding (z w : ℍ) : |normalCoord z-normalCoord w|≤dist z w := by
  have cmp : cosh (normalCoord z-normalCoord w)≤cosh (dist z w) := by
    rw [cosh_sub,cosh_normal,cosh_normal,show sinh (normalCoord z)=z.re/z.im from sinh_arsinh _,
      show sinh (normalCoord w)=w.re/w.im from sinh_arsinh _,UpperHalfPlane.cosh_dist']
    have zpos := z.im_pos
    have wpos := w.im_pos
    field_simp
    nlinarith [sq_nonneg (‖(z:ℂ)‖-‖(w:ℂ)‖),norm_sq z,norm_sq w]
  simpa only [abs_of_nonneg dist_nonneg] using cosh_le_cosh.mp cmp

def axisFoot (z : ℍ) : ℍ := ⟨⟨0,‖(z:ℂ)‖⟩,norm_pos_iff.mpr z.ne_zero⟩

theorem foot_distance (z : ℍ) : dist z (axisFoot z)=|normalCoord z| := by
  have eq : cosh (dist z (axisFoot z))=cosh (normalCoord z) := by
    rw [UpperHalfPlane.cosh_dist',cosh_normal]
    change ( (z.re-0)^2+z.im^2+‖(z:ℂ)‖^2)/(2*z.im*‖(z:ℂ)‖)=‖(z:ℂ)‖/z.im
    field_simp [z.im_ne_zero,norm_ne_zero_iff.mpr z.ne_zero]
    nlinarith [norm_sq z]
  have u := cosh_le_cosh.mp eq.le
  have l := cosh_le_cosh.mp eq.ge
  simpa only [abs_of_nonneg dist_nonneg] using le_antisymm u l

/-- The absolute value of the coordinate equals the actual distance to the axis. -/
theorem normal_distance_axis (z : ℍ) : Metric.infDist z {w : ℍ | w.re=0} = |normalCoord z| := by
  have onAxis : axisFoot z∈{w : ℍ | w.re=0} := rfl
  refine le_antisymm ((infDist_le_dist_of_mem onAxis).trans_eq (foot_distance z)) ?_
  apply (le_infDist ⟨_,onAxis⟩).mpr
  intro w hw
  have zero : normalCoord w=0 := by simp [normalCoord,show w.re=0 from hw]
  simpa [zero] using normal_nonexpanding z w

theorem normal_invariant (z : ℍ) (a : {t : ℝ // 0<t}) : normalCoord (a • z)=normalCoord z := by
  simp only [normalCoord,UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im]
  congr 1
  field_simp [a.property.ne',z.im_ne_zero]

/-- A normal-coordinate difference bounds below the distance between every two lifts,
and therefore the standard cyclic collar distance defined by the infimum over all deck powers. -/
theorem quotient_normal_bound (ℓ : ℝ) (z w : ℍ) : |normalCoord z-normalCoord w|≤
    ⨅ k : ℤ,dist z ((⟨exp (k*ℓ),exp_pos _⟩ : {t : ℝ // 0<t}) • w) := by
  apply le_ciInf
  intro k
  simpa only [normal_invariant] using normal_nonexpanding z ((⟨exp (k*ℓ),exp_pos _⟩ : {t : ℝ // 0<t}) • w)

end SurfaceBallCapacity
end

section
namespace SurfaceBallCapacity
open Real Filter Set
open scoped Topology

/-- The half-width in the hyperbolic collar lemma for a geodesic cuff of length ℓ. -/
def collarWidth (ℓ : ℝ) := arsinh (sinh (ℓ/2))⁻¹

theorem sinh_width (ℓ : ℝ) : sinh (collarWidth ℓ)=(sinh (ℓ/2))⁻¹ := sinh_arsinh _

theorem width_pos {ℓ : ℝ} (h : 0<ℓ) : 0<collarWidth ℓ :=
  arsinh_pos_iff.mpr (inv_pos.mpr (sinh_pos_iff.mpr (by linarith)))

theorem width_diverges : Tendsto collarWidth (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro C
  let t := max (C+1) 1
  have ht : 0<t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have htC : C≤t := by linarith [le_max_left (C+1) 1]
  let δ := 2*arsinh (sinh t)⁻¹
  have sd := sinh_pos_iff.mpr ht
  have hd : 0<δ := mul_pos (by norm_num) (arsinh_pos_iff.mpr (inv_pos.mpr sd))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with ℓ hl hδ
  apply htC.trans
  rw [←sinh_le_sinh,sinh_width]
  have H : sinh (ℓ/2) ≤ (sinh t)⁻¹ := by
    rw [←sinh_arsinh ((sinh t)⁻¹)]
    apply sinh_le_sinh.mpr
    change ℓ<2*arsinh (sinh t)⁻¹ at hδ
    linarith
  have a : 0<sinh (ℓ/2) := sinh_pos_iff.mpr (by have z := hl.out; linarith)
  exact (inv_inv (sinh t)) ▸ (inv_le_inv₀ (inv_pos.mpr sd) a).mpr H

theorem cosh_width {ℓ : ℝ} (h : 0<ℓ) : cosh (collarWidth ℓ)=cosh (ℓ/2)/sinh (ℓ/2) := by
  have sd : 0<sinh (ℓ/2) := sinh_pos_iff.mpr (by linarith)
  apply (sq_eq_sq₀ (cosh_pos _).le (div_nonneg (cosh_pos _).le sd.le)).mp
  rw [show cosh (collarWidth ℓ)^2=1+sinh (collarWidth ℓ)^2 by linarith [cosh_sq_sub_sinh_sq (collarWidth ℓ)],
    sinh_width,div_pow]
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq (ℓ/2)]

/-- The full circumference at a collar rim is uniformly bounded for small cuffs. -/
theorem rim_bound {ℓ : ℝ} (pos : 0<ℓ) (small : ℓ≤1) : ℓ*cosh (collarWidth ℓ)≤2*cosh 1 := by
  have sd : 0<sinh (ℓ/2) := sinh_pos_iff.mpr (by linarith)
  have sh : ℓ/2 ≤ sinh (ℓ/2) := self_le_sinh_iff.mpr (by linarith)
  have ch : cosh (ℓ/2)≤cosh 1 := cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0<ℓ/2),abs_one]; linarith)
  rw [cosh_width pos,←mul_div_assoc,div_le_iff₀ sd]
  nlinarith [mul_le_mul_of_nonneg_left ch pos.le,mul_le_mul_of_nonneg_left sh (cosh_pos 1).le]

def seamConstant := Real.log (2*(cosh 1+(cosh 1)^2))

/-- The right-angled hexagon seam formula bounds the segment left after removing the
endpoint collars by a single constant, even when both cuff lengths tend to zero. -/
theorem seam_remainder {a b c s : ℝ} (ap : 0<a) (bp : 0<b) (cp : 0≤c) (sp : 0≤s)
    (asml : a≤1) (bsml : b≤1) (csml : c≤1)
    (hexagon : cosh s=(cosh (c/2)+cosh (a/2)*cosh (b/2))/(sinh (a/2)*sinh (b/2))) :
    0≤s-collarWidth a-collarWidth b ∧ s-collarWidth a-collarWidth b≤seamConstant := by
  have da := sinh_pos_iff.mpr (show 0<a/2 by linarith)
  have db := sinh_pos_iff.mpr (show 0<b/2 by linarith)
  have wa := (width_pos ap).le
  have wb := (width_pos bp).le
  have lower : cosh (collarWidth a+collarWidth b)≤cosh s := by
    rw [cosh_add,cosh_width ap,cosh_width bp,sinh_width,sinh_width,hexagon]
    field_simp
    have := one_le_cosh (c/2)
    nlinarith
  have lo := cosh_le_cosh.mp lower
  rw [abs_of_nonneg (add_nonneg wa wb),abs_of_nonneg sp] at lo
  refine ⟨by linarith,?_⟩
  have cc (x : ℝ) (hx : 0≤x) (hl : x≤1) : cosh (x/2)≤cosh 1 := by
    apply cosh_le_cosh.mpr; rw [abs_of_nonneg (by linarith : 0≤x/2),abs_one]; linarith
  have ceq : cosh s=(cosh (c/2)+cosh (a/2)*cosh (b/2))*sinh (collarWidth a)*sinh (collarWidth b) := by
    rw [hexagon,sinh_width,sinh_width]; field_simp
  have se (z : ℝ) : sinh z≤exp z := by linarith [cosh_add_sinh z,cosh_pos z]
  have lead : cosh (c/2)+cosh (a/2)*cosh (b/2)≤cosh 1+(cosh 1)^2 := by
    rw [sq]; gcongr <;> first | exact cc _ cp csml | exact cc _ ap.le asml | exact cc _ bp.le bsml | positivity
  have upper : cosh s≤(cosh 1+(cosh 1)^2)*exp (collarWidth a)*exp (collarWidth b) := by
    rw [ceq]; gcongr <;> first | exact lead | exact se _ | positivity
  have es : exp s≤2*cosh s := by linarith [cosh_sub_sinh s,exp_pos (-s),cosh_add_sinh s]
  have cp' : 0<2*(cosh 1+(cosh 1)^2) := by positivity
  have e : exp s≤exp (seamConstant+collarWidth a+collarWidth b) := by
    rw [exp_add,exp_add,seamConstant,exp_log cp']
    nlinarith
  have := exp_le_exp.mp e
  linarith

end SurfaceBallCapacity
end

section
namespace SurfaceBallCapacity
open Set SimpleGraph Metric

/-- The finite graph has all strict traces at the single real threshold 3/2. -/
theorem graph_fixed_radius (n : ℕ) : Function.Injective (Node.probe (m:=n)) ∧
    ∀ s : Finset (Fin n),∃ c : Node n,∀ i : Fin n,
      (i∈s → ((Node.incidence n).dist c (.probe i) : ℝ)<3/2) ∧
      (i∉s → 3/2<((Node.incidence n).dist c (.probe i) : ℝ)) := by
  refine ⟨fun _ _ h => Node.probe.inj h,fun s => ⟨.center s,fun i => ?_⟩⟩
  rw [Node.incidence_distance]
  by_cases h : i∈s <;> norm_num [h]

end SurfaceBallCapacity
end
