module

public import SolvedProblems.ProfiniteCoherentPaths

@[expose] public section
namespace ProfiniteGraph
variable {G H : Type*} [Group G] [Group H]
def conjug (g x : G) := g*x*g⁻¹
def SmallOrbit (x : G) := ∀g h : G,conjug g x=x ∨ conjug h x=x ∨ conjug g x=conjug h x

theorem witness_orbit (p : ℕ) (x : G) : Witness p x ↔ x^p=1 ∧ SmallOrbit x ∧ ∃g,conjug g x≠x := by
  constructor
  · rintro ⟨pw,g,diff,all⟩
    refine ⟨pw,fun a b=>?_,g,diff⟩
    rcases all a with ha|ha
    · exact Or.inl ha
    rcases all b with hb|hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (ha.trans hb.symm))
  · rintro ⟨pw,sm,g,diff⟩
    exact ⟨pw,g,diff,fun h=>(sm h g).imp_right (fun k=>k.resolve_left diff)⟩

@[simp] theorem map_conjug (f : G→*H) (g x : G) : f (conjug g x)=conjug (f g) (f x) := by simp [conjug]
theorem SmallOrbit.map {x : G} (sx : SmallOrbit x) (f : G→*H) (sur : Function.Surjective f) :
    SmallOrbit (f x) := by
  intro a b
  obtain ⟨g,rfl⟩:=sur a
  obtain ⟨h,rfl⟩:=sur b
  rcases sx g h with d|d|d
  · exact Or.inl (by simpa only [map_conjug] using congrArg f d)
  · exact Or.inr (Or.inl (by simpa only [map_conjug] using congrArg f d))
  · exact Or.inr (Or.inr (by simpa only [map_conjug] using congrArg f d))

theorem conjug_fixed (g x : G) : conjug g x=x ↔ Commute g x := mul_inv_eq_iff_eq_mul

theorem centralizer_visible (f : G→*H) (sur : Function.Surjective f) {x : G} (sm : SmallOrbit x)
    (moves : ∃u : H,conjug u (f x)≠f x) (g : G) : Commute g x ↔ Commute (f g) (f x) := by
  rw [←conjug_fixed,←conjug_fixed,←map_conjug]
  constructor
  · exact congrArg f
  · intro h
    obtain ⟨u,du⟩:=moves
    obtain ⟨y,rfl⟩:=sur u
    rw [←map_conjug] at du
    rcases sm g y with yes|eq|eq
    · exact yes
    · exact False.elim (du (congrArg f eq))
    · exact False.elim (du ((congrArg f eq).symm.trans h))

namespace Tower
variable (T : Tower)
/-- A name for a centralizer uses just one element of one finite table.
Availability quantifies only over levels and elements of finite groups. -/
def Available (p m : ℕ) (v : T.Stage m) := Witness p v ∧
  ∀n (h : m≤n),∃u : T.Stage n,T.down h u=v ∧ u^p=1 ∧ SmallOrbit u

theorem small_limit (x : T.limit) (small : ∀n,SmallOrbit (T.evalAt n x)) : SmallOrbit x := by
  intro g h
  by_contra! failure
  obtain ⟨i,di⟩:=T.differ_at failure.1
  obtain ⟨j,dj⟩:=T.differ_at failure.2.1
  obtain ⟨k,dk⟩:=T.differ_at failure.2.2
  let n:=max i (max j k)
  have f:=small n (T.evalAt n g) (T.evalAt n h)
  simp only [←map_conjug] at f
  rcases f with E|E|E
  · exact T.differ_above (le_max_left ..) di E
  · exact T.differ_above ((le_max_left ..).trans (le_max_right i _)) dj E
  · exact T.differ_above ((le_max_right ..).trans (le_max_right i _)) dk E

theorem available_iff (p m : ℕ) (v : T.Stage m) : T.Available p m v ↔
    Witness p v ∧ ∃x : T.limit,Witness p x ∧ T.evalAt m x=v ∧ ∀g,Commute g x ↔ Commute (T.evalAt m g) v := by
  constructor
  · rintro ⟨vw,lev⟩
    obtain ⟨vp,vs,moving⟩:=(witness_orbit p v).mp vw
    let P (n : ℕ) (u : T.Stage n):=u^p=1 ∧ SmallOrbit u ∧ ∀h:m≤n,T.down h u=v
    have ex (n : ℕ) : ∃u,P n u := by
      rcases le_total m n with h|h
      · obtain ⟨u,uv,up,us⟩:=lev n h
        exact ⟨u,up,us,fun _=>uv⟩
      · refine ⟨T.down h v,by rw [←map_pow,vp,map_one],vs.map _ (T.down_onto h),?_⟩
        intro rev;have eq:=Nat.le_antisymm h rev;subst n;simp
    have stable {i j : ℕ} (h : i≤j) (u : T.Stage j) (pu : P j u) : P i (T.down h u) := by
      exact ⟨by rw [←map_pow,pu.1,map_one],pu.2.1.map _ (T.down_onto h),fun k=>(T.down_trans k h u).trans (pu.2.2 _)⟩
    obtain ⟨x,proof⟩:=T.compact_condition P ex stable
    have at_m : T.evalAt m x=v := by simpa [evalAt] using (proof m).2.2 (le_refl m)
    have sm:=T.small_limit x (fun n=>(proof n).2.1)
    have mov : ∃u,conjug u (T.evalAt m x)≠T.evalAt m x := at_m ▸ moving
    refine ⟨vw,x,(witness_orbit ..).mpr ⟨?_,sm,?_⟩,at_m,fun g=>by simpa only [at_m] using centralizer_visible _ (T.eval_onto m) sm mov g⟩
    · apply Subtype.ext;funext n;exact (proof n).1
    · obtain ⟨u,hu⟩:=mov
      obtain ⟨g,rfl⟩:=T.eval_onto m u
      exact ⟨g,fun eq=>hu (by simpa only [map_conjug] using congrArg (T.evalAt m) eq)⟩
  · rintro ⟨w,x,wx,vx,_⟩
    obtain ⟨xp,xs,_⟩:=(witness_orbit ..).mp wx
    refine ⟨w,fun n h=>⟨T.evalAt n x,(T.eval_down x h).trans vx,?_,xs.map _ (T.eval_onto n)⟩⟩
    rw [←map_pow,xp,map_one]

theorem name_for_witness {p : ℕ} {x : T.limit} (w : Witness p x) :
    ∃m,T.Available p m (T.evalAt m x) ∧ ∀g : T.limit,Commute g x ↔ Commute (T.evalAt m g) (T.evalAt m x) := by
  obtain ⟨pw,sm,g,moved⟩:=(witness_orbit ..).mp w
  obtain ⟨m,visible⟩:=T.differ_at moved
  have mv : ∃u,conjug u (T.evalAt m x)≠T.evalAt m x :=
    ⟨T.evalAt m g,by rw [←map_conjug];exact visible⟩
  have finiteW : Witness p (T.evalAt m x) := (witness_orbit ..).mpr ⟨by rw [←map_pow,pw,map_one],sm.map _ (T.eval_onto m),mv⟩
  have full:=centralizer_visible _ (T.eval_onto m) sm mv
  exact ⟨m,(T.available_iff ..).mpr ⟨finiteW,x,w,rfl,full⟩,full⟩
end Tower
end ProfiniteGraph
