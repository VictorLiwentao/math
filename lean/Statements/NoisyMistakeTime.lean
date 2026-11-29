module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Classical

namespace NoisyMistakeTime

open Real Set Finset

noncomputable def rate (γ : ℝ) : ℝ := (2:ℝ)^γ-1

theorem rate_bounds {γ : ℝ} (pos : 0 < γ) (upper : γ ≤ 3/4) :
    0 < rate γ ∧ rate γ ≤ (14/15)*γ ∧ rate γ < 1 := by
  have endpt : (2:ℝ)^(3/4:ℝ) < 17/10 := by
    by_contra! h
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/10) h 4
    rw [← rpow_mul_natCast (by norm_num)] at h4
    norm_num at h4
  have cd := (convexOn_rpow_left (b := (2:ℝ)) (by norm_num)).2 (show (0:ℝ) ∈ Set.univ by trivial)
    (show (3/4:ℝ) ∈ Set.univ by trivial) (show 0 ≤ 1-4*γ/3 by linarith) (show 0 ≤ 4*γ/3 by positivity) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,rpow_zero,mul_one] at cd
  rw [show 4*γ/3*(3/4)=γ by ring] at cd
  have prod := mul_le_mul_of_nonneg_left endpt.le (show 0 ≤ 4*γ/3 by positivity)
  unfold rate
  exact ⟨sub_pos.mpr (one_lt_rpow (by norm_num) pos),by linarith,by linarith⟩

theorem rate_logs {γ : ℝ} (pos : 0 < γ) (upper : γ ≤ 3/4) :
    log (1+rate γ) = γ*log 2 ∧ -(1+16*γ/9)*(γ*log 2) ≤ log (1-rate γ) := by
  obtain ⟨hp,hr,hu⟩ := rate_bounds pos upper
  have hplus : log (1+rate γ) = γ*log 2 := by
    rw [rate,show 1+((2:ℝ)^γ-1)=(2:ℝ)^γ by ring,log_rpow (by norm_num)]
  have h2 : rate γ ^ 2 ≤ (8/9)*γ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 14/15*γ+rate γ by positivity),sq_nonneg γ]
  have half : rate γ^2 ≤ 1/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 3/4+γ by positivity)]
  let z := rate γ ^ 2
  have conc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (1/2:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi]) (show 0 ≤ 1-2*z by dsimp [z];linarith)
    (show 0 ≤ 2*z by dsimp [z];positivity) (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one,one_div,log_inv] at conc
  rw [show (1-2*z)+2*z*(2:ℝ)⁻¹=1-z by ring] at conc
  have eq : log (1-z) = log (1+rate γ) + log (1-rate γ) := by
    rw [← log_mul (by linarith : 1+rate γ ≠ 0) (by linarith : 1-rate γ ≠ 0)]
    congr 1
    dsimp [z];ring
  rw [eq,hplus] at conc
  have logpos : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  exact ⟨hplus,by dsimp [z] at conc;nlinarith [mul_le_mul_of_nonneg_right h2 logpos]⟩

abbrev Kind (N : ℕ) := Finset (Fin N)

noncomputable def kind {N : ℕ} (L : Fin N → Set ℕ) (x : ℕ) : Kind N := univ.filter (fun h => x ∈ L h)

def errors {N : ℕ} (p : ℕ → Kind N) (h : Fin N) (xs : List ℕ) : ℕ :=
  (xs.filter fun x => h ∉ p x).length

noncomputable def weight {N : ℕ} (p : ℕ → Kind N) (γ : ℝ) (d o : List ℕ) (h : Fin N) : ℝ :=
  (1+rate γ)^(errors p h o) * (1-rate γ)^(errors p h d)

noncomputable def cost {N : ℕ} (w : Fin N → ℝ) (t : Kind N) := ∑ h, if h ∈ t then 0 else w h

theorem warm_choice {N : ℕ} (p : ℕ → Kind N) (w : Fin N → ℝ) (d : List ℕ) :
    ∃ y ∉ d, ∀ x ∉ d, cost w (p y) ≤ cost w (p x) := by
  classical
  let S := univ.filter fun t => ∃ y ∉ d, p y = t
  obtain ⟨y,_,hy⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finset d.toFinset
  have hd : y ∉ d := fun h => hy (List.mem_toFinset.mpr h)
  have ne : S.Nonempty := ⟨p y,mem_filter.mpr ⟨mem_univ _,y,hd,rfl⟩⟩
  obtain ⟨t,ht,opt⟩ := S.exists_min_image (cost w) ne
  obtain ⟨a,ha,rfl⟩ := (mem_filter.mp ht).2
  exact ⟨a,ha,fun b hb => opt _ (mem_filter.mpr ⟨mem_univ _,b,hb,rfl⟩)⟩

theorem warm_step {N : ℕ} {p : ℕ → Kind N} {γ : ℝ} (pos : 0 < γ) (upper : γ ≤ 3/4)
    (d o : List ℕ) {y x : ℕ}
    (opt : cost (weight p γ d o) (p y) ≤ cost (weight p γ d o) (p x)) :
    ∑ h, weight p γ (x::d) (y::o) h ≤ ∑ h, weight p γ d o h := by
  classical
  let w := weight p γ d o
  let a := fun h : Fin N => if h ∈ p y then 0 else w h
  let b := fun h : Fin N => if h ∈ p x then 0 else w h
  have hη := rate_bounds pos upper
  have pw (h : Fin N) : 0 ≤ w h := mul_nonneg (pow_nonneg (by linarith [hη.1]) _)
    (pow_nonneg (by linarith [hη.2.2]) _)
  have each (h : Fin N) : weight p γ (x::d) (y::o) h ≤ w h + rate γ*a h-rate γ*b h := by
    have cross : 0 ≤ rate γ^2 * w h := mul_nonneg (sq_nonneg _) (pw h)
    by_cases hx : h ∈ p x <;> by_cases hy : h ∈ p y <;>
      simp [weight,w,a,b,errors,hx,hy,pow_succ] at * <;> nlinarith
  calc
    _ ≤ ∑ h, (w h+rate γ*a h-rate γ*b h) := sum_le_sum fun h _ => each h
    _ = (∑ h, w h)+rate γ*(∑ h, a h)-rate γ*(∑ h,b h) := by
      simp [sum_sub_distrib,sum_add_distrib,mul_sum]
    _ ≤ _ := by
      change (∑ h,w h)+_ - _ ≤ ∑ h,w h
      change (∑ h,a h) ≤ ∑ h,b h at opt
      linarith [mul_le_mul_of_nonneg_left opt hη.1.le]

theorem warm_bound {N : ℕ} {p : ℕ → Kind N} {γ : ℝ} (pos : 0 < γ) (upper : γ ≤ 3/4)
    {d o : List ℕ} (budget : ∑ h, weight p γ d o h ≤ N) (h : Fin N) :
    (errors p h o : ℝ) ≤ (1+16*γ/9)*(errors p h d)+log N/(γ*log 2) := by
  have hr := rate_bounds pos upper
  have logs := rate_logs pos upper
  have p₁ : 0 < 1+rate γ := by linarith [hr.1]
  have p₂ : 0 < 1-rate γ := by linarith [hr.2.2]
  have pw (i : Fin N) : 0 < weight p γ d o i := mul_pos (pow_pos p₁ _) (pow_pos p₂ _)
  have bound := (single_le_sum (fun i _ => (pw i).le) (mem_univ h)).trans budget
  have logsBound := log_le_log (pw h) bound
  rw [weight,log_mul (pow_pos p₁ _).ne' (pow_pos p₂ _).ne',log_pow,log_pow,logs.1] at logsBound
  have p₃ : 0 < γ*log 2 := mul_pos pos (log_pos (by norm_num))
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ p₃]
  nlinarith [mul_le_mul_of_nonneg_left logs.2 (show (0:ℝ) ≤ errors p h d by positivity)]


noncomputable def tally {N : ℕ} (p : ℕ → Kind N) (d : List ℕ) (t : Kind N) : ℝ :=
  ((d.filter fun x => p x = t).length : ℕ)

theorem tally_cons {N : ℕ} (p : ℕ → Kind N) (x : ℕ) (d : List ℕ) (t : Kind N) :
    tally p (x::d) t = (if p x = t then 1 else 0)+tally p d t := by
  by_cases he : p x = t <;> simp [tally,he,add_comm]

theorem tally_filter {N : ℕ} (p : ℕ → Kind N) (d : List ℕ) (q : Kind N → Prop) [DecidablePred q] :
    (∑ t, if q t then tally p d t else 0) = ((d.filter fun x => q (p x)).length : ℕ) := by
  classical
  induction d with
  | nil => simp [tally]
  | cons x d ih =>
    simp_rw [tally_cons,ite_add_zero,sum_add_distrib,ih]
    have single : (∑ t : Kind N, if q t then (if p x = t then (1:ℝ) else 0) else 0) =
        (if q (p x) then 1 else 0) := by
      rw [Finset.sum_eq_single (p x)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [single]
    by_cases he : q (p x) <;> simp [he,add_comm]

noncomputable def quota {N : ℕ} (p : ℕ → Kind N) (δ : ℝ) (u v : List ℕ) (t : Kind N) :=
  δ*tally p u t + (1+δ)*tally p v t

theorem sum_quota {N : ℕ} (p : ℕ → Kind N) (δ : ℝ) (u v : List ℕ) (q : Kind N → Prop) [DecidablePred q] :
    (∑ t, if q t then quota p δ u v t else 0)
      = δ*((u.filter fun x => q (p x)).length : ℕ)+(1+δ)*((v.filter fun x => q (p x)).length : ℕ) := by
  classical
  simp only [quota,ite_add_zero,← mul_ite_zero,sum_add_distrib,← mul_sum,tally_filter]

def rare {N : ℕ} (p : ℕ → Kind N) (t : Kind N) := (p ⁻¹' {t}).Finite

theorem rare_union_finite {N : ℕ} (p : ℕ → Kind N) : {x | rare p (p x)}.Finite := by
  classical
  have eq : {x | rare p (p x)} = ⋃ t : {t : Kind N // rare p t}, p ⁻¹' {t.val} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨p x,h⟩,rfl⟩,fun ⟨t,ht⟩ => ht.symm ▸ t.property⟩
  rw [eq]
  exact Set.finite_iUnion fun t => t.property

noncomputable def rareCount {N : ℕ} (p : ℕ → Kind N) := (rare_union_finite p).toFinset.card

theorem finite_budget {N : ℕ} (p : ℕ → Kind N) {δ : ℝ} (pos : 0 ≤ δ)
    (u v : List ℕ) (distinct : (v++u).Nodup) :
    (∑ t, if rare p t then quota p δ u v t else 0) ≤ (1+δ)*rareCount p := by
  rw [sum_quota]
  let l := (v++u).filter fun x => rare p (p x)
  have sub : l.toFinset ⊆ (rare_union_finite p).toFinset := by
    intro x hx
    exact (rare_union_finite p).mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (distinct.filter _)] at count
  have le : (v.filter fun x => rare p (p x)).length + (u.filter fun x => rare p (p x)).length ≤ rareCount p := by
    simpa [l,rareCount] using count
  have realLe := mul_le_mul_of_nonneg_left (show (((v.filter fun x => rare p (p x)).length : ℝ)+
    (u.filter fun x => rare p (p x)).length) ≤ rareCount p by exact_mod_cast le) (show 0 ≤ 1+δ by linarith)
  linarith [show (0:ℝ) ≤ (u.filter fun x => rare p (p x)).length by positivity]

def Protected {N : ℕ} (p : ℕ → Kind N) (δ : ℝ) (d : List ℕ) (h : Fin N) :=
  (1+δ)*(errors p h d) ≤ δ*d.length/(4*N)

theorem errors_append {N : ℕ} (p : ℕ → Kind N) (h : Fin N) (l r : List ℕ) :
    errors p h (l++r) = errors p h l + errors p h r := by simp [errors]

theorem protected_budget {N : ℕ} (p : ℕ → Kind N) {δ : ℝ} (pos : 0 ≤ δ) (hN : 0 < N)
    (u v : List ℕ) :
    (∑ t, ∑ h : Fin N, if Protected p δ (v++u) h ∧ h ∉ t then quota p δ u v t else 0)
       ≤ δ*(v++u).length/4 := by
  classical
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin N, δ*(v++u).length/(4*N) := by
      apply sum_le_sum
      intro h _
      by_cases pr : Protected p δ (v++u) h
      · simp only [pr,true_and]
        calc
          _ = δ*(errors p h u)+(1+δ)*(errors p h v) := sum_quota p δ u v (fun t => h ∉ t)
          _ ≤ _ := ?_
        unfold Protected at pr
        rw [errors_append,Nat.cast_add] at pr
        linarith [show (0:ℝ) ≤ errors p h u by positivity]
      · simp [pr]
        positivity
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

theorem tail_choice {N : ℕ} (p : ℕ → Kind N) {δ : ℝ} (pos : 0 < δ) (hN : 0 < N)
    (u v o : List ℕ) (distinct : (v++u).Nodup) (len : o.length=v.length)
    (large : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*(v++u).length/2) :
    ∃ y ∉ v++u, tally p o (p y)+1 ≤ quota p δ u v (p y) ∧
       ∀ h, Protected p δ (v++u) h → h ∈ p y := by
  classical
  have existsType : ∃ t, ¬rare p t ∧ tally p o t+1 ≤ quota p δ u v t ∧
        ∀ h, Protected p δ (v++u) h → h ∈ t := by
    by_contra! none
    let cap := quota p δ u v
    let wasted := fun t : Kind N => if rare p t then cap t else 0
    let blocked := fun t : Kind N => ∑ h : Fin N, if Protected p δ (v++u) h ∧ h ∉ t then cap t else 0
    have capPos (t) : 0 ≤ cap t := by dsimp [cap,quota,tally];positivity
    have wp (t) : 0 ≤ wasted t := by dsimp [wasted];split <;> simp_all only [le_refl]
    have bp (t) : 0 ≤ blocked t := by
      exact sum_nonneg fun h _ => by split <;> first | exact capPos _ | exact le_rfl
    have tallyPos (t) : 0 ≤ tally p o t := Nat.cast_nonneg _
    have each (t) : cap t ≤ tally p o t+1+wasted t+blocked t := by
      by_cases rareT : rare p t
      · have is := (show wasted t=cap t from if_pos rareT)
        linarith [tallyPos t,bp t]
      by_cases slack : tally p o t+1 ≤ cap t
      · obtain ⟨h,hp,hm⟩ := none t rareT slack
        have le : cap t ≤ blocked t := by
          have s := single_le_sum (s := (univ : Finset (Fin N)))
            (f := fun h : Fin N => if Protected p δ (v++u) h ∧ h ∉ t then cap t else 0)
            (fun i _ => by split <;> first | exact capPos _ | exact le_rfl) (mem_univ h)
          simpa [blocked,hp,hm] using s
        linarith [tallyPos t,wp t]
      · linarith [wp t,bp t]
    have sumBound := sum_le_sum (s := (univ : Finset (Kind N))) (fun t _ => each t)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at sumBound
    have csum : ∑ t, cap t = δ*u.length+(1+δ)*v.length := by
      simpa [cap] using sum_quota p δ u v (fun _ => True)
    have osum : ∑ t, tally p o t = (o.length : ℝ) := by simpa using tally_filter p o (fun _ => True)
    rw [csum,osum,len] at sumBound
    have wb := finite_budget p pos.le u v distinct
    have bb := protected_budget p pos.le hN u v
    change ∑ t, wasted t ≤ _ at wb
    change ∑ t, blocked t ≤ _ at bb
    simp only [List.length_append,Nat.cast_add] at large bb
    have ge : 0 ≤ δ*(v.length+u.length : ℝ) := by positivity
    linarith
  obtain ⟨t,inf,slack,valid⟩ := existsType
  obtain ⟨y,hy,fresh⟩ := (show (p ⁻¹' {t}).Infinite from inf).exists_notMem_finset (v++u).toFinset
  have he : p y = t := hy
  exact ⟨y,fun h => fresh (List.mem_toFinset.mpr h),he ▸ slack,he ▸ valid⟩


/-- Lists are stored newest observation first. A rule sees only past demonstrations. -/
def predictions (g : List ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | _::d => g d :: predictions g d

structure Position where
  warmD : List ℕ := []
  warmO : List ℕ := []
  tailD : List ℕ := []
  tailO : List ℕ := []

def Position.demos (s : Position) := s.tailD ++ s.warmD
def Position.outputs (s : Position) := s.tailO ++ s.warmO

def Eligible {N : ℕ} (p : ℕ → Kind N) (δ : ℝ) (s : Position) (y : ℕ) :=
  y ∉ s.demos ∧ tally p s.tailO (p y)+1 ≤ quota p δ s.warmD s.tailD (p y) ∧
    ∀ h, Protected p δ s.demos h → h ∈ p y

noncomputable def output {N : ℕ} (p : ℕ → Kind N) (γ δ : ℝ) (cut : ℕ) (s : Position) :=
  if s.warmD.length < cut then (warm_choice p (weight p γ s.warmD s.warmO) s.demos).choose
  else if h : ∃ y, Eligible p δ s y then h.choose else 0

noncomputable def update {N : ℕ} (p : ℕ → Kind N) (γ δ : ℝ) (cut : ℕ) (s : Position) (x : ℕ) : Position :=
  let y := output p γ δ cut s
  if s.warmD.length < cut then {s with warmD := x::s.warmD, warmO := y::s.warmO}
  else {s with tailD := x::s.tailD, tailO := y::s.tailO}

noncomputable def run {N : ℕ} (p : ℕ → Kind N) (γ δ : ℝ) (cut : ℕ) : List ℕ → Position
  | [] => {}
  | x::xs => update p γ δ cut (run p γ δ cut xs) x

def Good {N : ℕ} (p : ℕ → Kind N) (γ δ : ℝ) (cut : ℕ) (s : Position) : Prop :=
  s.demos.Nodup ∧ s.warmD.length ≤ cut ∧ (s.warmD.length < cut → s.tailD=[] ∧ s.tailO=[]) ∧
   s.tailO.length = s.tailD.length ∧
   (∑ h, weight p γ s.warmD s.warmO h ≤ N) ∧
   ∀ t, tally p s.tailO t ≤ quota p δ s.warmD s.tailD t

theorem empty_good {N : ℕ} (p : ℕ → Kind N) (γ δ : ℝ) (cut : ℕ) :
    Good p γ δ cut {} := by simp [Good,Position.demos,weight,errors,tally,quota]

theorem tail_output {N : ℕ} (p : ℕ → Kind N) {γ δ : ℝ} (pos : 0 < δ) (hN : 0 < N)
    {cut : ℕ} (large : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*cut/2) {s : Position}
    (hs : Good p γ δ cut s) (post : ¬ s.warmD.length < cut) :
    Eligible p δ s (output p γ δ cut s) := by
  have len : (cut:ℝ) ≤ s.demos.length := by
    have : cut ≤ s.demos.length := by simp [Position.demos];omega
    exact_mod_cast this
  have enough : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*s.demos.length/2 := by
    linarith [mul_le_mul_of_nonneg_left len pos.le]
  obtain ⟨y,hy,cap,all⟩ := tail_choice p pos hN s.warmD s.tailD s.tailO hs.1 hs.2.2.2.1 enough
  have ok : ∃ y, Eligible p δ s y := ⟨y,hy,cap,all⟩
  simpa [output,post,ok] using ok.choose_spec

theorem warm_output {N : ℕ} (p : ℕ → Kind N) {γ δ : ℝ} {cut : ℕ} {s : Position}
    (pre : s.warmD.length < cut) :
    output p γ δ cut s ∉ s.demos ∧
      ∀ x ∉ s.demos, cost (weight p γ s.warmD s.warmO) (p (output p γ δ cut s)) ≤
        cost (weight p γ s.warmD s.warmO) (p x) := by
  simpa [output,pre] using (warm_choice p (weight p γ s.warmD s.warmO) s.demos).choose_spec

theorem update_good {N : ℕ} (p : ℕ → Kind N) {γ δ : ℝ} (pγ : 0 < γ) (uγ : γ ≤ 3/4)
    (pos : 0 < δ) (hN : 0 < N)
    {cut : ℕ} (large : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*cut/2)
    {s : Position} (hs : Good p γ δ cut s) {x : ℕ} (fresh : x ∉ s.demos) :
    Good p γ δ cut (update p γ δ cut s x) ∧
    (update p γ δ cut s x).demos = x::s.demos ∧
    (update p γ δ cut s x).outputs = output p γ δ cut s :: s.outputs := by
  classical
  obtain ⟨distinct,cutBound,splitState,lengthEq,warm,quotas⟩ := hs
  by_cases pre : s.warmD.length < cut
  · obtain ⟨dv,ov⟩ := splitState pre
    have gain := warm_step pγ uγ s.warmD s.warmO ((warm_output (δ := δ) p pre).2 x fresh)
    have nd := List.nodup_cons.mpr ⟨fresh,distinct⟩
    rw [update,if_pos pre]
    refine ⟨?_,?_,?_⟩
    · refine ⟨?_,by simpa using pre,fun _ => ⟨dv,ov⟩,lengthEq,gain.trans warm,?_⟩
      · simpa [Position.demos,dv] using nd
      · intro t
        change tally p s.tailO t ≤ quota p δ (x::s.warmD) s.tailD t
        rw [ov]
        simp only [tally,List.filter_nil,List.length_nil,Nat.cast_zero]
        dsimp [quota,tally]
        positivity
    · simp [Position.demos,dv]
    · simp [Position.outputs,ov]
  · have full : s.warmD.length = cut := by omega
    have el := tail_output p pos hN large (show Good p γ δ cut s from ⟨distinct,cutBound,splitState,lengthEq,warm,quotas⟩) pre
    let y := output p γ δ cut s
    have enough : tally p s.tailO (p y)+1 ≤ quota p δ s.warmD s.tailD (p y) := el.2.1
    have nd := List.nodup_cons.mpr ⟨fresh,distinct⟩
    rw [update,if_neg pre]
    refine ⟨?_,rfl,rfl⟩
    refine ⟨nd,cutBound,fun h => (pre h).elim,by simpa using lengthEq,warm,?_⟩
    intro t
    have capGrow : quota p δ s.warmD s.tailD t ≤ quota p δ s.warmD (x::s.tailD) t := by
      simp only [quota,tally_cons]
      split <;> linarith
    change tally p (y::s.tailO) t ≤ _
    rw [tally_cons]
    split
    · rename_i he
      rw [← he,add_comm]
      exact enough.trans (he.symm ▸ capGrow)
    · simpa only [zero_add] using (quotas t).trans capGrow

theorem play_good {N : ℕ} (p : ℕ → Kind N) {γ δ : ℝ} (pγ : 0 < γ) (uγ : γ ≤ 3/4)
    (pos : 0 < δ) (hN : 0 < N)
    {cut : ℕ} (large : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*cut/2)
    (d : List ℕ) (nd : d.Nodup) :
    let s := run p γ δ cut d
    Good p γ δ cut s ∧ s.demos=d ∧ s.outputs = predictions (fun l => output p γ δ cut (run p γ δ cut l)) d := by
  induction d with
  | nil => exact ⟨empty_good ..,rfl,rfl⟩
  | cons x d ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    obtain ⟨hs,dm,om⟩ := ih sub
    obtain ⟨ok,one,two⟩ := update_good p pγ uγ pos hN large hs (dm.symm ▸ fresh)
    exact ⟨ok,by simpa only [run,one,dm],by simpa only [run,two,om,predictions]⟩

theorem simultaneous (N : ℕ) (hN : 0 < N) (L : Fin N → Set ℕ) (γ : ℝ)
    (pγ : 0 < γ) (uγ : γ ≤ 3/4) :
    ∃ (g : List ℕ → ℕ) (cut : ℕ), ∀ d : List ℕ, d.Nodup → g d ∉ d ∧
      (∀ h, (errors (kind L) h (predictions g d) : ℝ) ≤
        (1+2*γ)*(errors (kind L) h d)+log N/(γ*log 2)) ∧
      ∀ h, cut ≤ d.length → (1+γ/9)*(errors (kind L) h d) ≤ (γ/9)*d.length/(4*N) → g d ∈ L h := by
  classical
  let p := kind L
  let δ := γ/9
  have pos : 0 < δ := div_pos pγ (by norm_num)
  obtain ⟨cut,big⟩ := exists_nat_gt (2*((1+δ)*rareCount p+Fintype.card (Kind N))/δ)
  have large : (1+δ)*rareCount p+Fintype.card (Kind N) < δ*cut/2 := by
    linarith [(div_lt_iff₀ pos).mp big]
  let g := fun d => output p γ δ cut (run p γ δ cut d)
  refine ⟨g,cut,fun d distinct => ?_⟩
  let s := run p γ δ cut d
  obtain ⟨good,dm,om⟩ := play_good p pγ uγ pos hN large d distinct
  change s.demos=d at dm
  change s.outputs=predictions g d at om
  have pre : s.warmD.length < cut → g d ∉ s.demos := fun h => (warm_output p h).1
  have post : ¬s.warmD.length < cut → Eligible p δ s (g d) := fun h => tail_output p pos hN large good h
  have fresh : g d ∉ s.demos := by
    by_cases h : s.warmD.length < cut
    · exact pre h
    · exact (post h).1
  refine ⟨fun hx => fresh (dm.symm ▸ hx),?_,?_⟩
  · intro h
    have warm := warm_bound pγ uγ good.2.2.2.2.1 h
    have spent := sum_le_sum (s := (univ : Finset (Kind N))) (fun t _ =>
      show (if h ∉ t then tally p s.tailO t else 0) ≤ (if h ∉ t then quota p δ s.warmD s.tailD t else 0)
        by split <;> first | exact good.2.2.2.2.2 _ | exact le_rfl)
    have nums : (errors p h s.tailO : ℝ) ≤ δ*(errors p h s.warmD)+(1+δ)*(errors p h s.tailD) := calc
      _ = _ := (tally_filter p s.tailO (fun t => h ∉ t)).symm
      _ ≤ _ := spent
      _ = _ := sum_quota p δ s.warmD s.tailD (fun t => h ∉ t)
    rw [← om,← dm]
    change (errors p h (s.tailO++s.warmO) : ℝ) ≤ _*(errors p h (s.tailD++s.warmD))+_
    rw [errors_append,errors_append,Nat.cast_add,Nat.cast_add]
    dsimp only [δ] at nums
    nlinarith [mul_nonneg pγ.le (show (0:ℝ) ≤ errors p h s.tailD by positivity),
      mul_nonneg pγ.le (show (0:ℝ) ≤ errors p h s.warmD by positivity)]
  · intro h idx low
    have late : ¬s.warmD.length < cut := by
      intro early
      have dv : s.tailD = [] := (good.2.2.1 early).1
      have eqD : d = s.warmD := dm.symm.trans (by simp [Position.demos,dv])
      exact (Nat.not_le.mpr early) (eqD ▸ idx)
    have he := (post late).2.2 h (dm.symm ▸ low)
    simpa [p,kind] using he

/-- For every noise budget, the same rule has a last-mistake bound that is uniform over histories and targets. -/
theorem uniform_last_mistake (N : ℕ) (hN : 0 < N) (L : Fin N → Set ℕ) (γ : ℝ)
    (pγ : 0 < γ) (uγ : γ ≤ 3/4) :
    ∃ g : List ℕ → ℕ, (∀ d, d.Nodup → g d ∉ d) ∧
      (∀ d, d.Nodup → ∀ h, (errors (kind L) h (predictions g d) : ℝ) ≤
        (1+2*γ)*(errors (kind L) h d)+log N/(γ*log 2)) ∧
      ∀ b : ℕ, ∃ T : ℕ, ∀ d, d.Nodup → T ≤ d.length → ∀ h, errors (kind L) h d ≤ b → g d ∈ L h := by
  obtain ⟨g,cut,all⟩ := simultaneous N hN L γ pγ uγ
  refine ⟨g,fun d nd => (all d nd).1,fun d nd => (all d nd).2.1,fun b => ?_⟩
  obtain ⟨n,big⟩ := exists_nat_gt ((1+γ/9)*b*(4*N)/(γ/9))
  refine ⟨max cut n,fun d nd late h errorsBound => (all d nd).2.2 h (le_trans (le_max_left ..) late) ?_⟩
  have nle : n ≤ d.length := (le_max_right ..).trans late
  have pos : 0 < γ/9 := by positivity
  have lhs := mul_le_mul_of_nonneg_left (show (errors (kind L) h d : ℝ) ≤ b by exact_mod_cast errorsBound)
    (show 0 ≤ 1+γ/9 by positivity)
  have rhs := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ d.length by exact_mod_cast nle) pos.le
  apply (le_div_iff₀ (by positivity)).mpr
  have x := (div_lt_iff₀ pos).mp big
  nlinarith [mul_le_mul_of_nonneg_right lhs (show 0 ≤ 4*(N:ℝ) by positivity)]

end NoisyMistakeTime
