module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

section

namespace LabelledCounts

abbrev Model {r : ℕ} (ar : Fin r → ℕ) (n : ℕ) :=
  (s : Fin r) → (Fin (ar s) → Fin n) → Bool

def rename {r n} {ar : Fin r → ℕ} (p : Equiv.Perm (Fin n)) (M : Model ar n) : Model ar n :=
  fun s t => M s (p ∘ t)

def Invariant {r n} {ar : Fin r → ℕ} (C : Finset (Model ar n)) :=
  ∀ M∈C, ∀ p, rename p M∈C

def Twin {r n} {ar : Fin r → ℕ} (M : Model ar n) (x y : Fin n) :=
  rename (Equiv.swap x y) M = M

theorem renamed_twins {r n} {ar : Fin r → ℕ} (M : Model ar n) (p : Equiv.Perm (Fin n)) (x y) :
    Twin (rename p M) x y ↔ Twin M (p x) (p y) := by
  have f (q : Equiv.Perm (Fin n)) (N : Model ar n) {a b} (h : Twin N (q a) (q b)) :
      Twin (rename q N) a b := by
    funext s t
    have hh := congrFun (congrFun h s) (q ∘ t)
    change N s (fun i => q (Equiv.swap a b (t i)))=N s (q ∘ t)
    change N s (fun i => Equiv.swap (q a) (q b) (q (t i)))=N s (q ∘ t) at hh
    rw [← hh]
    apply congrArg (N s)
    funext i
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg (fun e : Equiv.Perm (Fin n) => e (q (t i))) (Equiv.symm_trans_swap_trans a b q)
  constructor
  · intro h
    have hh := f p.symm (rename p M) (a:=p x) (b:=p y) (by simpa using h)
    have id : rename p.symm (rename p M)=M := by
      funext s t; apply congrArg (M s); funext i; exact p.apply_symm_apply _
    rwa [id] at hh
  · exact f p M

theorem twin_refl {r n} {ar : Fin r → ℕ} (M : Model ar n) (x) : Twin M x x := by
  unfold Twin; rw [Equiv.swap_self]; rfl

theorem twin_symm {r n} {ar : Fin r → ℕ} {M : Model ar n} {x y} (h : Twin M x y) : Twin M y x := by
  rwa [Twin,Equiv.swap_comm]

theorem twin_trans {r n} {ar : Fin r → ℕ} {M : Model ar n} {x y z}
    (xy : Twin M x y) (yz : Twin M y z) : Twin M x z := by
  by_cases xz : x=z
  · exact xz ▸ twin_refl _ _
  by_cases zy : z=y
  · simpa [zy] using xy
  have h : Twin (rename (Equiv.swap x y) M) y z := by rw [xy]; exact yz
  simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm xz) zy] using
    (renamed_twins M (Equiv.swap x y) y z).1 h

noncomputable def block {r n} {ar : Fin r → ℕ} (M : Model ar n) (x : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (Twin M x)

@[simp] theorem mem_block {r n} {ar : Fin r → ℕ} (M : Model ar n) (x y) :
    y∈block M x ↔ Twin M x y := by classical simp [block]

theorem grows_bits {r n b} {ar : Fin r → ℕ} (M : Model ar n) (hb : ∀ s, ar s≤b)
    (small : ∀ x, (block M x).card≤n/2) (t : ℕ) (S : Finset (Fin n))
    (budget : S.card+(b+2)*t<n-n/2) :
    ∃ f : (Fin t → Bool) → Equiv.Perm (Fin n),
      Function.Injective (fun bits => rename (f bits) M) ∧ ∀ bits, ∀ x∈S, f bits x=x := by
  classical
  induction t generalizing S with
  | zero =>
    exact ⟨fun _ => Equiv.refl _,fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl⟩
  | succ t ih =>
    have rem : n/2 < Sᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) rem)
    have miss : ¬ Sᶜ⊆block M x := fun sub => (not_lt_of_ge (small x)) (rem.trans_le (Finset.card_le_card sub))
    obtain ⟨y,hy,nb⟩ := Finset.not_subset.mp miss
    have nt := mt (mem_block M x y).mpr nb
    have witness : ∃ s t, M s (Equiv.swap x y ∘ t) ≠ M s t := by
      by_contra! absent
      exact nt (funext (fun s => funext (fun t => absent s t)))
    obtain ⟨s,v,dist⟩ := witness
    let support := Finset.univ.image v
    let S' := insert x (insert y (S ∪ support))
    have sz : S'.card ≤ S.card+b+2 := by
      have a := Finset.card_insert_le x (insert y (S ∪ support))
      have b' := Finset.card_insert_le y (S ∪ support)
      have c := Finset.card_union_le S support
      have d : support.card ≤ ar s := by simpa [support] using Finset.card_image_le (s:=Finset.univ) (f:=v)
      dsimp [S']
      have := hb s
      omega
    have bud : S'.card+(b+2)*t<n-n/2 := by rw [Nat.mul_succ] at budget; omega
    obtain ⟨f,inj,fix⟩ := ih S' bud
    let sw (flag : Bool) : Equiv.Perm (Fin n) := if flag then Equiv.swap x y else Equiv.refl _
    let make (bits : Fin (t+1) → Bool) := (sw (bits 0)).trans (f (Fin.tail bits))
    have val (bits : Fin (t+1) → Bool) :
        rename (make bits) M s v = M s (sw (bits 0) ∘ v) := by
      apply congrArg (M s)
      funext j
      apply fix
      have zv : v j∈support := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      cases h : bits 0
      · simpa [sw,S'] using (show v j=x ∨ v j=y ∨ v j∈S ∨ v j∈support from Or.inr (Or.inr (Or.inr zv)))
      · change Equiv.swap x y (v j)∈S'
        by_cases ex : v j=x
        · simp [ex,S']
        by_cases ey : v j=y
        · simp [ey,S']
        rw [Equiv.swap_apply_of_ne_of_ne ex ey]
        simp [S',zv]
    refine ⟨make,?_,?_⟩
    · intro a c eq
      have e := congrFun (congrFun eq s) v
      change rename (make a) M s v=rename (make c) M s v at e
      rw [val,val] at e
      have h0 : a 0=c 0 := by
        cases ha : a 0 <;> cases hc : c 0 <;> simp_all [sw,Function.comp_def]
      have tails : Fin.tail a=Fin.tail c := by
        apply inj
        funext s' v'
        have h := congrFun (congrFun eq s') ((sw (a 0)).symm ∘ v')
        simpa [make,rename,h0,Function.comp_def] using h
      exact funext (Fin.cases h0 (fun j => congrFun tails j))
    · intro bits z hz
      have zx : z≠x := fun h => (Finset.mem_compl.mp hx) (h ▸ hz)
      have zy : z≠y := fun h => (Finset.mem_compl.mp hy) (h ▸ hz)
      have keep : sw (bits 0) z=z := by cases bits 0 <;> simp [sw,Equiv.swap_apply_of_ne_of_ne zx zy]
      change f _ (sw (bits 0) z)=z
      rw [keep]
      exact fix _ z (by simp [S',hz])

end LabelledCounts

end

section

namespace LabelledCounts

def OneException {r n} {ar : Fin r → ℕ} (M : Model ar n) (x : Fin n) :=
  ∀ i ≠ x, ∀ j ≠ x, Twin M i j

def decode {n b} (hn : b+2≤n) (x : Fin n) : Option (Fin (b+2)) → Fin n
  | none => x
  | some j => Fin.castLE hn j

def template {r n b} {ar : Fin r → ℕ} (hn : b+2≤n) (x : Fin n) (M : Model ar n) :=
  fun (s : Fin r) (v : Fin (ar s) → Option (Fin (b+2))) => M s (decode hn x ∘ v)

theorem same_template {r n b} {ar : Fin r → ℕ} (hb : ∀ s, ar s≤b) (hn : b+2≤n)
    {x : Fin n} {M L : Model ar n} (hM : OneException M x) (hL : OneException L x)
    (h : template hn x M = template hn x L) : M=L := by
  classical
  let E : Fin (b+2) ↪ Fin n := Fin.castLEEmb hn
  let B := Finset.univ.map E
  let A := insert x B
  have big : B.card=b+2 := by simp [B]
  funext s t
  let out (v : Fin (ar s) → Fin n) := (Finset.univ.image v) \ A
  have all (d : ℕ) (v : Fin (ar s) → Fin n) (len : (out v).card=d) : M s v=L s v := by
    induction d using Nat.strong_induction_on generalizing v with
    | h d ih =>
      by_cases nil : out v=∅
      · have lift (j) : ∃ w, decode hn x w=v j := by
          have mem : v j∈A := by
            by_contra miss
            have bad : v j∈out v := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),miss⟩
            simp [nil] at bad
          rcases Finset.mem_insert.mp mem with eq|hj
          · exact ⟨none,eq.symm⟩
          · obtain ⟨w,_,eq⟩ := Finset.mem_map.mp hj
            exact ⟨some w,eq⟩
        choose u hu using lift
        have ev : decode hn x ∘ u=v := funext hu
        have hh := congrFun (congrFun h s) u
        simpa only [template,ev] using hh
      · obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr nil
        have zA := (Finset.mem_sdiff.mp hz).2
        have zx : z≠x := fun e => zA (e ▸ Finset.mem_insert_self _ _)
        let used := insert x (Finset.univ.image v)
        have sc : used.card≤b+1 := by
          have one := Finset.card_insert_le x (Finset.univ.image v)
          have two : (Finset.univ.image v).card ≤ ar s := by simpa using Finset.card_image_le (s:=Finset.univ) (f:=v)
          have := hb s
          exact one.trans (Nat.add_le_add_right (two.trans (hb s)) 1)
        obtain ⟨y,hy,un⟩ := Finset.not_subset.mp (show ¬B⊆used by
          intro sub; have k := Finset.card_le_card sub; omega)
        have yx : y≠x := fun e => un (e ▸ Finset.mem_insert_self _ _)
        have fresh (j) : v j≠y := by
          intro e; exact un (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))
        let v' := Equiv.swap z y ∘ v
        have sub : out v' ⊆ (out v).erase z := by
          intro w hw
          obtain ⟨img,miss⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp img
          by_cases eq : v j=z
          · have ey : v' j=y := by simp [v',eq]
            exact False.elim (miss (ey ▸ Finset.mem_insert_of_mem hy))
          · have same : v' j=v j := Equiv.swap_apply_of_ne_of_ne eq (fresh j)
            apply Finset.mem_erase.mpr
            refine ⟨same ▸ eq,Finset.mem_sdiff.mpr ⟨?_,miss⟩⟩
            rw [same]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have lt : (out v').card<d := (Finset.card_le_card sub).trans_lt (len ▸ Finset.card_erase_lt_of_mem hz)
        have mm : M s v'=M s v := congrFun (congrFun (hM z zx y yx) s) v
        have ll : L s v'=L s v := congrFun (congrFun (hL z zx y yx) s) v
        exact mm.symm.trans ((ih _ lt _ rfl).trans ll)
  exact all _ t rfl

theorem linear_bound {r n b} {ar : Fin r → ℕ} (hb : ∀ s, ar s≤b) (hn : b+2≤n)
    (C : Finset (Model ar n)) (h : ∀ M∈C, ∃ x, OneException M x) :
    C.card ≤ n * Fintype.card ((s : Fin r) → (Fin (ar s) → Option (Fin (b+2))) → Bool) := by
  classical
  choose marker prop using fun M : C => h M M.property
  let code (M : C) := (marker M,template hn (marker M) M.val)
  have inj : Function.Injective code := by
    intro M L eq
    have ex : marker M=marker L := congrArg Prod.fst eq
    have vals := congrArg Prod.snd eq
    change template hn (marker M) M.val=template hn (marker L) L.val at vals
    rw [← ex] at vals
    exact Subtype.ext (same_template hb hn (prop M) (ex ▸ prop L) vals)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inj

end LabelledCounts

end

section

namespace LabelledCounts

theorem perm_between {n} (s t : Finset (Fin n)) (h : s.card=t.card) :
    ∃ p : Equiv.Perm (Fin n), ∀ x, x∈s ↔ p x∈t := by
  classical
  let C (u : Finset (Fin n)) := {x : Fin n // x∉u}
  have sz (u : Finset (Fin n)) : Fintype.card (C u)=n-u.card := by simp [C,Fintype.card_subtype_compl]
  let a := s.equivOfCardEq h
  let b : C s ≃ C t := Fintype.equivOfCardEq (by rw [sz,sz,h])
  let p := Equiv.subtypeCongr a b
  refine ⟨p,fun x => ?_⟩
  by_cases hx : x∈s
  · have eq : p x=a ⟨x,hx⟩ := by simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx]
    exact iff_of_true hx (eq ▸ (a ⟨x,hx⟩).property)
  · have eq : p x=b ⟨x,hx⟩ := by simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hx]
    exact iff_of_false hx (eq ▸ (b ⟨x,hx⟩).property)

theorem block_eq {r n} {ar : Fin r → ℕ} (M : Model ar n) {x y} (h : Twin M x y) :
    block M x=block M y := by
  ext z
  simp only [mem_block]
  exact ⟨twin_trans (twin_symm h),twin_trans h⟩

theorem majority_count {r n} {ar : Fin r → ℕ} {C : Finset (Model ar n)} (inv : Invariant C)
    {M : Model ar n} (h : M∈C) (x : Fin n) (big : n/2 < (block M x).card) :
    n.choose (block M x).card ≤ C.card := by
  classical
  let B := block M x
  let opts := (Finset.univ : Finset (Fin n)).powersetCard B.card
  have cS (S : opts) : S.val.card=B.card := (Finset.mem_powersetCard.mp S.property).2
  choose p hp using fun S : opts => perm_between S.val B (cS S)
  let mark (S : opts) := (p S).symm x
  let model (S : opts) : C := ⟨rename (p S) M,inv _ h _⟩
  have get (S : opts) : block (model S).val (mark S)=S.val := by
    ext z
    rw [mem_block]
    change Twin (rename (p S) M) _ _ ↔ _
    rw [renamed_twins]
    simpa [mark,B] using (hp S z).symm
  have inj : Function.Injective model := by
    intro S T eq
    have cm := congrArg Subtype.val eq
    have st : ¬Disjoint S.val T.val := by
      intro dis
      have u := (S.val ∪ T.val).card_le_univ
      rw [Finset.card_union_of_disjoint dis,Fintype.card_fin,cS S,cS T] at u
      change n/2<B.card at big
      omega
    obtain ⟨j,sj,tj⟩ := Finset.not_disjoint_iff.mp st
    rw [← get S,mem_block,cm] at sj
    rw [← get T,mem_block] at tj
    apply Subtype.ext
    rw [← get S,← get T,cm]
    exact block_eq _ (twin_trans sj (twin_symm tj))
  simpa [opts,B,Finset.card_powersetCard] using Fintype.card_le_of_injective _ inj

theorem one_or_many {r n b} {ar : Fin r → ℕ} (hb : ∀ s, ar s≤b)
    (C : Finset (Model ar n)) (inv : Invariant C) (hn : 0<n)
    (t : ℕ) (bud : (b+2)*t<n-n/2) (pow : n.choose 2 ≤ 2^t) :
    (∀ M∈C, ∃ x, OneException M x) ∨ n.choose 2≤C.card := by
  classical
  by_contra! bad
  obtain ⟨M,hM,notOne⟩ := bad.1
  by_cases small : ∀ x, (block M x).card≤n/2
  · obtain ⟨f,inj,_⟩ := grows_bits M hb small t ∅ (by simpa using bud)
    let g (a : Fin t → Bool) : C := ⟨rename (f a) M,inv _ hM _⟩
    have h : Function.Injective g := fun a b e => inj (congrArg Subtype.val e)
    have c := Fintype.card_le_of_injective g h
    simp [Fintype.card_fun] at c
    omega
  · push_neg at small
    obtain ⟨x,big⟩ := small
    let B := block M x
    have sz := B.card_le_univ
    rw [Fintype.card_fin] at sz
    have notSmall : 2≤n-B.card := by
      by_contra! too
      obtain ⟨a,ha⟩ : ∃ a : Fin n, ∀ z≠a, z∈B := by
        by_cases empty : Bᶜ=∅
        · exact ⟨x,fun z _ => by by_contra miss; have := Finset.mem_compl.mpr miss; rw [empty] at this; exact Finset.notMem_empty _ this⟩
        · have one : Bᶜ.card=1 := by
            have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
            rw [Finset.card_compl,Fintype.card_fin] at pos ⊢
            omega
          obtain ⟨a,eq⟩ := Finset.card_eq_one.mp one
          exact ⟨a,fun z ne => by by_contra miss; have hz := Finset.mem_compl.mpr miss; rw [eq,Finset.mem_singleton] at hz; contradiction⟩
      exact notOne a (fun i hi j hj => twin_trans (twin_symm ((mem_block _ _ _).mp (ha _ hi))) ((mem_block _ _ _).mp (ha _ hj)))
    have half : n-B.card≤n/2 := by change n/2<B.card at big; omega
    have mono (u v : ℕ) (uv : u≤v) (hh : v≤n/2) : n.choose u≤n.choose v := by
      induction v,uv using Nat.le_induction with
      | base => exact le_rfl
      | succ l hl ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    have count := majority_count inv hM x big
    rw [← Nat.choose_symm sz] at count
    exact bad.2.not_ge ((mono _ _ notSmall half).trans count)

end LabelledCounts

end

section

namespace LabelledCounts

open Filter Real

theorem exponential_cube {t : ℕ} (h : 16≤t) : (t+1)^3≤2^t := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ 2 t]
    nlinarith [Nat.mul_le_mul_right (t*t) h,Nat.mul_le_mul_right t h]

/-- Every isomorphism-invariant class in a fixed finite relational signature
has, at every sufficiently large order, either linearly many models or at least
one model orbit of quadratic size. The linear constant is uniform in the class. -/
theorem linear_quadratic_gap {r} (ar : Fin r → ℕ) :
    ∃ K, ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Model ar n), Invariant C →
      C.card≤K*n ∨ n.choose 2≤C.card := by
  let b := Finset.univ.sup ar
  have hb (s) : ar s≤b := Finset.le_sup (Finset.mem_univ s)
  let d := 2*(b+2)+1
  refine ⟨Fintype.card ((s : Fin r) → (Fin (ar s) → Option (Fin (b+2))) → Bool),?_⟩
  filter_upwards [eventually_ge_atTop (d*(d^2+17))] with n large
  intro C inv
  let t := n/d
  have hd : 0<d := by dsimp [d]; omega
  have lower : d^2+17≤t := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have upper : n<d*(t+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self t)
  have le : t*d≤n := Nat.div_mul_le_self _ _
  have nn : 0<n := by exact lt_of_lt_of_le (Nat.mul_pos hd (by omega)) large
  have bn : b+2≤n := by
    have u : d ≤ d*(d^2+17) := Nat.le_mul_of_pos_right d (by omega)
    dsimp [d] at u; dsimp [d] at large; omega
  have bud : (b+2)*t<n-n/2 := by
    have tpos : 0<t := by omega
    dsimp [d] at le
    rw [Nat.mul_add,Nat.mul_one] at le
    rw [show t*(2*(b+2))=2*((b+2)*t) by ring] at le
    omega
  have quad : n.choose 2≤2^t := calc
    _ ≤ n^2 := Nat.choose_le_pow _ _
    _ ≤ (d*(t+1))^2 := Nat.pow_le_pow_left upper.le _
    _ = d^2*(t+1)^2 := mul_pow _ _ _
    _ ≤ (t+1)*(t+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (t+1)^3 := by ring
    _ ≤ _ := exponential_cube (by omega)
  rcases one_or_many hb C inv nn t bud quad with h|h
  · exact Or.inl (by rw [Nat.mul_comm]; exact linear_bound hb bn C h)
  · exact Or.inr h

theorem prime_index (n : ℕ) : (Nat.nth Nat.Prime n).primeCounting=n+1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (_+1)=n+1
  rw [Nat.count_succ]
  simp only [Nat.prime_nth_prime,ite_true,Nat.add_right_cancel_iff]
  exact Nat.primeCounting'_nth_eq n

theorem primes_between (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    K*(n+1)<Nat.nth Nat.Prime n ∧ Nat.nth Nat.Prime n<n.choose 2 := by
  let p := Nat.nth Nat.Prime
  have nt : Tendsto p atTop atTop := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have rt : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp nt
  have logbig := (Real.tendsto_log_atTop.comp rt).eventually_gt_atTop ((K+1 : ℝ)*(Real.log 4+1))
  have small := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
      (show 0<Real.log 2/100 by positivity)
  have smallnat := rt.eventually small
  have pibound := rt.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)
  filter_upwards [logbig,smallnat,pibound,eventually_ge_atTop 6] with n hl hs hpi hn
  let x := (p n : ℝ)
  have hxnat : 2≤p n := by exact (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n)
  have hx : 2≤x := by dsimp [x]; exact_mod_cast hxnat
  have hx0 : 0<x := by linarith
  have lx : 0<log x := log_pos (by linarith)
  have npi := prime_index n
  change (p n).primeCounting=n+1 at npi
  simp only [Nat.floor_natCast] at hpi
  change (p n).primeCounting ≤ (log 4+1)*x/log x at hpi
  rw [npi] at hpi
  push_cast at hpi
  have hhi := (le_div_iff₀ lx).mp hpi
  change (K+1 : ℝ)*(log 4+1)<log x at hl
  have high : (K : ℝ)*(n+1)<x := by
    have h₁ := mul_lt_mul_of_pos_left hl (show (0:ℝ)<n+1 by positivity)
    have h₂ : 0<log 4+1 := by positivity
    nlinarith [mul_nonneg (show (0:ℝ)≤n+1 by positivity) h₂.le]
  have low := (Chebyshev.pi_ge (p n))
  rw [npi] at low
  push_cast at low
  have low' := (div_le_iff₀ lx).mp low
  have lp : log (x+1)≤log 2+log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  change ‖log x‖ ≤ log 2/100*‖x^(1/2 : ℝ)‖ at hs
  rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_pos lx,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hs
  have bl : (0:ℝ)<log 2 := by positivity
  have sq := Real.sq_sqrt hx0.le
  have rs : 1≤sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have root : sqrt x < ((n:ℝ)+2)/10 := by
    by_contra! gr
    have step : x*log 2 ≤ ((n:ℝ)+2)*(log 2/100*sqrt x)+log 2 := by
      have hh := mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤n+2 by positivity)
      dsimp [x] at lp ⊢
      nlinarith
    have step' : x ≤ ((n:ℝ)+2)/100*sqrt x+1 := by
      apply le_of_mul_le_mul_right (a:=log 2) _ bl
      nlinarith [step]
    nlinarith [mul_le_mul_of_nonneg_right gr (Real.sqrt_nonneg x)]
  have lowNat : 2*p n < n*(n-1) - 1 := by
    have nr : (n:ℝ) ≥ 6 := by exact_mod_cast hn
    have root' := sq_lt_sq' (show -(((n:ℝ)+2)/10) < sqrt x by linarith) root
    have pred : n-1+1=n := by omega
    have v : (n-1 : ℕ)= (n:ℝ)-1 := by exact_mod_cast (Nat.cast_sub (R:=ℝ) (show 1≤n by omega))
    have cmp : (2:ℝ)*x+1 < (n:ℝ)*(↑(n-1:ℕ):ℝ) := by rw [v]; nlinarith [sq_nonneg ((n:ℝ)-6)]
    have k : 2*p n+1 < n*(n-1) := by dsimp [x] at cmp; exact_mod_cast cmp
    omega
  exact ⟨by dsimp [x,p] at high; exact_mod_cast high,by rw [Nat.choose_two_right]; change p n<_; omega⟩

/-- Counts at positive order n of arbitrary invariant classes cannot enumerate
the primes in increasing order (the first prime, at order one, is two). -/
theorem eventually_not_nth_prime {r} (ar : Fin r → ℕ) (C : (n : ℕ) → Finset (Model ar n))
    (inv : ∀ n, Invariant (C n)) :
    ∀ᶠ n : ℕ in atTop, (C (n+1)).card≠Nat.nth Nat.Prime n := by
  obtain ⟨K,gap⟩ := linear_quadratic_gap ar
  have gap' := (tendsto_add_atTop_nat 1).eventually gap
  filter_upwards [gap',primes_between K] with n hn hp eq
  rcases hn _ (inv _) with a|a
  · rw [eq] at a; omega
  · rw [eq] at a
    exact hp.2.not_ge ((Nat.choose_le_choose 2 (Nat.le_succ n)).trans a)

theorem no_nth_prime {r} (ar : Fin r → ℕ) (C : (n : ℕ) → Finset (Model ar n))
    (inv : ∀ n, Invariant (C n)) :
    ¬ ∀ᶠ n : ℕ in atTop, (C (n+1)).card=Nat.nth Nat.Prime n := by
  intro h
  obtain ⟨n,ne,eq⟩ := ((eventually_not_nth_prime ar C inv).and h).exists
  exact ne eq

end LabelledCounts

end
