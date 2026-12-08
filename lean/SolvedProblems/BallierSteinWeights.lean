module
public import SolvedProblems.BallierSteinBalance
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace BallierStein.Balance
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def constForm (n : ℕ) (c : ℚ) : Form n := ⟨c,fun _ => 0⟩
def variableForm {n : ℕ} (i : Fin n) : Form n := ⟨0,fun j => if i=j then 1 else 0⟩
def sumForms {n : ℕ} {B : Type*} [Fintype B] (f : B → Form n) : Form n :=
  ⟨∑ i,(f i).constant,fun j => ∑ i,(f i).coeff j⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_const {n} (c : ℚ) (x : Fin n → F) : eval (constForm n c) x = c := by
  simp [eval,constForm]
omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_variable {n} (i : Fin n) (x : Fin n → F) : eval (variableForm i) x = x i := by
  unfold eval variableForm
  simp only [Rat.cast_zero,zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp
@[simp] theorem eval_sumForms {n} {B : Type*} [Fintype B] (f : B → Form n) (x : Fin n → F) :
    eval (sumForms f) x = ∑ i,eval (f i) x := by
  change (Rat.castHom F) (∑ i,(f i).constant) +
    ∑ j, (Rat.castHom F) (∑ i,(f i).coeff j)*x j = _
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (j : Fin n) (i : B) => (Rat.castHom F) ((f i).coeff j) * x j)]
  simp [eval,Finset.sum_add_distrib]

def equation {n} (p q : Form n) := [difference p q,difference q p]
@[simp] theorem satisfies_equation {n} (p q : Form n) (x : Fin n → F) :
    Satisfies (equation p q) x ↔ eval p x=eval q x := by
  simp [Satisfies,equation,eval_difference,le_antisymm_iff, and_comm]

variable {B J : Type*} [DecidableEq B] [Fintype B]
abbrev Var (B : Type*) := B ⊕ (B × B)

def varList (bs : List B) : List (Var B) :=
  bs.map Sum.inl ++ bs.flatMap (fun b => bs.map (fun d => Sum.inr (b,d)))
def index (bs : List B) (i : Var B) : Fin ((varList bs).length+1) :=
  ⟨(varList bs).idxOf i,Nat.lt_succ_of_le List.idxOf_le_length⟩
def pForm (bs : List B) (b : B) := variableForm (index bs (.inl b))
def qForm (bs : List B) (b d : B) := variableForm (index bs (.inr (b,d)))

/-- All inequalities use integral coefficients; the total mass constraint
normalizes the one-site distribution before the denominator-clearing step. -/
def system (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : List (Form ((varList bs).length+1)) :=
  let P := pForm bs
  let Q := qForm bs
  let Z := constForm _ 0
  equation (sumForms P) (constForm _ 1) ++
  bs.flatMap (fun b =>
    [P b] ++ (if ok b then [] else equation (P b) Z) ++
    equation (sumForms (Q b)) (P b) ++ equation (sumForms (fun d => Q d b)) (P b) ++
    js.flatMap (fun j => equation (P (shift j b)) (P b)) ++
    bs.flatMap (fun d => [Q b d] ++ if allowed b d then [] else equation (Q b d) Z))

structure Marginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (p : B → F) (q : B → B → F) : Prop where
  total : ∑ b,p b=1
  pos : ∀ b,0≤p b
  pairPos : ∀ b d,0≤q b d
  row : ∀ b,∑ d,q b d=p b
  col : ∀ d,∑ b,q b d=p d
  stationary : ∀ j∈js,∀ b,p (shift j b)=p b
  bad : ∀ b,ok b=false → p b=0
  forbidden : ∀ b d,allowed b d=false → q b d=0

omit [IsStrictOrderedRing F] in
private theorem sat_append {n} (a b : List (Form n)) (x : Fin n → F) :
    Satisfies (a++b) x ↔ Satisfies a x ∧ Satisfies b x := by
  simp only [Satisfies,List.mem_append]
  constructor
  · intro h; exact ⟨fun p h' => h p (.inl h'),fun p h' => h p (.inr h')⟩
  · rintro ⟨ha,hb⟩ p (h|h)
    · exact ha p h
    · exact hb p h

omit [IsStrictOrderedRing F] in
private theorem sat_flatMap {I : Type*} {n} (l : List I) (f : I → List (Form n)) (x : Fin n → F) :
    Satisfies (l.flatMap f) x ↔ ∀ i∈l,Satisfies (f i) x := by
  simp only [Satisfies,List.mem_flatMap]
  constructor
  · intro h i hi p hp; exact h p ⟨i,hi,hp⟩
  · rintro h p ⟨i,hi,hp⟩; exact h i hi p hp

omit [IsStrictOrderedRing F] in
private theorem sat_guard {n} (t : Bool) (l : List (Form n)) (x : Fin n → F) :
    Satisfies (if t then [] else l) x ↔ (t=false → Satisfies l x) := by
  cases t <;> simp [Satisfies]

omit [IsStrictOrderedRing F] in
private theorem sat_single {n} (p : Form n) (x : Fin n → F) :
    Satisfies [p] x ↔ 0≤eval p x := by simp [Satisfies]

theorem system_correct (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) (x : Fin ((varList bs).length+1) → F) :
    Satisfies (system bs js shift ok allowed) x ↔ Marginals js shift ok allowed
      (fun b => x (index bs (.inl b))) (fun b d => x (index bs (.inr (b,d)))) := by
  simp only [system,sat_append,sat_flatMap,sat_guard,sat_single,satisfies_equation,
    eval_sumForms,pForm,qForm,eval_variable,eval_const,Rat.cast_one,Rat.cast_zero,covers,
    forall_const]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun b=>(h b).1.1.1.1.1,fun b d => ((h b).2 d).1,
      fun b=>(h b).1.1.1.2,fun b=>(h b).1.1.2,fun j hj b=>(h b).1.2 j hj,
      fun b=>(h b).1.1.1.1.2,fun b d=>((h b).2 d).2⟩
  · intro h
    exact ⟨h.total,fun b => ⟨⟨⟨⟨⟨h.pos b,h.bad b⟩,h.row b⟩,h.col b⟩,fun j hj=>h.stationary j hj b⟩,
      fun d=>⟨h.pairPos b d,h.forbidden b d⟩⟩⟩

omit [DecidableEq B] [Fintype B] in
theorem variable_mem (bs : List B) (covers : ∀ b,b∈bs) (i : Var B) : i∈varList bs := by
  cases i with
  | inl b => simp [varList,covers]
  | inr bd => rcases bd with ⟨b,d⟩; simp [varList,covers]

def assign (bs : List B) (z : Var B → F) (i : Fin ((varList bs).length+1)) : F :=
  ((varList bs)[i.val]?.map z).getD 0

omit [LinearOrder F] [IsStrictOrderedRing F] [Fintype B] in
theorem assign_index (bs : List B) (covers : ∀ b,b∈bs) (z : Var B → F) (i : Var B) :
    assign bs z (index bs i)=z i := by
  simp [assign,index,List.getElem?_idxOf (variable_mem bs covers i)]

def denominator {n} (x : Fin n → ℚ) : ℕ := ∏ i,(x i).den
def integralWeight {n} (x : Fin n → ℚ) (i : Fin n) : ℕ :=
  (x i).num.toNat * ∏ j ∈ Finset.univ.erase i,(x j).den

theorem denominator_pos {n} (x : Fin n → ℚ) : 0<denominator x :=
  Finset.prod_pos (fun i _ => (x i).den_pos)

theorem integralWeight_eq {n} (x : Fin n → ℚ) (i : Fin n) (h : 0≤x i) :
    (integralWeight x i : ℚ) = (denominator x : ℚ)*x i := by
  let d := ∏ j ∈ Finset.univ.erase i,(x j).den
  have dm : denominator x=d*(x i).den := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have e : (↑(x i).den : ℚ)*x i=(x i).num := by
    have z := (x i).num_div_den
    have den : ((x i).den : ℚ)≠0 := by exact_mod_cast (x i).den_ne_zero
    rw [div_eq_iff den] at z
    rw [mul_comm]; exact z.symm
  have m : (((x i).num.toNat : ℕ) : ℚ) = (x i).num := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)]
  change ((↑((x i).num.toNat*d) : ℚ))=_
  rw [dm,Nat.cast_mul,Nat.cast_mul,m,mul_assoc,e,mul_comm]

/-- A constructive procedure returning all the integer block and edge counts,
or none if the finite marginal problem has no solution over the reals. -/
def solveCounts (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : Option ((B → ℕ) × (B → B → ℕ)) :=
  (solve (system bs js shift ok allowed)).map fun x =>
    (fun b => integralWeight x (index bs (.inl b)), fun b d => integralWeight x (index bs (.inr (b,d))))

theorem solveCounts_isSome (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) :
    (solveCounts bs js shift ok allowed).isSome ↔
      ∃ (p : B → F) (q : B → B → F), Marginals js shift ok allowed p q := by
  simp only [solveCounts,Option.isSome_map,solve_correct (K:=F),Feasible]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,(system_correct bs covers js shift ok allowed _).mp hx⟩
  · rintro ⟨p,q,h⟩
    let z : Var B → F := Sum.elim p (fun bd=>q bd.1 bd.2)
    refine ⟨assign bs z,(system_correct bs covers js shift ok allowed _).mpr ?_⟩
    simpa only [assign_index bs covers, z,Sum.elim_inl,Sum.elim_inr] using h

structure IntegralMarginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (P : B → ℕ) (Q : B → B → ℕ) : Prop where
  mass : ∃ b,0<P b
  row : ∀ b,∑ d,Q b d=P b
  col : ∀ d,∑ b,Q b d=P d
  stationary : ∀ j∈js,∀ b,P (shift j b)=P b
  localOK : ∀ b,0<P b → ok b=true
  pairOK : ∀ b d,0<Q b d → allowed b d=true

theorem solveCounts_sound (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) {P : B → ℕ} {Q : B → B → ℕ}
    (h : solveCounts bs js shift ok allowed=some (P,Q)) :
    IntegralMarginals js shift ok allowed P Q := by
  simp only [solveCounts,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,hpair⟩ := h
  let p := fun b => x (index bs (.inl b))
  let q := fun b d => x (index bs (.inr (b,d)))
  have hM : Marginals js shift ok allowed p q :=
    (system_correct bs covers js shift ok allowed x).mp (solve_sound _ _ hx)
  have first := congrArg Prod.fst hpair
  have snd := congrArg Prod.snd hpair
  have eP b : (P b : ℚ) = (denominator x : ℚ)*p b := by
    rw [←show (fun b => integralWeight x (index bs (.inl b)))=P from first]
    exact integralWeight_eq _ _ (hM.pos b)
  have eQ b d : (Q b d : ℚ) = (denominator x : ℚ)*q b d := by
    rw [←show (fun b d => integralWeight x (index bs (.inr (b,d))))=Q from snd]
    exact integralWeight_eq _ _ (hM.pairPos b d)
  constructor
  · by_contra! hz
    have hsum : (∑ b,(P b : ℚ)) = 0 := Finset.sum_eq_zero (fun b _=>by simp [Nat.eq_zero_of_le_zero (hz b)])
    simp only [eP,←Finset.mul_sum,hM.total,mul_one,Nat.cast_eq_zero] at hsum
    exact (denominator_pos x).ne' hsum
  · intro b
    have z : (∑ d,(Q b d : ℚ))=(P b : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.row,eP]
    exact_mod_cast z
  · intro d
    have z : (∑ b,(Q b d : ℚ))=(P d : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.col,eP]
    exact_mod_cast z
  · intro j hj b
    have z : (P (shift j b) : ℚ)=(P b : ℚ) := by simp only [eP,hM.stationary j hj b]
    exact_mod_cast z
  · intro b hp
    by_contra! h
    have z := eP b
    simp only [hM.bad b (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega
  · intro b d hp
    by_contra! h
    have z := eQ b d
    simp only [hM.forbidden b d (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega

end BallierStein.Balance
