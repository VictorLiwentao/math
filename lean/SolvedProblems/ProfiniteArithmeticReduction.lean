module

public import SolvedProblems.ProfiniteArithmeticCompiler

@[expose] public section
namespace ProfiniteGraph.Coding
open Function Arithmetic Element Encodable Denumerable Nat.Partrec
variable {A B : Type*} [Primcodable A] [Primcodable B]

/-- Primitive recursion on the chosen syntax trees, with access to the original children. -/
def treeFold (z s l r : B) (f g h : C×C×B×B→B) (u : C×B→B) (c : C) : B :=
  Code.recOn c z s l r (fun a b x y=>f (a,b,x,y)) (fun a b x y=>g (a,b,x,y)) (fun a b x y=>h (a,b,x,y)) (fun a x=>u (a,x))

theorem prim_treeFold (z s l r : B) {f g h : C×C×B×B→B} {u : C×B→B}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hu : Primrec u) :
    Primrec (treeFold z s l r f g h u) :=
  Code.primrec_recOn Primrec.id (Primrec.const z) (Primrec.const s) (Primrec.const l) (Primrec.const r)
    (hf.comp Primrec.snd) (hg.comp Primrec.snd) (hh.comp Primrec.snd) (hu.comp Primrec.snd)

theorem prim_imp : Primrec₂ imp := Code.primrec_rfind'.comp₂
  (Code.primrec₂_pair.comp₂ Primrec₂.left (Code.primrec_rfind'.comp₂ Primrec₂.right))

theorem prim_all : Primrec₂ Pure.all := Code.primrec₂_prec.comp₂ ((Primrec.ofNat C).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_var : Primrec Pure.var := Code.primrec₂_comp.comp (Primrec.ofNat C) (Primrec.const Code.zero)

theorem prim_quoteTerm {n} (t : GTerm n) (x : Fin n→A→ℕ) (hx : ∀j,Primrec (x j)) :
    Primrec (fun a=>quoteTerm (fun j=>x j a) t) := by
  induction t with
  | one=>exact Primrec.const _
  | var i=>exact prim_var.comp (hx i)
  | mul t u ih jh=>exact Code.primrec₂_pair.comp ih jh
  | inv t ih=>exact Code.primrec_rfind'.comp ih

theorem prim_quoteGroup {n} (p : GFormula n) (x : Fin n→A→ℕ) (b : A→ℕ) (hx : ∀j,Primrec (x j)) (hb : Primrec b) :
    Primrec (fun a=>quoteGroup (fun j=>x j a) (b a) p) := by
  induction p generalizing b with
  | eq t u=>exact Code.primrec₂_comp.comp (prim_quoteTerm t x hx) (prim_quoteTerm u x hx)
  | neg p ih=>exact Code.primrec_rfind'.comp (ih x b hx hb)
  | conj p q ih jh=>exact Code.primrec₂_pair.comp (ih x b hx hb) (jh x b hx hb)
  | all p ih=>
    let y : Fin (_+1)→A→ℕ:=Fin.cons b x
    have hy (j) : Primrec (y j) := Fin.cases hb hx j
    have H:=prim_all.comp hb (ih y (fun a=>b a+1) hy (Primrec.succ.comp hb))
    apply H.of_eq;intro a
    have eq : (fun j=>y j a)=Fin.cons (b a) (fun j=>x j a) := funext (fun j=>Fin.cases rfl (fun _=>rfl) j)
    rw [eq];rfl

theorem prim_guardCode : Primrec guardCode := prim_quoteGroup indicator (fun _=>id) Nat.succ (fun _=>Primrec.id) Primrec.succ

theorem prim_numName : Primrec numName := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
theorem prim_setName : Primrec setName := Primrec.succ.comp prim_numName

theorem prim_atomFixed (p : GFormula 4) {a b c : A→ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun z=>quoteGroup (argumentNames (a z) (b z) (c z)) (freshBase (a z) (b z) (c z)) p) := by
  apply prim_quoteGroup
  · intro j;fin_cases j <;> first | exact prim_numName.comp ha | exact prim_numName.comp hb | exact prim_numName.comp hc | exact prim_setName.comp hb
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) hc)) (Primrec.const 2)

theorem prim_atomCode {k a b c : A→ℕ} (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun z=>atomCode (k z) (a z) (b z) (c z)) := by
  have fixed (j : ℕ) := prim_atomFixed (atomTemplate j) ha hb hc
  refine (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) (fixed 0) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (fixed 1)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) (fixed 2) (fixed 3)))).of_eq ?_
  intro z
  by_cases e:k z=0 <;> by_cases f:k z=1 <;> by_cases g:k z=2 <;>
    simp [e,f,g,atomCode,atomTemplate,arithmeticAtom]

theorem prim_binder : Primrec₂ lowerBinder := by
  let n : Primrec (fun p : C×C=>val p.1/2) := Primrec.nat_div.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
    (Primrec.const 0)) (prim_all.comp (prim_numName.comp n) (prim_imp.comp (prim_guardCode.comp (prim_numName.comp n)) Primrec.snd))
    (prim_all.comp (prim_setName.comp n) Primrec.snd))

theorem prim_args {p : A→C} (hp : Primrec p) : Primrec (fun a=>args (p a)) := by
  let u:=Primrec.unpair.comp (Primrec.encode.comp hp)
  exact (Primrec.fst.comp u).pair (Primrec.unpair.comp (Primrec.snd.comp u))

theorem prim_lower : Primrec lower := by
  let f (p : C×C×C×C):=conj p.2.2.1 p.2.2.2
  let g (p : C×C×C×C):=atomCode (val p.1) (args p.2.1).1 (args p.2.1).2.1 (args p.2.1).2.2
  let h (p : C×C×C×C):=lowerBinder p.1 p.2.2.2
  let u (p : C×C):=neg p.2
  have H:=prim_treeFold bottom top bottom bottom (f:=f) (g:=g) (h:=h) (u:=u)
    (Code.primrec₂_pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (prim_atomCode (Primrec.encode.comp Primrec.fst) (Primrec.fst.comp (prim_args (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd)))))
    (prim_binder.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Code.primrec_rfind'.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,lower,f,g,h,u]

theorem prim_support : Primrec support := by
  let f (p : C×C×ℕ×ℕ):=max p.2.2.1 p.2.2.2
  let g (p : C×C×ℕ×ℕ):=(args p.2.1).1+(args p.2.1).2.1+(args p.2.1).2.2+1
  let h (p : C×C×ℕ×ℕ):=p.2.2.2
  let u (p : C×ℕ):=p.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp (prim_args (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd))))) (Primrec.snd.comp (Primrec.snd.comp (prim_args (Primrec.fst.comp Primrec.snd))))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,support,f,g,h,u]

theorem prim_guards : Primrec guards := by
  apply (Primrec.nat_rec₁ top (Code.primrec₂_pair.comp₂ ((prim_guardCode.comp prim_numName).comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change conj _ _=conj _ (guards n);rw [ih]

theorem lower_reduction : arithmeticTruth ≤₀ groupTruth (Element graph) :=
  ⟨lowerClosed,(prim_imp.comp (prim_guards.comp prim_support) prim_lower).to_comp,lowerClosed_correct⟩

end ProfiniteGraph.Coding
