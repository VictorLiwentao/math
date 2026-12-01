module

public import SolvedProblems.ProfiniteCoordinateTruth

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Nat.Partrec Encodable Denumerable
variable {A : Type*} [Primcodable A] {T : Tower}

theorem prim_allN : Primrec₂ allN := Code.primrec₂_prec.comp₂ (((Primrec.ofNat C).comp prim_numName).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_allS : Primrec₂ allS := Code.primrec₂_prec.comp₂ (((Primrec.ofNat C).comp prim_setName).comp₂ Primrec₂.left) Primrec₂.right
theorem prim_exN : Primrec₂ exN := Code.primrec_rfind'.comp₂ (prim_allN.comp₂ Primrec₂.left (Code.primrec_rfind'.comp₂ Primrec₂.right))
theorem prim_iffCode : Primrec₂ iffCode := Code.primrec₂_pair.comp₂ prim_imp prim_imp.swap
theorem prim_useOut (i : ℕ) : Primrec (useOutput i) :=
  prim_exN.comp (Primrec.const 1) (Code.primrec₂_pair.comp (Primrec.const _) Primrec.id)
theorem prim_productTerm : Primrec₂ productTerm := Primrec₂.mk (prim_exN.comp (Primrec.const 2) (prim_exN.comp (Primrec.const 3)
  (Code.primrec₂_pair.comp ((prim_useOut 2).comp Primrec.fst) (Code.primrec₂_pair.comp ((prim_useOut 3).comp Primrec.snd) (Primrec.const _)))))
theorem prim_inverseTerm : Primrec inverseTerm := prim_exN.comp (Primrec.const 2) (Code.primrec₂_pair.comp (prim_useOut 2) (Primrec.const _))

theorem prim_pathName : Primrec pathName := Primrec.nat_add.comp (Primrec.const 5) Primrec.id

theorem prim_atGraph (x y : Expr) : Primrec (fun s=>atGraph s x y) := by
  let e:=pair x y
  exact prim_exN.comp (Primrec.const e.bound) (Code.primrec₂_pair.comp (Primrec.const (e.valueCode e.bound (e.bound+1)))
    (Code.primrec₂_comp.comp (Primrec.const (label 3)) ((Primrec.ofNat C).comp (Primrec₂.natPair.comp (Primrec.const e.bound)
      (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))))))

theorem prim_pathCode : Primrec pathCode := by
  let n:=var 0;let a:=var 1;let b:=var 2
  have All (i : ℕ) {f : ℕ→C} (h : Primrec f) : Primrec (fun s=>allN i (f s)) := prim_allN.comp (Primrec.const i) h
  have Ex (i : ℕ) {f : ℕ→C} (h : Primrec f) : Primrec (fun s=>exN i (f s)) := prim_exN.comp (Primrec.const i) h
  have total := All 0 (Ex 1 (prim_atGraph n a))
  have unique := All 0 (All 1 (All 2 (prim_imp.comp (Code.primrec₂_pair.comp (prim_atGraph n a) (prim_atGraph n b)) (Primrec.const (equal a b)))))
  have bounded := All 0 (All 1 (prim_imp.comp (prim_atGraph n a) (Primrec.const (exN 2 (conj (atGraph 0 n b) (ltc 1 2 3))))))
  have coherent := All 0 (All 1 (All 2 (prim_imp.comp (Code.primrec₂_pair.comp (prim_atGraph (add n .one) a) (prim_atGraph n b)) (Primrec.const (atGraph 4 (pair n a) b)))))
  exact Code.primrec₂_pair.comp total (Code.primrec₂_pair.comp unique (Code.primrec₂_pair.comp bounded coherent))

theorem prim_termCode : Primrec termCode := by
  let k:=atGraph 1 (var 0) (var 1)
  let f (z : C×C×C×C):=productTerm z.2.2.1 z.2.2.2
  let g (z : C×C×C×C):=atGraph (pathName (val z.1)) (var 0) (var 1)
  let h (_ : C×C×C×C):=k
  let u (z : C×C):=inverseTerm z.2
  have H:=prim_treeFold k k k k (f:=f) (g:=g) (h:=h) (u:=u)
    (prim_productTerm.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    ((prim_atGraph ..).comp (prim_pathName.comp (Primrec.encode.comp Primrec.fst))) (Primrec.const k) (prim_inverseTerm.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,termCode,f,g,h,u,k]

theorem prim_termSupport : Primrec termSupport := by
  let f (z : C×C×ℕ×ℕ):=max z.2.2.1 z.2.2.2
  let g (z : C×C×ℕ×ℕ):=val z.1+1
  let h (_ : C×C×ℕ×ℕ):=0
  let u (z : C×ℕ):=z.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.encode.comp Primrec.fst)) (Primrec.const 0) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,termSupport,f,g,h,u]

theorem prim_groupEquality : Primrec₂ groupEquality := Primrec₂.mk
  (prim_allN.comp (Primrec.const 0) (prim_allN.comp (Primrec.const 1) (prim_iffCode.comp Primrec.fst Primrec.snd)))
theorem prim_upperBinder : Primrec₂ upperBinder := Primrec₂.mk (prim_allS.comp (prim_pathName.comp Primrec.fst)
  (prim_imp.comp ((prim_pathCode.comp prim_pathName).comp Primrec.fst) Primrec.snd))

theorem prim_upper : Primrec upper := by
  let f (z : C×C×C×C):=conj z.2.2.1 z.2.2.2
  let g (z : C×C×C×C):=groupEquality (termCode z.1) (termCode z.2.1)
  let h (z : C×C×C×C):=upperBinder (val z.1) z.2.2.2
  let u (z : C×C):=neg z.2
  have H:=prim_treeFold bottom top bottom bottom (f:=f) (g:=g) (h:=h) (u:=u)
    (Code.primrec₂_pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (prim_groupEquality.comp (prim_termCode.comp Primrec.fst) (prim_termCode.comp (Primrec.fst.comp Primrec.snd)))
    (prim_upperBinder.comp (Primrec.encode.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Code.primrec_rfind'.comp Primrec.snd)
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,upper,f,g,h,u]

theorem prim_groupSupport : Primrec groupSupport := by
  let f (z : C×C×ℕ×ℕ):=max z.2.2.1 z.2.2.2
  let g (z : C×C×ℕ×ℕ):=max (termSupport z.1) (termSupport z.2.1)
  let h (z : C×C×ℕ×ℕ):=z.2.2.2
  let u (z : C×ℕ):=z.2
  have H:=prim_treeFold 0 0 0 0 (f:=f) (g:=g) (h:=h) (u:=u)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_max.comp (prim_termSupport.comp Primrec.fst) (prim_termSupport.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.snd
  apply H.of_eq;intro c;induction c <;> simp_all [treeFold,groupSupport,f,g,h,u]

def pathGuards : ℕ→C | 0=>top | n+1=>conj (pathCode (pathName n)) (pathGuards n)
theorem prim_pathGuards : Primrec pathGuards := by
  apply (Primrec.nat_rec₁ top (Code.primrec₂_pair.comp₂ ((prim_pathCode.comp prim_pathName).comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change conj _ _=conj _ (pathGuards n);rw [ih]

end ProfiniteGraph.Coding
