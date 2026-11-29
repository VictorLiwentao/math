module

public import SolvedProblems.EdgeCoordinates

@[expose] public section

namespace EdgeAvoidance

def permute (R : Relation) : Relation := ⟨R.b,R.c,R.a,R.hb,R.hc,R.ha,by linarith [R.total]⟩
def flip (R : Relation) : Relation := ⟨R.a,R.c,R.b,R.ha,R.hc,R.hb,by linarith [R.total]⟩

theorem holds_perm (L : Labels) (R : Relation) (p q r : Edge) :
    holds L (permute R) q r p ↔ holds L R p q r := by
  dsimp [holds,permute]; constructor <;> intro h <;> linarith only [h]

theorem holds_flip (L : Labels) (R : Relation) (p q r : Edge) :
    holds L (flip R) p r q ↔ holds L R p q r := by
  dsimp [holds,flip]; constructor <;> intro h <;> linarith only [h]

def Bad (L : Labels) (p q r : Edge) :=
  ∃ R, Invariant L R ∧ holds L R p q r

theorem Bad.rot {L p q r} (bad : Bad L p q r) : Bad L q r p := by
  obtain ⟨R,inv,h⟩ := bad
  refine ⟨permute R,?_,(holds_perm ..).2 h⟩
  intro q' r' p' u v hu hv
  simpa only [holds_perm] using inv p' q' r' u v hu hv

theorem Bad.rev {L p q r} (bad : Bad L p q r) : Bad L p r q := by
  obtain ⟨R,inv,h⟩ := bad
  refine ⟨flip R,?_,(holds_flip ..).2 h⟩
  intro p' r' q' u v hu hv
  simpa only [holds_flip] using inv p' q' r' u v hu hv

theorem Invariant.spread {L : Labels} {R : Relation} (inv : Invariant L R)
    {p q r} (h : holds L R p q r) : law L R p q r :=
  fun u hu => (inv p q r id u strictMono_id hu).1 h

def outside (v : ℕ) (q r : Edge) := v ≠ q.1 ∧ v ≠ q.2 ∧ v ≠ r.1 ∧ v ≠ r.2
def leaf (p q r : Edge) := outside p.1 q r ∨ outside p.2 q r
def triangle (p q r : Edge) := p.1=q.1 ∧ p.2=r.1 ∧ q.2=r.2

theorem leaf_reject {L : Labels} (h : EqInvariant L) (nr : ¬ RowConstant L)
    (nc : ¬ ColConstant L) {p q r : Edge} (po : p.1 < p.2) (hl : leaf p q r) :
    ¬ Bad L p q r := by
  rintro ⟨R,inv,e⟩
  have fix (v : ℕ) (s : Edge) (h₁ : v ≠ s.1) (h₂ : v ≠ s.2) :
      lift (bump v) s = lift dbl s := by simp [lift,bump,dbl,h₁.symm,h₂.symm]
  have same (v : ℕ) (out : outside v q r) :
      val L (lift (bump v) p) = val L (lift dbl p) :=
    unchanged (inv.spread e) (bump_inc v) dbl_inc
      (congrArg (val L) (fix v q out.1 out.2.1))
      (congrArg (val L) (fix v r out.2.2.1 out.2.2.2))
  rcases hl with lf | rt
  · have eq := same _ lf
    have cmp := bump_inc p.1 po
    simp [bump,po.ne'] at cmp
    have diff : 2*p.1+1 = 2*p.1 ∨ ColConstant L := (col h cmp (dbl_inc po)).1 (by
      simpa [lift,val,dbl,bump,po.ne'] using eq)
    exact nc (diff.resolve_left (by omega))
  · have eq := same _ rt
    have cmp : dbl p.1 < 2*p.2+1 := by dsimp [dbl]; omega
    have diff : 2*p.2+1 = 2*p.2 ∨ RowConstant L := (row h cmp (dbl_inc po)).1 (by
      simpa [lift,val,dbl,bump,po.ne] using eq)
    exact nr (diff.resolve_left (by omega))

theorem triangle_reject {L : Labels} (h : EqInvariant L) (nr : ¬ RowConstant L)
    {p q r : Edge} (po : p.1 < p.2) (ro : r.1 < r.2) (tri : triangle p q r) :
    ¬ Bad L p q r := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,k⟩ := q
  obtain ⟨b,c⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := tri
  rintro ⟨R,inv,tr⟩
  have all (x y z : ℕ) (xy : x < y) (yz : y < z) :
      R.a*L x y+R.b*L x z+R.c*L y z=0 :=
    (inv (0,1) (0,2) (1,2) (triple i j k) (triple x y z) (triple_inc po ro)
      (triple_inc xy yz)).1 tr
  let D (v : ℕ) := L v 3 - L v 4
  have rel (v w : ℕ) (vw : v < w) (w3 : w < 3) : R.b*D v+R.c*D w=0 := by
    dsimp [D]
    linarith only [all v w 3 vw w3,all v w 4 vw (by omega)]
  have e₀ := rel 0 1 (by decide) (by decide)
  have e₁ := rel 0 2 (by decide) (by decide)
  have e₂ := rel 1 2 (by decide) (by decide)
  have eq : D 1 = D 2 := mul_left_cancel₀ R.hc (by linarith only [e₀,e₁])
  rw [eq] at e₂
  have prod : (R.b+R.c)*D 2=0 := by linarith only [e₂]
  have nz : R.b+R.c ≠ 0 := fun he => R.ha (by linarith [R.total])
  have zero := (mul_eq_zero.mp prod).resolve_left nz
  exact nr (((row h (i := 2) (j := 3) (k := 4) (by decide) (by decide)).1
    (sub_eq_zero.mp zero)).resolve_left (by decide))

theorem patterns {p q r : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    leaf p q r ∨ leaf q r p ∨ leaf r p q ∨
    triangle p q r ∨ triangle p r q ∨ triangle q p r ∨
    triangle q r p ∨ triangle r p q ∨ triangle r q p := by
  by_cases hp : leaf p q r
  · exact Or.inl hp
  by_cases hq : leaf q r p
  · exact Or.inr (Or.inl hq)
  by_cases hr : leaf r p q
  · exact Or.inr (Or.inr (Or.inl hr))
  apply Or.inr; apply Or.inr; apply Or.inr
  have tied {s t w : Edge} (so : s.1 < s.2) (to' : t.1 < t.2) (wo : w.1 < w.2)
      (st : s ≠ t) (fst : s.1 = t.1) (hs : ¬ leaf s t w) (ht : ¬ leaf t w s) :
      triangle s t w ∨ triangle t s w := by
    have last : s.2 ≠ t.2 := fun e => st (Prod.ext fst e)
    have es := fun z => hs (Or.inr z)
    have et := fun z => ht (Or.inr z)
    dsimp only [outside] at es et
    have a : s.2 = w.1 ∨ s.2 = w.2 := by
      by_contra! e
      exact es ⟨by omega,last,e.1,e.2⟩
    have b : t.2 = w.1 ∨ t.2 = w.2 := by
      by_contra! e
      exact et ⟨e.1,e.2,by omega,last.symm⟩
    dsimp [triangle]
    omega
  have first (s t w : Edge) (ts : s.1 < t.1) (ws : s.1 < w.1)
      (to' : t.1 < t.2) (wo : w.1 < w.2) : leaf s t w :=
    Or.inl ⟨ts.ne,(ts.trans to').ne,ws.ne,(ws.trans wo).ne⟩
  by_cases t : p.1 = q.1
  · rcases tied po qo ro pq t hp hq with a | a <;> simp [a]
  by_cases u : q.1 = r.1
  · rcases tied qo ro po qr u hq hr with a | a <;> simp [a]
  by_cases v : r.1 = p.1
  · rcases tied ro po qo pr.symm v hr hp with a | a <;> simp [a]
  exfalso
  by_cases a : p.1 < q.1
  · by_cases b : p.1 < r.1
    · exact hp (first _ _ _ a b qo ro)
    · exact hr (first _ _ _ (by omega) (by omega) po qo)
  · by_cases b : q.1 < r.1
    · exact hq (first _ _ _ b (by omega) ro po)
    · exact hr (first _ _ _ (by omega) (by omega) po qo)

theorem no_law {L : Labels} (eqI : EqInvariant L) {R : Relation} (inv : Invariant L R)
    {p q r : Edge} (po : p.1 < p.2) (qo : q.1 < q.2) (ro : r.1 < r.2)
    (pq : val L p ≠ val L q) (pr : val L p ≠ val L r) (qr : val L q ≠ val L r) :
    ¬ holds L R p q r := by
  intro posed
  by_cases hr : RowConstant L
  · exact first_reject eqI po qo ro hr pq pr (inv.spread posed)
  by_cases hc : ColConstant L
  · exact last_reject eqI po qo ro hc pq pr (inv.spread posed)
  have b : Bad L p q r := ⟨R,inv,posed⟩
  rcases patterns po qo ro (fun e => pq (congrArg _ e)) (fun e => pr (congrArg _ e))
      (fun e => qr (congrArg _ e)) with l | l | l | tr | tr | tr | tr | tr | tr
  · exact leaf_reject eqI hr hc po l b
  · exact leaf_reject eqI hr hc qo l b.rot
  · exact leaf_reject eqI hr hc ro l b.rot.rot
  · exact triangle_reject eqI hr po ro tr b
  · exact triangle_reject eqI hr po qo tr b.rev
  · exact triangle_reject eqI hr qo ro tr b.rev.rot.rot
  · exact triangle_reject eqI hr qo po tr b.rot
  · exact triangle_reject eqI hr ro qo tr b.rot.rot
  · exact triangle_reject eqI hr ro po tr b.rev.rot

end EdgeAvoidance
