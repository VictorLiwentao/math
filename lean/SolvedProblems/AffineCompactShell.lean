module

public import SolvedProblems.AffineCompactWords

public section
namespace AffineCompact

variable {A : Type u} [LinearOrder A]

omit [LinearOrder A] in
/-- The part before the first retained letter contains no other retained letter. -/
private theorem omitted_prefix (keep : A → Bool) (a : A) (p q r : List A)
    (nd : (p ++ a :: q).Nodup) (eq : (p ++ a :: q).filter keep = a :: r) :
    ∀ x ∈ p, keep x = false := by
  induction p with
  | nil => simp
  | cons b p ih =>
    change (b :: (p ++ a :: q)).Nodup at nd
    by_cases hb : keep b = true
    · have eq' : b :: (p ++ a :: q).filter keep = a :: r := by simpa [hb] using eq
      have hba := (List.cons.inj eq').1
      exact (nd.notMem (hba ▸ (by simp))).elim
    · have eq' : (p ++ a :: q).filter keep = a :: r := by simpa [hb] using eq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Bool.eq_false_iff.mpr hb
      · exact ih (List.nodup_cons.mp nd).2 eq' x hp

/-- Between a larger first point and a smaller endpoint lies an adjacent
descent. Here every possible left endpoint is outside the retained subword. -/
private theorem find_descent (keep : A → Bool) {a b : A} (ab : a < b)
    (p q : List A) (outside : ∀ x ∈ b :: p, keep x = false) :
    ∃ (s : List A) (x y : A) (t : List A), b :: (p ++ a :: q) = s ++ x :: y :: t ∧
      y < x ∧ keep x = false := by
  induction p generalizing b with
  | nil => exact ⟨[], b, a, q, rfl, ab, outside b List.mem_cons_self⟩
  | cons c p ih =>
    by_cases cb : c < b
    · exact ⟨[], b, c, p ++ a :: q, rfl, cb, outside b List.mem_cons_self⟩
    · obtain ⟨s,x,y,t,eq,hy,hx⟩ := ih (lt_of_lt_of_le ab (le_of_not_gt cb))
        (fun z hz => outside z (List.mem_cons_of_mem _ hz))
      exact ⟨b :: s, x, y, t, congrArg (b :: ·) eq, hy, hx⟩

private theorem swap_respects {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (s t : List A) (x y : A) (hyx : y < x)
    (old : (s ++ x :: y :: t).Pairwise (fun a b => ¬ P b a)) :
    (s ++ y :: x :: t).Pairwise (fun a b => ¬ P b a) := by
  obtain ⟨hs,ht,cross⟩ := List.pairwise_append.mp old
  obtain ⟨xt,yt,tt⟩ := (show (∀ z ∈ y :: t, ¬ P z x) ∧ (∀ z ∈ t, ¬ P z y) ∧
      t.Pairwise (fun a b => ¬ P b a) by simpa only [List.pairwise_cons] using ht)
  apply List.pairwise_append.mpr
  refine ⟨hs, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,tt⟩⟩, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fun h => (lt_asymm hyx) (lext h)
    · exact yt _ hz
  · exact fun z hz => xt z (List.mem_cons_of_mem _ hz)
  · intro a ha b hb
    exact cross a ha b ((List.Perm.swap x y t).subset hb)

private theorem prefix_lt (s : List A) (x y : A) (t : List A) (hyx : y < x) :
    s ++ y :: x :: t < s ++ x :: y :: t := by
  induction s with
  | nil => exact List.cons_lt_cons_iff.mpr (Or.inl hyx)
  | cons _ _ ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

/-- If an earlier linear extension agrees on a retained subword, a single
omitted letter can be moved to obtain an earlier linear extension. The lexicographic
reference order extends P; it need not be the auxiliary order in the manuscript. -/
private theorem word_shell {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (keep : A → Bool) (u w : List A) (pe : u.Perm w) (nd : w.Nodup)
    (pu : u.Pairwise (fun a b => ¬ P b a)) (pw : w.Pairwise (fun a b => ¬ P b a))
    (lt : u < w) (same : u.filter keep = w.filter keep) :
    ∃ (v : List A) (x : A), v.Perm w ∧ v.Pairwise (fun a b => ¬ P b a) ∧ v < w ∧
      keep x = false ∧ v.filter (· != x) = w.filter (· != x) := by
  induction u generalizing w with
  | nil =>
    have wn := pe.nil_eq
    subst w
    exact (lt_irrefl _ lt).elim
  | cons a us ih =>
    cases w with
    | nil => exact (List.not_mem_nil (pe.subset List.mem_cons_self)).elim
    | cons b ws =>
      rcases List.cons_lt_cons_iff.mp lt with ab | ⟨eq,tailLt⟩
      · have ane : a ≠ b := ne_of_lt ab
        have ain : a ∈ b :: ws := pe.subset List.mem_cons_self
        by_cases ka : keep a = true
        · obtain ⟨p,q,hws⟩ := List.append_of_mem ((List.mem_cons.mp ain).resolve_left ane)
          subst ws
          have kept : (b :: (p ++ a :: q)).filter keep = a :: us.filter keep := by
            simpa [ka] using same.symm
          have outside := omitted_prefix keep a (b :: p) q (us.filter keep) nd kept
          obtain ⟨s,x,y,t,eq,hyx,kx⟩ := find_descent keep ab p q outside
          rw [eq] at pw ⊢
          refine ⟨s ++ y :: x :: t, x, (List.Perm.swap x y t).append_left s,
            swap_respects (P := P) lext s t x y hyx pw, prefix_lt s x y t hyx, kx, ?_⟩
          simp [List.filter_append, ne_of_lt hyx]
        · let rest := (b :: ws).erase a
          have pv : (a :: rest).Perm (b :: ws) := (List.perm_cons_erase ain).symm
          have restPerm : rest.Perm us := (pv.trans pe.symm).cons_inv
          have ok : (a :: rest).Pairwise (fun a b => ¬ P b a) :=
            List.pairwise_cons.mpr ⟨fun z hz => (List.pairwise_cons.mp pu).1 z (restPerm.subset hz),
              pw.sublist List.erase_sublist⟩
          refine ⟨a :: rest, a, pv, ok, List.cons_lt_cons_iff.mpr (Or.inl ab),
            Bool.eq_false_iff.mpr ka, ?_⟩
          change (a :: (b :: ws).erase a).filter (· != a) = (b :: ws).filter (· != a)
          simp [nd.erase_eq_filter, List.filter_filter]
      · subst b
        have eq' : us.filter keep = ws.filter keep := by
          by_cases k : keep a = true <;> simpa [k] using same
        obtain ⟨v,x,pv,ok,vlt,kx,fx⟩ := ih ws pe.cons_inv (List.nodup_cons.mp nd).2
          (List.pairwise_cons.mp pu).2 (List.pairwise_cons.mp pw).2 tailLt eq'
        refine ⟨a :: v, x, pv.cons _, List.pairwise_cons.mpr ⟨?_,ok⟩,
          List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,vlt⟩), kx, ?_⟩
        · exact fun z hz => (List.pairwise_cons.mp pw).1 z (pv.subset hz)
        · by_cases h : a = x <;> simp [h,fx]

private theorem descending_shell {W I : Type*} [LinearOrder W] {F : I → Type*}
    {R : I → I → Type*} (D : Deletions W I F R)
    (localShell : ∀ u w : W, u < w → ∀ i j, i ≠ j →
      D.left i j (D.face i u) = D.left i j (D.face i w) →
      ∃ v : W, v < w ∧ (D.face i v = D.face i w ∨ D.face j v = D.face j w))
    (l : List W) (sorted : l.Pairwise (· > ·))
    (down : ∀ w ∈ l, ∀ v, v < w → v ∈ l) : D.Shelled l := by
  induction l with
  | nil => trivial
  | cons w l ih =>
    have before := List.pairwise_cons.mp sorted
    constructor
    · intro u hu i j ne eq
      obtain ⟨v,hv,h⟩ := localShell u w (before.1 u hu) i j ne eq
      have hvl := (List.mem_cons.mp (down w List.mem_cons_self v hv)).resolve_left hv.ne
      exact h.elim (fun h => Or.inl ⟨v,hvl,h⟩) (fun h => Or.inr ⟨v,hvl,h⟩)
    · apply ih before.2
      intro u hu v hv
      exact (List.mem_cons.mp (down u (List.mem_cons_of_mem _ hu) v hv)).resolve_left
        (lt_trans hv (before.1 _ hu)).ne

/-- The complex of linear-extension words admits the ridge shelling used for
integer marginal lifting, for every finite induced poset. -/
theorem linear_extension_shell {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (S : Finset A) : ∃ l : List (Word P S), (∀ w, w ∈ l) ∧ (wordDeletions P S).Shelled l := by
  classical
  let _ := LinearOrder.lift' (fun w : Word P S => w.letters) (fun _ _ => Word.ext)
  let l := (Finset.univ : Finset (Word P S)).sort (· ≥ ·)
  have all_mem (w : Word P S) : w ∈ l  := by simp [l]
  refine ⟨l, all_mem, descending_shell _ ?_ l Finset.univ.sortedGT_sort.pairwise
    (fun _ _ v _ => all_mem v)⟩
  intro u w lt i j _ agree
  let keep := fun a => (a != j.val) && (a != i.val)
  have same : u.letters.filter keep = w.letters.filter keep := by
    simpa [wordDeletions, Word.drop, List.filter_filter, keep] using agree
  have pe : u.letters.Perm w.letters := (List.perm_ext_iff_of_nodup u.nodup w.nodup).mpr
    (fun x => (u.support x).trans (w.support x).symm)
  obtain ⟨v,x,pv,hv,vlt,kx,eq⟩ := word_shell (P := P) lext keep u.letters w.letters pe w.nodup
    u.respects w.respects lt same
  let z : Word P S := ⟨v, pv.nodup_iff.mpr w.nodup, fun a => pv.mem_iff.trans (w.support a), hv⟩
  refine ⟨z,vlt,?_⟩
  have e : x = j.val ∨ x = i.val := by
    by_cases hj : x = j.val
    · exact Or.inl hj
    · right
      by_contra hi
      simp [keep,hj,hi] at kx
  rcases e with e | e
  · subst x
    exact Or.inr (Word.ext eq)
  · subst x
    exact Or.inl (Word.ext eq)

end AffineCompact
