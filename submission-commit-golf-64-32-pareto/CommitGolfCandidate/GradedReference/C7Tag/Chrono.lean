import CommitGolfCandidate.GradedReference.C7Tag.Static
import CommitGolfCandidate.GradedReference.C7Tag.Fibre
/-! C7 retagged copy of `GradedParent.C2LCore.Chrono` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C2-L standalone `Chrono`: chronology, backward links and the bad-reply sets

A cache is a newest-first list of distinct compression rows. `Safe` is checked at every prefix:
a fresh key, a reply that is not a full-output collision, no backward link (the reply is not the
left half of any earlier key or of the current key — a conservative enlargement of the C1 `Back`
event, which only needs continuation keys), and no static `GradedTreeWitness`.

Main results:
* `chain_new_or_old` — the chronology lemma: outside `Back`, a chain that is complete after a
  fresh query is either already complete, or it ends at the fresh key, its endpoint is the fresh
  reply, and its completion was determined by the old cache and the key (`Completes`).
* `completes_extend` — conversely a predicted completion really yields a new distinct root.
* `unsafe_bad` — every reply that leaves the safe region lies in an explicit target set
  (`BadReply`) determined by the old cache and the fresh key only. -/
namespace GradedParent.C2.T
open Finset

abbrev Cache := List (Key × State)

def keys (L : Cache) : List Key := L.map Prod.fst
def outputs (L : Cache) : List State := L.map Prod.snd

/-- Lookup with a default value (newest first). -/
def look : Cache → Key → State
  | [], _ => 0
  | (a, v) :: L, x => if a = x then v else look L x

def Safe : Cache → Prop
  | [] => True
  | (x, y) :: L => Safe L ∧ x ∉ keys L ∧ y ∉ outputs L ∧ y ∉ (x :: keys L).map leftHalf ∧
      ¬ GradedTreeWitness ((x, y) :: L)

theorem keys_cons (x : Key) (y : State) (L : Cache) : keys ((x, y) :: L) = x :: keys L := rfl

theorem mem_keys {L : Cache} {x : Key} {y : State} (m : row L x y) : x ∈ keys L :=
  List.mem_map.mpr ⟨(x, y), m, rfl⟩

theorem mem_outputs {L : Cache} {x : Key} {y : State} (m : row L x y) : y ∈ outputs L :=
  List.mem_map.mpr ⟨(x, y), m, rfl⟩

theorem row_cons {L : Cache} {x z : Key} {y a : State} :
    row ((x, y) :: L) z a ↔ (z = x ∧ a = y) ∨ row L z a := by
  unfold row
  rw [List.mem_cons, Prod.mk.injEq]

theorem row_nil {z : Key} {a : State} : ¬ row ([] : Cache) z a := by
  unfold row; simp

theorem safe_tail {L : Cache} {x : Key} {y : State} (s : Safe ((x, y) :: L)) : Safe L := s.1

theorem safe_consistent {L : Cache} (s : Safe L) : consistent L := by
  induction L with
  | nil => intro x a c ha; exact (row_nil ha).elim
  | cons p L ih =>
    obtain ⟨x', y'⟩ := p
    obtain ⟨sL, fresh, _, _, _⟩ := s
    intro x a c ha hc
    rcases row_cons.mp ha with ⟨ex, ea⟩ | ha <;> rcases row_cons.mp hc with ⟨ex', ec⟩ | hc
    · rw [ea, ec]
    · exact (fresh (ex ▸ mem_keys hc)).elim
    · exact (fresh (ex' ▸ mem_keys ha)).elim
    · exact ih sL x a c ha hc

theorem safe_noFull {L : Cache} (s : Safe L) : noFullCollision L := by
  induction L with
  | nil => intro x z a ha; exact (row_nil ha).elim
  | cons p L ih =>
    obtain ⟨x', y'⟩ := p
    obtain ⟨sL, _, out, _, _⟩ := s
    intro x z a ha hz
    rcases row_cons.mp ha with ⟨ex, ea⟩ | ha <;> rcases row_cons.mp hz with ⟨ez, ez'⟩ | hz
    · rw [ex, ez]
    · exact (out (ea ▸ mem_outputs hz)).elim
    · exact (out (ez' ▸ mem_outputs ha)).elim
    · exact ih sL x z a ha hz

theorem noFull_cons {L : Cache} {x : Key} {y : State} (nc : noFullCollision L) (out : y ∉ outputs L) :
    noFullCollision ((x, y) :: L) := by
  intro x1 x2 a h1 h2
  rcases row_cons.mp h1 with ⟨e1, f1⟩ | h1 <;> rcases row_cons.mp h2 with ⟨e2, f2⟩ | h2
  · rw [e1, e2]
  · exact (out (f1 ▸ mem_outputs h2)).elim
  · exact (out (f2 ▸ mem_outputs h1)).elim
  · exact nc _ _ _ h1 h2

theorem noWitness_nil : ¬ GradedTreeWitness ([] : Cache) := by
  rintro (⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨h, _, _, _, _, ⟨_, f, cv, _⟩, _⟩)
  · exact row_nil hx
  · exact row_nil hx
  · exact row_nil hx
  · exact row_nil (cv 0 (k_pos h))

theorem safe_noWitness {L : Cache} (s : Safe L) : ¬ GradedTreeWitness L := by
  cases L with
  | nil => exact noWitness_nil
  | cons p L => obtain ⟨x, y⟩ := p; exact s.2.2.2.2

theorem safe_nodup {L : Cache} (s : Safe L) : (keys L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons p L ih =>
    obtain ⟨x, y⟩ := p
    rw [keys_cons]
    exact List.nodup_cons.mpr ⟨s.2.1, ih s.1⟩

theorem look_eq {L : Cache} (s : Safe L) {x : Key} {v : State} (m : row L x v) : look L x = v := by
  induction L with
  | nil => exact (row_nil m).elim
  | cons p L ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨sL, fresh, _, _, _⟩ := s
    unfold look
    rcases row_cons.mp m with ⟨ex, ev⟩ | m
    · rw [if_pos ex.symm, ev]
    · have ne : a ≠ x := fun e => fresh (e ▸ mem_keys m)
      rw [if_neg ne]
      exact ih sL m

/-- Determinism of chain keys up to and including index `n` under a common cover. -/
theorem keyAt_eq_of_covers {rows : Cache} {f g : Key → State} {h : H} {r : Key} {n : Nat}
    (co : consistent rows) (cf : covers rows f h r n) (cg : covers rows g h r n) :
    ∀ i ≤ n, keyAt f h r i = keyAt g h r i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have same := ih (by omega)
    have v := cg i (by omega)
    rw [← same] at v
    have out := co _ _ _ (cf i (by omega)) v
    simp only [keyAt]
    rw [out, same]

/-- With `look` the canonical cover of any complete chain is recovered from the cache. -/
theorem look_covers {L : Cache} (s : Safe L) {f : Key → State} {h : H} {r : Key} {n : Nat}
    (cv : covers L f h r n) : covers L (look L) h r n ∧ ∀ i ≤ n, keyAt (look L) h r i = keyAt f h r i := by
  have agree : ∀ i ≤ n, keyAt (look L) h r i = keyAt f h r i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      simp only [keyAt]
      rw [ih (by omega), look_eq s (cv i (by omega))]
  refine ⟨fun i hi => ?_, agree⟩
  rw [agree i hi.le, look_eq s (cv i hi)]
  exact cv i hi

/-- The fresh key `x` would complete a height-`h` chain given only the old cache. -/
def Completes (L : Cache) (x : Key) (h : H) : Prop :=
  ∃ (r : Key) (f : Key → State), First h r ∧ covers L f h r (k h - 1) ∧ keyAt f h r (k h - 1) = x

/-- Outside a backward link, a chain covered after the fresh query never meets the fresh key
before its last position. -/
theorem early_not_fresh {L : Cache} {x : Key} {y : State} (fresh : x ∉ keys L)
    (noBack : y ∉ (x :: keys L).map leftHalf) {f : Key → State} {h : H} {r : Key} {n : ℕ}
    (cv : covers ((x, y) :: L) f h r n) {i : ℕ} (hi : i + 1 < n) : keyAt f h r i ≠ x := by
  intro e
  have r1 := cv i (by omega)
  rw [e] at r1
  have fx : f x = y := by
    rcases row_cons.mp r1 with ⟨_, h1⟩ | h1
    · exact h1
    · exact (fresh (mem_keys h1)).elim
  have r2 := cv (i + 1) hi
  have key2 : keyAt f h r (i + 1) = cont h y := by
    show cont h (f (keyAt f h r i)) = cont h y
    rw [e, fx]
  have mem2 : keyAt f h r (i + 1) ∈ x :: keys L := by
    rcases row_cons.mp r2 with ⟨h2, _⟩ | h2
    · exact List.mem_cons.mpr (Or.inl h2)
    · exact List.mem_cons_of_mem _ (mem_keys h2)
  apply noBack
  rw [List.mem_map]
  exact ⟨_, mem2, by rw [key2, cont_left]⟩

/-- **Chronology lemma.** -/
theorem chain_new_or_old {L : Cache} {x : Key} {y : State} (fresh : x ∉ keys L)
    (noBack : y ∉ (x :: keys L).map leftHalf) {h : H} {r : Key} {e : State}
    (c : CompleteChain ((x, y) :: L) h r e) :
    CompleteChain L h r e ∨
      (e = y ∧ Completes L x h ∧ ∃ f, covers ((x, y) :: L) f h r (k h) ∧ keyAt f h r (k h - 1) = x) := by
  obtain ⟨fr, f, cv, fin⟩ := c
  have kp := k_pos h
  by_cases hit : keyAt f h r (k h - 1) = x
  · right
    have rl := cv (k h - 1) (by omega)
    rw [hit] at rl
    have fx : f x = y := by
      rcases row_cons.mp rl with ⟨_, h1⟩ | h1
      · exact h1
      · exact (fresh (mem_keys h1)).elim
    refine ⟨by rw [fin, hit, fx], ⟨r, f, fr, fun i hi => ?_, hit⟩, f, cv, hit⟩
    have ri := cv i (by omega)
    rcases row_cons.mp ri with ⟨e1, _⟩ | ri
    · exact (early_not_fresh fresh noBack cv (by omega) e1).elim
    · exact ri
  · left
    refine ⟨fr, f, fun i hi => ?_, fin⟩
    have ri := cv i hi
    rcases row_cons.mp ri with ⟨e1, _⟩ | ri
    · exfalso
      by_cases last : i = k h - 1
      · exact hit (last ▸ e1)
      · exact early_not_fresh fresh noBack cv (by omega) e1
    · exact ri

/-- A predicted completion yields a complete chain with a root that was not complete before. -/
theorem completes_extend {L : Cache} {x : Key} (y : State) (co : consistent L) (fresh : x ∉ keys L)
    {h : H} (cx : Completes L x h) :
    ∃ r, CompleteChain ((x, y) :: L) h r y ∧ r ∈ keys ((x, y) :: L) ∧ ¬ ∃ e, CompleteChain L h r e := by
  classical
  obtain ⟨r, f, fr, cv, last⟩ := cx
  have kp := k_pos h
  set f' := Function.update f x y with hf'
  have agree : ∀ i, i ≤ k h - 1 → keyAt f' h r i = keyAt f h r i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have ne : keyAt f h r i ≠ x := fun e => fresh (e ▸ mem_keys (cv i (by omega)))
      simp only [keyAt]
      rw [ih (by omega), hf', Function.update_of_ne ne]
  have cv' : covers ((x, y) :: L) f' h r (k h) := by
    intro i hi
    by_cases lastI : i = k h - 1
    · rw [lastI, agree _ le_rfl, last, hf', Function.update_self]
      exact List.mem_cons_self
    · have hi' : i < k h - 1 := by omega
      have ne : keyAt f h r i ≠ x := fun e => fresh (e ▸ mem_keys (cv i hi'))
      rw [agree i (by omega), hf', Function.update_of_ne ne]
      exact List.mem_cons_of_mem _ (cv i hi')
  refine ⟨r, ⟨fr, f', cv', ?_⟩, mem_keys (cv' 0 kp), ?_⟩
  · rw [agree _ le_rfl, last, hf', Function.update_self]
  · rintro ⟨e, _, g, cg, _⟩
    have eqk := keyAt_eq_of_covers co cv (fun i hi => cg i (by omega)) (k h - 1) le_rfl
    rw [last] at eqk
    exact fresh (eqk ▸ mem_keys (cg (k h - 1) (by omega)))

/-- Replies that can make a safe cache unsafe, described from the old cache and the key only. -/
def BadReply (L : Cache) (x : Key) (y : State) : Prop :=
  y ∈ outputs L ∨ y ∈ (x :: keys L).map leftHalf ∨
  (U x ∧ ∃ z c, row L z c ∧ U z ∧ low 239 y = low 239 c) ∨
  (∃ z c, row L z c ∧ ¬ (U x ∧ U z) ∧ low 240 y = low 240 c) ∨
  (∃ z c, row L z c ∧ mid240 y = mid240 c) ∨
  (∃ h, Completes L x h ∧ ∃ s c, CompleteChain L h s c ∧ low (b h) y = low (b h) c)

theorem unsafe_bad {L : Cache} {x : Key} {y : State} (s : Safe L) (fresh : x ∉ keys L)
    (uns : ¬ Safe ((x, y) :: L)) : BadReply L x y := by
  by_cases o : y ∈ outputs L
  · exact Or.inl o
  by_cases bk : y ∈ (x :: keys L).map leftHalf
  · exact Or.inr (Or.inl bk)
  have w : GradedTreeWitness ((x, y) :: L) := by
    by_contra nw
    exact uns ⟨s, fresh, o, bk, nw⟩
  have nwL := safe_noWitness s
  right; right
  rcases w with ⟨x1, x2, a, c, r1, r2, ne, u1, u2, eq⟩ | ⟨x1, x2, a, c, r1, r2, ne, eq⟩ |
      ⟨x1, x2, a, c, r1, r2, ne, eq⟩ | ⟨h, r, s', a, c, cr, cs, ne, eq⟩
  · rcases row_cons.mp r1 with ⟨e1, f1⟩ | r1 <;> rcases row_cons.mp r2 with ⟨e2, f2⟩ | r2
    · exact (ne (e1.trans e2.symm)).elim
    · rw [e1] at u1; rw [f1] at eq
      exact Or.inl ⟨u1, x2, c, r2, u2, eq⟩
    · rw [e2] at u2; rw [f2] at eq
      exact Or.inl ⟨u2, x1, a, r1, u1, eq.symm⟩
    · exact (nwL (Or.inl ⟨x1, x2, a, c, r1, r2, ne, u1, u2, eq⟩)).elim
  · rcases row_cons.mp r1 with ⟨e1, f1⟩ | r1 <;> rcases row_cons.mp r2 with ⟨e2, f2⟩ | r2
    · exact (ne (e1.trans e2.symm)).elim
    · rw [f1] at eq
      by_cases both : U x ∧ U x2
      · exact Or.inl ⟨both.1, x2, c, r2, both.2, low_mono (by norm_num) eq⟩
      · exact Or.inr (Or.inl ⟨x2, c, r2, both, eq⟩)
    · rw [f2] at eq
      by_cases both : U x ∧ U x1
      · exact Or.inl ⟨both.1, x1, a, r1, both.2, low_mono (by norm_num) eq.symm⟩
      · exact Or.inr (Or.inl ⟨x1, a, r1, both, eq.symm⟩)
    · exact (nwL (Or.inr (Or.inl ⟨x1, x2, a, c, r1, r2, ne, eq⟩))).elim
  · rcases row_cons.mp r1 with ⟨e1, f1⟩ | r1 <;> rcases row_cons.mp r2 with ⟨e2, f2⟩ | r2
    · exact (ne (e1.trans e2.symm)).elim
    · rw [f1] at eq
      exact Or.inr (Or.inr (Or.inl ⟨x2, c, r2, eq⟩))
    · rw [f2] at eq
      exact Or.inr (Or.inr (Or.inl ⟨x1, a, r1, eq.symm⟩))
    · exact (nwL (Or.inr (Or.inr (Or.inl ⟨x1, x2, a, c, r1, r2, ne, eq⟩)))).elim
  · rcases chain_new_or_old fresh bk cr with cr' | ⟨ea, cxr, f, cvf, lf⟩ <;>
      rcases chain_new_or_old fresh bk cs with cs' | ⟨ec, cxs, g, cvg, lg⟩
    · exact (nwL (Or.inr (Or.inr (Or.inr ⟨h, r, s', a, c, cr', cs', ne, eq⟩)))).elim
    · rw [ec] at eq
      exact Or.inr (Or.inr (Or.inr ⟨h, cxs, r, a, cr', eq.symm⟩))
    · rw [ea] at eq
      exact Or.inr (Or.inr (Or.inr ⟨h, cxr, s', c, cs', eq⟩))
    · exfalso
      have nc : noFullCollision ((x, y) :: L) := noFull_cons (safe_noFull s) o
      have kp := k_pos h
      obtain ⟨rs, _⟩ := shared_key nc cr.1 cs.1 cvf cvg (k h - 1) (k h - 1) (by omega) (by omega)
        (lf.trans lg.symm)
      exact ne rs

#print axioms chain_new_or_old
#print axioms completes_extend
#print axioms unsafe_bad
end GradedParent.C2.T
