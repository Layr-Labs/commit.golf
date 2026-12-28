import CommitGolfCandidate.GradedReference.C7Tag.Formats
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! C7 retagged copy of `GradedParent.C2LCore.Static` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! C2-L standalone `Static`: port of the C2 draft `C2Static` with official `PublicRow` compression
rows replaced by standalone pairs `(input, reply) : Key × State`. Proof bodies are the draft's,
except where a C2-L repair note says otherwise. The official-only `GradedReplayEvidence`,
`replay_mono` and `old_leaf_event_embeds` (which need `C3PPermWitness`, `C3PReplayEvidence`)
are NOT ported; they remain open against the pinned sources. -/
namespace GradedParent.C2.T

def row (rows : List (Key × State)) (x : Key) (y : State) : Prop :=
  (x, y) ∈ rows

def consistent (rows : List (Key × State)) : Prop :=
  ∀ x a c, row rows x a → row rows x c → a = c

def noFullCollision (rows : List (Key × State)) : Prop :=
  ∀ x z a, row rows x a → row rows z a → x = z

def keyAt (f : Key → State) (h : H) (r : Key) : Nat → Key
  | 0 => r
  | n+1 => cont h (f (keyAt f h r n))

def covers (rows : List (Key × State)) (f : Key → State) (h : H) (r : Key) (n : Nat) : Prop :=
  ∀ i < n, row rows (keyAt f h r i) (f (keyAt f h r i))

def CompleteChain (rows : List (Key × State)) (h : H) (r : Key) (final : State) : Prop :=
  First h r ∧ ∃ f : Key → State, covers rows f h r (k h) ∧
    final = f (keyAt f h r (k h - 1))

theorem complete_mono {a c : List (Key × State)} (inc : ∀ v ∈ a, v ∈ c)
    {h : H} {r : Key} {y : State} (w : CompleteChain a h r y) : CompleteChain c h r y := by
  obtain ⟨hf, f, cv, fin⟩ := w
  exact ⟨hf, f, fun i hi => inc _ (cv i hi), fin⟩

theorem consistent_keyAt {rows : List (Key × State)} {f g : Key → State} {h : H} {r : Key} {n : Nat}
    (co : consistent rows) (cf : covers rows f h r n) (cg : covers rows g h r n)
    (i : Nat) (hi : i < n) : keyAt f h r i = keyAt g h r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : i < n := by omega
    have same := ih hp
    have v := cg i hp
    rw [← same] at v
    have sameOut := co _ _ _ (cf i hp) v
    -- C2-L repair (R1): the draft's `simp only [keyAt, same, sameOut]` rewrites `same` first,
    -- after which `sameOut` no longer matches; rewrite in the correct order.
    simp only [keyAt]
    rw [sameOut, same]

theorem keyAt_class {f : Key → State} {h : H} {r : Key} (hf : First h r) (i : Nat) :
    InHeight h (keyAt f h r i) := by
  cases i with
  | zero => exact Or.inl hf
  | succ i => exact Or.inr (cont_class h _)

theorem complete_final_unique {rows : List (Key × State)} {h : H} {r : Key} {y z : State}
    (co : consistent rows) (a : CompleteChain rows h r y) (c : CompleteChain rows h r z) : y = z := by
  obtain ⟨_, f, cf, rfl⟩ := a
  obtain ⟨_, g, cg, rfl⟩ := c
  have kp : 0 < k h := by fin_cases h <;> decide
  have i : k h - 1 < k h := by omega
  have same := consistent_keyAt co cf cg (k h - 1) i
  have cr := cg (k h - 1) i
  rw [← same] at cr
  -- C2-L repair (R2): the goal still mentions `keyAt g`; rewrite it as well.
  rw [← same]
  exact co _ _ _ (cf (k h - 1) i) cr

-- Backwards induction from any shared query, not just a shared endpoint.
-- The no-collision hypothesis only covers actual recorded rows.
theorem shared_key {rows : List (Key × State)} {f g : Key → State} {h : H} {r s : Key} {n : Nat}
    (nc : noFullCollision rows) (fr : First h r) (fs : First h s)
    (cf : covers rows f h r n) (cg : covers rows g h s n)
    (i j : Nat) (hi : i < n) (hj : j < n)
    (eq : keyAt f h r i = keyAt g h s j) : r = s ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨eq, rfl⟩
    | succ j =>
      have hc : Continue h r := by
        rw [show r = cont h (g (keyAt g h s j)) from eq]
        exact cont_class h _
      exact (first_continue_disjoint fr hc).elim
  | succ i ih =>
    cases j with
    | zero =>
      have hc : Continue h s := by
        rw [← show cont h (f (keyAt f h r i)) = s from eq]
        exact cont_class h _
      exact (first_continue_disjoint fs hc).elim
    | succ j =>
      have oe : f (keyAt f h r i) = g (keyAt g h s j) := cont_injective h eq
      have cr := cf i (by omega)
      have cs := cg j (by omega)
      rw [← oe] at cs
      have prior := nc _ _ _ cr cs
      obtain ⟨rs, ij⟩ := ih j (by omega) (by omega) prior
      exact ⟨rs, congrArg Nat.succ ij⟩

-- All complete roots have k distinct keys; the injection is into class keys,
-- not the length of a replay row list containing duplicates.
theorem count_complete_roots (rows : List (Key × State)) (f : Key → State) (h : H)
    (roots keys : Finset Key) (nc : noFullCollision rows)
    (fr : ∀ r ∈ roots, First h r)
    (cv : ∀ r ∈ roots, covers rows f h r (k h))
    (keyCovered : ∀ x y, row rows x y → InHeight h x → x ∈ keys) :
    k h * roots.card ≤ keys.card := by
  classical
  have bound := Finset.card_le_card_of_injOn
    (s := roots ×ˢ Finset.range (k h)) (t := keys)
    (fun p : Key × Nat => keyAt f h p.1 p.2)
    (by
      intro p hp
      have parts := Finset.mem_product.mp hp
      exact keyCovered _ _ (cv p.1 parts.1 p.2 (Finset.mem_range.mp parts.2))
        (keyAt_class (fr _ parts.1) _))
    (by
      intro p hp q hq eq
      have pp := Finset.mem_product.mp hp
      have qq := Finset.mem_product.mp hq
      obtain ⟨hr, hi⟩ := shared_key nc (fr _ pp.1) (fr _ qq.1) (cv _ pp.1) (cv _ qq.1)
        p.2 q.2 (Finset.mem_range.mp pp.2) (Finset.mem_range.mp qq.2) eq
      exact Prod.ext hr hi)
  simpa [Finset.card_product, Nat.mul_comm] using bound

/-- Standalone form of the official `CompressionWitness` (global low-240 collision);
see `globalCollision_iff_extract` for the BitVec `extractLsb' 0 240` form used by the source. -/
def globalCollision (rows : List (Key × State)) : Prop :=
  ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ low 240 a = low 240 c

def midCollision (rows : List (Key × State)) : Prop :=
  ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ mid240 a = mid240 c

def ordinaryCollision (rows : List (Key × State)) : Prop :=
  ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ U x ∧ U z ∧ low 239 a = low 239 c

def gradedCollision (rows : List (Key × State)) : Prop :=
  -- C2-L repair (R3): the draft's binder list `∃ (h : H) r s a c,` does not parse
  -- (mixed bracketed/bare binders); the statement is otherwise unchanged.
  ∃ (h : H) (r s : Key) (a c : State), CompleteChain rows h r a ∧ CompleteChain rows h s c ∧ r ≠ s ∧ low (b h) a = low (b h) c

def GradedTreeWitness (rows : List (Key × State)) : Prop :=
  ordinaryCollision rows ∨ globalCollision rows ∨ midCollision rows ∨ gradedCollision rows

theorem tree_mono {a c : List (Key × State)} (inc : ∀ v ∈ a, v ∈ c) (w : GradedTreeWitness a) : GradedTreeWitness c := by
  rcases w with ⟨x,z,y,w,hx,hz,ne,ux,uz,eq⟩ | ⟨x,z,y,w,hx,hz,ne,eq⟩ |
      ⟨x,z,y,w,hx,hz,ne,eq⟩ | ⟨h,r,s,y,w,hr,hs,ne,eq⟩
  · exact Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,ux,uz,eq⟩
  · exact Or.inr (Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,eq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,eq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,r,s,y,w,complete_mono inc hr,complete_mono inc hs,ne,eq⟩))

-- Chronology abstraction: `time` maps a queried key to its unique first exposure.
-- A no-Back prefix enforces the strict inequality for every recorded link into a
-- continuation key (the conservative flag also includes the current key).
theorem ordered_link {rows : List (Key × State)} {f : Key → State} {h : H} {r : Key} {n : Nat}
    (cv : covers rows f h r n) (time : Key → Nat)
    (noBack : ∀ x y a, row rows x a → row rows (cont h a) y → time x < time (cont h a))
    (i : Nat) (hi : i+1 < n) : time (keyAt f h r i) < time (keyAt f h r (i+1)) := by
  exact noBack _ _ _ (cv i (by omega)) (cv (i+1) hi)

#print axioms shared_key
#print axioms count_complete_roots
#print axioms tree_mono
#print axioms ordered_link

/-- Link to the official BitVec form `low240 v = v.extractLsb' 0 240`. -/
theorem globalCollision_iff_extract (rows : List (Key × State)) :
    globalCollision rows ↔ ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧
      a.extractLsb' 0 240 = c.extractLsb' 0 240 := by
  simp only [globalCollision, extract_eq_iff_low]

theorem ordinaryCollision_iff_extract (rows : List (Key × State)) :
    ordinaryCollision rows ↔ ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ U x ∧ U z ∧
      a.extractLsb' 0 239 = c.extractLsb' 0 239 := by
  simp only [ordinaryCollision, extract_eq_iff_low]

/-- A full-output collision at distinct keys implies the global low-240 disjunct. -/
theorem fullCollision_global {rows : List (Key × State)} {x z : Key} {a : State}
    (hx : row rows x a) (hz : row rows z a) (ne : x ≠ z) : GradedTreeWitness rows :=
  Or.inr (Or.inl ⟨x, z, a, a, hx, hz, ne, rfl⟩)

#print axioms globalCollision_iff_extract
#print axioms fullCollision_global
end GradedParent.C2.T
