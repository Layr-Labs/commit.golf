import CommitGolfCandidate.C18.CapEvent
import CommitGolfCandidate.P93.Spec

/-! # P93 — cap window encoding (SPEC `GradedParent.P93.capWindow`) and its two facts

Layout (STATUS.md): 200-byte window = 25 little-endian 64-bit words,
words 0..19 = c0..c4, word 20 = c5.w0, word 21 = level constant `(1,2,4) <<< 48`,
word 22 = c5.w1, word 23 = c5.w3, word 24 = c5.w2; missing children are zero (`getD j 0`).

* `capWindow_slot`: the window determines every child slot (no collision of the encoding);
* `capValid_card`: at most `2^1429` blocks are well-formed windows of levels 1, 2, 3
  (level 1: six 238-bit canonical children; levels 2, 3: five 256-bit children, slot 5 zero). -/

namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section

theorem words_eq {c d : BitVec 256}
    (h0 : c.extractLsb' 0 64 = d.extractLsb' 0 64) (h1 : c.extractLsb' 64 64 = d.extractLsb' 64 64)
    (h2 : c.extractLsb' 128 64 = d.extractLsb' 128 64) (h3 : c.extractLsb' 192 64 = d.extractLsb' 192 64) :
    c = d := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases a : j < 64
  · simpa [BitVec.getLsbD_extractLsb', a] using congrArg (fun u : BitVec 64 => u.getLsbD j) h0
  by_cases b : j < 128
  · simpa [BitVec.getLsbD_extractLsb', show j - 64 < 64 by omega, show 64 + (j - 64) = j by omega]
      using congrArg (fun u : BitVec 64 => u.getLsbD (j - 64)) h1
  by_cases e : j < 192
  · simpa [BitVec.getLsbD_extractLsb', show j - 128 < 64 by omega, show 128 + (j - 128) = j by omega]
      using congrArg (fun u : BitVec 64 => u.getLsbD (j - 128)) h2
  · simpa [BitVec.getLsbD_extractLsb', show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega]
      using congrArg (fun u : BitVec 64 => u.getLsbD (j - 192)) h3

theorem capWindow_slot {level : Nat} {cs ds : List (BitVec 256)}
    (h : GradedParent.P93.capWindow level cs = GradedParent.P93.capWindow level ds) (j : Nat) (hj : j < 6) :
    cs.getD j 0 = ds.getD j 0 := by
  unfold GradedParent.P93.capWindow at h
  obtain ⟨h, e0⟩ := sep h
  obtain ⟨h, e1⟩ := sep h
  obtain ⟨h, e2⟩ := sep h
  obtain ⟨h, e3⟩ := sep h
  obtain ⟨h, e4⟩ := sep h
  obtain ⟨h, w0⟩ := sep h
  obtain ⟨h, _⟩ := sep h
  obtain ⟨h, w1⟩ := sep h
  obtain ⟨w2, w3⟩ := sep h
  interval_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact words_eq w0 w1 w2 w3

theorem capWindow_congr {level : Nat} {cs ds : List (BitVec 256)}
    (h : ∀ j < 6, cs.getD j 0 = ds.getD j 0) : GradedParent.P93.capWindow level cs = GradedParent.P93.capWindow level ds := by
  unfold GradedParent.P93.capWindow GradedParent.P93.capChild
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide)]

/-- Well-formed child lists: level 1 has six canonical (238-bit) children; levels 2 and 3 leave
slot 5 empty. -/
def CapWF (level : Nat) (cs : List (BitVec 256)) : Prop :=
  (level = 1 ∧ ∀ j < 6, Canonical (cs.getD j 0)) ∨ ((level = 2 ∨ level = 3) ∧ cs.getD 5 0 = 0)

def embed238 (w : BitVec 238) : BitVec 256 := swapW23 ((0 : BitVec 18) ++ w : BitVec 256)

abbrev C6 := BitVec 238 × BitVec 238 × BitVec 238 × BitVec 238 × BitVec 238 × BitVec 238
abbrev C5 := BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256
abbrev WinCode := C6 ⊕ (C5 ⊕ C5)

def winEnc : WinCode → Block
  | .inl (a, b, c, d, e, f) => GradedParent.P93.capWindow 1 ([a, b, c, d, e, f].map embed238)
  | .inr (.inl (a, b, c, d, e)) => GradedParent.P93.capWindow 2 [a, b, c, d, e]
  | .inr (.inr (a, b, c, d, e)) => GradedParent.P93.capWindow 3 [a, b, c, d, e]

/-- A block is a valid cap window if it encodes a well-formed child list of level 1, 2 or 3. -/
def CapValid (x : Block) : Prop := ∃ d, winEnc d = x

theorem valid_of_wf {level : Nat} {cs : List (BitVec 256)} (w : CapWF level cs) :
    CapValid (GradedParent.P93.capWindow level cs) := by
  rcases w with ⟨rfl, canon⟩ | ⟨lv, five⟩
  · refine ⟨.inl (c238 (cs.getD 0 0), c238 (cs.getD 1 0), c238 (cs.getD 2 0), c238 (cs.getD 3 0),
      c238 (cs.getD 4 0), c238 (cs.getD 5 0)), capWindow_congr fun j hj => ?_⟩
    interval_cases j
    · exact canon 0 (by decide)
    · exact canon 1 (by decide)
    · exact canon 2 (by decide)
    · exact canon 3 (by decide)
    · exact canon 4 (by decide)
    · exact canon 5 (by decide)
  · have key : ∀ j < 6, [cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, cs.getD 3 0, cs.getD 4 0].getD j 0 =
        cs.getD j 0 := by
      intro j hj
      interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact five.symm
    rcases lv with rfl | rfl
    · exact ⟨.inr (.inl (cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, cs.getD 3 0, cs.getD 4 0)),
        capWindow_congr key⟩
    · exact ⟨.inr (.inr (cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, cs.getD 3 0, cs.getD 4 0)),
        capWindow_congr key⟩

theorem winCode_card : Fintype.card WinCode ≤ 2^1429 := by
  simp only [WinCode, C6, C5, Fintype.card_sum, Fintype.card_prod, Fintype.card_bitVec, ← pow_add]
  have a : 2^1280 ≤ 2^1427 := Nat.pow_le_pow_right (by decide) (by decide)
  have b : (2:Nat)^1429 = 2^1427 + 2^1427 + 2^1428 := by
    rw [show 1429 = 1427 + 2 by rfl, show 1428 = 1427 + 1 by rfl, pow_add, pow_add]; ring
  rw [b]
  omega

theorem capValid_card [DecidablePred CapValid] :
    (Finset.univ.filter CapValid).card ≤ 2^1429 := by
  have sub : Finset.univ.filter CapValid ⊆ Finset.univ.image winEnc := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_image]
    exact hx.2.elim fun d e => ⟨d, by simp, e⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ]
  exact winCode_card

end
end GradedTwoPermutation.Sampling.C18
