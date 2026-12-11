import CommitGolfCandidate.ProjectedCollisionROM
import CommitGolfCandidate.Model

/-! Internal tree nodes store a zero-extended 238-bit digest in a 240-bit field. -/
namespace CommitGolfCandidate.ShortTree
open CommitGolf

def padLow (x : Digest) : Digest := (0 : BitVec 16) ++ low240 x

def parentCompression (compress : Compression) : Compression := fun input => padLow (compress input)

theorem low240_padLow (digest : Digest) : low240 (padLow digest) = low240 digest := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low240, padLow, lowBits, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 238
  · have h' : i < 240 := by omega
    simp [h, h', hi]
  · simp [h]

/-- The 240-bit projection used for the lowest internal levels. -/
def pad240 (x : Digest) : Digest := (0 : BitVec 16) ++ x.extractLsb' 0 240

theorem low240_pad240 (digest : Digest) : low240 (pad240 digest) = low240 digest := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low240, pad240, lowBits, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 238
  · have h' : i < 240 := by omega
    simp [h, h', hi]
  · simp [h]

/-- The stored lower-path digest at counter `left` (`16 - level`). -/
def lowerPad (left : Nat) (answer : BitVec 256) : BitVec 256 :=
  if left < 9 then padLow answer else if left < 12 then pad240 answer else answer

theorem lower_pad_cases (left : Nat) (answer : BitVec 256) :
    lowerPad left answer = padLow answer ∨ lowerPad left answer = pad240 answer ∨
      lowerPad left answer = answer := by
  unfold lowerPad; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

def parentOracle (oracle : Oracle) : Oracle :=
  { oracle with compression := parentCompression oracle.compression }

end CommitGolfCandidate.ShortTree
