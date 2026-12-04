import CommitGolfCandidate.QuadOpeningCapMoves
import CommitGolfCandidate.QuadOpeningBytes
import CommitGolfCandidate.ProjectedHalfwordMemory
import CommitGolfCandidate.QOpeningFootprint
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Wide record copies for the quad2 opener (opening words 826..935).

Each of the 18 wide copy sites (three leaf mates, three quad mates and the quad2 sibling, 32 bytes;
eleven projected siblings, 30 bytes) starts with `jal x10,<stub>`. The stub for its size tests the
destination's alignment (`x21 & 7`, with `x7` the 8-aligned source): an 8-aligned destination copies
doublewords, a 4-aligned one words, and a destination at 2 mod 4 loads doublewords and stores each as
a halfword, a shifted word and a shifted halfword. Every path returns with `jalr x0,back(x10)` to the
word after the site's halfword pairs, having changed only `x10` and `x31`. The idea of word-wide
record copies through a `jal x10` stub, and the byte lemmas below up to `half_store`, follow
kaankolcu's 5d0c1c31 (GroupOpenWideCopy); the split path for 2 mod 4 destinations is new. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
set_option maxRecDepth 8192

namespace Wide

theorem offset_nat (q : Nat) (fit : q < 2^64) : byteOffset (BitVec.ofNat 64 q) = q % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    show (7#64 : Word).toNat = 2^3-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem align_nat (q : Nat) (fit : q < 2^64) : (alignToDword (BitVec.ofNat 64 q)).toNat = q - q % 8 := by
  let word : Word := BitVec.ofNat 64 q
  let aligned := alignToDword word
  have wordAsNat : word.toNat = q := by
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2^64)]
  have alignedAtMost : aligned.toNat ≤ q := by
    rw [show aligned.toNat = word.toNat &&& (~~~7#64).toNat by exact BitVec.toNat_and _ _]
    exact Nat.and_le_left.trans (le_of_eq wordAsNat)
  have offset : byteOffset word = q % 8 := offset_nat q (by omega)
  have whole := congrArg BitVec.toNat (alignToDword_add_byteOffset word)
  change (aligned+BitVec.ofNat 64 (byteOffset word)).toNat = word.toNat at whole
  rw [BitVec.toNat_add, wordAsNat, BitVec.toNat_ofNat, offset, Nat.mod_eq_of_lt (by omega : q % 8 < 2^64),
    Nat.mod_eq_of_lt (by omega)] at whole
  change aligned.toNat = _
  omega

theorem align_eq (q : Nat) (fit : q < 2^64) :
    alignToDword (BitVec.ofNat 64 q) = BitVec.ofNat 64 (q - q % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [align_nat q fit, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem of_align (q : Word) (base : Nat)
    (same : alignToDword q = BitVec.ofNat 64 base) :
    q = BitVec.ofNat 64 (base + byteOffset q) := by
  have whole := alignToDword_add_byteOffset q
  rw [same, ← BitVec.ofNat_add] at whole
  exact whole.symm

theorem word_byte (d : Word) (q i : Nat) (hq : q < 2) (hi : i < 4) :
    ((extractWord32 d q) >>> (8*i)).truncate 8 = extractByte d (4*q+i) := by
  unfold extractWord32 extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show q * 32 + (8 * i + j) = (4*q+i)*8 + j by omega, show decide (8 * i + j < 32) = true by simp; omega,
    Bool.true_and]

theorem half_byte (d : Word) (q i : Nat) (hq : q < 4) (hi : i < 2) :
    ((extractHalfword d q) >>> (8*i)).truncate 8 = extractByte d (2*q+i) := by
  unfold extractHalfword extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show q * 16 + (8 * i + j) = (2*q+i)*8 + j by omega, show decide (8 * i + j < 16) = true by simp; omega,
    Bool.true_and]

theorem byte_at (s : MachineState) (base i : Nat) (aligned : base % 8 = 0) (small : i < 8) (fit : base+8 ≤ 2^64) :
    s.getByte (BitVec.ofNat 64 (base+i)) = extractByte (s.getMem (BitVec.ofNat 64 base)) i := by
  unfold MachineState.getByte
  rw [align_eq (base+i) (by omega), offset_nat (base+i) (by omega),
    show base+i - (base+i)%8 = base by omega, show (base+i)%8 = i by omega]

/-- `ld; sd` between 8-aligned dwords copies the 8 bytes and touches only the target dword. -/
theorem dword_store (s : MachineState) (S T : Nat) (sa : S % 8 = 0) (ta : T % 8 = 0)
    (sf : S+8 ≤ 2^64) (tf : T+8 ≤ 2^64) :
    ByteCopy s (s.setMem (BitVec.ofNat 64 T) (s.getMem (BitVec.ofNat 64 S))) S T 8 ∧
    ∀ q, q ≠ BitVec.ofNat 64 T →
      (s.setMem (BitVec.ofNat 64 T) (s.getMem (BitVec.ofNat 64 S))).getMem q = s.getMem q := by
  refine ⟨⟨fun i inside => ?_, fun q outside => ?_⟩, fun q other => MachineState.getMem_setMem_ne other⟩
  · rw [byte_at _ T i ta inside tf, byte_at _ S i sa inside sf, MachineState.getMem_setMem_eq]
  · unfold MachineState.getByte
    by_cases same : alignToDword q = BitVec.ofNat 64 T
    · exfalso
      exact outside (byteOffset q) byteOffset_lt_8 (of_align q T same)
    · rw [MachineState.getMem_setMem_ne same]

theorem mask_bit (n : Nat) : (4294967295#64).getLsbD n = decide (n < 32) := by
  rw [show (4294967295#64) = BitVec.ofNat 64 (2^32-1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : n < 32
  · simp [h]; omega
  · simp [h]

theorem mask_elem (n : Nat) (h : n < 64) : (4294967295#64)[n] = decide (n < 32) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact mask_bit n

set_option linter.unusedSimpArgs false in
theorem replace_word_byte (w : Word) (v : BitVec 32) (p j : Nat) (hp : p < 2) (hj : j < 8) :
    extractByte (replaceWord32 w p v) j =
      if 4*p ≤ j ∧ j < 4*p+4 then (v >>> (8*(j-4*p))).truncate 8 else extractByte w j := by
  unfold extractByte replaceWord32
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases inside : 4*p ≤ j ∧ j < 4*p+4
  · rw [if_pos inside]
    have e : j * 8 + k - p * 32 = 8 * (j - 4 * p) + k := by omega
    have l1 : j*8+k < 64 := by omega
    have l2 : ¬ (j*8+k < p*32) := by omega
    have l3 : j*8+k-p*32 < 64 := by omega
    have l4 : j*8+k-p*32 < 32 := by omega
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hk, mask_bit, l1, l2, l3, l4, e,
      mask_elem (8 * (j - 4 * p) + k) (by omega), show 8 * (j - 4 * p) + k < 32 by omega]
  · rw [if_neg inside]
    have l1 : j*8+k < 64 := by omega
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hk, mask_bit, l1]
    by_cases below : j*8+k < p*32
    · simp [below]
    · have out : ¬ (j*8+k-p*32 < 32) := by omega
      have out64 : j*8+k-p*32 < 64 := by omega
      simp [below, out, out64, mask_elem (j * 8 + k - p * 32) out64, BitVec.getLsbD_of_ge v _ (by omega : 32 ≤ j * 8 + k - p * 32)]

/-- `lw; sw` between 4-aligned words copies the 4 bytes and touches only the target dword. -/
theorem word_store (s : MachineState) (S T : Nat) (sa : S % 4 = 0) (ta : T % 4 = 0)
    (sf : S+4 ≤ 2^64) (tf : T+4 ≤ 2^64) :
    ByteCopy s (s.setWord32 (BitVec.ofNat 64 T) (s.getWord32 (BitVec.ofNat 64 S))) S T 4 ∧
    ∀ q, q ≠ alignToDword (BitVec.ofNat 64 T) →
      (s.setWord32 (BitVec.ofNat 64 T) (s.getWord32 (BitVec.ofNat 64 S))).getMem q = s.getMem q := by
  have offT := offset_nat T (by omega)
  have offS := offset_nat S (by omega)
  have alignT := align_eq T (by omega)
  have alignS := align_eq S (by omega)
  have pos : byteOffset (BitVec.ofNat 64 T) / 4 < 2 := by rw [offT]; omega
  refine ⟨⟨fun i inside => ?_, fun q outside => ?_⟩, fun q other => ?_⟩
  · have alignTi : alignToDword (BitVec.ofNat 64 (T+i)) = alignToDword (BitVec.ofNat 64 T) := by
      rw [align_eq (T+i) (by omega), alignT, show T+i - (T+i)%8 = T - T%8 by omega]
    have alignSi : alignToDword (BitVec.ofNat 64 (S+i)) = alignToDword (BitVec.ofNat 64 S) := by
      rw [align_eq (S+i) (by omega), alignS, show S+i - (S+i)%8 = S - S%8 by omega]
    unfold MachineState.getByte MachineState.setWord32 MachineState.getWord32
    dsimp only
    rw [alignTi, alignSi, MachineState.getMem_setMem_eq, offset_nat (T+i) (by omega), offset_nat (S+i) (by omega),
      replace_word_byte _ _ _ _ pos (by omega), offT, if_pos (by omega), offS,
      show 8 * ((T+i)%8 - 4*(T%8/4)) = 8*i by omega, word_byte _ _ _ (by omega) inside,
      show 4*(S%8/4)+i = (S+i)%8 by omega]
  · unfold MachineState.getByte MachineState.setWord32
    dsimp only
    by_cases same : alignToDword q = alignToDword (BitVec.ofNat 64 T)
    · rw [same, MachineState.getMem_setMem_eq, replace_word_byte _ _ _ _ pos byteOffset_lt_8]
      by_cases hit : 4 * (byteOffset (BitVec.ofNat 64 T) / 4) ≤ byteOffset q ∧
          byteOffset q < 4 * (byteOffset (BitVec.ofNat 64 T) / 4) + 4
      · exfalso
        rw [offT] at hit
        have back := of_align q (T - T%8) (by rw [same, alignT])
        apply outside (byteOffset q - T%8) (by omega)
        exact back.trans (congrArg (BitVec.ofNat 64) (by omega))
      · rw [if_neg hit]
    · rw [MachineState.getMem_setMem_ne same]
  · unfold MachineState.setWord32
    dsimp only
    exact MachineState.getMem_setMem_ne other

/-- `lhu; sh` between 2-aligned halfwords copies the 2 bytes and touches only the target dword. -/
theorem half_store (s : MachineState) (S T : Nat) (sa : S % 2 = 0) (ta : T % 2 = 0)
    (sf : S+2 ≤ 2^64) (tf : T+2 ≤ 2^64) :
    ByteCopy s (s.setHalfword (BitVec.ofNat 64 T) (s.getHalfword (BitVec.ofNat 64 S))) S T 2 ∧
    ∀ q, q ≠ alignToDword (BitVec.ofNat 64 T) →
      (s.setHalfword (BitVec.ofNat 64 T) (s.getHalfword (BitVec.ofNat 64 S))).getMem q = s.getMem q := by
  have offT := offset_nat T (by omega)
  have offS := offset_nat S (by omega)
  have alignT := align_eq T (by omega)
  have alignS := align_eq S (by omega)
  refine ⟨⟨fun i inside => ?_, fun q outside => ?_⟩, fun q other => ?_⟩
  · have alignTi : alignToDword (BitVec.ofNat 64 (T+i)) = alignToDword (BitVec.ofNat 64 T) := by
      rw [align_eq (T+i) (by omega), alignT, show T+i - (T+i)%8 = T - T%8 by omega]
    have alignSi : alignToDword (BitVec.ofNat 64 (S+i)) = alignToDword (BitVec.ofNat 64 S) := by
      rw [align_eq (S+i) (by omega), alignS, show S+i - (S+i)%8 = S - S%8 by omega]
    rw [ProjectedHalfword.store_byte, if_pos ⟨alignTi, by rw [offset_nat (T+i) (by omega), offT]; omega⟩,
      offset_nat (T+i) (by omega)]
    unfold MachineState.getHalfword MachineState.getByte
    rw [alignSi, offS, offset_nat (S+i) (by omega), show (T+i)%8%2*8 = 8*i by omega,
      half_byte _ _ _ (by omega) inside, show 2*(S%8/2)+i = (S+i)%8 by omega]
  · rw [ProjectedHalfword.store_byte]
    by_cases hit : alignToDword q = alignToDword (BitVec.ofNat 64 T) ∧
        byteOffset q / 2 = byteOffset (BitVec.ofNat 64 T) / 2
    · exfalso
      rw [offT] at hit
      have back := of_align q (T - T%8) (by rw [hit.1, alignT])
      have ob := @byteOffset_lt_8 q
      apply outside (byteOffset q - T%8) (by omega)
      exact back.trans (congrArg (BitVec.ofNat 64) (by omega))
    · rw [if_neg hit]
  · unfold MachineState.setHalfword
    dsimp only
    exact MachineState.getMem_setMem_ne other

/-! #### Stores of shifted pieces of a loaded doubleword (the 2 mod 4 path) -/

theorem bits_low (v : Word) (i : Nat) (hi : i < 2) :
    ((v.truncate 16) >>> (8*i)).truncate 8 = extractByte v i := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show 8 * i + j = i * 8 + j by omega]
  have b : i * 8 + j < 16 := by omega
  simp [b]

theorem bits_mid (v : Word) (m : Nat) (hm : m < 4) :
    (((v >>> 16).truncate 32) >>> (8*m)).truncate 8 = extractByte v (2+m) := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show 16 + (8 * m + j) = (2 + m) * 8 + j by omega]
  have b : 8 * m + j < 32 := by omega
  simp [b]

theorem bits_high (v : Word) (m : Nat) (hm : m < 2) :
    ((((v >>> 16) >>> 32).truncate 16) >>> (8*m)).truncate 8 = extractByte v (6+m) := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show 48 + (8 * m + j) = (6 + m) * 8 + j by omega]
  have b : 8 * m + j < 16 := by omega
  simp [b]

theorem put_half_hit (s : MachineState) (T i : Nat) (u : BitVec 16) (ta : T % 2 = 0) (hi : i < 2)
    (tf : T+2 ≤ 2^64) :
    (s.setHalfword (BitVec.ofNat 64 T) u).getByte (BitVec.ofNat 64 (T+i)) = (u >>> (8*i)).truncate 8 := by
  rw [ProjectedHalfword.store_byte, if_pos]
  · rw [offset_nat (T+i) (by omega), show (T+i) % 8 % 2 * 8 = 8*i by omega]
  · refine ⟨?_, ?_⟩
    · rw [align_eq (T+i) (by omega), align_eq T (by omega), show T+i - (T+i)%8 = T - T%8 by omega]
    · rw [offset_nat (T+i) (by omega), offset_nat T (by omega)]; omega

theorem put_half_miss (s : MachineState) (T : Nat) (u : BitVec 16) (ta : T % 2 = 0) (tf : T+2 ≤ 2^64)
    (q : Word) (outside : ∀ i < 2, q ≠ BitVec.ofNat 64 (T+i)) :
    (s.setHalfword (BitVec.ofNat 64 T) u).getByte q = s.getByte q := by
  rw [ProjectedHalfword.store_byte, if_neg]
  intro hit
  have offT := offset_nat T (by omega)
  rw [offT] at hit
  have back := of_align q (T - T%8) (by rw [hit.1, align_eq T (by omega)])
  have ob := @byteOffset_lt_8 q
  apply outside (byteOffset q - T%8) (by omega)
  exact back.trans (congrArg (BitVec.ofNat 64) (by omega))

theorem put_word_hit (s : MachineState) (T i : Nat) (u : BitVec 32) (ta : T % 4 = 0) (hi : i < 4)
    (tf : T+4 ≤ 2^64) :
    (s.setWord32 (BitVec.ofNat 64 T) u).getByte (BitVec.ofNat 64 (T+i)) = (u >>> (8*i)).truncate 8 := by
  have offT := offset_nat T (by omega)
  have alignT := align_eq T (by omega)
  have pos : byteOffset (BitVec.ofNat 64 T) / 4 < 2 := by rw [offT]; omega
  have alignTi : alignToDword (BitVec.ofNat 64 (T+i)) = alignToDword (BitVec.ofNat 64 T) := by
    rw [align_eq (T+i) (by omega), alignT, show T+i - (T+i)%8 = T - T%8 by omega]
  unfold MachineState.getByte MachineState.setWord32
  dsimp only
  rw [alignTi, MachineState.getMem_setMem_eq, offset_nat (T+i) (by omega),
    replace_word_byte _ _ _ _ pos (by omega), offT, if_pos (by omega),
    show 8 * ((T+i)%8 - 4*(T%8/4)) = 8*i by omega]

theorem put_word_miss (s : MachineState) (T : Nat) (u : BitVec 32) (ta : T % 4 = 0) (tf : T+4 ≤ 2^64)
    (q : Word) (outside : ∀ i < 4, q ≠ BitVec.ofNat 64 (T+i)) :
    (s.setWord32 (BitVec.ofNat 64 T) u).getByte q = s.getByte q := by
  have offT := offset_nat T (by omega)
  have alignT := align_eq T (by omega)
  have pos : byteOffset (BitVec.ofNat 64 T) / 4 < 2 := by rw [offT]; omega
  unfold MachineState.getByte MachineState.setWord32
  dsimp only
  by_cases same : alignToDword q = alignToDword (BitVec.ofNat 64 T)
  · rw [same, MachineState.getMem_setMem_eq, replace_word_byte _ _ _ _ pos byteOffset_lt_8]
    by_cases hit : 4 * (byteOffset (BitVec.ofNat 64 T) / 4) ≤ byteOffset q ∧
        byteOffset q < 4 * (byteOffset (BitVec.ofNat 64 T) / 4) + 4
    · exfalso
      rw [offT] at hit
      have back := of_align q (T - T%8) (by rw [same, alignT])
      apply outside (byteOffset q - T%8) (by omega)
      exact back.trans (congrArg (BitVec.ofNat 64) (by omega))
    · rw [if_neg hit]
  · rw [MachineState.getMem_setMem_ne same]

end Wide

open Wide

theorem copy_congr_mem {s t u : MachineState} {S T n : Nat} (same : t.mem = u.mem)
    (copy : ByteCopy s u S T n) : ByteCopy s t S T n :=
  ⟨fun i inside => by simpa only [MachineState.getByte, MachineState.getMem, same] using copy.copied i inside,
   fun q outside => by simpa only [MachineState.getByte, MachineState.getMem, same] using copy.frame q outside⟩

theorem copy_congr_before {s s' t : MachineState} {S T n : Nat} (same : s.mem = s'.mem)
    (copy : ByteCopy s' t S T n) : ByteCopy s t S T n :=
  ⟨fun i inside => by simpa only [MachineState.getByte, MachineState.getMem, same] using copy.copied i inside,
   fun q outside => by simpa only [MachineState.getByte, MachineState.getMem, same] using copy.frame q outside⟩

/-- Two adjacent copies whose second source the first does not overwrite. -/
theorem copy_extend {before middle after : MachineState} {source target first second : Nat}
    (head : ByteCopy before middle source target first)
    (tail : ByteCopy middle after (source+first) (target+first) second)
    (apart : source+first+second ≤ target) (fit : target+first+second ≤ 2^64) :
    ByteCopy before after source target (first+second) := by
  constructor
  · intro i inside
    by_cases low : i < first
    · rw [tail.frame]
      · exact head.copied i low
      · intro j hj same
        have eq := QOpening.nat_address_injective (by omega) (by omega) same
        omega
    · have shifted := tail.copied (i-first) (by omega)
      rw [show target+first+(i-first) = target+i by omega, show source+first+(i-first) = source+i by omega] at shifted
      rw [shifted, head.frame]
      intro j hj same
      have eq := QOpening.nat_address_injective (by omega) (by omega) same
      omega
  · intro address outside
    rw [tail.frame _ (fun j hj => by
      have := outside (first+j) (by omega)
      rwa [← Nat.add_assoc] at this)]
    exact head.frame _ (fun j hj => outside j (by omega))

/-! ### Code -/

/-- Copy sites routed through a stub. -/
def CopySite.wide : CopySite → Bool
  | _ => true

/-- Bytes copied by a wide site's stub. -/
def CopySite.size : CopySite → Nat
  | .nonce => 16
  | .sibling _ | .cap => 30
  | _ => 32

def CopySite.stub (site : CopySite) : Nat := if site.size = 30 then 881 else 826

/-! ### The path table

Words `943 ..` hold seven 64-word blocks. Block `j` serves destinations `≡ 2j (mod 8)`: its words 0, 25
and 48 start the 32-, 30- and 16-byte copy paths for that alignment. Each record loads
`x14 = blockPtr R` (block `R%8/2`), and every record site enters its path with
`jalr x10,imm(x14)`, where `imm` skips `site.lane` further blocks (the alignment of the site's
offset within the record) and selects the path inside the block. The cap cursor loads `x14` the
same way before each emission. -/
def tableWord : Nat := 943

def blockWord (j : Nat) : Nat := tableWord+64*j

def CopySite.direct : CopySite → Bool
  | _ => true

def CopySite.inner (site : CopySite) : Nat :=
  if site.size = 32 then 0 else if site.size = 30 then 25 else 48

def CopySite.lane : CopySite → Nat
  | .sibling l => (3*l.val) % 4
  | _ => 0

def CopySite.imm (site : CopySite) : Nat := 256*site.lane+4*site.inner

def blockPtr (R : Nat) : Nat := 4096+4*tableWord+128*(R%8)

def Decodes (word : Nat) (instruction : Instr) : Prop :=
  (openingImage.code[word]?).bind QOpening.decodeBase = some instruction

instance (word : Nat) (instruction : Instr) : Decidable (Decodes word instruction) := by
  unfold Decodes; infer_instance

def wideLoad (width : Nat) (imm : Nat) : Instr :=
  if width = 8 then .LD .x31 .x7 (BitVec.ofNat 12 imm)
  else if width = 4 then .LW .x31 .x7 (BitVec.ofNat 12 imm)
  else .LHU .x31 .x7 (BitVec.ofNat 12 imm)

def wideStore (width : Nat) (imm : Nat) : Instr :=
  if width = 8 then .SD .x21 .x31 (BitVec.ofNat 12 imm)
  else if width = 4 then .SW .x21 .x31 (BitVec.ofNat 12 imm)
  else .SH .x21 .x31 (BitVec.ofNat 12 imm)

/-- `count` load/store pairs of `width` bytes at words `word, word+1, ...`, the `k`-th reading
`load+width*k(x7)` and writing `load+width*k(x21)`. -/
def PairsAt (word count width load : Nat) : Prop :=
  ∀ k < count, Decodes (word+2*k) (wideLoad width (load+width*k)) ∧
    Decodes (word+2*k+1) (wideStore width (load+width*k))

instance (word count width load : Nat) : Decidable (PairsAt word count width load) := by
  unfold PairsAt; infer_instance

/-- One split chunk at `word`: `ld x31,k(x7); sh x31,k(x21); srli x31,16; sw x31,k+2(x21)`, followed
(for a full chunk) by `srli x31,32; sh x31,k+6(x21)`. -/
def SplitAt (word k : Nat) (full : Bool) : Prop :=
  Decodes word (.LD .x31 .x7 (BitVec.ofNat 12 k)) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 k)) ∧
  Decodes (word+2) (.SRLI .x31 .x31 16) ∧ Decodes (word+3) (.SW .x21 .x31 (BitVec.ofNat 12 (k+2))) ∧
  (full = true → Decodes (word+4) (.SRLI .x31 .x31 32) ∧
    Decodes (word+5) (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))))

instance (word k : Nat) (full : Bool) : Decidable (SplitAt word k full) := by
  unfold SplitAt; infer_instance

def SplitsAt (word count : Nat) : Prop := ∀ j < count, SplitAt (word+6*j) (8*j) true

instance (word count : Nat) : Decidable (SplitsAt word count) := by
  unfold SplitsAt; infer_instance

/-- The dispatch words shared by both stubs, relative to `base`. -/
structure Dispatch (base dword : Nat) : Prop where
  test : Decodes base (.ANDI .x31 .x21 7)
  eight : Decodes (base+1) (.BEQ .x31 .x0 (BitVec.ofNat 13 (4*(dword-1))))
  less : Decodes (base+2) (.ADDI .x31 .x31 4092)
  four : Decodes (base+3) (.BEQ .x31 .x0 140)

structure Stub32Code : Prop where
  dispatch : Dispatch 826 29
  splits : SplitsAt 830 4
  splitBack : Decodes 854 (.JALR .x0 .x10 124)
  dwords : PairsAt 855 4 8 0
  dwordsBack : Decodes 863 (.JALR .x0 .x10 124)
  words : PairsAt 864 8 4 0
  wordsBack : Decodes 880 (.JALR .x0 .x10 124)

structure Stub30Code : Prop where
  dispatch : Dispatch 881 27
  splits : SplitsAt 885 3
  tail : SplitAt 903 24 false
  splitBack : Decodes 907 (.JALR .x0 .x10 116)
  dwords : PairsAt 908 3 8 0
  dwordWord : PairsAt 914 1 4 24
  dwordHalf : PairsAt 916 1 2 28
  dwordsBack : Decodes 918 (.JALR .x0 .x10 116)
  words : PairsAt 919 7 4 0
  wordHalf : PairsAt 933 1 2 28
  wordsBack : Decodes 935 (.JALR .x0 .x10 116)

set_option maxHeartbeats 4000000 in
theorem stub32_code : Stub32Code := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxHeartbeats 4000000 in
theorem stub30_code : Stub30Code := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

structure DwordBlock (w : Nat) : Prop where
  p32 : PairsAt w 4 8 0
  b32 : Decodes (w+8) (.JALR .x0 .x10 124)
  p30 : PairsAt (w+25) 3 8 0
  p30w : PairsAt (w+31) 1 4 24
  p30h : PairsAt (w+33) 1 2 28
  b30 : Decodes (w+35) (.JALR .x0 .x10 116)
  p16 : PairsAt (w+48) 2 8 0
  b16 : Decodes (w+52) (.JALR .x0 .x10 60)

structure WordBlock (w : Nat) : Prop where
  p32 : PairsAt w 8 4 0
  b32 : Decodes (w+16) (.JALR .x0 .x10 124)
  p30 : PairsAt (w+25) 7 4 0
  p30h : PairsAt (w+39) 1 2 28
  b30 : Decodes (w+41) (.JALR .x0 .x10 116)
  p16 : PairsAt (w+48) 4 4 0
  b16 : Decodes (w+56) (.JALR .x0 .x10 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem dword_blocks : DwordBlock (blockWord 0) ∧ DwordBlock (blockWord 4) :=
  ⟨by constructor <;> decide, by constructor <;> decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem word_blocks : WordBlock (blockWord 2) ∧ WordBlock (blockWord 6) :=
  ⟨by constructor <;> decide, by constructor <;> decide⟩

theorem dword_block (j : Nat) (hj : j < 7) (h : (2*j) % 8 = 0) : DwordBlock (blockWord j) := by
  have d := dword_blocks
  interval_cases j <;> first | omega | exact d.1 | exact d.2

theorem word_block (j : Nat) (hj : j < 7) (h : (2*j) % 8 = 4) : WordBlock (blockWord j) := by
  have d := word_blocks
  interval_cases j <;> first | omega | exact d.1 | exact d.2

def entryJump (site : CopySite) : Instr := .JAL .x10 (BitVec.ofNat 21 (4*(site.stub-site.start)))

structure SiteFacts (site : CopySite) : Prop where
  size : site.size = 32 ∨ site.size = 30 ∨ site.size = 16
  startFit : site.start+site.size ≤ 826
  entry : Decodes site.start
    (if site.direct then .JALR .x10 .x14 (BitVec.ofNat 12 site.imm) else entryJump site)
  immSmall : site.imm < 2048
  jump : BitVec.ofNat 64 (4096+4*site.start) + signExtend21 (BitVec.ofNat 21 (4*(site.stub-site.start))) =
    BitVec.ofNat 64 (4096+4*site.stub)
  back : (BitVec.ofNat 64 (4096+4*(site.start+1)) + signExtend12 (BitVec.ofNat 12 (4*(site.size-1)))) &&& ~~~1#64 =
    BitVec.ofNat 64 (4096+4*(site.start+site.size))

set_option maxHeartbeats 4000000 in
theorem site_facts (site : CopySite) (_wide : site.wide = true) : SiteFacts site := by
  cases site with
  | leaf j => constructor <;> revert j <;> decide
  | quad j => constructor <;> revert j <;> decide
  | quad2 j => constructor <;> revert j <;> decide
  | firstSibling => constructor <;> decide
  | sibling l => constructor <;> revert l <;> decide
  | cap => constructor <;> decide
  | nonce => constructor <;> decide

/-! ### One step -/

def stepKind : Instr → Bool
  | .LHU .. | .SH .. | .LW .. | .SW .. | .LD .. | .SD .. | .ADDI .. | .ANDI .. | .SRLI .. | .SLLI .. | .ADD .. | .OR .. | .BEQ .. | .JAL .. | .JALR .. =>
    true
  | _ => false

theorem run_step (s : MachineState) (word : Nat) (i : Instr) (bounded : word < 1446)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*word)) (dec : Decodes word i) (kind : stepKind i = true)
    (valid : memoryArgumentsValid s i = true) : RunsOpeningBlock s (execInstrBr s i) 1 := by
  intro fuel coins
  have run := execute_unit_steps openingImage 1 fuel (fun n => if n = 0 then s else execInstrBr s i) coins (by
    intro n hn
    have n0 : n = 0 := by omega
    subst n0
    refine ⟨.base i, by simpa using packed_fetch_base s word i bounded pc dec, ?_, ?_⟩
    · simp only [if_pos, Nat.zero_add, show (1 = 0) = False from by simp, if_false]
      cases i <;> simp_all [stepKind, ordinaryStep]
    · cases i <;> simp_all [stepKind] <;> rfl)
  simpa using run

theorem sign12 (n : Nat) (small : n < 2048) : signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega

theorem access_ok (a w : Nat) (aligned : a % w = 0) (fit : a+w ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) w = true := by
  have small : a < 2^64 := by unfold MEMORY_BYTES at fit; omega
  unfold accessValid rangeValid
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [aligned, decide_true, Bool.and_true, decide_eq_true_eq]
  exact fit

private theorem mem_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem getMem_congr {a b : MachineState} (same : a.mem = b.mem) (q : Word) : a.getMem q = b.getMem q := by
  simp only [MachineState.getMem, same]

theorem reg_setHalfword (u : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (u.setHalfword a v).getReg r = u.getReg r := by cases r <;> rfl

theorem reg_setWord32 (u : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (u.setWord32 a v).getReg r = u.getReg r := by cases r <;> rfl

theorem reg_setMem (u : MachineState) (a v : Word) (r : Reg) :
    (u.setMem a v).getReg r = u.getReg r := by cases r <;> rfl

theorem sign_truncate (v : BitVec 32) : (v.signExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi]
  intro _; omega

theorem zero_truncate (v : BitVec 16) : (v.zeroExtend 64).truncate 16 = v := by
  apply BitVec.eq_of_toNat_eq
  have fit : v.toNat < 2^16 := v.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (show v.toNat < 2^64 by omega)]

/-! ### Load/store pairs -/

def pairStep (width load k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (wideLoad width (load+width*k))) (wideStore width (load+width*k))

def pairsRun (width load : Nat) : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | k, n+1, s => pairsRun width load (k+1) n (pairStep width load k s)

structure PairPost (s t : MachineState) (S T width : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 8
  regs : ∀ r, r ≠ .x31 → t.getReg r = s.getReg r
  bytes : ByteCopy s t S T width
  frame : ∀ q : Word, q ≠ alignToDword (BitVec.ofNat 64 T) → t.getMem q = s.getMem q

theorem pair_post (width : Nat) (hw : width = 2 ∨ width = 4 ∨ width = 8)
    (load k S T : Nat) (s : MachineState)
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (immL : load + width*k < 2048)
    (sa : (S+load+width*k) % width = 0) (ta : (T+load+width*k) % width = 0)
    (sf : S+load+width*k+width ≤ MEMORY_BYTES) (tf : T+load+width*k+width ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (wideLoad width (load+width*k)) = true ∧
    memoryArgumentsValid (execInstrBr s (wideLoad width (load+width*k))) (wideStore width (load+width*k)) = true ∧
    PairPost s (pairStep width load k s) (S+load+width*k) (T+load+width*k) width := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (load+width*k)) =
      BitVec.ofNat 64 (S+load+width*k) := by
    rw [sr, sign12 _ immL, ← BitVec.ofNat_add, Nat.add_assoc]
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 (load+width*k)) = BitVec.ofNat 64 (T+load+width*k) := by
    rw [same, dr, sign12 _ immL, ← BitVec.ofNat_add, Nat.add_assoc]
  have regs (u : MachineState) (r : Reg) (h : r ≠ .x31) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have eight : s.pc + 4 + 4 = s.pc + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
  rcases hw with rfl | rfl | rfl
  · -- halfwords
    simp only [pairStep, wideLoad, wideStore, show (2 = 8) = False from by decide, show (2 = 4) = False from by decide,
      if_false]
    let a := execInstrBr s (.LHU .x31 .x7 (BitVec.ofNat 12 (load+2*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : (a.getReg .x31).truncate 16 = s.getHalfword (BitVec.ofNat 64 (S+load+2*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), zero_truncate]
    obtain ⟨copy, frame⟩ := half_store s (S+load+2*k) (T+load+2*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (load+2*k)))).mem =
        (s.setHalfword (BitVec.ofNat 64 (T+load+2*k)) (s.getHalfword (BitVec.ofNat 64 (S+load+2*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      unfold MachineState.setHalfword
      simp only [MachineState.setMem, MachineState.getMem, aMem]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy, fun q other => (getMem_congr tMem q).trans (frame q other)⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setHalfword]
      exact regs _ _ h _
  · -- words
    simp only [pairStep, wideLoad, wideStore, show (4 = 8) = False from by decide, if_true, if_false]
    let a := execInstrBr s (.LW .x31 .x7 (BitVec.ofNat 12 (load+4*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : (a.getReg .x31).truncate 32 = s.getWord32 (BitVec.ofNat 64 (S+load+4*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sign_truncate]
    obtain ⟨copy, frame⟩ := word_store s (S+load+4*k) (T+load+4*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SW .x21 .x31 (BitVec.ofNat 12 (load+4*k)))).mem =
        (s.setWord32 (BitVec.ofNat 64 (T+load+4*k)) (s.getWord32 (BitVec.ofNat 64 (S+load+4*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      unfold MachineState.setWord32
      simp only [MachineState.setMem, MachineState.getMem, aMem]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy, fun q other => (getMem_congr tMem q).trans (frame q other)⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setWord32]
      exact regs _ _ h _
  · -- dwords
    simp only [pairStep, wideLoad, wideStore, if_true]
    let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 (load+8*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : a.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+load+8*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    obtain ⟨copy, frame⟩ := dword_store s (S+load+8*k) (T+load+8*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SD .x21 .x31 (BitVec.ofNat 12 (load+8*k)))).mem =
        (s.setMem (BitVec.ofNat 64 (T+load+8*k)) (s.getMem (BitVec.ofNat 64 (S+load+8*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      simp only [MachineState.setMem, aMem]
    have alignT : alignToDword (BitVec.ofNat 64 (T+load+8*k)) = BitVec.ofNat 64 (T+load+8*k) := by
      rw [align_eq _ (by omega), ta, Nat.sub_zero]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy,
      fun q other => (getMem_congr tMem q).trans (frame q (by rwa [alignT] at other))⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setMem]
      exact regs _ _ h _

theorem load_pc (s : MachineState) (width : Nat) (imm : Nat) :
    (execInstrBr s (wideLoad width imm)).pc = s.pc + 4 := by
  unfold wideLoad; split <;> (try split) <;> rfl

theorem load_kind (width : Nat) (imm : Nat) : stepKind (wideLoad width imm) = true := by
  unfold wideLoad; split <;> (try split) <;> rfl

theorem store_kind (width : Nat) (imm : Nat) : stepKind (wideStore width imm) = true := by
  unfold wideStore; split <;> (try split) <;> rfl

theorem run_zero (s : MachineState) : RunsOpeningBlock s s 0 := by
  intro fuel coins
  simp [Execution.charge]

/-- Facts about a straight-line block that copies `size` bytes from `S` (`x7`) to `T` (`x21`). -/
structure BlockPost (s t : MachineState) (S T size : Nat) : Prop where
  regs : ∀ r, r ≠ .x31 → t.getReg r = s.getReg r
  bytes : ByteCopy s t S T size
  below : ∀ q : Word, q.toNat < T - T % 8 → t.getMem q = s.getMem q

theorem run_pairs (width : Nat) (hw : width = 2 ∨ width = 4 ∨ width = 8)
    (word load S T : Nat) (sa : (S+load) % width = 0) (ta : (T+load) % width = 0) :
    ∀ (n j : Nat) (s : MachineState), PairsAt word (j+n) width load → word+2*(j+n) ≤ 1446 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+2*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 = BitVec.ofNat 64 T →
      load + width*(j+n) ≤ 2048 →
      S+load+width*(j+n) ≤ T → T+load+width*(j+n) ≤ MEMORY_BYTES →
      RunsOpeningBlock s (pairsRun width load j n s) (2*n) ∧
      (pairsRun width load j n s).pc = BitVec.ofNat 64 (4096+4*(word+2*(j+n))) ∧
      BlockPost s (pairsRun width load j n s) (S+load+width*j) (T+load+width*j) (width*n) := by
  have wpos : 2 ≤ width := by omega
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ _ _ _
    refine ⟨run_zero s, by simpa [pairsRun] using pc, ⟨fun r _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩,
      fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr immL apart room
    have e3 : width*(j+1) = width*j + width := by rw [Nat.mul_add, Nat.mul_one]
    have e4 : width*(n+1) = width + width*n := by rw [Nat.mul_add, Nat.mul_one]; omega
    have e1 : width*(j+(n+1)) = width*j + width*n + width := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have e2 : width*(j+1+n) = width*j + width*n + width := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have saj : (S+load+width*j) % width = 0 := by rw [Nat.add_mul_mod_self_left]; exact sa
    have taj : (T+load+width*j) % width = 0 := by rw [Nat.add_mul_mod_self_left]; exact ta
    obtain ⟨vl, vs, post⟩ := pair_post width hw load j S T s sr dr (by omega) saj taj (by omega) (by omega)
    let m := pairStep width load j s
    have codeJ := code j (by omega)
    have ranPair : RunsOpeningBlock s m 2 :=
      (run_step s (word+2*j) _ (by omega) pc codeJ.1 (load_kind _ _) vl).next
        (run_step _ (word+2*j+1) _ (by omega) (by
          rw [load_pc, pc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1)
          codeJ.2 (store_kind _ _) vs)
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+2*(j+1))) := by
      rw [post.pc, pc, ← BitVec.ofNat_add]; congr 1
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((post.regs .x7 (by decide)).trans sr) ((post.regs .x21 (by decide)).trans dr) (by omega)
      (by omega) (by omega)
    obtain ⟨rRun, rPC, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : pairsRun width load j (n+1) s = pairsRun width load (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, ⟨fun r h => (rRegs r h).trans (post.regs r h), ?_, ?_⟩⟩
    · rw [show 2*(n+1) = 2+2*n by omega]; exact ranPair.next rRun
    · have tail : ByteCopy m (pairsRun width load (j+1) n m) (S+load+width*j+width) (T+load+width*j+width)
          (width*n) := by
        rw [show S+load+width*j+width = S+load+width*(j+1) by omega,
          show T+load+width*j+width = T+load+width*(j+1) by omega]
        exact rCopy
      rw [e4]
      exact copy_extend post.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      apply post.frame
      intro same
      have := align_nat (T+load+width*j) (by unfold MEMORY_BYTES at room; omega)
      rw [← same] at this
      omega

/-! ### Split chunks -/

def splitPrefix (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 k)))
    (.SH .x21 .x31 (BitVec.ofNat 12 k))) (.SRLI .x31 .x31 16)) (.SW .x21 .x31 (BitVec.ofNat 12 (k+2)))

def splitStep (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (splitPrefix k s) (.SRLI .x31 .x31 32)) (.SH .x21 .x31 (BitVec.ofNat 12 (k+6)))

def splitsRun : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | j, n+1, s => splitsRun (j+1) n (splitStep (8*j) s)

theorem setHalfword_mem_congr {a b : MachineState} (h : a.mem = b.mem) (x : Word) (u : BitVec 16) :
    (a.setHalfword x u).mem = (b.setHalfword x u).mem := by
  unfold MachineState.setHalfword; simp only [MachineState.setMem, MachineState.getMem, h]

private theorem ne_of_nat {a b : Nat} (fa : a < 2^64) (fb : b < 2^64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun same => h (QOpening.nat_address_injective fa fb same)

private theorem below_align (T q : Nat) (fit : T < 2^64) (below : q < T - T % 8) :
    BitVec.ofNat 64 q ≠ alignToDword (BitVec.ofNat 64 T) := by
  intro same
  have := align_nat T fit
  rw [← same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem word_below {q : Word} {T : Nat} (fit : T < 2^64) (below : q.toNat < T - T % 8) :
    q ≠ alignToDword (BitVec.ofNat 64 T) := by
  intro same
  have := align_nat T fit
  rw [← same] at this
  omega

theorem split_chunk (word k S T : Nat) (full : Bool) (s : MachineState) (code : SplitAt word k full)
    (fits : word+6 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (immK : k+6 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k) % 4 = 2)
    (sf : S+k+8 ≤ MEMORY_BYTES) (tfAny : T+k+(if full then 8 else 6) ≤ MEMORY_BYTES) :
    let t := if full then splitStep k s else splitPrefix k s
    RunsOpeningBlock s t (if full then 6 else 4) ∧
    t.pc = BitVec.ofNat 64 (4096+4*(word+(if full then 6 else 4))) ∧
    BlockPost s t (S+k) (T+k) (if full then 8 else 6) := by
  intro t
  have ram : MEMORY_BYTES < 2^64 := by decide
  have tf : T+k+6 ≤ MEMORY_BYTES := by cases full <;> simp at tfAny <;> omega
  let v := s.getMem (BitVec.ofNat 64 (S+k))
  have regs (u : MachineState) (r : Reg) (h : r ≠ .x31) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  -- the six states
  let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 k))
  let b := execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 k))
  let c := execInstrBr b (.SRLI .x31 .x31 16)
  let d := execInstrBr c (.SW .x21 .x31 (BitVec.ofNat 12 (k+2)))
  let e := execInstrBr d (.SRLI .x31 .x31 32)
  let f := execInstrBr e (.SH .x21 .x31 (BitVec.ofNat 12 (k+6)))
  have hd : splitPrefix k s = d := rfl
  have hf : splitStep k s = f := rfl
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (S+k) := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add]
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) (o : Nat) (small : o < 2048) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (T+o) := by
    rw [same, dr, sign12 _ small, ← BitVec.ofNat_add]
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ h _
  have a31 : a.getReg .x31 = v := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have bMem : b.mem = (s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr a (aR .x21 (by decide)) k (by omega), a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
  have cR (r : Reg) (h : r ≠ .x31) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [regs _ _ h, bR, aR r h]
  have c31 : c.getReg .x31 = v >>> 16 := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      bR, a31]
    rfl
  have cMem : c.mem = b.mem := by simp only [c, execInstrBr, MachineState.setPC, mem_setReg']
  have dR (r : Reg) : d.getReg r = c.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, reg_setWord32]
  have dMem : d.mem = ((s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).setWord32
      (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)).mem := by
    simp only [d, execInstrBr, MachineState.setPC, dstAddr c (cR .x21 (by decide)) (k+2) (by omega), c31]
    unfold MachineState.setWord32
    simp only [MachineState.setMem, MachineState.getMem, cMem, bMem]
  have eR (r : Reg) (h : r ≠ .x31) : e.getReg r = s.getReg r := by
    simp only [e, execInstrBr, MachineState.getReg_setPC]; rw [regs _ _ h, dR, cR r h]
  have e31 : e.getReg .x31 = (v >>> 16) >>> 32 := by
    simp only [e, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      dR, c31]
    rfl
  have eMem : e.mem = d.mem := by simp only [e, execInstrBr, MachineState.setPC, mem_setReg']
  have fR (r : Reg) : f.getReg r = e.getReg r := by
    simp only [f, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have fMem : f.mem = (((s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).setWord32
      (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)).setHalfword
      (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)).mem := by
    have step : f.mem = (d.setHalfword (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)).mem := by
      simp only [f, execInstrBr, MachineState.setPC, dstAddr e (eR .x21 (by decide)) (k+6) (by omega), e31]
      unfold MachineState.setHalfword
      simp only [MachineState.setMem, MachineState.getMem, eMem]
    exact step.trans (setHalfword_mem_congr dMem _ _)
  -- pure memory states
  let m1 := s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)
  let m2 := m1.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)
  let m3 := m2.setHalfword (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)
  have even0 : (T+k) % 2 = 0 := by omega
  have word2 : (T+(k+2)) % 4 = 0 := by omega
  have even6 : (T+(k+6)) % 2 = 0 := by omega
  have src (i : Nat) (hi : i < 8) : s.getByte (BitVec.ofNat 64 (S+k+i)) = extractByte v i :=
    byte_at s (S+k) i sa hi (by omega)
  have lowBytes (i : Nat) (hi : i < 2) : m1.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    rw [put_half_hit s (T+k) i _ even0 hi (by omega), bits_low v i hi]
  have midBytes (i : Nat) (hi : 2 ≤ i) (hj : i < 6) : m2.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    have := put_word_hit m1 (T+(k+2)) (i-2) ((v >>> 16).truncate 32) word2 (by omega) (by omega)
    rw [show T+(k+2)+(i-2) = T+k+i by omega] at this
    rw [this, bits_mid v (i-2) (by omega), show 2+(i-2) = i by omega]
  have m2low (i : Nat) (hi : i < 2) : m2.getByte (BitVec.ofNat 64 (T+k+i)) = m1.getByte (BitVec.ofNat 64 (T+k+i)) :=
    put_word_miss m1 (T+(k+2)) _ word2 (by omega) _ (fun j hj => ne_of_nat (by omega) (by omega) (by omega))
  have m3keep (i : Nat) (hi : i < 6) : m3.getByte (BitVec.ofNat 64 (T+k+i)) = m2.getByte (BitVec.ofNat 64 (T+k+i)) :=
    put_half_miss m2 (T+(k+6)) _ even6 (by omega) _ (fun j hj => ne_of_nat (by omega) (by omega) (by omega))
  have highBytes (i : Nat) (hi : 6 ≤ i) (hj : i < 8) : m3.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    have := put_half_hit m2 (T+(k+6)) (i-6) (((v >>> 16) >>> 32).truncate 16) even6 (by omega) (by omega)
    rw [show T+(k+6)+(i-6) = T+k+i by omega] at this
    rw [this, bits_high v (i-6) (by omega), show 6+(i-6) = i by omega]
  have m1frame (q : Word) (out : ∀ i < 2, q ≠ BitVec.ofNat 64 (T+k+i)) : m1.getByte q = s.getByte q :=
    put_half_miss s (T+k) _ even0 (by omega) q out
  have m2frame (q : Word) (out : ∀ i < 4, q ≠ BitVec.ofNat 64 (T+(k+2)+i)) : m2.getByte q = m1.getByte q :=
    put_word_miss m1 (T+(k+2)) _ word2 (by omega) q out
  have m3frame (q : Word) (out : ∀ i < 2, q ≠ BitVec.ofNat 64 (T+(k+6)+i)) : m3.getByte q = m2.getByte q :=
    put_half_miss m2 (T+(k+6)) _ even6 (by omega) q out
  have memBelow (base : Nat) (q : Word) (hb : (T+k) ≤ base) (fb : base < 2^64)
      (below : q.toNat < (T+k) - (T+k) % 8) : q ≠ alignToDword (BitVec.ofNat 64 base) := by
    intro same
    have := align_nat base fb
    rw [← same] at this
    omega
  have m1mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m1.getMem q = s.getMem q := by
    unfold m1 MachineState.setHalfword; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+k) q (by omega) (by omega) below)
  have m2mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m2.getMem q = m1.getMem q := by
    unfold m2 MachineState.setWord32; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+(k+2)) q (by omega) (by omega) below)
  have m3mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m3.getMem q = m2.getMem q := by
    unfold m3 MachineState.setHalfword; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+(k+6)) q (by omega) (by omega) below)
  -- validity and steps
  have code' := code
  obtain ⟨cLD, cSH, cSR, cSW, cRest⟩ := code'
  have vLD : memoryArgumentsValid s (.LD .x31 .x7 (BitVec.ofNat 12 k)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ sa (by omega)
  have vSH : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 k)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr a (aR .x21 (by decide)) k (by omega)]; exact access_ok _ _ even0 (by omega)
  have vSW : memoryArgumentsValid c (.SW .x21 .x31 (BitVec.ofNat 12 (k+2))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr c (cR .x21 (by decide)) (k+2) (by omega)]; exact access_ok _ _ word2 (by omega)
  have vSH6 (tf8 : T+k+8 ≤ MEMORY_BYTES) : memoryArgumentsValid e (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr e (eR .x21 (by decide)) (k+6) (by omega)]; exact access_ok _ _ even6 (by omega)
  have pcStep (u : MachineState) (n : Nat) (h : u.pc = BitVec.ofNat 64 (4096+4*(word+n))) :
      u.pc + 4 = BitVec.ofNat 64 (4096+4*(word+(n+1))) := by
    rw [h, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep s 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep a 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep b 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep c 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl vSH
  have r3 := run_step b (word+2) _ (by omega) pb cSR rfl rfl
  have r4 := run_step c (word+3) _ (by omega) pcc cSW rfl vSW
  have prefixRun : RunsOpeningBlock s d 4 := ((r1.next r2).next r3).next r4
  have prefixPost : BlockPost s d (S+k) (T+k) 6 := by
    refine ⟨fun r h => by rw [dR, cR r h], ⟨fun i hi => ?_, fun q out => ?_⟩, fun q below => ?_⟩
    · rw [show d.getByte (BitVec.ofNat 64 (T+k+i)) = m2.getByte (BitVec.ofNat 64 (T+k+i)) by
        simp only [MachineState.getByte, MachineState.getMem, dMem]; rfl, src i (by omega)]
      by_cases low : i < 2
      · rw [m2low i low, lowBytes i low]
      · exact midBytes i (by omega) hi
    · rw [show d.getByte q = m2.getByte q by simp only [MachineState.getByte, MachineState.getMem, dMem]; rfl,
        m2frame q (fun i hi => by have := out (2+i) (by omega); rwa [show T+k+(2+i) = T+(k+2)+i by omega] at this),
        m1frame q (fun i hi => out i (by omega))]
    · rw [show d.getMem q = m2.getMem q by simp only [MachineState.getMem, dMem]; rfl, m2mem q below, m1mem q below]
  cases full with
  | false =>
    simp only [t, if_false, Bool.false_eq_true, hd]
    exact ⟨prefixRun, pd, prefixPost⟩
  | true =>
    simp only [t, if_true, hf]
    obtain ⟨cSR2, cSH2⟩ := cRest rfl
    have pe : e.pc = BitVec.ofNat 64 (4096+4*(word+5)) := pcStep d 4 pd
    have pf : f.pc = BitVec.ofNat 64 (4096+4*(word+6)) := pcStep e 5 pe
    have r5 := run_step d (word+4) _ (by omega) pd cSR2 rfl rfl
    have r6 := run_step e (word+5) _ (by omega) pe cSH2 rfl (vSH6 (by simpa using tfAny))
    refine ⟨(prefixRun.next r5).next r6, pf, ⟨fun r h => by rw [fR, eR r h], ⟨fun i hi => ?_, fun q out => ?_⟩,
      fun q below => ?_⟩⟩
    · rw [show f.getByte (BitVec.ofNat 64 (T+k+i)) = m3.getByte (BitVec.ofNat 64 (T+k+i)) by
        simp only [MachineState.getByte, MachineState.getMem, fMem]; rfl, src i hi]
      by_cases high : 6 ≤ i
      · exact highBytes i high hi
      · rw [m3keep i (by omega)]
        by_cases low : i < 2
        · rw [m2low i low, lowBytes i low]
        · exact midBytes i (by omega) (by omega)
    · rw [show f.getByte q = m3.getByte q by simp only [MachineState.getByte, MachineState.getMem, fMem]; rfl,
        m3frame q (fun i hi => by have := out (6+i) (by omega); rwa [show T+k+(6+i) = T+(k+6)+i by omega] at this),
        m2frame q (fun i hi => by have := out (2+i) (by omega); rwa [show T+k+(2+i) = T+(k+2)+i by omega] at this),
        m1frame q (fun i hi => out i (by omega))]
    · rw [show f.getMem q = m3.getMem q by simp only [MachineState.getMem, fMem]; rfl, m3mem q below, m2mem q below,
        m1mem q below]

theorem run_splits (word S T : Nat) (sa : S % 8 = 0) (ta : T % 4 = 2) :
    ∀ (n j : Nat) (s : MachineState), SplitsAt word (j+n) → word+6*(j+n) ≤ 1446 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+6*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 = BitVec.ofNat 64 T →
      8*(j+n) ≤ 2040 → S+8*(j+n) ≤ T → T+8*(j+n) ≤ MEMORY_BYTES →
      RunsOpeningBlock s (splitsRun j n s) (6*n) ∧
      (splitsRun j n s).pc = BitVec.ofNat 64 (4096+4*(word+6*(j+n))) ∧
      BlockPost s (splitsRun j n s) (S+8*j) (T+8*j) (8*n) := by
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ _ _ _
    refine ⟨run_zero s, by simpa [splitsRun] using pc, ⟨fun r _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩,
      fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr imm apart room
    obtain ⟨cRun, cPC, cPost⟩ := split_chunk (word+6*j) (8*j) S T true s (code j (by omega)) (by omega) pc sr dr
      (by omega) (by omega) (by omega) (by omega) (by rw [if_pos rfl]; omega)
    simp only [if_true] at cRun cPC cPost
    let m := splitStep (8*j) s
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+6*(j+1))) := by rw [cPC]; congr 2 <;> omega
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((cPost.regs .x7 (by decide)).trans sr) ((cPost.regs .x21 (by decide)).trans dr) (by omega) (by omega) (by omega)
    obtain ⟨rRun, rPC, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : splitsRun j (n+1) s = splitsRun (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, ⟨fun r h => (rRegs r h).trans (cPost.regs r h), ?_, ?_⟩⟩
    · rw [show 6*(n+1) = 6+6*n by omega]; exact cRun.next rRun
    · have tail : ByteCopy m (splitsRun (j+1) n m) (S+8*j+8) (T+8*j+8) (8*n) := by
        rw [show S+8*j+8 = S+8*(j+1) by omega, show T+8*j+8 = T+8*(j+1) by omega]
        exact rCopy
      rw [show 8*(n+1) = 8+8*n by omega]
      exact copy_extend cPost.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      exact cPost.below q (by omega)

/-! ### Merge chunks (the 2 mod 8 path)

For a destination at 2 mod 8 the source's doublewords are realigned in registers: with `x31` holding
the zero-extended source halfword at `k+6`, the step `ld x11,k+8(x7); slli x11,x11,16;
or x11,x11,x31; sd x11,k+6(x21); lhu x31,k+14(x7)` stores the 8 source bytes `k+6 .. k+13` as one
doubleword and reloads `x31` with the next halfword. -/

namespace Wide

theorem merge_byte (D : Word) (H : BitVec 16) (i : Nat) (hi : i < 8) :
    extractByte ((D <<< 16) ||| H.zeroExtend 64) i =
      if i < 2 then (H >>> (8*i)).truncate 8 else extractByte D (i-2) := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases low : i < 2
  · rw [if_pos low]
    have b2 : i*8+j < 64 := by omega
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hj, show i*8+j = 8*i+j by omega, show 8*i+j < 16 by omega]
    intro _; omega
  · rw [if_neg low]
    have b2 : i*8+j < 64 := by omega
    have b3 : ¬ (i*8+j < 16) := by omega
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hj, b2, b3]
    rw [BitVec.getLsbD_of_ge H _ (by omega), Bool.or_false, ← BitVec.getLsbD_eq_getElem]
    congr 1; omega

theorem half_src_byte (s : MachineState) (A i : Nat) (even : A % 2 = 0) (hi : i < 2) (fit : A+2 ≤ 2^64) :
    ((s.getHalfword (BitVec.ofNat 64 A)) >>> (8*i)).truncate 8 = s.getByte (BitVec.ofNat 64 (A+i)) := by
  unfold MachineState.getHalfword MachineState.getByte
  rw [align_eq A (by omega), align_eq (A+i) (by omega), offset_nat A (by omega), offset_nat (A+i) (by omega),
    show A+i - (A+i)%8 = A - A%8 by omega, half_byte _ _ _ (by omega) hi, show 2*(A%8/2)+i = (A+i)%8 by omega]

end Wide

open Wide

def mergeLoad (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr s (.LHU .x31 .x7 (BitVec.ofNat 12 (k+6)))

def mergeBody (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))))
    (.SLLI .x11 .x11 16)) (.OR .x11 .x11 .x31)) (.SD .x21 .x11 (BitVec.ofNat 12 (k+6)))

def mergeStep (k : Nat) (s : MachineState) : MachineState := mergeLoad (k+8) (mergeBody k s)

def mergesRun : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | j, n+1, s => mergesRun (j+1) n (mergeStep (8*j) s)

def mergeHead (s : MachineState) : MachineState := mergeLoad 0 (splitPrefix 0 s)

def mergeTail (k : Nat) (s : MachineState) : MachineState := execInstrBr s (.SH .x21 .x31 (BitVec.ofNat 12 (k+6)))

def MergeBodyAt (word k : Nat) : Prop :=
  Decodes word (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) ∧ Decodes (word+1) (.SLLI .x11 .x11 16) ∧
  Decodes (word+2) (.OR .x11 .x11 .x31) ∧ Decodes (word+3) (.SD .x21 .x11 (BitVec.ofNat 12 (k+6)))

instance (word k : Nat) : Decidable (MergeBodyAt word k) := by unfold MergeBodyAt; infer_instance

def MergesAt (word count : Nat) : Prop :=
  ∀ j < count, MergeBodyAt (word+5*j) (8*j) ∧ Decodes (word+5*j+4) (.LHU .x31 .x7 (BitVec.ofNat 12 (8*j+14)))

instance (word count : Nat) : Decidable (MergesAt word count) := by unfold MergesAt; infer_instance

/-- Facts about a straight-line block that copies `size` bytes from `S` to `T`, clobbering `x31` and `x11`. -/
structure MergePost (s t : MachineState) (S T size : Nat) : Prop where
  regs : ∀ r, r ≠ .x31 → r ≠ .x11 → t.getReg r = s.getReg r
  bytes : ByteCopy s t S T size
  below : ∀ q : Word, q.toNat < T - T % 8 → t.getMem q = s.getMem q

theorem BlockPost.merge {s t : MachineState} {S T size : Nat} (p : BlockPost s t S T size) :
    MergePost s t S T size := ⟨fun r h _ => p.regs r h, p.bytes, p.below⟩

theorem merge_join {s m t : MachineState} {S T a b : Nat}
    (first : MergePost s m S T a) (second : MergePost m t (S+a) (T+a) b)
    (apart : S+a+b ≤ T) (fit : T+a+b ≤ 2^64) : MergePost s t S T (a+b) :=
  ⟨fun r h g => (second.regs r h g).trans (first.regs r h g), copy_extend first.bytes second.bytes apart fit,
    fun q below => (second.below q (by omega)).trans (first.below q below)⟩

private theorem pcStep' (u : MachineState) (word n : Nat) (h : u.pc = BitVec.ofNat 64 (4096+4*(word+n))) :
    u.pc + 4 = BitVec.ofNat 64 (4096+4*(word+(n+1))) := by
  rw [h, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1

/-- `lhu x31,k+6(x7)`. -/
theorem merge_load (word k S : Nat) (s : MachineState) (code : Decodes word (.LHU .x31 .x7 (BitVec.ofNat 12 (k+6))))
    (fits : word < 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (immK : k+6 < 2048) (sa : (S+k+6) % 2 = 0)
    (sf : S+k+8 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeLoad k s) 1 ∧ (mergeLoad k s).pc = BitVec.ofNat 64 (4096+4*(word+1)) ∧
    (∀ r, r ≠ .x31 → (mergeLoad k s).getReg r = s.getReg r) ∧ (mergeLoad k s).mem = s.mem ∧
    (mergeLoad k s).getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (k+6)) = BitVec.ofNat 64 (S+k+6) := by
    rw [sr, sign12 _ immK, ← BitVec.ofNat_add, Nat.add_assoc]
  have valid : memoryArgumentsValid s (.LHU .x31 .x7 (BitVec.ofNat 12 (k+6))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ sa (by omega)
  refine ⟨run_step s word _ fits pc code rfl valid, pcStep' s word 0 (by simpa using pc), ?_, ?_, ?_⟩
  · intro r h
    simp only [mergeLoad, execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · simp only [mergeLoad, execInstrBr, MachineState.setPC]
    cases s; rfl
  · simp only [mergeLoad, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]

private theorem ne_nat {a b : Nat} (fa : a < 2^64) (fb : b < 2^64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun same => h (QOpening.nat_address_injective fa fb same)

/-- `ld x11,k+8(x7); slli x11,x11,16; or x11,x11,x31; sd x11,k+6(x21)` with `x31` the zero-extended
source halfword at `k+6`: the 8 source bytes `k+6 .. k+13` land at `T+k+6`. -/
theorem merge_body (word k S T : Nat) (s : MachineState) (code : MergeBodyAt word k)
    (fits : word+4 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : k+8 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+6) % 8 = 0)
    (sf : S+k+16 ≤ MEMORY_BYTES) (tf : T+k+14 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeBody k s) 4 ∧
    (mergeBody k s).pc = BitVec.ofNat 64 (4096+4*(word+4)) ∧
    (∀ r, r ≠ .x11 → (mergeBody k s).getReg r = s.getReg r) ∧
    MergePost s (mergeBody k s) (S+k+6) (T+k+6) 8 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k+8))
  let H := s.getHalfword (BitVec.ofNat 64 (S+k+6))
  let V := (D <<< 16) ||| H.zeroExtend 64
  let a := execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8)))
  let b := execInstrBr a (.SLLI .x11 .x11 16)
  let c := execInstrBr b (.OR .x11 .x11 .x31)
  let d := execInstrBr c (.SD .x21 .x11 (BitVec.ofNat 12 (k+6)))
  have hd : mergeBody k s = d := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x11) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (k+8)) = BitVec.ofNat 64 (S+k+8) := by
    rw [sr, sign12 _ immK, ← BitVec.ofNat_add, Nat.add_assoc]
  have aR (r : Reg) (h : r ≠ .x11) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a11 : a.getReg .x11 = D := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC]; cases s; rfl
  have bR (r : Reg) (h : r ≠ .x11) : b.getReg r = s.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, aR r h]
  have b11 : b.getReg .x11 = D <<< 16 := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0),
      a11]
    rfl
  have bMem : b.mem = s.mem := by simp only [b, execInstrBr, MachineState.setPC]; rw [← aMem]; cases a; rfl
  have cR (r : Reg) (h : r ≠ .x11) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, bR r h]
  have c11 : c.getReg .x11 = V := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0),
      b11, bR .x31 (by decide), h31]
    rfl
  have cMem : c.mem = s.mem := by simp only [c, execInstrBr, MachineState.setPC]; rw [← bMem]; cases b; rfl
  have dstAddr : c.getReg .x21 + signExtend12 (BitVec.ofNat 12 (k+6)) = BitVec.ofNat 64 (T+k+6) := by
    rw [cR .x21 (by decide), dr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_assoc]
  have dMem : d.mem = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).mem := by
    simp only [d, execInstrBr, MachineState.setPC, dstAddr, c11]
    simp only [MachineState.setMem, cMem]
  have dR (r : Reg) (h : r ≠ .x11) : d.getReg r = s.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, reg_setMem]; exact cR r h
  -- validity and steps
  obtain ⟨cLD, cSL, cOR, cSD⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ (by omega) (by omega)
  have vSD : memoryArgumentsValid c (.SD .x21 .x11 (BitVec.ofNat 12 (k+6))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ ta (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep' c word 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSL rfl rfl
  have r3 := run_step b (word+2) _ (by omega) pb cOR rfl rfl
  have r4 := run_step c (word+3) _ (by omega) pcc cSD rfl vSD
  rw [hd]
  refine ⟨((r1.next r2).next r3).next r4, pd, dR, ⟨fun r _ h => dR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, fun q below => ?_⟩⟩
  · have mem : d.getByte (BitVec.ofNat 64 (T+k+6+i)) = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getByte
        (BitVec.ofNat 64 (T+k+6+i)) := by simp only [MachineState.getByte, MachineState.getMem, dMem]
    rw [mem, byte_at _ (T+k+6) i ta hi (by omega), MachineState.getMem_setMem_eq, merge_byte D H i hi]
    by_cases low : i < 2
    · rw [if_pos low, half_src_byte s (S+k+6) i (by omega) low (by omega)]
    · rw [if_neg low, ← byte_at s (S+k+8) (i-2) (by omega) (by omega) (by omega),
        show S+k+8+(i-2) = S+k+6+i by omega]
  · have mem : d.getByte q = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getByte q := by
      simp only [MachineState.getByte, MachineState.getMem, dMem]
    rw [mem]
    unfold MachineState.getByte
    by_cases same : alignToDword q = BitVec.ofNat 64 (T+k+6)
    · exfalso
      exact out (byteOffset q) byteOffset_lt_8 (of_align q (T+k+6) same)
    · rw [MachineState.getMem_setMem_ne same]
  · have mem : d.getMem q = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getMem q := by
      simp only [MachineState.getMem, dMem]
    rw [mem]
    apply MachineState.getMem_setMem_ne
    intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at below
    omega

theorem getHalfword_congr {a b : MachineState} (h : a.mem = b.mem) (x : Word) : a.getHalfword x = b.getHalfword x := by
  simp only [MachineState.getHalfword, MachineState.getMem, h]

/-- A full merge step: the body, then `lhu x31,k+14(x7)`. -/
theorem merge_step (word k S T : Nat) (s : MachineState) (code : MergeBodyAt word k)
    (load : Decodes (word+4) (.LHU .x31 .x7 (BitVec.ofNat 12 (k+14))))
    (fits : word+5 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : k+14 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+6) % 8 = 0)
    (sf : S+k+16 ≤ MEMORY_BYTES) (tf : T+k+14 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeStep k s) 5 ∧
    (mergeStep k s).pc = BitVec.ofNat 64 (4096+4*(word+5)) ∧
    (mergeStep k s).getReg .x31 = ((mergeStep k s).getHalfword (BitVec.ofNat 64 (S+(k+8)+6))).zeroExtend 64 ∧
    MergePost s (mergeStep k s) (S+k+6) (T+k+6) 8 := by
  obtain ⟨run, pcB, regB, post⟩ := merge_body word k S T s code (by omega) pc sr dr h31 (by omega) sa ta sf tf
  have ld := merge_load (word+4) (k+8) S (mergeBody k s) (by simpa [Nat.add_assoc] using load) (by omega) pcB
    ((regB .x7 (by decide)).trans sr) (by omega) (by omega) (by omega)
  obtain ⟨runL, pcL, regL, memL, x31L⟩ := ld
  rw [show mergeStep k s = mergeLoad (k+8) (mergeBody k s) from rfl]
  refine ⟨run.next runL, by simpa [Nat.add_assoc] using pcL, ?_, ⟨fun r h g => (regL r h).trans (post.regs r h g),
    copy_congr_mem memL post.bytes, fun q below => (getMem_congr memL q).trans (post.below q below)⟩⟩
  rw [x31L, getHalfword_congr memL]

theorem run_merges (word S T : Nat) (sa : S % 8 = 0) (ta : T % 8 = 2) :
    ∀ (n j : Nat) (s : MachineState), MergesAt word (j+n) → word+5*(j+n) ≤ 1446 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+5*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 = BitVec.ofNat 64 T →
      s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+8*j+6))).zeroExtend 64 →
      8*(j+n)+6 < 2048 → S+8*(j+n)+8 ≤ T → T+8*(j+n)+6 ≤ MEMORY_BYTES →
      RunsOpeningBlock s (mergesRun j n s) (5*n) ∧
      (mergesRun j n s).pc = BitVec.ofNat 64 (4096+4*(word+5*(j+n))) ∧
      (mergesRun j n s).getReg .x31 =
        ((mergesRun j n s).getHalfword (BitVec.ofNat 64 (S+8*(j+n)+6))).zeroExtend 64 ∧
      MergePost s (mergesRun j n s) (S+8*j+6) (T+8*j+6) (8*n) := by
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ h31 _ _ _
    refine ⟨run_zero s, by simpa [mergesRun] using pc, by simpa [mergesRun] using h31,
      ⟨fun r _ _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩, fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr h31 imm apart room
    have ram : MEMORY_BYTES < 2^64 := by decide
    obtain ⟨cRun, cPC, c31, cPost⟩ := merge_step (word+5*j) (8*j) S T s (code j (by omega)).1
      (by simpa [Nat.add_assoc] using (code j (by omega)).2) (by omega) pc sr dr h31 (by omega) (by omega) (by omega)
      (by omega) (by omega)
    let m := mergeStep (8*j) s
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+5*(j+1))) := by rw [cPC, show word+5*j+5 = word+5*(j+1) by omega]
    have m31 : m.getReg .x31 = (m.getHalfword (BitVec.ofNat 64 (S+8*(j+1)+6))).zeroExtend 64 := by
      rw [c31, show S+(8*j+8)+6 = S+8*(j+1)+6 by omega]
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((cPost.regs .x7 (by decide) (by decide)).trans sr) ((cPost.regs .x21 (by decide) (by decide)).trans dr) m31
      (by omega) (by omega) (by omega)
    obtain ⟨rRun, rPC, r31, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : mergesRun j (n+1) s = mergesRun (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, by rw [r31, show S+8*(j+1+n)+6 = S+8*(j+(n+1))+6 by omega],
      ⟨fun r h g => (rRegs r h g).trans (cPost.regs r h g), ?_, ?_⟩⟩
    · rw [show 5*(n+1) = 5+5*n by omega]; exact cRun.next rRun
    · have tail : ByteCopy m (mergesRun (j+1) n m) (S+8*j+6+8) (T+8*j+6+8) (8*n) := by
        rw [show S+8*j+6+8 = S+8*(j+1)+6 by omega, show T+8*j+6+8 = T+8*(j+1)+6 by omega]
        exact rCopy
      rw [show 8*(n+1) = 8+8*n by omega]
      exact copy_extend cPost.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      exact cPost.below q (by omega)

/-- The head: `ld; sh; srli 16; sw` (the split prefix) and `lhu x31,6(x7)`. -/
theorem merge_head (word S T : Nat) (s : MachineState) (code : SplitAt word 0 false)
    (load : Decodes (word+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (fits : word+6 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (ta : T % 8 = 2) (sf : S+8 ≤ MEMORY_BYTES) (tf : T+6 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeHead s) 5 ∧
    (mergeHead s).pc = BitVec.ofNat 64 (4096+4*(word+5)) ∧
    (mergeHead s).getReg .x31 = ((mergeHead s).getHalfword (BitVec.ofNat 64 (S+6))).zeroExtend 64 ∧
    MergePost s (mergeHead s) S T 6 := by
  obtain ⟨run, pcP, post⟩ := split_chunk word 0 S T false s code (by omega) pc sr dr (by omega) (by omega)
    (by omega) (by omega) (by rw [if_neg (by decide)]; omega)
  simp only [Bool.false_eq_true, if_false] at run pcP post
  have ld := merge_load (word+4) 0 S (splitPrefix 0 s) (by simpa using load) (by omega) pcP
    ((post.regs .x7 (by decide)).trans sr) (by omega) (by omega) (by omega)
  obtain ⟨runL, pcL, regL, memL, x31L⟩ := ld
  rw [show mergeHead s = mergeLoad 0 (splitPrefix 0 s) from rfl]
  refine ⟨run.next runL, by simpa [Nat.add_assoc] using pcL, ?_, ⟨fun r h _ => (regL r h).trans (post.regs r h),
    copy_congr_mem memL (by simpa using post.bytes), fun q below => (getMem_congr memL q).trans (by simpa using post.below q below)⟩⟩
  rw [x31L, getHalfword_congr memL]

/-- The tail: `sh x31,k+6(x21)` with `x31` the zero-extended source halfword at `k+6`. -/
theorem merge_tail (word k S T : Nat) (s : MachineState) (code : Decodes word (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))))
    (fits : word < 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : k+6 < 2048) (sa : (S+k+6) % 2 = 0) (ta : (T+k+6) % 2 = 0)
    (sf : S+k+8 ≤ MEMORY_BYTES) (tf : T+k+8 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeTail k s) 1 ∧
    (mergeTail k s).pc = BitVec.ofNat 64 (4096+4*(word+1)) ∧
    MergePost s (mergeTail k s) (S+k+6) (T+k+6) 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  have dstAddr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (k+6)) = BitVec.ofNat 64 (T+k+6) := by
    rw [dr, sign12 _ immK, ← BitVec.ofNat_add, Nat.add_assoc]
  obtain ⟨copy, frame⟩ := half_store s (S+k+6) (T+k+6) sa ta (by omega) (by omega)
  have tMem : (mergeTail k s).mem =
      (s.setHalfword (BitVec.ofNat 64 (T+k+6)) (s.getHalfword (BitVec.ofNat 64 (S+k+6)))).mem := by
    simp only [mergeTail, execInstrBr, MachineState.setPC, dstAddr, h31, zero_truncate]
  have valid : memoryArgumentsValid s (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ ta (by omega)
  refine ⟨run_step s word _ fits pc code rfl valid, pcStep' s word 0 (by simpa using pc), ⟨?_, copy_congr_mem tMem copy, ?_⟩⟩
  · intro r _ _
    simp only [mergeTail, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  · intro q below
    rw [getMem_congr tMem q]
    apply frame
    intro same
    have := align_nat (T+k+6) (by omega)
    rw [← same] at this
    omega


/-! ### Fix chunks (the 6 mod 8 path)

For a destination at 6 mod 8 with `x31 = D_k >>> 16` (`D_k` the source doubleword at `k`), the step
`ld x11,k+8(x7); sd x31,k+2(x21); sh x11,k+8(x21); srli x31,x11,16` stores the doubleword at the
8-aligned `T+k+2` (its top two bytes are zero), overwrites those two bytes with the low halfword of the
next source doubleword `D_{k+1}`, and leaves `x31 = D_{k+1} >>> 16` for the next step. -/

namespace Wide

theorem shr16_byte (v : Word) (i : Nat) (hi : i < 6) : extractByte (v >>> 16) i = extractByte v (i+2) := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [show 16 + (i * 8 + j) = (i + 2) * 8 + j by omega]

end Wide

open Wide

def fixHead (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 0)))
    (.SH .x21 .x31 (BitVec.ofNat 12 0))) (.SRLI .x31 .x31 16)

def fixStep (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))))
    (.SD .x21 .x31 (BitVec.ofNat 12 (k+2)))) (.SH .x21 .x11 (BitVec.ofNat 12 (k+8)))) (.SRLI .x31 .x11 16)

def fixesRun : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | j, n+1, s => fixesRun (j+1) n (fixStep (8*j) s)

def fixWord (k : Nat) (s : MachineState) : MachineState := execInstrBr s (.SW .x21 .x31 (BitVec.ofNat 12 (k+2)))

def fixHalf (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (.SRLI .x31 .x31 32)) (.SH .x21 .x31 (BitVec.ofNat 12 (k+6)))

def FixHeadAt (word : Nat) : Prop :=
  Decodes word (.LD .x31 .x7 (BitVec.ofNat 12 0)) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 0)) ∧
  Decodes (word+2) (.SRLI .x31 .x31 16)

instance (word : Nat) : Decidable (FixHeadAt word) := by unfold FixHeadAt; infer_instance

def FixStepAt (word k : Nat) : Prop :=
  Decodes word (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) ∧ Decodes (word+1) (.SD .x21 .x31 (BitVec.ofNat 12 (k+2))) ∧
  Decodes (word+2) (.SH .x21 .x11 (BitVec.ofNat 12 (k+8))) ∧ Decodes (word+3) (.SRLI .x31 .x11 16)

instance (word k : Nat) : Decidable (FixStepAt word k) := by unfold FixStepAt; infer_instance

def FixesAt (word count : Nat) : Prop := ∀ j < count, FixStepAt (word+4*j) (8*j)

instance (word count : Nat) : Decidable (FixesAt word count) := by unfold FixesAt; infer_instance

def FixHalfAt (word k : Nat) : Prop :=
  Decodes word (.SRLI .x31 .x31 32) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 (k+6)))

instance (word k : Nat) : Decidable (FixHalfAt word k) := by unfold FixHalfAt; infer_instance

/-- `ld x31,0(x7); sh x31,0(x21); srli x31,x31,16`. -/
theorem fix_head (word S T : Nat) (s : MachineState) (code : FixHeadAt word)
    (fits : word+3 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (ta : T % 8 = 6) (apart : S+8 ≤ T) (tf : T+2 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixHead s) 3 ∧
    (fixHead s).pc = BitVec.ofNat 64 (4096+4*(word+3)) ∧
    (fixHead s).getReg .x31 = (fixHead s).getMem (BitVec.ofNat 64 S) >>> 16 ∧
    MergePost s (fixHead s) S T 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let v := s.getMem (BitVec.ofNat 64 S)
  let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 0))
  let b := execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 0))
  let c := execInstrBr b (.SRLI .x31 .x31 16)
  have hc : fixHead s = c := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x31) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 S := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_zero]
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a31 : a.getReg .x31 = v := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr : a.getReg .x21 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 T := by
    rw [aR .x21 (by decide), dr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_zero]
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have bMem : b.mem = (s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr, a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
  have cR (r : Reg) (h : r ≠ .x31) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, bR, aR r h]
  have c31 : c.getReg .x31 = v >>> 16 := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      bR, a31]
    rfl
  have cMem : c.mem = (s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)).mem := by
    rw [← bMem]; simp only [c, execInstrBr, MachineState.setPC, mem_setReg']
  let m1 := s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)
  have below (q : Word) (hq : q.toNat < T - T % 8) : c.getMem q = s.getMem q := by
    rw [getMem_congr cMem q]
    unfold MachineState.setHalfword; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat T (by omega)
    rw [← same] at this
    omega
  obtain ⟨cLD, cSH, cSR⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x31 .x7 (BitVec.ofNat 12 0)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ sa (by omega)
  have vSH : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 0)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ (by omega) (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl vSH
  have r3 := run_step b (word+2) _ (by omega) pb cSR rfl rfl
  rw [hc]
  refine ⟨(r1.next r2).next r3, pcc, ?_, ⟨fun r h _ => cR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [c31, below (BitVec.ofNat 64 S) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  · rw [show c.getByte (BitVec.ofNat 64 (T+i)) = m1.getByte (BitVec.ofNat 64 (T+i)) by
      simp only [MachineState.getByte, MachineState.getMem, cMem]; rfl,
      put_half_hit s T i _ (by omega) hi (by omega), bits_low v i hi, byte_at s S i sa (by omega) (by omega)]
  · rw [show c.getByte q = m1.getByte q by simp only [MachineState.getByte, MachineState.getMem, cMem]; rfl]
    exact put_half_miss s T _ (by omega) (by omega) q out

/-- One fix step at `k`: the 8 source bytes `k+2 .. k+9` land at the 8-aligned `T+k+2`. -/
theorem fix_step (word k S T : Nat) (s : MachineState) (code : FixStepAt word k)
    (fits : word+4 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : k+8 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (apart : S+k+16 ≤ T+k+2) (tf : T+k+10 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixStep k s) 4 ∧
    (fixStep k s).pc = BitVec.ofNat 64 (4096+4*(word+4)) ∧
    (fixStep k s).getReg .x31 = (fixStep k s).getMem (BitVec.ofNat 64 (S+(k+8))) >>> 16 ∧
    MergePost s (fixStep k s) (S+k+2) (T+k+2) 8 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  let E := s.getMem (BitVec.ofNat 64 (S+k+8))
  let a := execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8)))
  let b := execInstrBr a (.SD .x21 .x31 (BitVec.ofNat 12 (k+2)))
  let c := execInstrBr b (.SH .x21 .x11 (BitVec.ofNat 12 (k+8)))
  let d := execInstrBr c (.SRLI .x31 .x11 16)
  have hd : fixStep k s = d := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x11) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (k+8)) = BitVec.ofNat 64 (S+k+8) := by
    rw [sr, sign12 _ immK, ← BitVec.ofNat_add, Nat.add_assoc]
  have aR (r : Reg) (h : r ≠ .x11) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a11 : a.getReg .x11 = E := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) (o : Nat) (small : o < 2048) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (T+o) := by
    rw [same, dr, sign12 _ small, ← BitVec.ofNat_add]
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setMem]
  have bMem : b.mem = (s.setMem (BitVec.ofNat 64 (T+(k+2))) (D >>> 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr a (aR .x21 (by decide)) (k+2) (by omega),
      aR .x31 (by decide), h31]
    simp only [MachineState.setMem, aMem]
    all_goals rfl
  let m1 := s.setMem (BitVec.ofNat 64 (T+(k+2))) (D >>> 16)
  have cR (r : Reg) : c.getReg r = a.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, bR]
  have cMem : c.mem = (m1.setHalfword (BitVec.ofNat 64 (T+(k+8))) (E.truncate 16)).mem := by
    simp only [c, execInstrBr, MachineState.setPC, bR, dstAddr a (aR .x21 (by decide)) (k+8) (by omega), a11]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, bMem, m1]
    all_goals rfl
  let m2 := m1.setHalfword (BitVec.ofNat 64 (T+(k+8))) (E.truncate 16)
  have dR (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) : d.getReg r = s.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h), cR, aR r g]
  have d31 : d.getReg .x31 = E >>> 16 := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      cR, a11]
    rfl
  have dMem : d.mem = m2.mem := by
    rw [← cMem]; simp only [d, execInstrBr, MachineState.setPC, mem_setReg']
  have even8 : (T+(k+8)) % 2 = 0 := by omega
  have below (q : Word) (hq : q.toNat < (T+k+2) - (T+k+2) % 8) : d.getMem q = s.getMem q := by
    rw [getMem_congr dMem q]
    have one : m2.getMem q = m1.getMem q := by
      unfold m2 MachineState.setHalfword; dsimp only
      apply MachineState.getMem_setMem_ne
      intro same
      have := align_nat (T+(k+8)) (by omega)
      rw [← same] at this
      omega
    rw [one]
    apply MachineState.getMem_setMem_ne
    intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
    omega
  obtain ⟨cLD, cSD, cSH, cSR⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ (by omega) (by omega)
  have vSD : memoryArgumentsValid a (.SD .x21 .x31 (BitVec.ofNat 12 (k+2))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr a (aR .x21 (by decide)) (k+2) (by omega)]; exact access_ok _ _ (by omega) (by omega)
  have vSH : memoryArgumentsValid b (.SH .x21 .x11 (BitVec.ofNat 12 (k+8))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr b ((bR .x21).trans (aR .x21 (by decide))) (k+8) (by omega)]; exact access_ok _ _ even8 (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep' c word 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSD rfl vSD
  have r3 := run_step b (word+2) _ (by omega) pb cSH rfl vSH
  have r4 := run_step c (word+3) _ (by omega) pcc cSR rfl rfl
  rw [hd]
  refine ⟨((r1.next r2).next r3).next r4, pd, ?_, ⟨dR, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [d31, below (BitVec.ofNat 64 (S+(k+8))) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      ← Nat.add_assoc]
  · rw [show d.getByte (BitVec.ofNat 64 (T+k+2+i)) = m2.getByte (BitVec.ofNat 64 (T+k+2+i)) by
      simp only [MachineState.getByte, MachineState.getMem, dMem]]
    by_cases high : 6 ≤ i
    · have hit := put_half_hit m1 (T+(k+8)) (i-6) (E.truncate 16) even8 (by omega) (by omega)
      rw [show T+(k+8)+(i-6) = T+k+2+i by omega] at hit
      rw [hit, bits_low E (i-6) (by omega), ← byte_at s (S+k+8) (i-6) (by omega) (by omega) (by omega),
        show S+k+8+(i-6) = S+k+2+i by omega]
    · have miss := put_half_miss m1 (T+(k+8)) (E.truncate 16) even8 (by omega) (BitVec.ofNat 64 (T+k+2+i))
        (fun j hj => ne_nat (by omega) (by omega) (by omega))
      rw [miss, show T+k+2+i = (T+(k+2))+i by omega, byte_at m1 (T+(k+2)) i (by omega) (by omega) (by omega),
        MachineState.getMem_setMem_eq, shr16_byte D i (by omega),
        ← byte_at s (S+k) (i+2) sa (by omega) (by omega), show S+k+(i+2) = S+k+2+i by omega]
  · rw [show d.getByte q = m2.getByte q by simp only [MachineState.getByte, MachineState.getMem, dMem]]
    rw [put_half_miss m1 (T+(k+8)) _ even8 (by omega) q (fun j hj => by
      have := out (6+j) (by omega); rwa [show T+k+2+(6+j) = T+(k+8)+j by omega] at this)]
    unfold MachineState.getByte
    by_cases same : alignToDword q = BitVec.ofNat 64 (T+(k+2))
    · exfalso
      have back := of_align q (T+(k+2)) same
      exact out (byteOffset q) byteOffset_lt_8 (back.trans (congrArg (BitVec.ofNat 64) (by omega)))
    · rw [MachineState.getMem_setMem_ne same]

theorem fix_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) :
    (fixStep k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm g)
  have keep31 (u : MachineState) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [fixStep, execInstrBr, MachineState.getReg_setPC, reg_setMem, reg_setHalfword, keep, keep31]

theorem run_fixes (word S T : Nat) (sa : S % 8 = 0) (ta : T % 8 = 6) :
    ∀ (n j : Nat) (s : MachineState), FixesAt word (j+n) → word+4*(j+n) ≤ 1446 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+4*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 = BitVec.ofNat 64 T →
      s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+8*j)) >>> 16 →
      8*(j+n) < 2048 → S+14 ≤ T → S+8*n ≤ T → T+8*(j+n)+2 ≤ MEMORY_BYTES →
      RunsOpeningBlock s (fixesRun j n s) (4*n) ∧
      (fixesRun j n s).pc = BitVec.ofNat 64 (4096+4*(word+4*(j+n))) ∧
      (fixesRun j n s).getReg .x31 = (fixesRun j n s).getMem (BitVec.ofNat 64 (S+8*(j+n))) >>> 16 ∧
      MergePost s (fixesRun j n s) (S+8*j+2) (T+8*j+2) (8*n) := by
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ h31 _ _ _ _
    refine ⟨run_zero s, by simpa [fixesRun] using pc, by simpa [fixesRun] using h31,
      ⟨fun r _ _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩, fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr h31 imm apart apart2 room
    have ram : MEMORY_BYTES < 2^64 := by decide
    obtain ⟨cRun, cPC, c31, cPost⟩ := fix_step (word+4*j) (8*j) S T s (code j (by omega)) (by omega) pc sr dr h31
      (by omega) (by omega) (by omega) (by omega) (by omega)
    let m := fixStep (8*j) s
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+4*(j+1))) := by rw [cPC, show word+4*j+4 = word+4*(j+1) by omega]
    have m31 : m.getReg .x31 = m.getMem (BitVec.ofNat 64 (S+8*(j+1))) >>> 16 := by
      rw [c31, show S+(8*j+8) = S+8*(j+1) by omega]
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((cPost.regs .x7 (by decide) (by decide)).trans sr) ((cPost.regs .x21 (by decide) (by decide)).trans dr) m31
      (by omega) apart (by omega) (by omega)
    obtain ⟨rRun, rPC, r31, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : fixesRun j (n+1) s = fixesRun (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, by rw [r31, show S+8*(j+1+n) = S+8*(j+(n+1)) by omega],
      ⟨fun r h g => (rRegs r h g).trans (cPost.regs r h g), ?_, ?_⟩⟩
    · rw [show 4*(n+1) = 4+4*n by omega]; exact cRun.next rRun
    · have tail : ByteCopy m (fixesRun (j+1) n m) (S+8*j+2+8) (T+8*j+2+8) (8*n) := by
        rw [show S+8*j+2+8 = S+8*(j+1)+2 by omega, show T+8*j+2+8 = T+8*(j+1)+2 by omega]
        exact rCopy
      rw [show 8*(n+1) = 8+8*n by omega]
      exact copy_extend cPost.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      exact cPost.below q (by omega)

/-- `sw x31,k+2(x21)` with `x31 = D_k >>> 16`: the source bytes `k+2 .. k+5` land at `T+k+2`. -/
theorem fix_word (word k S T : Nat) (s : MachineState) (code : Decodes word (.SW .x21 .x31 (BitVec.ofNat 12 (k+2))))
    (fits : word+1 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : k+2 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (apart : S+k+8 ≤ T+k+2) (tf : T+k+6 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixWord k s) 1 ∧
    (fixWord k s).pc = BitVec.ofNat 64 (4096+4*(word+1)) ∧
    (fixWord k s).getReg .x31 = (fixWord k s).getMem (BitVec.ofNat 64 (S+k)) >>> 16 ∧
    MergePost s (fixWord k s) (S+k+2) (T+k+2) 4 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  have dstAddr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (k+2)) = BitVec.ofNat 64 (T+(k+2)) := by
    rw [dr, sign12 _ immK, ← BitVec.ofNat_add]
  have tMem : (fixWord k s).mem = (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).mem := by
    simp only [fixWord, execInstrBr, MachineState.setPC, dstAddr, h31]
    all_goals rfl
  have tR (r : Reg) : (fixWord k s).getReg r = s.getReg r := by
    simp only [fixWord, execInstrBr, MachineState.getReg_setPC, reg_setWord32]
  have word2 : (T+(k+2)) % 4 = 0 := by omega
  have below (q : Word) (hq : q.toNat < (T+k+2) - (T+k+2) % 8) : (fixWord k s).getMem q = s.getMem q := by
    rw [getMem_congr tMem q]
    unfold MachineState.setWord32; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat (T+(k+2)) (by omega)
    rw [← same] at this
    omega
  have valid : memoryArgumentsValid s (.SW .x21 .x31 (BitVec.ofNat 12 (k+2))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ word2 (by omega)
  refine ⟨run_step s word _ (by omega) pc code rfl valid, pcStep' s word 0 (by simpa using pc), ?_,
    ⟨fun r _ _ => tR r, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [tR, h31, below (BitVec.ofNat 64 (S+k)) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  · have hit := put_word_hit s (T+(k+2)) i ((D >>> 16).truncate 32) word2 hi (by omega)
    rw [show T+(k+2)+i = T+k+2+i by omega] at hit
    rw [show (fixWord k s).getByte (BitVec.ofNat 64 (T+k+2+i)) =
        (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).getByte (BitVec.ofNat 64 (T+k+2+i)) by
      simp only [MachineState.getByte, MachineState.getMem, tMem], hit, bits_mid D i hi,
      ← byte_at s (S+k) (2+i) sa (by omega) (by omega), show S+k+(2+i) = S+k+2+i by omega]
  · rw [show (fixWord k s).getByte q =
        (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).getByte q by
      simp only [MachineState.getByte, MachineState.getMem, tMem]]
    exact put_word_miss s (T+(k+2)) _ word2 (by omega) q (fun j hj => by
      have := out j hj; rwa [show T+k+2+j = T+(k+2)+j by omega] at this)

/-- `srli x31,x31,32; sh x31,k+6(x21)` with `x31 = D_k >>> 16`: the source bytes `k+6, k+7` land at `T+k+6`. -/
theorem fix_half (word k S T : Nat) (s : MachineState) (code : FixHalfAt word k)
    (fits : word+2 ≤ 1446) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : k+6 < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (tf : T+k+8 ≤ MEMORY_BYTES) (sf : S+k+8 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixHalf k s) 2 ∧
    (fixHalf k s).pc = BitVec.ofNat 64 (4096+4*(word+2)) ∧
    MergePost s (fixHalf k s) (S+k+6) (T+k+6) 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  let a := execInstrBr s (.SRLI .x31 .x31 32)
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have a31 : a.getReg .x31 = (D >>> 16) >>> 32 := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      h31]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr : a.getReg .x21 + signExtend12 (BitVec.ofNat 12 (k+6)) = BitVec.ofNat 64 (T+(k+6)) := by
    rw [aR .x21 (by decide), dr, sign12 _ immK, ← BitVec.ofNat_add]
  have even6 : (T+(k+6)) % 2 = 0 := by omega
  let u := ((D >>> 16) >>> 32).truncate 16
  have tMem : (fixHalf k s).mem = (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).mem := by
    rw [show fixHalf k s = execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))) from rfl]
    simp only [execInstrBr, MachineState.setPC, dstAddr, a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
    all_goals rfl
  have tR (r : Reg) (h : r ≠ .x31) : (fixHalf k s).getReg r = s.getReg r := by
    simp only [fixHalf, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]; exact aR r h
  obtain ⟨cSR, cSH⟩ := code
  have valid : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 (k+6))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ even6 (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have r1 := run_step s word _ (by omega) pc cSR rfl rfl
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl valid
  refine ⟨r1.next r2, pcStep' a word 1 pa, ⟨fun r h _ => tR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, fun q hq => ?_⟩⟩
  · have hit := put_half_hit s (T+(k+6)) i u even6 hi (by omega)
    rw [show T+(k+6)+i = T+k+6+i by omega] at hit
    rw [show (fixHalf k s).getByte (BitVec.ofNat 64 (T+k+6+i)) =
        (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).getByte (BitVec.ofNat 64 (T+k+6+i)) by
      simp only [MachineState.getByte, MachineState.getMem, tMem], hit, bits_high D i hi,
      ← byte_at s (S+k) (6+i) sa (by omega) (by omega), show S+k+(6+i) = S+k+6+i by omega]
  · rw [show (fixHalf k s).getByte q = (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).getByte q by
      simp only [MachineState.getByte, MachineState.getMem, tMem]]
    exact put_half_miss s (T+(k+6)) u even6 (by omega) q (fun j hj => by
      have := out j hj; rwa [show T+k+6+j = T+(k+6)+j by omega] at this)
  · rw [getMem_congr tMem q]
    unfold MachineState.setHalfword; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat (T+(k+6)) (by omega)
    rw [← same] at this
    omega

structure FixBlock (w : Nat) : Prop where
  h32 : FixHeadAt w
  f32 : FixesAt (w+3) 3
  w32 : Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 26))
  t32 : FixHalfAt (w+16) 24
  b32 : Decodes (w+18) (.JALR .x0 .x10 124)
  h30 : FixHeadAt (w+25)
  f30 : FixesAt (w+28) 3
  w30 : Decodes (w+40) (.SW .x21 .x31 (BitVec.ofNat 12 26))
  b30 : Decodes (w+41) (.JALR .x0 .x10 116)
  h16 : FixHeadAt (w+48)
  f16 : FixesAt (w+51) 1
  w16 : Decodes (w+55) (.SW .x21 .x31 (BitVec.ofNat 12 10))
  t16 : FixHalfAt (w+56) 8
  b16 : Decodes (w+58) (.JALR .x0 .x10 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fix_blocks : FixBlock (blockWord 3) := by constructor <;> decide

theorem fix_block (j : Nat) (hj : j < 7) (h6 : (2*j) % 8 = 6) : FixBlock (blockWord j) := by
  have d := fix_blocks
  interval_cases j <;> first | omega | exact d

structure MergeBlock (w : Nat) : Prop where
  h32 : SplitAt w 0 false
  l32 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6))
  m32 : MergesAt (w+5) 3
  t32 : Decodes (w+20) (.SH .x21 .x31 (BitVec.ofNat 12 30))
  b32 : Decodes (w+21) (.JALR .x0 .x10 124)
  h30 : SplitAt (w+25) 0 false
  l30 : Decodes (w+29) (.LHU .x31 .x7 (BitVec.ofNat 12 6))
  m30 : MergesAt (w+30) 2
  e30 : MergeBodyAt (w+40) 16
  b30 : Decodes (w+44) (.JALR .x0 .x10 116)
  h16 : SplitAt (w+48) 0 false
  l16 : Decodes (w+52) (.LHU .x31 .x7 (BitVec.ofNat 12 6))
  m16 : MergesAt (w+53) 1
  t16 : Decodes (w+58) (.SH .x21 .x31 (BitVec.ofNat 12 14))
  b16 : Decodes (w+59) (.JALR .x0 .x10 60)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem merge_blocks : MergeBlock (blockWord 1) ∧ MergeBlock (blockWord 5) :=
  ⟨by constructor <;> decide, by constructor <;> decide⟩

theorem merge_block (j : Nat) (hj : j < 7) (h2 : (2*j) % 8 = 2) : MergeBlock (blockWord j) := by
  have d := merge_blocks
  interval_cases j <;> first | omega | exact d.1 | exact d.2

/-! ### The stub paths -/

structure Moves (u v : MachineState) (changed : Reg) : Prop where
  regs : ∀ r, r ≠ changed → v.getReg r = u.getReg r
  mem : v.mem = u.mem

theorem x0_any (u v : MachineState) : v.getReg .x0 = u.getReg .x0 := rfl

theorem keep_x0 {u v : MachineState} (m : Moves u v .x0) (r : Reg) : v.getReg r = u.getReg r := by
  by_cases z : r = .x0
  · subst z; exact x0_any _ _
  · exact m.regs r z

theorem jal_facts (u : MachineState) (off : BitVec 21) :
    let v := execInstrBr u (.JAL .x10 off)
    v.pc = u.pc + signExtend21 off ∧ v.getReg .x10 = u.pc + 4 ∧ Moves u v .x10 := by
  refine ⟨rfl, by simp only [execInstrBr, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide),
    fun r h => ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · simp only [execInstrBr, MachineState.setPC, mem_setReg']

theorem andi_facts (u : MachineState) :
    let v := execInstrBr u (.ANDI .x31 .x21 7)
    v.pc = u.pc + 4 ∧ v.getReg .x31 = u.getReg .x21 &&& signExtend12 7 ∧ Moves u v .x31 := by
  refine ⟨rfl, by simp only [execInstrBr, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide),
    fun r h => ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · simp only [execInstrBr, MachineState.setPC, mem_setReg']

theorem addi_facts (u : MachineState) :
    let v := execInstrBr u (.ADDI .x31 .x31 4092)
    v.pc = u.pc + 4 ∧ v.getReg .x31 = u.getReg .x31 + signExtend12 4092 ∧ Moves u v .x31 := by
  refine ⟨rfl, by simp only [execInstrBr, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide),
    fun r h => ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · simp only [execInstrBr, MachineState.setPC, mem_setReg']

theorem beq_facts (u : MachineState) (off : BitVec 13) :
    let v := execInstrBr u (.BEQ .x31 .x0 off)
    v.pc = (if u.getReg .x31 = 0#64 then u.pc + signExtend13 off else u.pc + 4) ∧ Moves u v .x0 := by
  refine ⟨?_, fun r _ => ?_, ?_⟩
  · simp only [execInstrBr, show (u.getReg .x0) = 0#64 from rfl]
    by_cases h : u.getReg .x31 = 0#64 <;> simp [h, MachineState.setPC]
  · simp only [execInstrBr]; split <;> rfl
  · simp only [execInstrBr]; split <;> rfl

theorem jalr_facts (u : MachineState) (off : BitVec 12) :
    let v := execInstrBr u (.JALR .x0 .x10 off)
    v.pc = (u.getReg .x10 + signExtend12 off) &&& ~~~1#64 ∧ Moves u v .x0 := by
  refine ⟨rfl, fun r h => ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · simp only [execInstrBr, MachineState.setPC, mem_setReg']

theorem ofNat_step (a b : Nat) : BitVec.ofNat 64 (4096+4*a) + BitVec.ofNat 64 (4*b) = BitVec.ofNat 64 (4096+4*(a+b)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem ofNat_four (a : Nat) : BitVec.ofNat 64 (4096+4*a) + 4 = BitVec.ofNat 64 (4096+4*(a+1)) := by
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1

theorem low_bits (x : Word) (T : Nat) (fit : T < 2^64) (sum : x = BitVec.ofNat 64 T) :
    x &&& signExtend12 7 = BitVec.ofNat 64 (T % 8) := by
  subst sum
  apply BitVec.eq_of_toNat_eq
  rw [show signExtend12 7 = (7#64 : Word) from rfl, BitVec.toNat_and,
    show (7#64 : Word).toNat = 2^3-1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit]
  omega

/-- Distance (in words) from a stub's first word to its doubleword path. -/
def CopySite.dword (site : CopySite) : Nat := if site.size = 32 then 29 else 27

def enterState (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr s (entryJump site)) (.ANDI .x31 .x21 7))
    (.BEQ .x31 .x0 (BitVec.ofNat 13 (4*(site.dword-1))))

def slowState (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (enterState site s) (.ADDI .x31 .x31 4092)) (.BEQ .x31 .x0 140)

structure WideInputs (site : CopySite) (s : MachineState) (S T : Nat) : Prop where
  wide : site.wide = true
  pc : s.pc = BitVec.ofNat 64 (4096+4*site.start)
  src : s.getReg .x7 = BitVec.ofNat 64 S
  dst : s.getReg .x21 = BitVec.ofNat 64 T
  srcAligned : S % 8 = 0
  dstEven : T % 2 = 0
  apart : S+site.size ≤ T
  room : T+site.size ≤ MEMORY_BYTES
  path : site.direct = true → ∃ B j, s.getReg .x14 = BitVec.ofNat 64 B ∧ j < 7 ∧ (2*j) % 8 = T % 8 ∧
    B+site.imm = 4096+4*(blockWord j+site.inner)

structure Entered (site : CopySite) (s e : MachineState) (S T : Nat) : Prop where
  x10 : e.getReg .x10 = BitVec.ofNat 64 (4096+4*(site.start+1))
  src : e.getReg .x7 = BitVec.ofNat 64 S
  dst : e.getReg .x21 = BitVec.ofNat 64 T
  mem : e.mem = s.mem
  regs : ∀ r, r ≠ .x31 → r ≠ .x10 → e.getReg r = s.getReg r

theorem stub_dispatch (site : CopySite) (narrow : site.size = 30) : Dispatch site.stub site.dword := by
  unfold CopySite.stub CopySite.dword
  simp only [narrow, if_true, show (30 = 32) = False by decide, if_false]
  exact stub30_code.dispatch

theorem enter_facts (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (narrow : site.size = 30) (nd : site.direct = false) :
    RunsOpeningBlock s (enterState site s) 3 ∧ Entered site s (enterState site s) S T ∧
    (enterState site s).getReg .x31 = BitVec.ofNat 64 (T % 8) ∧
    (enterState site s).pc = (if T % 8 = 0 then BitVec.ofNat 64 (4096+4*(site.stub+site.dword))
      else BitVec.ofNat 64 (4096+4*(site.stub+2))) := by
  have facts := site_facts site input.wide
  have code := stub_dispatch site narrow
  have sf := facts.startFit
  have stubSmall : site.stub+55 ≤ 936 := by unfold CopySite.stub; split <;> decide
  have dw : site.dword = 29 ∨ site.dword = 27 := by unfold CopySite.dword; split <;> simp
  have andBits := low_bits (s.getReg .x21) T (by have := input.room; unfold MEMORY_BYTES at this; omega) input.dst
  have entry : Decodes site.start (entryJump site) := by
    have e := facts.entry
    rw [nd, if_neg (by decide)] at e
    exact e
  have run1 := run_step s site.start _ (by omega) input.pc entry rfl rfl
  obtain ⟨p1, x10a, m1⟩ := jal_facts s (BitVec.ofNat 21 (4*(site.stub-site.start)))
  generalize he1 : execInstrBr s (.JAL .x10 (BitVec.ofNat 21 (4*(site.stub-site.start)))) = e1 at p1 x10a m1
  have run1' : RunsOpeningBlock s e1 1 := by rw [← he1]; exact run1
  have pc1 : e1.pc = BitVec.ofNat 64 (4096+4*site.stub) := by rw [p1, input.pc]; exact facts.jump
  have run2 := run_step e1 site.stub _ (by omega) pc1 code.test rfl rfl
  obtain ⟨p2, x31b, m2⟩ := andi_facts e1
  generalize he2 : execInstrBr e1 (.ANDI .x31 .x21 7) = e2 at p2 x31b m2 run2
  have pc2 : e2.pc = BitVec.ofNat 64 (4096+4*(site.stub+1)) := by rw [p2, pc1, ofNat_four]
  have v31 : e2.getReg .x31 = BitVec.ofNat 64 (T % 8) := by rw [x31b, m1.regs .x21 (by decide), andBits]
  have run3 := run_step e2 (site.stub+1) _ (by omega) pc2 code.eight rfl rfl
  obtain ⟨p3, m3⟩ := beq_facts e2 (BitVec.ofNat 13 (4*(site.dword-1)))
  generalize he3 : execInstrBr e2 (.BEQ .x31 .x0 (BitVec.ofNat 13 (4*(site.dword-1)))) = e3 at p3 m3 run3
  have same : enterState site s = e3 := by rw [← he3, ← he2, ← he1]; unfold enterState entryJump; exact Eq.refl _
  rw [same]
  have keep (r : Reg) (a : r ≠ .x31) (b : r ≠ .x10) : e3.getReg r = s.getReg r := by
    by_cases z : r = .x0
    · subst z; exact x0_any _ _
    · rw [m3.regs r z, m2.regs r a, m1.regs r b]
  have total := (run1'.next run2).next run3
  rw [show 1+1+1 = 3 from rfl] at total
  refine ⟨total, ⟨?_, ?_, ?_, ?_, keep⟩, by rw [m3.regs .x31 (by decide), v31], ?_⟩
  · rw [m3.regs .x10 (by decide), m2.regs .x10 (by decide), x10a, input.pc, ofNat_four]
  · rw [keep _ (by decide) (by decide), input.src]
  · rw [keep .x21 (by decide) (by decide)]; exact input.dst
  · rw [m3.mem, m2.mem, m1.mem]
  · rw [p3, v31, pc2]
    have cls : T % 8 = 0 ∨ T % 8 = 2 ∨ T % 8 = 4 ∨ T % 8 = 6 := by have := input.dstEven; omega
    rcases cls with h | h | h | h <;> rw [h]
    · rw [if_pos rfl, if_pos rfl]
      rcases dw with d | d <;> rw [d]
      · rw [show site.stub+29 = site.stub+1+28 by omega,
          show signExtend13 (BitVec.ofNat 13 (4*(29-1))) = BitVec.ofNat 64 (4*28) from rfl, ofNat_step]
      · rw [show site.stub+27 = site.stub+1+26 by omega,
          show signExtend13 (BitVec.ofNat 13 (4*(27-1))) = BitVec.ofNat 64 (4*26) from rfl, ofNat_step]
    all_goals rw [if_neg (by decide), if_neg (by decide), ofNat_four]

theorem slow_facts (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (narrow : site.size = 30) (nd : site.direct = false) (slow : T % 8 ≠ 0) :
    RunsOpeningBlock s (slowState site s) 5 ∧ Entered site s (slowState site s) S T ∧
    (slowState site s).pc = (if T % 8 = 4 then BitVec.ofNat 64 (4096+4*(site.stub+38))
      else BitVec.ofNat 64 (4096+4*(site.stub+4))) := by
  have code := stub_dispatch site narrow
  have stubSmall : site.stub+55 ≤ 936 := by unfold CopySite.stub; split <;> decide
  obtain ⟨run3, entered, x31e, pc3⟩ := enter_facts site s S T input narrow nd
  rw [if_neg slow] at pc3
  generalize he3 : enterState site s = e3 at run3 entered pc3 x31e
  have run4 := run_step e3 (site.stub+2) _ (by omega) pc3 code.less rfl rfl
  obtain ⟨p4, x31c, m4⟩ := addi_facts e3
  generalize he4 : execInstrBr e3 (.ADDI .x31 .x31 4092) = e4 at p4 x31c m4 run4
  have pc4 : e4.pc = BitVec.ofNat 64 (4096+4*(site.stub+3)) := by rw [p4, pc3, ofNat_four]
  have run5 := run_step e4 (site.stub+3) _ (by omega) pc4 code.four rfl rfl
  obtain ⟨p5, m5⟩ := beq_facts e4 140
  generalize he5 : execInstrBr e4 (.BEQ .x31 .x0 140) = e5 at p5 m5 run5
  have same : slowState site s = e5 := by rw [← he5, ← he4, ← he3]; unfold slowState; exact Eq.refl _
  rw [same]
  have keep (r : Reg) (a : r ≠ .x31) : e5.getReg r = e3.getReg r := by
    by_cases z : r = .x0
    · subst z; exact x0_any _ _
    · rw [m5.regs r z, m4.regs r a]
  have total := (run3.next run4).next run5
  rw [show 3+1+1 = 5 from rfl] at total
  refine ⟨total, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [keep .x10 (by decide)]; exact entered.x10
  · rw [keep _ (by decide)]; exact entered.src
  · rw [keep .x21 (by decide)]; exact entered.dst
  · rw [m5.mem, m4.mem]; exact entered.mem
  · intro r a b; rw [keep r a]; exact entered.regs r a b
  · rw [p5, x31c, x31e, pc4]
    have cls : T % 8 = 2 ∨ T % 8 = 4 ∨ T % 8 = 6 := by have := input.dstEven; omega
    rcases cls with h | h | h <;> rw [h]
    · rw [if_neg (by decide), if_neg (by decide), ofNat_four]
    · rw [if_pos (by decide), if_pos rfl, show site.stub+38 = site.stub+3+35 by omega,
        show signExtend13 140 = BitVec.ofNat 64 (4*35) from rfl, ofNat_step]
    · rw [if_neg (by decide), if_neg (by decide), ofNat_four]

/-- A direct site's entry: `jalr x10,imm(x14)` into its block's path. -/
def directEnter (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr s (.JALR .x10 .x14 (BitVec.ofNat 12 site.imm))

theorem mask_even (n : Nat) (fit : n < 2^64) (even : n % 2 = 0) :
    BitVec.ofNat 64 n &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  rcases i with _ | i
  · have bit : (BitVec.ofNat 64 n).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, even]
    rw [bit]; simp
  · simp [hi, BitVec.getLsbD_ofNat]

theorem direct_of_size (site : CopySite) (h : site.size ≠ 30) : site.direct = true := by
  cases site <;> simp_all [CopySite.size, CopySite.direct]

theorem inner_le (site : CopySite) : site.inner ≤ 48 := by
  unfold CopySite.inner; split_ifs <;> omega

theorem direct_facts (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (d : site.direct = true) :
    ∃ j, j < 7 ∧ (2*j) % 8 = T % 8 ∧ RunsOpeningBlock s (directEnter site s) 1 ∧
      Entered site s (directEnter site s) S T ∧
      (directEnter site s).pc = BitVec.ofNat 64 (4096+4*(blockWord j+site.inner)) := by
  have facts := site_facts site input.wide
  have sf := facts.startFit
  have entry : Decodes site.start (.JALR .x10 .x14 (BitVec.ofNat 12 site.imm)) := by
    have e := facts.entry
    rw [d, if_pos rfl] at e
    exact e
  obtain ⟨B, j, x14, hj, align, hit⟩ := input.path d
  have run1 := run_step s site.start _ (by omega) input.pc entry rfl rfl
  refine ⟨j, hj, align, run1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [directEnter, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide), input.pc, ofNat_four]
  · simp only [directEnter, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact input.src
  · simp only [directEnter, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact input.dst
  · simp only [directEnter, execInstrBr, MachineState.setPC, mem_setReg']
  · intro r _ b
    simp only [directEnter, execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm b)
  · simp only [directEnter, execInstrBr]
    rw [x14, sign12 _ facts.immSmall, ← BitVec.ofNat_add, hit]
    have := inner_le site
    apply mask_even
    · unfold blockWord tableWord; omega
    · omega

/-! ### The paths -/

def dword32 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 8 0 0 4 (directEnter site s)) (.JALR .x0 .x10 124)

def word32 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 4 0 0 8 (directEnter site s)) (.JALR .x0 .x10 124)

def fix32 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (fixHalf 24 (fixWord 24 (fixesRun 0 3 (fixHead (directEnter site s))))) (.JALR .x0 .x10 124)

def merge32 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (mergeTail 24 (mergesRun 0 3 (mergeHead (directEnter site s)))) (.JALR .x0 .x10 124)

def merge30d (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (mergeBody 16 (mergesRun 0 2 (mergeHead (directEnter site s)))) (.JALR .x0 .x10 116)

def merge16 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (mergeTail 8 (mergesRun 0 1 (mergeHead (directEnter site s)))) (.JALR .x0 .x10 60)

def dword30d (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 2 28 0 1 (pairsRun 4 24 0 1 (pairsRun 8 0 0 3 (directEnter site s)))) (.JALR .x0 .x10 116)

def word30d (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 2 28 0 1 (pairsRun 4 0 0 7 (directEnter site s))) (.JALR .x0 .x10 116)

def fix30d (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (fixWord 24 (fixesRun 0 3 (fixHead (directEnter site s)))) (.JALR .x0 .x10 116)

def dword16 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 8 0 0 2 (directEnter site s)) (.JALR .x0 .x10 60)

def word16 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 4 0 0 4 (directEnter site s)) (.JALR .x0 .x10 60)

def fix16 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (fixHalf 8 (fixWord 8 (fixesRun 0 1 (fixHead (directEnter site s))))) (.JALR .x0 .x10 60)

def dword30 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 2 28 0 1 (pairsRun 4 24 0 1 (pairsRun 8 0 0 3 (enterState site s)))) (.JALR .x0 .x10 116)

def word30 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (pairsRun 2 28 0 1 (pairsRun 4 0 0 7 (slowState site s))) (.JALR .x0 .x10 116)

def split30 (site : CopySite) (s : MachineState) : MachineState :=
  execInstrBr (splitPrefix 24 (splitsRun 0 3 (slowState site s))) (.JALR .x0 .x10 116)

/-- The state after a wide site's copy: the path for the destination `x21`'s alignment. -/
def wideState (site : CopySite) (s : MachineState) : MachineState :=
  let t := (s.getReg .x21).toNat % 8
  if site.size = 32 then
    if t = 0 then dword32 site s else if t = 4 then word32 site s else if t = 2 then merge32 site s
    else fix32 site s
  else if site.size = 16 then
    if t = 0 then dword16 site s else if t = 4 then word16 site s else if t = 2 then merge16 site s
    else fix16 site s
  else if site.direct then
    if t = 0 then dword30d site s else if t = 4 then word30d site s else if t = 2 then merge30d site s
    else fix30d site s
  else
    if t = 0 then dword30 site s else if t = 4 then word30 site s else split30 site s

/-- Cycles of a wide site's copy into `target`, including the entry and (the cap site) the
dispatch. -/
def wideCost (site : CopySite) (target : Nat) : Nat :=
  if site.size = 32 then
    (if target % 8 = 0 then 10 else if target % 8 = 4 then 18 else if target % 8 = 2 then 23 else 20)
  else if site.size = 16 then
    (if target % 8 = 0 then 6 else if target % 8 = 4 then 10 else if target % 8 = 2 then 13 else 12)
  else if site.direct then
    (if target % 8 = 0 then 12 else if target % 8 = 4 then 18 else if target % 8 = 2 then 21 else 18)
  else
    (if target % 8 = 0 then 14 else if target % 8 = 4 then 22 else 28)

structure WideDone (site : CopySite) (s t : MachineState) (S T cost : Nat) : Prop where
  run : RunsOpeningBlock s t cost
  pc : t.pc = BitVec.ofNat 64 (4096+4*(site.start+site.size))
  regs : ∀ r, r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → t.getReg r = s.getReg r
  bytes : ByteCopy s t S T site.size
  below : ∀ q : Word, q.toNat < T - T % 8 → t.getMem q = s.getMem q

private theorem stub_of (site : CopySite) (h : site.size = 32) : site.stub = 826 ∧ site.dword = 29 := by
  unfold CopySite.stub CopySite.dword; simp [h]

private theorem stub_of30 (site : CopySite) (h : site.size = 30) : site.stub = 881 ∧ site.dword = 27 := by
  unfold CopySite.stub CopySite.dword; simp [h]

private theorem finish (site : CopySite) (wide : site.wide = true) (s e c f : MachineState) (S T cost : Nat) (sz : Nat)
    (hsz : site.size = sz) (back : BitVec 12) (hback : back = BitVec.ofNat 12 (4*(sz-1)))
    (entered : Entered site s e S T) (run : RunsOpeningBlock s f cost)
    (post : BlockPost e c S T sz) (hf : f = execInstrBr c (.JALR .x0 .x10 back)) :
    WideDone site s f S T cost := by
  have facts := site_facts site wide
  obtain ⟨pJ, mJ⟩ := jalr_facts c back
  rw [← hf] at pJ mJ
  refine ⟨run, ?_, ?_, ?_, ?_⟩
  · rw [pJ, post.regs .x10 (by decide), entered.x10, hback]
    have := facts.back
    rw [hsz] at this ⊢
    exact this
  · intro r a b _; rw [keep_x0 mJ r, post.regs r a, entered.regs r a b]
  · rw [hsz]; exact copy_congr_mem mJ.mem (copy_congr_before entered.mem.symm post.bytes)
  · intro q below; rw [getMem_congr mJ.mem, post.below q below, getMem_congr entered.mem]

private theorem finish_merge (site : CopySite) (wide : site.wide = true) (s e c f : MachineState) (S T cost : Nat)
    (sz : Nat) (hsz : site.size = sz) (back : BitVec 12) (hback : back = BitVec.ofNat 12 (4*(sz-1)))
    (entered : Entered site s e S T) (run : RunsOpeningBlock s f cost)
    (post : MergePost e c S T sz) (hf : f = execInstrBr c (.JALR .x0 .x10 back)) :
    WideDone site s f S T cost := by
  have facts := site_facts site wide
  obtain ⟨pJ, mJ⟩ := jalr_facts c back
  rw [← hf] at pJ mJ
  refine ⟨run, ?_, ?_, ?_, ?_⟩
  · rw [pJ, post.regs .x10 (by decide) (by decide), entered.x10, hback]
    have := facts.back
    rw [hsz] at this ⊢
    exact this
  · intro r a b g; rw [keep_x0 mJ r, post.regs r a g, entered.regs r a b]
  · rw [hsz]; exact copy_congr_mem mJ.mem (copy_congr_before entered.mem.symm post.bytes)
  · intro q below; rw [getMem_congr mJ.mem, post.below q below, getMem_congr entered.mem]

private theorem post_join {s m t : MachineState} {S T a b : Nat}
    (first : BlockPost s m S T a) (second : BlockPost m t (S+a) (T+a) b)
    (apart : S+a+b ≤ T) (fit : T+a+b ≤ 2^64) : BlockPost s t S T (a+b) :=
  ⟨fun r h => (second.regs r h).trans (first.regs r h), copy_extend first.bytes second.bytes apart fit,
    fun q below => (second.below q (by omega)).trans (first.below q below)⟩

private theorem block_bound (j : Nat) (hj : j < 7) : blockWord j+64 ≤ 1446 := by
  unfold blockWord tableWord; omega

theorem dword32_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 32) (h : T % 8 = 0) : WideDone site s (dword32 site s) S T 10 := by
  have apart := input.apart
  have room := input.room
  rw [sz] at apart room
  obtain ⟨j, hj, align, run3, entered, pc3⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := dword_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 0 by simp [CopySite.inner, sz]] at pc3
  generalize he3 : directEnter site s = e3 at run3 entered pc3
  obtain ⟨runP, pcP, postP⟩ := run_pairs 8 (by decide) (blockWord j) 0 S T (by simpa using input.srcAligned)
    (by simpa using h) 4 0 e3 (by simpa using code.p32) (by omega) (by simpa using pc3) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hc : pairsRun 8 0 0 4 e3 = c at runP pcP postP
  have runJ := run_step c (blockWord j+8) _ (by omega) (by simpa using pcP) code.b32 rfl rfl
  have same : dword32 site s = execInstrBr c (.JALR .x0 .x10 124) := by rw [← hc, ← he3]; rfl
  rw [same]
  exact finish site input.wide s e3 c _ S T 10 32 sz 124 rfl entered (by simpa using (run3.next runP).next runJ)
    (by simpa using postP) rfl

theorem word32_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 32) (h : T % 8 = 4) : WideDone site s (word32 site s) S T 18 := by
  have apart := input.apart
  have room := input.room
  rw [sz] at apart room
  obtain ⟨j, hj, align, run5, entered, pc5⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := word_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 0 by simp [CopySite.inner, sz]] at pc5
  generalize he5 : directEnter site s = e5 at run5 entered pc5
  obtain ⟨runP, pcP, postP⟩ := run_pairs 4 (by decide) (blockWord j) 0 S T (by have := input.srcAligned; omega)
    (by omega) 8 0 e5 (by simpa using code.p32) (by omega) (by simpa using pc5) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hc : pairsRun 4 0 0 8 e5 = c at runP pcP postP
  have runJ := run_step c (blockWord j+16) _ (by omega) (by simpa using pcP) code.b32 rfl rfl
  have same : word32 site s = execInstrBr c (.JALR .x0 .x10 124) := by rw [← hc, ← he5]; rfl
  rw [same]
  exact finish site input.wide s e5 c _ S T 18 32 sz 124 rfl entered (by simpa using (run5.next runP).next runJ)
    (by simpa using postP) rfl

theorem merge32_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 32) (h : T % 8 = 2) : WideDone site s (merge32 site s) S T 23 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := merge_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 0 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head (blockWord j) S T e code.h32 (by simpa using code.l32) (by omega)
    (by simpa using pc1) entered.src entered.dst sa h (by omega) (by omega)
  generalize hh : mergeHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (blockWord j+5) S T sa h 3 0 hs (by simpa using code.m32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 3 hs = m at runM pcM m31 postM
  obtain ⟨runT, pcT, postT⟩ := merge_tail (blockWord j+20) 24 S T m (by simpa using code.t32) (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x21 (by decide) (by decide)).trans dst1)
    (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : mergeTail 24 m = t at runT pcT postT
  have runJ := run_step t (blockWord j+21) _ (by omega) (by simpa [Nat.add_assoc] using pcT) code.b32 rfl rfl
  have same : merge32 site s = execInstrBr t (.JALR .x0 .x10 124) := by rw [← ht, ← hm, ← hh, ← he]; rfl
  rw [same]
  have hm' : MergePost e m S T (6+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost e t S T (6+24+2) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e t _ S T 23 32 sz 124 rfl entered
    (by simpa using (((run1.next runH).next runM).next runT).next runJ) (by simpa using all) rfl

theorem merge16_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 16) (h : T % 8 = 2) : WideDone site s (merge16 site s) S T 13 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := merge_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 48 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head (blockWord j+48) S T e code.h16 (by simpa [Nat.add_assoc] using code.l16)
    (by omega) (by simpa using pc1) entered.src entered.dst sa h (by omega) (by omega)
  generalize hh : mergeHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (blockWord j+53) S T sa h 1 0 hs (by simpa using code.m16) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 1 hs = m at runM pcM m31 postM
  obtain ⟨runT, pcT, postT⟩ := merge_tail (blockWord j+58) 8 S T m (by simpa using code.t16) (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x21 (by decide) (by decide)).trans dst1)
    (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : mergeTail 8 m = t at runT pcT postT
  have runJ := run_step t (blockWord j+59) _ (by omega) (by simpa [Nat.add_assoc] using pcT) code.b16 rfl rfl
  have same : merge16 site s = execInstrBr t (.JALR .x0 .x10 60) := by rw [← ht, ← hm, ← hh, ← he]; rfl
  rw [same]
  have hm' : MergePost e m S T (6+8) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost e t S T (6+8+2) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e t _ S T 13 16 sz 60 rfl entered
    (by simpa using (((run1.next runH).next runM).next runT).next runJ) (by simpa using all) rfl

theorem merge30d_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (d : site.direct = true) (h : T % 8 = 2) : WideDone site s (merge30d site s) S T 21 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  have ram : MEMORY_BYTES < 2^64 := by decide
  rw [sz] at apart room
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input d
  have code := merge_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 25 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head (blockWord j+25) S T e code.h30 (by simpa [Nat.add_assoc] using code.l30)
    (by omega) (by simpa using pc1) entered.src entered.dst sa h (by omega) (by omega)
  generalize hh : mergeHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (blockWord j+30) S T sa h 2 0 hs (by simpa using code.m30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 2 hs = m at runM pcM m31 postM
  have sfit : S+32 ≤ MEMORY_BYTES := by omega
  obtain ⟨runB, pcB, regB, postB⟩ := merge_body (blockWord j+40) 16 S T m code.e30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x7 (by decide) (by decide)).trans src1)
    ((postM.regs .x21 (by decide) (by decide)).trans dst1) (by simpa using m31) (by norm_num) (by omega) (by omega)
    (by omega) (by omega)
  generalize hb : mergeBody 16 m = t at runB pcB regB postB
  have runJ := run_step t (blockWord j+44) _ (by omega) (by simpa [Nat.add_assoc] using pcB) code.b30 rfl rfl
  have same : merge30d site s = execInstrBr t (.JALR .x0 .x10 116) := by rw [← hb, ← hm, ← hh, ← he]; rfl
  rw [same]
  have hm' : MergePost e m S T (6+16) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost e t S T (6+16+8) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e t _ S T 21 30 sz 116 rfl entered
    (by simpa using (((run1.next runH).next runM).next runB).next runJ) (by simpa using all) rfl

theorem dword16_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 16) (h : T % 8 = 0) : WideDone site s (dword16 site s) S T 6 := by
  have apart := input.apart
  have room := input.room
  rw [sz] at apart room
  obtain ⟨j, hj, align, run3, entered, pc3⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := dword_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 48 by simp [CopySite.inner, sz]] at pc3
  generalize he3 : directEnter site s = e3 at run3 entered pc3
  obtain ⟨runP, pcP, postP⟩ := run_pairs 8 (by decide) (blockWord j+48) 0 S T (by simpa using input.srcAligned)
    (by simpa using h) 2 0 e3 (by simpa using code.p16) (by omega) (by simpa using pc3) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hc : pairsRun 8 0 0 2 e3 = c at runP pcP postP
  have runJ := run_step c (blockWord j+52) _ (by omega) (by simpa [Nat.add_assoc] using pcP) code.b16 rfl rfl
  have same : dword16 site s = execInstrBr c (.JALR .x0 .x10 60) := by rw [← hc, ← he3]; rfl
  rw [same]
  exact finish site input.wide s e3 c _ S T 6 16 sz 60 rfl entered (by simpa using (run3.next runP).next runJ)
    (by simpa using postP) rfl

theorem word16_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 16) (h : T % 8 = 4) : WideDone site s (word16 site s) S T 10 := by
  have apart := input.apart
  have room := input.room
  rw [sz] at apart room
  obtain ⟨j, hj, align, run5, entered, pc5⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := word_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 48 by simp [CopySite.inner, sz]] at pc5
  generalize he5 : directEnter site s = e5 at run5 entered pc5
  obtain ⟨runP, pcP, postP⟩ := run_pairs 4 (by decide) (blockWord j+48) 0 S T (by have := input.srcAligned; omega)
    (by omega) 4 0 e5 (by simpa using code.p16) (by omega) (by simpa using pc5) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hc : pairsRun 4 0 0 4 e5 = c at runP pcP postP
  have runJ := run_step c (blockWord j+56) _ (by omega) (by simpa [Nat.add_assoc] using pcP) code.b16 rfl rfl
  have same : word16 site s = execInstrBr c (.JALR .x0 .x10 60) := by rw [← hc, ← he5]; rfl
  rw [same]
  exact finish site input.wide s e5 c _ S T 10 16 sz 60 rfl entered (by simpa using (run5.next runP).next runJ)
    (by simpa using postP) rfl

theorem dword30d_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (d : site.direct = true) (h : T % 8 = 0) : WideDone site s (dword30d site s) S T 12 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨j, hj, align, run3, entered, pc3⟩ := direct_facts site s S T input d
  have code := dword_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 25 by simp [CopySite.inner, sz]] at pc3
  generalize he3 : directEnter site s = e3 at run3 entered pc3
  obtain ⟨runA, pcA, postA⟩ := run_pairs 8 (by decide) (blockWord j+25) 0 S T (by simpa using sa)
    (by simpa using h) 3 0 e3 (by simpa using code.p30) (by omega) (by simpa using pc3) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hA : pairsRun 8 0 0 3 e3 = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 4 (by decide) (blockWord j+31) 24 S T (by omega) (by omega) 1 0 a
    (by simpa using code.p30w) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans entered.src)
    ((postA.regs .x21 (by decide)).trans entered.dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 4 24 0 1 a = b at runB pcB postB
  obtain ⟨runC, pcC, postC⟩ := run_pairs 2 (by decide) (blockWord j+33) 28 S T (by omega) (by omega) 1 0 b
    (by simpa using code.p30h) (by omega) (by simpa [Nat.add_assoc] using pcB)
    ((postB.regs .x7 (by decide)).trans ((postA.regs .x7 (by decide)).trans entered.src))
    ((postB.regs .x21 (by decide)).trans ((postA.regs .x21 (by decide)).trans entered.dst)) (by norm_num) (by omega)
    (by omega)
  generalize hC : pairsRun 2 28 0 1 b = c at runC pcC postC
  have runJ := run_step c (blockWord j+35) _ (by omega) (by simpa [Nat.add_assoc] using pcC) code.b30 rfl rfl
  have same : dword30d site s = execInstrBr c (.JALR .x0 .x10 116) := by rw [← hC, ← hB, ← hA, ← he3]; rfl
  rw [same]
  have ab : BlockPost e3 b S T (24+4) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have abc : BlockPost e3 c S T (24+4+2) :=
    post_join ab (by simpa using postC) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish site input.wide s e3 c _ S T 12 30 sz 116 rfl entered
    (by simpa using (((run3.next runA).next runB).next runC).next runJ) (by simpa using abc) rfl

theorem word30d_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (d : site.direct = true) (h : T % 8 = 4) : WideDone site s (word30d site s) S T 18 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨j, hj, align, run5, entered, pc5⟩ := direct_facts site s S T input d
  have code := word_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 25 by simp [CopySite.inner, sz]] at pc5
  generalize he5 : directEnter site s = e5 at run5 entered pc5
  obtain ⟨runA, pcA, postA⟩ := run_pairs 4 (by decide) (blockWord j+25) 0 S T (by omega) (by omega) 7 0 e5
    (by simpa using code.p30) (by omega) (by simpa using pc5) entered.src entered.dst (by norm_num) (by omega)
    (by omega)
  generalize hA : pairsRun 4 0 0 7 e5 = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 2 (by decide) (blockWord j+39) 28 S T (by omega) (by omega) 1 0 a
    (by simpa using code.p30h) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans entered.src)
    ((postA.regs .x21 (by decide)).trans entered.dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 2 28 0 1 a = c at runB pcB postB
  have runJ := run_step c (blockWord j+41) _ (by omega) (by simpa [Nat.add_assoc] using pcB) code.b30 rfl rfl
  have same : word30d site s = execInstrBr c (.JALR .x0 .x10 116) := by rw [← hB, ← hA, ← he5]; rfl
  rw [same]
  have ab : BlockPost e5 c S T (28+2) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish site input.wide s e5 c _ S T 18 30 sz 116 rfl entered
    (by simpa using ((run5.next runA).next runB).next runJ) (by simpa using ab) rfl

theorem dword30_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (nd : site.direct = false) (h : T % 8 = 0) : WideDone site s (dword30 site s) S T 14 := by
  have code := stub30_code
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨stubEq, dwEq⟩ := stub_of30 site sz
  obtain ⟨run3, entered, _, pc3⟩ := enter_facts site s S T input sz nd
  rw [if_pos h, stubEq, dwEq] at pc3
  generalize he3 : enterState site s = e3 at run3 entered pc3
  obtain ⟨runA, pcA, postA⟩ := run_pairs 8 (by decide) 908 0 S T (by simpa using sa)
    (by simpa using h) 3 0 e3 (by simpa using code.dwords) (by norm_num) (by simpa using pc3) entered.src entered.dst
    (by norm_num) (by omega) (by omega)
  generalize hA : pairsRun 8 0 0 3 e3 = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 4 (by decide) 914 24 S T (by omega) (by omega) 1 0 a
    (by simpa using code.dwordWord) (by norm_num) (by simpa using pcA) ((postA.regs .x7 (by decide)).trans entered.src)
    ((postA.regs .x21 (by decide)).trans entered.dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 4 24 0 1 a = b at runB pcB postB
  obtain ⟨runC, pcC, postC⟩ := run_pairs 2 (by decide) 916 28 S T (by omega) (by omega) 1 0 b
    (by simpa using code.dwordHalf) (by norm_num) (by simpa using pcB)
    ((postB.regs .x7 (by decide)).trans ((postA.regs .x7 (by decide)).trans entered.src))
    ((postB.regs .x21 (by decide)).trans ((postA.regs .x21 (by decide)).trans entered.dst)) (by norm_num) (by omega)
    (by omega)
  generalize hC : pairsRun 2 28 0 1 b = c at runC pcC postC
  have runJ := run_step c 918 _ (by norm_num) (by simpa using pcC) code.dwordsBack rfl rfl
  have same : dword30 site s = execInstrBr c (.JALR .x0 .x10 116) := by rw [← hC, ← hB, ← hA, ← he3]; rfl
  rw [same]
  have ab : BlockPost e3 b S T (24+4) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have abc : BlockPost e3 c S T (24+4+2) :=
    post_join ab (by simpa using postC) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish site input.wide s e3 c _ S T 14 30 sz 116 rfl entered
    (by simpa using (((run3.next runA).next runB).next runC).next runJ) (by simpa using abc) rfl

theorem word30_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (nd : site.direct = false) (h : T % 8 = 4) : WideDone site s (word30 site s) S T 22 := by
  have code := stub30_code
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨stubEq, _⟩ := stub_of30 site sz
  obtain ⟨run5, entered, pc5⟩ := slow_facts site s S T input sz nd (by omega)
  rw [if_pos h, stubEq] at pc5
  generalize he5 : slowState site s = e5 at run5 entered pc5
  obtain ⟨runA, pcA, postA⟩ := run_pairs 4 (by decide) 919 0 S T (by omega) (by omega) 7 0 e5
    (by simpa using code.words) (by norm_num) (by simpa using pc5) entered.src entered.dst (by norm_num) (by omega)
    (by omega)
  generalize hA : pairsRun 4 0 0 7 e5 = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 2 (by decide) 933 28 S T (by omega) (by omega) 1 0 a
    (by simpa using code.wordHalf) (by norm_num) (by simpa using pcA) ((postA.regs .x7 (by decide)).trans entered.src)
    ((postA.regs .x21 (by decide)).trans entered.dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 2 28 0 1 a = c at runB pcB postB
  have runJ := run_step c 935 _ (by norm_num) (by simpa using pcB) code.wordsBack rfl rfl
  have same : word30 site s = execInstrBr c (.JALR .x0 .x10 116) := by rw [← hB, ← hA, ← he5]; rfl
  rw [same]
  have ab : BlockPost e5 c S T (28+2) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish site input.wide s e5 c _ S T 22 30 sz 116 rfl entered
    (by simpa using ((run5.next runA).next runB).next runJ) (by simpa using ab) rfl

theorem split30_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (nd : site.direct = false) (h0 : T % 8 ≠ 0) (h4 : T % 8 ≠ 4) : WideDone site s (split30 site s) S T 28 := by
  have code := stub30_code
  have apart := input.apart
  have room := input.room
  have even := input.dstEven
  have sa := input.srcAligned
  rw [sz] at apart room
  obtain ⟨stubEq, _⟩ := stub_of30 site sz
  obtain ⟨run5, entered, pc5⟩ := slow_facts site s S T input sz nd h0
  rw [if_neg h4, stubEq] at pc5
  generalize he5 : slowState site s = e5 at run5 entered pc5
  obtain ⟨runA, pcA, postA⟩ := run_splits 885 S T sa (by omega) 3 0 e5 (by simpa using code.splits)
    (by norm_num) (by simpa using pc5) entered.src entered.dst (by norm_num) (by omega) (by omega)
  generalize hA : splitsRun 0 3 e5 = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := split_chunk 903 24 S T false a code.tail (by norm_num) (by simpa using pcA)
    ((postA.regs .x7 (by decide)).trans entered.src) ((postA.regs .x21 (by decide)).trans entered.dst)
    (by norm_num) (by omega) (by omega) (by omega) (by rw [if_neg (by decide)]; omega)
  simp only [Bool.false_eq_true, if_false] at runB pcB postB
  generalize hB : splitPrefix 24 a = c at runB pcB postB
  have runJ := run_step c 907 _ (by norm_num) (by simpa using pcB) code.splitBack rfl rfl
  have same : split30 site s = execInstrBr c (.JALR .x0 .x10 116) := by rw [← hB, ← hA, ← he5]; rfl
  rw [same]
  have ab : BlockPost e5 c S T (24+6) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish site input.wide s e5 c _ S T 28 30 sz 116 rfl entered
    (by simpa using ((run5.next runA).next runB).next runJ) (by simpa using ab) rfl

theorem fix32_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 32) (h0 : T % 8 ≠ 0) (h4 : T % 8 ≠ 4) (h2 : T % 8 ≠ 2) : WideDone site s (fix32 site s) S T 20 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  have even := input.dstEven
  rw [sz] at apart room
  have h6 : T % 8 = 6 := by omega
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := fix_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 0 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head (blockWord j) S T e code.h32 (by omega) (by simpa using pc1)
    entered.src entered.dst sa h6 (by omega) (by omega)
  generalize hh : fixHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (blockWord j+3) S T sa h6 3 0 hs (by simpa using code.f32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 3 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (blockWord j+15) 24 S T m code.w32 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 24 m = w at runW pcW w31 postW
  obtain ⟨runT, pcT, postT⟩ := fix_half (blockWord j+16) 24 S T w code.t32 (by omega)
    (by simpa [Nat.add_assoc] using pcW) ((postW.regs .x21 (by decide) (by decide)).trans dst2) w31
    (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : fixHalf 24 w = t at runT pcT postT
  have runJ := run_step t (blockWord j+18) _ (by omega) (by simpa [Nat.add_assoc] using pcT) code.b32 rfl rfl
  have same : fix32 site s = execInstrBr t (.JALR .x0 .x10 124) := by rw [← ht, ← hw, ← hm, ← hh, ← he]; rfl
  rw [same]
  have a1 : MergePost e m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost e w S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a3 : MergePost e t S T (2+24+4+2) :=
    merge_join a2 (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e t _ S T 20 32 sz 124 rfl entered
    (by simpa using ((((run1.next runH).next runM).next runW).next runT).next runJ) (by simpa using a3) rfl

theorem fix16_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 16) (h0 : T % 8 ≠ 0) (h4 : T % 8 ≠ 4) (h2 : T % 8 ≠ 2) : WideDone site s (fix16 site s) S T 12 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  have even := input.dstEven
  rw [sz] at apart room
  have h6 : T % 8 = 6 := by omega
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input (direct_of_size site (by omega))
  have code := fix_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 48 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head (blockWord j+48) S T e code.h16 (by omega) (by simpa using pc1)
    entered.src entered.dst sa h6 (by omega) (by omega)
  generalize hh : fixHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (blockWord j+51) S T sa h6 1 0 hs (by simpa using code.f16) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 1 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (blockWord j+55) 8 S T m code.w16 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 8 m = w at runW pcW w31 postW
  obtain ⟨runT, pcT, postT⟩ := fix_half (blockWord j+56) 8 S T w code.t16 (by omega)
    (by simpa [Nat.add_assoc] using pcW) ((postW.regs .x21 (by decide) (by decide)).trans dst2) w31
    (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : fixHalf 8 w = t at runT pcT postT
  have runJ := run_step t (blockWord j+58) _ (by omega) (by simpa [Nat.add_assoc] using pcT) code.b16 rfl rfl
  have same : fix16 site s = execInstrBr t (.JALR .x0 .x10 60) := by rw [← ht, ← hw, ← hm, ← hh, ← he]; rfl
  rw [same]
  have a1 : MergePost e m S T (2+8) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost e w S T (2+8+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a3 : MergePost e t S T (2+8+4+2) :=
    merge_join a2 (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e t _ S T 12 16 sz 60 rfl entered
    (by simpa using ((((run1.next runH).next runM).next runW).next runT).next runJ) (by simpa using a3) rfl

theorem fix30d_done (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T)
    (sz : site.size = 30) (d : site.direct = true) (h0 : T % 8 ≠ 0) (h4 : T % 8 ≠ 4) (h2 : T % 8 ≠ 2) :
    WideDone site s (fix30d site s) S T 18 := by
  have apart := input.apart
  have room := input.room
  have sa := input.srcAligned
  have even := input.dstEven
  rw [sz] at apart room
  have h6 : T % 8 = 6 := by omega
  obtain ⟨j, hj, align, run1, entered, pc1⟩ := direct_facts site s S T input d
  have code := fix_block j hj (by omega)
  have wb := block_bound j hj
  rw [show site.inner = 25 by simp [CopySite.inner, sz]] at pc1
  generalize he : directEnter site s = e at run1 entered pc1
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head (blockWord j+25) S T e code.h30 (by omega) (by simpa using pc1)
    entered.src entered.dst sa h6 (by omega) (by omega)
  generalize hh : fixHead e = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans entered.src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans entered.dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (blockWord j+28) S T sa h6 3 0 hs (by simpa using code.f30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 3 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (blockWord j+40) 24 S T m code.w30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 24 m = w at runW pcW w31 postW
  have runJ := run_step w (blockWord j+41) _ (by omega) (by simpa [Nat.add_assoc] using pcW) code.b30 rfl rfl
  have same : fix30d site s = execInstrBr w (.JALR .x0 .x10 116) := by rw [← hw, ← hm, ← hh, ← he]; rfl
  rw [same]
  have a1 : MergePost e m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost e w S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact finish_merge site input.wide s e w _ S T 18 30 sz 116 rfl entered
    (by simpa using (((run1.next runH).next runM).next runW).next runJ) (by simpa using a2) rfl

/-- A wide site's copy: the cycles depend on the destination's alignment; everything else is as for
the halfword copy it replaces, except that `x10` is clobbered too. -/
theorem wide_copy (site : CopySite) (s : MachineState) (S T : Nat) (input : WideInputs site s S T) :
    WideDone site s (wideState site s) S T (wideCost site T) := by
  have facts := site_facts site input.wide
  have fit : T < 2^64 := by have := input.room; unfold MEMORY_BYTES at this; omega
  have low : (s.getReg .x21).toNat % 8 = T % 8 := by
    rw [input.dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold wideState wideCost
  simp only [low]
  rcases facts.size with sz | sz | sz
  · simp only [sz, if_true]
    by_cases h0 : T % 8 = 0
    · rw [if_pos h0, if_pos h0]; exact dword32_done site s S T input sz h0
    · rw [if_neg h0, if_neg h0]
      by_cases h4 : T % 8 = 4
      · rw [if_pos h4, if_pos h4]; exact word32_done site s S T input sz h4
      · rw [if_neg h4, if_neg h4]
        by_cases h2 : T % 8 = 2
        · rw [if_pos h2, if_pos h2]; exact merge32_done site s S T input sz h2
        · rw [if_neg h2, if_neg h2]; exact fix32_done site s S T input sz h0 h4 h2
  · simp only [sz, show (30 = 32) = False by decide, show (30 = 16) = False by decide, if_false]
    by_cases d : site.direct = true
    · simp only [d, if_true]
      by_cases h0 : T % 8 = 0
      · rw [if_pos h0, if_pos h0]; exact dword30d_done site s S T input sz d h0
      · rw [if_neg h0, if_neg h0]
        by_cases h4 : T % 8 = 4
        · rw [if_pos h4, if_pos h4]; exact word30d_done site s S T input sz d h4
        · rw [if_neg h4, if_neg h4]
          by_cases h2 : T % 8 = 2
          · rw [if_pos h2, if_pos h2]; exact merge30d_done site s S T input sz d h2
          · rw [if_neg h2, if_neg h2]; exact fix30d_done site s S T input sz d h0 h4 h2
    · have nd : site.direct = false := by simpa using d
      simp only [nd, Bool.false_eq_true, if_false]
      by_cases h0 : T % 8 = 0
      · rw [if_pos h0, if_pos h0]; exact dword30_done site s S T input sz nd h0
      · rw [if_neg h0, if_neg h0]
        by_cases h4 : T % 8 = 4
        · rw [if_pos h4, if_pos h4]; exact word30_done site s S T input sz nd h4
        · rw [if_neg h4, if_neg h4]; exact split30_done site s S T input sz nd h0 h4
  · simp only [sz, show (16 = 32) = False by decide, if_false, if_true]
    by_cases h0 : T % 8 = 0
    · rw [if_pos h0, if_pos h0]; exact dword16_done site s S T input sz h0
    · rw [if_neg h0, if_neg h0]
      by_cases h4 : T % 8 = 4
      · rw [if_pos h4, if_pos h4]; exact word16_done site s S T input sz h4
      · rw [if_neg h4, if_neg h4]
        by_cases h2 : T % 8 = 2
        · rw [if_pos h2, if_pos h2]; exact merge16_done site s S T input sz h2
        · rw [if_neg h2, if_neg h2]; exact fix16_done site s S T input sz h0 h4 h2

theorem pair_regs (width load k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) :
    (pairStep width load k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  unfold pairStep wideLoad wideStore
  by_cases h8 : width = 8
  · simp only [h8, ite_true, execInstrBr, MachineState.getReg_setPC, reg_setMem, keep]
  · by_cases h4 : width = 4
    · simp only [h4, show (4 = 8) = False from by decide, ite_true, ite_false, execInstrBr,
        MachineState.getReg_setPC, reg_setWord32, keep]
    · simp only [h8, h4, ite_false, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, keep]

theorem pairs_regs (width load : Nat) (r : Reg) (h : r ≠ .x31) :
    ∀ n k (s : MachineState), (pairsRun width load k n s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro k s; rfl
  | succ n ih => intro k s; exact (ih (k+1) _).trans (pair_regs width load k s r h)

theorem prefix_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) :
    (splitPrefix k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [splitPrefix, execInstrBr, MachineState.getReg_setPC, reg_setWord32, reg_setHalfword, keep]

theorem split_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) :
    (splitStep k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [splitStep, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, keep]
  exact prefix_regs k s r h

theorem splits_regs (r : Reg) (h : r ≠ .x31) :
    ∀ n j (s : MachineState), (splitsRun j n s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro j s; rfl
  | succ n ih => intro j s; exact (ih (j+1) _).trans (split_regs (8*j) s r h)

theorem load_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) :
    (mergeLoad k s).getReg r = s.getReg r := by
  simp only [mergeLoad, execInstrBr, MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)

theorem body_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x11) :
    (mergeBody k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [mergeBody, execInstrBr, MachineState.getReg_setPC, reg_setMem, keep]

theorem tail_regs (k : Nat) (s : MachineState) (r : Reg) : (mergeTail k s).getReg r = s.getReg r := by
  simp only [mergeTail, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]

theorem merges_regs (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) :
    ∀ n j (s : MachineState), (mergesRun j n s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro j s; rfl
  | succ n ih =>
    intro j s
    exact (ih (j+1) _).trans ((load_regs _ _ r h).trans (body_regs _ _ r g))

theorem head_regs (s : MachineState) (r : Reg) (h : r ≠ .x31) : (mergeHead s).getReg r = s.getReg r :=
  (load_regs _ _ r h).trans (prefix_regs 0 s r h)

theorem fixhead_regs (s : MachineState) (r : Reg) (h : r ≠ .x31) : (fixHead s).getReg r = s.getReg r := by
  have keep (u : MachineState) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [fixHead, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, keep]

theorem fixes_regs (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) :
    ∀ n j (s : MachineState), (fixesRun j n s).getReg r = s.getReg r := by
  intro n
  induction n with
  | zero => intro j s; rfl
  | succ n ih => intro j s; exact (ih (j+1) _).trans (fix_regs _ _ r h g)

theorem fixword_regs (k : Nat) (s : MachineState) (r : Reg) : (fixWord k s).getReg r = s.getReg r := by
  simp only [fixWord, execInstrBr, MachineState.getReg_setPC, reg_setWord32]

theorem fixhalf_regs (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) : (fixHalf k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [fixHalf, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, keep]

/-- Whatever the inputs, a wide site's copy changes no register but `x10`, `x11` and `x31`. -/
theorem wide_regs (site : CopySite) (s : MachineState) (r : Reg) (a : r ≠ .x31) (b : r ≠ .x10) (c : r ≠ .x11) :
    (wideState site s).getReg r = s.getReg r := by
  have enter : (enterState site s).getReg r = s.getReg r := by
    unfold enterState entryJump
    rw [keep_x0 (beq_facts _ _).2, (andi_facts _).2.2.regs r a, (jal_facts _ _).2.2.regs r b]
  have slow : (slowState site s).getReg r = s.getReg r := by
    unfold slowState
    rw [keep_x0 (beq_facts _ 140).2, (addi_facts _).2.2.regs r a, enter]
  have jr (u : MachineState) (off : BitVec 12) : (execInstrBr u (.JALR .x0 .x10 off)).getReg r = u.getReg r :=
    keep_x0 (jalr_facts u off).2 r
  have direct : (directEnter site s).getReg r = s.getReg r := by
    simp only [directEnter, execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm b)
  unfold wideState
  dsimp only
  split
  · split
    · unfold dword32; rw [jr, pairs_regs _ _ r a, direct]
    · split
      · unfold word32; rw [jr, pairs_regs _ _ r a, direct]
      · split
        · unfold merge32; rw [jr, tail_regs, merges_regs r a c, head_regs _ r a, direct]
        · unfold fix32; rw [jr, fixhalf_regs _ _ r a, fixword_regs, fixes_regs r a c, fixhead_regs _ r a, direct]
  · split
    · split
      · unfold dword16; rw [jr, pairs_regs _ _ r a, direct]
      · split
        · unfold word16; rw [jr, pairs_regs _ _ r a, direct]
        · split
          · unfold merge16; rw [jr, tail_regs, merges_regs r a c, head_regs _ r a, direct]
          · unfold fix16; rw [jr, fixhalf_regs _ _ r a, fixword_regs, fixes_regs r a c, fixhead_regs _ r a, direct]
    · split
      · split
        · unfold dword30d; rw [jr, pairs_regs _ _ r a, pairs_regs _ _ r a, pairs_regs _ _ r a, direct]
        · split
          · unfold word30d; rw [jr, pairs_regs _ _ r a, pairs_regs _ _ r a, direct]
          · split
            · unfold merge30d; rw [jr, body_regs _ _ r c, merges_regs r a c, head_regs _ r a, direct]
            · unfold fix30d; rw [jr, fixword_regs, fixes_regs r a c, fixhead_regs _ r a, direct]
      · split
        · unfold dword30; rw [jr, pairs_regs _ _ r a, pairs_regs _ _ r a, pairs_regs _ _ r a, enter]
        · split
          · unfold word30; rw [jr, pairs_regs _ _ r a, pairs_regs _ _ r a, slow]
          · unfold split30; rw [jr, prefix_regs _ _ r a, splits_regs r a, slow]

end TwoPermutationPrototype.QuadOpening
