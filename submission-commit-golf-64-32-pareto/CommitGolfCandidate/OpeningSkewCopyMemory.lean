import CommitGolfCandidate.OpeningWordCopyFieldMemory

namespace CommitGolfCandidate.OpeningSkewCopy
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OpeningWordCopy

/-- Each copied source block is one aligned doubleword. The first and last
halfwords of a full block surround the word-aligned middle destination. -/
def storeChunk (last : Bool) (s : MachineState) (dest : Word) (value : Word) : MachineState :=
  let first := s.setHalfword dest (value.truncate 16)
  let middle := first.setWord32 (dest+2) ((value >>> 16).truncate 32)
  if last then middle
  else middle.setHalfword (dest+6) (((value >>> 16) >>> 32).truncate 16)

private theorem addNat (base delta : Nat) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 delta = BitVec.ofNat 64 (base + delta) :=
  (BitVec.ofNat_add base delta).symm

private theorem sourceSlot (source j : Nat) (aligned : source%8=0) (fit : source+8≤2^64)
    (inside : j<4) :
    alignToDword (BitVec.ofNat 64 (source+2*j)) = BitVec.ofNat 64 source ∧
      byteOffset (BitVec.ofNat 64 (source+2*j)) = 2*j := by
  have off : byteOffset (BitVec.ofNat 64 (source+2*j)) = 2*j := by
    rw [byte_offset_mod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : source+2*j<2^64)]
    omega
  have split := alignToDword_add_byteOffset (BitVec.ofNat 64 (source+2*j))
  rw [off,BitVec.ofNat_add] at split
  exact ⟨by simpa only [BitVec.ofNat_add,BitVec.add_sub_cancel] using congrArg (· - BitVec.ofNat 64 (2*j)) split,off⟩

private def fixedHalves (value : Word) : Nat → Nat → MachineState → Word → MachineState
  | 0, _, s, _ => s
  | n+1, j, s, dest =>
      fixedHalves value n (j+1) (s.setHalfword dest (extractHalfword value j)) (dest+2)

private theorem frozenSource (source target : Nat) (aligned : source%8=0)
    (gap : source+16≤target) (fit : target+8≤2^64) (value : Word) :
    ∀ n j, n+j≤4 → ∀ s : MachineState, s.getMem (BitVec.ofNat 64 source)=value →
      halfMemory n s (BitVec.ofNat 64 (source+2*j)) (BitVec.ofNat 64 (target+2*j)) =
        fixedHalves value n j s (BitVec.ofNat 64 (target+2*j)) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j inside s stored
    have slots := sourceSlot source j aligned (by omega) (by omega)
    have zero := (sourceSlot source 0 aligned (by omega) (by decide)).1
    simp only [Nat.mul_zero,Nat.add_zero] at zero
    have separated : BitVec.ofNat 64 source ≠ alignToDword (BitVec.ofNat 64 (target+2*j)) := by
      rw [←zero]
      exact separated_dwords _ _ (by omega) (by omega)
    have read : s.getHalfword (BitVec.ofNat 64 (source+2*j)) = extractHalfword value j := by
      simp only [MachineState.getHalfword,slots.1,slots.2,stored,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    have advance (base : Nat) : BitVec.ofNat 64 (base+2*j)+2 = BitVec.ofNat 64 (base+2*(j+1)) := by
      rw [show (2:Word)=BitVec.ofNat 64 2 by rfl,addNat]
      congr 1
    rw [halfMemory,fixedHalves,read,advance,advance]
    apply ih _ (by omega)
    simp only [MachineState.setHalfword,MachineState.getMem_setMem_ne separated,stored]

theorem chunk_memory (s : MachineState) (source target : Nat) (last : Bool)
    (aligned : source%8=0) (skew : target%4=2) (gap : source+16≤target) (fit : target+8≤2^64) :
    storeChunk last s (BitVec.ofNat 64 target) (s.getMem (BitVec.ofNat 64 source)) =
      halfMemory (if last then 3 else 4) s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target) := by
  let v := s.getMem (BitVec.ofNat 64 source)
  have frozen := frozenSource source target aligned gap fit v (if last then 3 else 4) 0
    (by cases last <;> decide) s rfl
  simp only [Nat.mul_zero,Nat.add_zero] at frozen
  have middleAligned : (BitVec.ofNat 64 target+2).toNat%4=0 := by
    rw [show (2:Word)=BitVec.ofNat 64 2 by rfl,addNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : target+2<2^64)]
    omega
  have low : (v.truncate 16) = extractHalfword v 0 := by rfl
  have second : ((v >>> 16).truncate 32).extractLsb' 0 16 = extractHalfword v 1 := by
    unfold extractHalfword
    ext i inside
    interval_cases i <;> simp [BitVec.truncate,BitVec.zeroExtend]
  have third : ((v >>> 16).truncate 32).extractLsb' 16 16 = extractHalfword v 2 := by
    unfold extractHalfword
    ext i inside
    interval_cases i <;> simp [BitVec.truncate,BitVec.zeroExtend]
  have fourth : (((v >>> 16) >>> 32).truncate 16) = extractHalfword v 3 := by
    unfold extractHalfword
    ext i inside
    interval_cases i <;> simp [BitVec.truncate,BitVec.zeroExtend]
  rw [frozen]
  change storeChunk last s _ v = _
  cases last <;> simp only [storeChunk,Bool.false_eq_true,ite_false,ite_true,fixedHalves] <;>
    rw [store_word_as_halves _ _ _ middleAligned,low,second,third] <;>
    (try rw [fourth]) <;> simp [BitVec.add_assoc]

end CommitGolfCandidate.OpeningSkewCopy
