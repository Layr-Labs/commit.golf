import CommitGolfCandidate.W64C7HonestUnpackStream

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckBits (natOfBits MEM_CAP)
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem Window.get {xs ys : List Byte} {i : Nat} (h : Window xs i ys) (j : Nat) (hj : j < ys.length) :
    xs.getD (i + j) 0 = ys[j] := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
  simp [List.getElem_append_left hj]

structure Source (s : MachineState) (recPtr : Nat) (bs : List Byte) : Prop where
  al : recPtr % 8 = 0
  fit : recPtr + 488 ≤ MEM_CAP
  read : ∀ j < 488, s.getByte (BitVec.ofNat 64 (recPtr + j)) = bs.getD j 0

theorem Source.word {s : MachineState} {recPtr : Nat} {bs : List Byte} (src : Source s recPtr bs)
    {ys : List Byte} {off : Nat} (h : Window bs off ys) (ha : off % 8 = 0) (hf : off + ys.length ≤ 488)
    {n : Nat} (x : BitVec n)
    (hbytes : ∀ j, (hj : j < ys.length) → ys[j] = x.extractLsb' (8 * j) 8)
    (w : Nat) (hw : 8 * w + 8 ≤ ys.length) :
    s.getMem (BitVec.ofNat 64 (recPtr + (off + 8 * w))) = x.extractLsb' (64 * w) 64 := by
  have hal := src.al
  have hfit := src.fit
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let j := 8 * w + b / 8
  have hj : j < ys.length := by dsimp [j]; omega
  have hread := (src.read (off + j) (by omega)).trans ((h.get j hj).trans (hbytes j hj))
  have hbit := congrArg (fun v : Byte => v.toNat.testBit (b % 8)) hread
  rw [MachineState.getByte, alignToDword_ofNat_lt _ (by omega), byteOffset_ofNat_lt _ (by omega),
      show recPtr + (off + j) - (recPtr + (off + j)) % 8 = recPtr + (off + 8 * w) by dsimp [j]; omega,
      show (recPtr + (off + j)) % 8 = b / 8 by dsimp [j]; omega,
      extractByte_eq_testBit _ _ _ (by omega) (by omega),
      show 8 * (b / 8) + b % 8 = b by omega,
      BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega), Bool.true_and, show 8 * j + b % 8 = 64 * w + b by dsimp [j]; omega] at hbit
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  exact hbit

theorem Source.salt {s : MachineState} {recPtr : Nat} {bs : List Byte} (src : Source s recPtr bs)
    {x : BitVec 128} (h : Window bs 0 (saltBytes x)) (w : Nat) (hw : w < 2) :
    s.getMem (BitVec.ofNat 64 (recPtr + (0 + 8 * w))) = x.extractLsb' (64 * w) 64 := by
  apply src.word h (by decide) (by simp [saltBytes]) x _ w (by simp [saltBytes]; omega)
  intro j hj
  simp only [saltBytes, List.getElem_ofFn]

theorem Source.digest {s : MachineState} {recPtr : Nat} {bs : List Byte} (src : Source s recPtr bs)
    {off : Nat} {x : BitVec 256} (h : Window bs off (digestBytes x)) (ha : off % 8 = 0) (hf : off + 32 ≤ 488)
    (w : Nat) (hw : w < 4) :
    s.getMem (BitVec.ofNat 64 (recPtr + (off + 8 * w))) = x.extractLsb' (64 * w) 64 := by
  apply src.word h ha (by simpa [digestBytes] using hf) x _ w (by simp [digestBytes]; omega)
  intro j hj
  simp only [digestBytes, List.getElem_ofFn]

theorem Source.short {s : MachineState} {recPtr : Nat} {bs : List Byte} (src : Source s recPtr bs)
    {off : Nat} {x : BitVec 192} (h : Window bs off (bytesOf192 x)) (ha : off % 8 = 0) (hf : off + 24 ≤ 488)
    (w : Nat) (hw : w < 3) :
    s.getMem (BitVec.ofNat 64 (recPtr + (off + 8 * w))) = x.extractLsb' (64 * w) 64 := by
  apply src.word h ha (by simpa [bytesOf192] using hf) x _ w (by simp [bytesOf192]; omega)
  intro j hj
  simp only [bytesOf192, List.getElem_map, List.getElem_range]
  rfl

theorem read_words (s : MachineState) (off n : Nat) (x : BitVec (8 * n))
    (hal : off % 8 = 0) (hfit : off + n ≤ 560)
    (h : ∀ w < n / 8, s.getMem (BitVec.ofNat 64 (REC_BUF + (off + 8 * w))) = x.extractLsb' (64 * w) 64)
    (hn : n % 8 = 0) :
    readBuffer s (REC_BUF + off) n = x := by
  have hbuf : REC_BUF = 0x50000 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [← BitVec.testBit_toNat, readBuffer_testBit _ _ _ _ hb]
  rw [MachineState.getByte, alignToDword_ofNat_lt _ (by omega), byteOffset_ofNat_lt _ (by omega),
      show REC_BUF + off + b / 8 - (REC_BUF + off + b / 8) % 8 = REC_BUF + (off + 8 * (b / 64)) by omega,
      show (REC_BUF + off + b / 8) % 8 = b / 8 % 8 by omega,
      extractByte_eq_testBit _ _ _ (by omega) (by omega), h (b / 64) (by omega),
      BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      show 64 * (b / 64) + (8 * (b / 8 % 8) + b % 8) = b by omega]

theorem read_short (s : MachineState) (off : Nat) (x : BitVec 256)
    (hal : off % 8 = 0) (hfit : off + 32 ≤ 560)
    (h : ∀ w < 3, s.getMem (BitVec.ofNat 64 (REC_BUF + (off + 8 * w))) =
      (x.extractLsb' 0 192).extractLsb' (64 * w) 64)
    (hh : s.getMem (BitVec.ofNat 64 (REC_BUF + (off + 24))) = x.extractLsb' 192 64) :
    readBuf32 s (REC_BUF + off) = x := by
  apply read_words s off 32 x hal hfit _ (by decide)
  intro w hw
  by_cases hw3 : w < 3
  · rw [h w hw3]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hb, decide_eq_true (by omega : 64 * w + b < 192),
      Bool.true_and, Nat.zero_add]
  · have : w = 3 := by omega
    subst w
    exact hh

end CommitGolfCandidate.W64C7.HonestUnpack
