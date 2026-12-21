import CommitGolfCandidate.Stage3cRngDraws
import CommitGolfCandidate.Stage3cMemory
import CommitGolfCandidate.Stage3cChainBlock

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolfCandidate.Late
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

private theorem add_mem (q : MachineState) (dst src : Reg) (imm : BitVec 12) :
    (execInstrBr q (.ADDI dst src imm)).mem = q.mem := by cases dst <;> rfl

private theorem store_mem (t : MachineState) (k : BitVec 12) :
    (execInstrBr t (.SW .x10 .x10 k)).mem =
      (t.setWord32 (t.getReg .x10 + signExtend12 k) ((t.getReg .x10).truncate 32)).mem := rfl

private theorem set_word_congr {t u : MachineState} (same : t.mem = u.mem) (A : Word) (v : BitVec 32) :
    (t.setWord32 A v).mem = (u.setWord32 A v).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [same]

theorem random_step_mem (s : MachineState) (w : PairCoins) (a : Nat)
    (dest : s.getReg .x10 = BitVec.ofNat 64 a) :
    (randomStep s w).mem = (pairFill s a w).mem := by
  let t := writeBits s (s.getReg .x10) w
  let t1 := execInstrBr t tagStoreEven
  have treg : t.getReg .x10 = BitVec.ofNat 64 a := (writeBits_register _ _ _ _).trans dest
  have t1reg : t1.getReg .x10 = BitVec.ofNat 64 a := (store_reg t .x10 20 .x10).trans treg
  have trunc : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  have a20 : BitVec.ofNat 64 a + signExtend12 (20 : BitVec 12) = BitVec.ofNat 64 (a+20) := by
    rw [BitVec.ofNat_add]; rfl
  have a44 : BitVec.ofNat 64 a + signExtend12 (44 : BitVec 12) = BitVec.ofNat 64 (a+44) := by
    rw [BitVec.ofNat_add]; rfl
  have m1 : t1.mem = ((writeBits s (BitVec.ofNat 64 a) w).setWord32 (BitVec.ofNat 64 (a+20))
      (BitVec.ofNat 32 a)).mem := by
    change (execInstrBr t (.SW .x10 .x10 20)).mem = _
    rw [store_mem, treg, a20, trunc]
    show ((writeBits s (s.getReg .x10) w).setWord32 _ _).mem = _
    rw [dest]
  let t2 := execInstrBr t1 tagStoreOdd
  have t2reg : t2.getReg .x10 = BitVec.ofNat 64 a := (store_reg t1 .x10 44 .x10).trans t1reg
  have m2 : t2.mem = (((writeBits s (BitVec.ofNat 64 a) w).setWord32 (BitVec.ofNat 64 (a+20))
      (BitVec.ofNat 32 a)).setWord32 (BitVec.ofNat 64 (a+44)) (BitVec.ofNat 32 a)).mem := by
    change (execInstrBr t1 (.SW .x10 .x10 44)).mem = _
    rw [store_mem, t1reg, a44, trunc]
    exact set_word_congr m1 _ _
  have a19 : BitVec.ofNat 64 a + signExtend12 (19 : BitVec 12) = BitVec.ofNat 64 (a+19) := by
    rw [BitVec.ofNat_add]; rfl
  change (execInstrBr (execInstrBr t2 zeroStore) (.ADDI .x10 .x10 192)).mem = _
  rw [add_mem]
  change (t2.setByte (t2.getReg .x10 + signExtend12 19) ((t2.getReg .x0).truncate 8)).mem = _
  rw [t2reg, a19, show (t2.getReg .x0).truncate 8 = (0 : BitVec 8) from rfl]
  unfold pairFill
  unfold MachineState.setByte MachineState.setMem MachineState.getMem
  rw [m2]

attribute [local irreducible] randomStep in
theorem next_memory (p : Nat) (s : MachineState) (w : PairCoins)
    (dest : s.getReg .x10 = BitVec.ofNat 64 (pairAddress p)) :
    (nextPair p s w).mem = (pairFill s (pairAddress p) w).mem := by
  let r := randomStep s w
  have step : r.mem = (pairFill s (pairAddress p) w).mem := random_step_mem s w _ dest
  by_cases e : p%512 = 511
  · change (if p%512 = 511 then latchState r p else r).mem = _
    rw [if_pos e]
    exact (add_mem r .x20 .x20 4095).trans step
  · simpa only [nextPair, if_neg e] using step

theorem read_next (p : Nat) (s : MachineState) (w : PairCoins) (r n : Nat) (a : AtPair s p) :
    readBuffer (nextPair p s w) r n = readBuffer (pairFill s (pairAddress p) w) r n :=
  read_congr_mem _ _ _ _ (next_memory p s w a.dest)

end CommitGolfCandidate.Chained.BinaryMachine
