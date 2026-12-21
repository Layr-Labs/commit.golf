import CommitGolfCandidate.Stage3cPairDraw
import CommitGolfCandidate.Stage3cRow

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false

def pairCount := 8388608
def pairAddress (p : Nat) := rowBase+192*p+72
abbrev destination := pairAddress
private theorem pair_address_valid (p : Nat) (hi : p<pairCount) :
    pairAddress p%8=0 ∧ pairAddress p+48≤MEMORY_BYTES := by
  change p<8388608 at hi
  change (5905588224+192*p+72)%8=0 ∧ 5905588224+192*p+72+48≤2^36
  omega


structure AtPair (s : MachineState) (p : Nat) : Prop where
  pc : s.pc = pcAt (if p < pairCount then 12+5*(p%512) else 4111)
  counter : s.getReg .x20 = BitVec.ofNat 64 (16384-p/512)
  selector : s.getReg .x5 = 2
  bytes : s.getReg .x11 = 43
  dest : s.getReg .x10 = BitVec.ofNat 64 (destination p)

def decrement (s : MachineState) := execInstrBr s (.ADDI .x20 .x20 4095)
def latchState (s : MachineState) (p : Nat) :=
  (decrement s).setPC (pcAt (if p+1<pairCount then 12 else 4111))
def nextPair (p : Nat) (s : MachineState) (w : Draw48) :=
  if p%512=511 then latchState (randomStep s w) p else randomStep s w
/-- The latch takes three steps on both arms: the last tile leaves through one extra jump. -/
def extra (_p : Nat) := 3
def pairSteps (p : Nat) := if p%512=511 then 5+extra p else 5
def pairCycles (p : Nat) := if p%512=511 then 11+extra p else 11
theorem random_registers (s : MachineState) (w : Draw48) :
    (randomStep s w).pc = s.pc + 20 ∧
    (randomStep s w).getReg .x10 = s.getReg .x10 + 192 ∧
    ∀ r, r ≠ .x10 → (randomStep s w).getReg r = s.getReg r := by
  let t := writeBits s (s.getReg .x10) w
  let t3 := execInstrBr (execInstrBr (execInstrBr t tagStoreEven) tagStoreOdd) zeroStore
  have r3 : ∀ q, t3.getReg q = s.getReg q := fun q =>
    (byte_store_reg _ 19 q).trans
    (((store_reg _ .x10 44 q).trans (store_reg t .x10 20 q)).trans (writeBits_register _ _ _ _))
  have p3 : t3.pc = s.pc + 16 := by
    rw [show t3.pc = (execInstrBr (execInstrBr t tagStoreEven) tagStoreOdd).pc + 4 from byte_store_pc _ 19,
      show (execInstrBr (execInstrBr t tagStoreEven) tagStoreOdd).pc = (execInstrBr t tagStoreEven).pc + 4 from store_pc _ .x10 44,
      show (execInstrBr t tagStoreEven).pc = t.pc + 4 from store_pc t .x10 20,
      show t.pc = s.pc + 4 from rfl, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  constructor
  · change t3.pc + 4 = s.pc + 20
    rw [p3, BitVec.add_assoc]
    rfl
  constructor
  · change (execInstrBr t3 (.ADDI .x10 .x10 192)).getReg .x10 = _
    simp only [execInstrBr, signExtend12, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0), r3]
    rfl
  · intro r hr
    change (execInstrBr t3 (.ADDI .x10 .x10 192)).getReg r = _
    simp only [execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr.symm, r3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem latch_decode :
    decoded 2572 = some (.base (.ADDI .x20 .x20 4095)) ∧
    decoded 2573 = some (.base (.BEQ .x20 .x0 8)) ∧
    decoded 2574 = some (.base (.JAL .x0 2086904)) ∧
    decoded 2575 = some (.base (.JAL .x0 6144)) := by
  decide +kernel

private theorem latch_run (s : MachineState) (p : Nat) (ip : s.pc=pcAt 2572)
    (zero : (decrement s).getReg .x20=0 ↔ ¬p+1<pairCount) (fuel : Nat) :
    execute commitImage (fuel+extra p) s true =
      (do let r←execute commitImage fuel (latchState s p) true;return r.charge (extra p) 0) := by
  let t:=decrement s
  have here : t.pc=pcAt 2573 := by change s.pc+4=_;rw [ip];rfl
  have f0 : fetch commitImage s=some (.base (.ADDI .x20 .x20 4095)) :=
    decoded_site (by decide) latch_decode.1 s ip
  have f1 : fetch commitImage t=some (.base (.BEQ .x20 .x0 8)) :=
    decoded_site (by decide) latch_decode.2.1 t here
  by_cases more : p+1<pairCount
  · have nz : t.getReg .x20≠0:=fun e=>(zero.mp e) more
    let u:=t.setPC (pcAt 2574)
    have turn : ordinaryStep t (.base (.BEQ .x20 .x0 8))=some u := by
      change some (if (t.getReg .x20==t.getReg .x0) then _ else t.setPC (t.pc+4))=_
      rw [show t.getReg .x0=0 from rfl,beq_eq_false_iff_ne.mpr nz,if_neg (by decide : ¬false=true),here];rfl
    have f2 : fetch commitImage u=some (.base (.JAL .x0 2086904)) :=
      decoded_site (by decide) latch_decode.2.2.1 u rfl
    have back : ordinaryStep u (.base (.JAL .x0 2086904))=some (latchState s p) := by
      change some (t.setPC (pcAt 2574+signExtend21 2086904))=some (latchState s p)
      rw [show pcAt 2574+signExtend21 2086904=pcAt 12 by decide,latchState,if_pos more]
    rw [extra,execute_ordinary_step _ _ _ t _ _ f0 rfl,
      execute_ordinary_step _ _ _ u _ _ f1 turn,execute_ordinary_step _ _ _ _ _ _ f2 back]
    simp [Execution.charge,instructionCycles,bind_assoc,←Nat.add_assoc]
  · have eq:=zero.mpr more
    let u:=t.setPC (pcAt 2575)
    have turn : ordinaryStep t (.base (.BEQ .x20 .x0 8))=some u := by
      change some (if (t.getReg .x20==t.getReg .x0) then t.setPC (t.pc+signExtend13 8) else _)=_
      rw [show t.getReg .x0=0 from rfl,eq,beq_self_eq_true,if_pos (rfl : true=true),here];rfl
    have f2 : fetch commitImage u=some (.base (.JAL .x0 6144)) :=
      decoded_site (by decide) latch_decode.2.2.2 u rfl
    have exit : ordinaryStep u (.base (.JAL .x0 6144))=some (latchState s p) := by
      change some (t.setPC (pcAt 2575+signExtend21 6144))=some (latchState s p)
      rw [show pcAt 2575+signExtend21 6144=pcAt 4111 by decide,latchState,if_neg more]
    rw [extra,execute_ordinary_step _ _ _ t _ _ f0 rfl,
      execute_ordinary_step _ _ _ u _ _ f1 turn,execute_ordinary_step _ _ _ _ _ _ f2 exit]
    simp [Execution.charge,instructionCycles,bind_assoc,←Nat.add_assoc]

theorem latch_counter (p : Nat) (s : MachineState) (inside : p<pairCount) (atEnd : p%512=511)
    (ctr : s.getReg .x20=BitVec.ofNat 64 (16384-p/512)) :
    (decrement s).getReg .x20=BitVec.ofNat 64 (16384-(p+1)/512) := by
  change p<8388608 at inside
  change s.getReg .x20+(-1)=_
  rw [ctr,←BitVec.sub_eq_add_neg]
  exact (BitVec.ofNat_sub_ofNat_of_le (w:=64) (16384-p/512) 1 (by decide) (by omega)).trans
    (congrArg (BitVec.ofNat 64) (by omega))

theorem execute_one_pair {s : MachineState} {p : Nat} (a : AtPair s p) (inside : p < pairCount)
    (fuel : Nat) :
    execute commitImage (fuel+pairSteps p) s true =
      (do let w ← draw48
          let r ← execute commitImage fuel (nextPair p s w) true
          return r.charge (pairCycles p) 0) := by
  have ip := a.pc
  rw [if_pos inside] at ip
  have valid : randomArgumentsValid s = true := by
    obtain ⟨align, ceiling⟩ := pair_address_valid p inside
    have h : pairAddress p < 2^64 := by change pairAddress p + 48 ≤ 2^36 at ceiling; omega
    simp only [randomArgumentsValid, rangeValid, a.bytes, a.dest, destination, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h, align, decide_true, Bool.true_and]
    exact decide_eq_true (show pairAddress p + 43 ≤ MEMORY_BYTES by
      change pairAddress p + 48 ≤ 2^36 at ceiling; change pairAddress p + 43 ≤ 2^36; omega)
  obtain ⟨align, ceiling⟩ := pair_address_valid p inside
  have room : pairAddress p + 48 ≤ 2^36 := ceiling
  by_cases endOfTile : p%512=511
  · unfold pairSteps pairCycles nextPair
    simp only [if_pos endOfTile]
    rw [show fuel+(5+extra p)=fuel+extra p+5 by omega,execute_pair s _ (fuel+extra p) _ (Nat.mod_lt _ (by decide)) ip a.selector a.bytes valid a.dest align room]
    apply bind_congr;intro w
    have pc : (randomStep s w).pc=pcAt 2572 := by rw [(random_registers s w).1,ip,endOfTile];rfl
    have newc:=latch_counter p (randomStep s w) inside endOfTile (((random_registers s w).2.2 _ (by decide)).trans a.counter)
    have zero : (decrement (randomStep s w)).getReg .x20=0 ↔ ¬p+1<pairCount := by
      rw [newc];change p<8388608 at inside
      constructor
      · intro e;have val:=congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
        change _=0 at val;change ¬p+1<8388608;omega
      · intro e;change ¬p+1<8388608 at e;rw [show 16384-(p+1)/512=0 by omega];rfl
    rw [latch_run _ p pc zero]
    simp [bind_assoc,Execution.charge,←Nat.add_assoc,Nat.add_comm (extra p) 11]
  · simpa only [pairSteps,pairCycles,nextPair,if_neg endOfTile] using execute_pair s _ fuel _ (Nat.mod_lt _ (by decide)) ip a.selector a.bytes valid a.dest align room

end CommitGolfCandidate.Chained.BinaryMachine
