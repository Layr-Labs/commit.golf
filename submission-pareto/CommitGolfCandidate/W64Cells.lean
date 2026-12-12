import CommitGolfCandidate.W64Slots
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.CopyRefinement

namespace CommitGolfCandidate.W64.Cells
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 700000
attribute [local irreducible] readBuffer writeBits

theorem pairRead (s : MachineState) (a : Nat) :
    readBuffer s a 64 = readBuffer s (a+32) 32 ++ readBuffer s a 32 := by
  have lo:=read_buffer_slice s a 64 0 32 (by decide)
  have hi:=read_buffer_slice s a 64 32 32 (by decide)
  rw [Nat.add_zero] at lo
  rw [←lo,←hi]
  exact (BitVec.extractLsb'_append_extractLsb' (w:=256) (len:=256) (x:=readBuffer s a 64)).symm

def cellAddr (base j : Nat) := base+32*j

structure CellView (s : MachineState) (base : Nat) (bank : Nat → BitVec 256) : Prop where
  small : base+32*18 ≤ 2^64
  live : ∀ j<18, readBuffer s (cellAddr base j) 32=bank j

theorem CellView.pair {s base bank} (h : CellView s base bank) {j : Nat} (hj : j+1<18) :
    readBuffer s (cellAddr base j) 64=bank (j+1) ++ bank j := by
  rw [pairRead,show cellAddr base j+32=cellAddr base (j+1) by unfold cellAddr;omega,h.live _ hj,h.live _ (by omega)]

theorem CellView.update {s base bank} (h : CellView s base bank) {t : MachineState}
    (j : Nat) (hj : j<18) (x : BitVec 256)
    (write : t.mem=(writeBits s (BitVec.ofNat 64 (cellAddr base j)) x).mem) :
    CellView t base (fun k=>if k=j then x else bank k) := by
  refine ⟨h.small,?_⟩
  intro k hk
  rw [read_buffer_memory_congr _ _ write]
  by_cases e : k=j
  · subst k
    simpa using write_bits_digest s (cellAddr base j) 0 x (by decide) (by decide)
  · rw [if_neg e,←h.live k hk]
    have cap:=h.small
    apply write_bits_read_outside
    all_goals unfold cellAddr;omega

/-- The local proof bank after a row is precisely the state used by W64Slots.step.
The caller supplies the actual write effect after the appropriate width projection. -/
theorem record_step {s t : MachineState} {base : Nat} {bank : Nat → BitVec 256}
    {q : Nat → BitVec 256} {join : Nat → BitVec 256 → BitVec 256 → BitVec 256}
    (v : CellView s base bank) (op : Slots.Op) (room : Slots.dst op < 18)
    (wrote : t.mem = (writeBits s (BitVec.ofNat 64 (cellAddr base (Slots.dst op)))
      (match op with | .pair n _ => q n | .parent n r _ => join n (bank r) (bank (r+1)))).mem) :
    CellView t base (Slots.step q join bank op) :=
  v.update (Slots.dst op) room _ wrote

theorem shape : Slots.schedule.all (fun op => match op with
    | .pair _ d => decide (d < 18)
    | .parent _ r d => decide (d < 18 ∧ r+1 < 18)) = true := by decide +kernel

end CommitGolfCandidate.W64.Cells
