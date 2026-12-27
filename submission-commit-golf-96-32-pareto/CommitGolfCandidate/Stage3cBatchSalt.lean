import CommitGolfCandidate.Stage3cBatchPath
import CommitGolfCandidate.Stage3cSaltLookup
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Levels SaltTape)
open Writer (widths)
set_option maxRecDepth 16000
attribute [local irreducible] emitted privStart ix

theorem mov_run (s : MachineState) (n : Nat) (rd rs : Reg) (diff : rd≠.x0) (pc : s.pc=pcAt n)
    (code : Site .opening n (.ADDI rd rs 0)) :
    let t:=execInstrBr s (.ADDI rd rs 0)
    Runs s t 1 1 ∧ t.pc=pcAt (n+1) ∧ t.getReg rd=s.getReg rs ∧ t.mem=s.mem ∧
      ∀ r,r≠rd → t.getReg r=s.getReg r := by
  let t:=execInstrBr s (.ADDI rd rs 0)
  have run : Runs s t 1 1:=fun fuel=>execute_ordinary_step _ _ _ _ _ _ (code s pc) rfl
  refine ⟨run,?_,?_,?_,?_⟩
  · change s.pc+4=_;rw [pc,pc_succ]
  · simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq diff,show signExtend12 0=0#64 by rfl,BitVec.add_zero]
  · cases rd <;> rfl
  · intro r ne;exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ ne.symm)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

/-- The 16 private bytes of a leaf's window, as the record's salt field. -/
def privateRaw (salt : SaltTape) (i : Index) : BitVec 128 :=
  if i.val.testBit 0 then (salt i).extractLsb' 64 128 else (salt i).extractLsb' 0 128

theorem private_raw_nat (salt : SaltTape) (i : Index) : (privateRaw salt i).toNat = Binary.privateSalt salt i := by
  unfold privateRaw Binary.privateSalt; split <;> rfl

theorem private_read (s : MachineState) (salt : SaltTape) (i : Index) (full : readBuffer s (saltAddress i) 24 = salt i) :
    readBuffer s (privateAddress i.val) 16 = privateRaw salt i := by
  have h := i.isLt; change i.val < 16777216 at h
  unfold privateRaw
  by_cases odd : i.val.testBit 0
  · rw [if_pos odd, ← full]
    have e : privateAddress i.val = saltAddress i + 8 := by
      have m : i.val % 2 = 1 := by
        rw [Nat.testBit_zero] at odd; simpa using odd
      unfold privateAddress saltAddress; rw [m]
    rw [e, ← read_buffer_slice s (saltAddress i) 24 8 16 (by decide)]
  · rw [if_neg odd, ← full]
    have e : privateAddress i.val = saltAddress i + 0 := by
      have m : i.val % 2 = 0 := by
        rw [Nat.testBit_zero] at odd; simpa using odd
      unfold privateAddress saltAddress; rw [m]
    rw [e, ← read_buffer_slice s (saltAddress i) 24 0 16 (by decide)]

theorem batch_salt (s : MachineState) (r : Nat) (xs seen : List Index) (tree : Levels) (salt : SaltTape)
    (fs : List Binary.Field) (hr : r<xs.length) (size : xs.length≤LENGTH) (limit : widths fs≤539392)
    (cur : FieldCursor tree s fs) (env : InputRows s xs seen tree salt) (pc : s.pc=pcAt 127)
    (indexPtr : s.getReg .x9=W (indexBase+8*r)) (row : s.getReg .x20=W rowBase) :
    let i:=ix xs r
    let cost:=11+emitCycles .salt (widths fs)
    ∃ t,Runs s t cost (cost+6) ∧ t.pc=pcAt 140 ∧ t.getReg .x14=W i.val ∧ t.getReg .x9=W (indexBase+8*(r+1)) ∧
      FieldCursor tree t (fs++[⟨128,Binary.privateSalt salt i⟩]) ∧ InputRows t xs seen tree salt ∧
      ∀ reg∈outerRegs,reg≠.x9 → t.getReg reg=s.getReg reg := by
  let i:=ix xs r
  let a:=indexBase+8*r
  have nmax : xs.length≤16777216:=size
  have av : accessValid (W a) 8=true := by
    apply access_ok <;> dsimp [a,indexBase] <;> first | omega | (change _≤2^36;omega)
  obtain ⟨first,ip,src,cursor,index,mem,keep⟩:=priv_lookup s a i pc indexPtr av (env.sources.index r hr) row
  let v:=privStart s
  have eq : v.mem=s.mem:=mem
  have stable (reg : Reg) (ok : reg∉([.x6,.x7,.x9,.x10,.x14] : List Reg)) : v.getReg reg=s.getReg reg := by
    apply keep <;> intro e <;> subst reg <;> simp at ok
  have ready:=cursor_same cur eq (stable _ (by decide)) (stable _ (by decide)) (stable _ (by decide)) (stable _ (by decide))
  have bounds:=salt_ok i
  have hi := i.isLt; change i.val < 16777216 at hi
  have al : privateAddress i.val % 8 = 0 := by unfold privateAddress rowBase; omega
  have below : privateAddress i.val+32≤proofBase := by unfold privateAddress rowBase proofBase; omega
  have written:=put_field v .salt fs tree (privateAddress i.val) 16 (privateRaw salt i) ready ip src al below limit
    (fun _=>(privateRaw salt i).isLt) ((read_congr_mem v s _ 16 eq).trans (private_read s salt i (env.sources.salts i))) (by decide)
  let t:=emitted .salt (widths fs) v
  refine ⟨t,?_,written.pc,?_,?_,?_,inputs_below (inputs_mem env eq) size written.low,?_⟩
  · have all:=first.trans written.run
    change Runs s t _ _; convert all using 1 <;> omega
  · exact (written.keep _ (by simp [Writer.preserved]) (by decide) (by decide)).trans index
  · exact (written.outer .x9 (by decide)).trans (cursor.trans (congrArg W (by dsimp [a];omega)))
  · have c := written.cursor
    rw [private_raw_nat] at c
    exact c
  · intro reg hr diff
    apply (written.outer reg hr).trans
    apply stable;cases reg <;> simp_all [outerRegs]
end CommitGolfCandidate.Chained.BinaryMachine.Open
