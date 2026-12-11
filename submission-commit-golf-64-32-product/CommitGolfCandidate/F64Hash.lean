import CommitGolfCandidate.F64FullHash
import CommitGolfCandidate.F64Mask

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
attribute [local irreducible] execute DetRun readBuffer writeBits

private theorem hashNext {s t : MachineState} {n : Nat} (p : s.pc=W (4096+4*n)) (ip : t.pc=s.pc+4) :
    t.pc=W (4096+4*(n+1)) := by
  rw [ip,p,show (4 : Word)=W 4 by rfl,←BitVec.ofNat_add]
  exact congrArg W (by omega)

theorem hash240 {img s ip src dst} (o : Oracle) (h : HashInput img s ip src dst)
    (short : Site img (ip+1) (.SH .x12 .x0 30)) :
    ∃ t, HashEffect o img s t 2 dst (projectReply (o.compression (readBuffer s src 64))) := by
  let v := o.compression (readBuffer s src 64)
  let a := writeBits s (W dst) v
  have run : HashEffect o img s a 1 dst v := fullHash o h
  have dstEq : a.getReg .x12=W dst := (run.stable .x12 (by decide)).trans h.output
  have half:=halfStep o img a (ip+1) dst (hashNext h.ipOk run.next) short dstEq h.dstAlign h.dstBound
  refine ⟨(a.setHalfword (W (dst+30)) 0).setPC (a.pc+4),
    run.run.trans half.1,?_,fun r hr => (half.2 r).trans (run.stable r hr),?_⟩
  · change a.pc+4=s.pc+8
    rw [run.next,BitVec.add_assoc];rfl
  · exact masked_reply_memory s dst v h.dstAlign (h.dstBound.trans (by decide))

theorem hash238 {img s ip src dst} (o : Oracle) (h : HashInput img s ip src dst)
    (mask : s.getReg .x27=16383)
    (load : Site img (ip+1) (.LHU .x7 .x12 28)) (band : Site img (ip+2) (.AND .x7 .x7 .x27))
    (store : Site img (ip+3) (.SW .x12 .x7 28)) :
    ∃ t, HashEffect o img s t 4 dst (pad238 (o.compression (readBuffer s src 64))) := by
  let v := o.compression (readBuffer s src 64)
  let a := writeBits s (W dst) v
  have run : HashEffect o img s a 1 dst v := fullHash o h
  have d := (run.stable .x12 (by decide)).trans h.output
  have m := (run.stable .x27 (by decide)).trans mask
  obtain ⟨t,go,ip',stable,mem⟩:=maskStep o img a (ip+1) dst (hashNext h.ipOk run.next)
    d m h.dstAlign h.dstBound load band store
  refine ⟨t,run.run.trans go,?_,fun r hr => (stable r hr).trans (run.stable r hr),?_⟩
  · rw [ip',run.next,BitVec.add_assoc];rfl
  · have read : a.getHalfword (W (dst+28)) = v.extractLsb' 224 16 :=
      loaded238 s dst v h.dstAlign (h.dstBound.trans (by decide))
    rw [mem,read]
    exact cleared238_memory s dst v h.dstAlign (h.dstBound.trans (by decide))

end CommitGolfCandidate.F64
