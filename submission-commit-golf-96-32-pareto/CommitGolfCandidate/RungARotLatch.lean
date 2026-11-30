import CommitGolfCandidate.RungARotHead
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] execute DetRun readBuffer
def tilePC (b : Nat) := if b<10591 then 131149 else 138649
def latchOps : List Instr := [.ADD .x21 .x21 .x25,.ADD .x24 .x24 .x25,.ADD .x27 .x27 .x25,
  .ADD .x22 .x22 .x29]
def backOff := BitVec.ofInt 21 (4*(131149-138645 : Int))
private theorem enc : latchOps.all Setup.setupOp=true ∧ listed 138640 latchOps=true ∧ hasOp 138644 (.BEQ .x22 .x20 20)=true ∧
    hasOp 138645 (.JAL .x0 backOff)=true :=by decide +kernel

def beforeRegs (b : Nat) : Setup.KnownRegs
  | .x21=>some (Z (wheelAddr b 33))
  | .x24=>some (Z (wheelAddr b 34))
  | .x27=>some (Z (wheelAddr b 35))
  | .x22=>some (Z (dstBase b))
  | .x25=>some 12144
  | .x20=>some (Z (dstBase 10591))
  | .x29=>some 3168
  | q=>envRegs q

theorem beforeKnown {s b} (p : Regs b (start 66) s) (env : Env s) : Setup.Agrees (beforeRegs b) s := by
  intro q w hit
  cases q <;> simp only [beforeRegs,envRegs,Option.some.injEq,reduceCtorEq] at hit
  all_goals subst w
  case x0 => exact rfl
  case x5 => exact env.mode
  case x11 => exact env.width
  case x13 => exact env.kind
  case x26 => exact env.root
  case x25 => exact p.stride
  case x22 => exact p.dest
  case x20 => exact p.limit
  case x29 => exact p.outputStride
  case x21 => exact p.wheel .a
  case x24 => exact p.wheel .b
  case x27 => exact p.wheel .c

theorem tile_shift (b : Nat) (w : Wheel) :
    Z (wheelAddr b ((start 66).get w)) + 12144 = Z (wheelAddr (b+1) ((start 0).get w)) := by
  apply (BitVec.ofNat_add _ 12144).symm.trans
  apply congrArg Z;cases w <;> dsimp [wheelAddr,start,Wheels.get] <;> omega

theorem afterRegs (o : Oracle) (s : MachineState) (b : Nat)
    (pc : s.pc=pcAt 138640) (p : Regs b (start 66) s) (env : Env s) :
    ∃ u,MRun o s 4 u 4 0 ∧ u.pc=pcAt 138644 ∧ u.mem=s.mem ∧ Env u ∧ Regs (b+1) (start 0) u := by
  obtain ⟨ok,site,_,_⟩:=enc
  obtain ⟨run,mem,ip⟩:=runSetup 138640 latchOps o s pc ok site
  have facts:=Setup.known_header latchOps (beforeRegs b) s (List.all_eq_true.mp ok) (beforeKnown p env)
  refine ⟨_,run,ip,mem,⟨facts .x5 0 rfl,facts .x13 0 rfl,facts .x11 96 rfl,facts .x26 _ rfl⟩,⟨?_,facts .x25 _ rfl,?_,facts .x20 _ rfl,facts .x29 _ rfl⟩⟩
  · intro w;cases w with
    | a=>exact (facts .x21 (Z (wheelAddr b 33)+12144) rfl).trans (tile_shift b .a)
    | b=>exact (facts .x24 (Z (wheelAddr b 34)+12144) rfl).trans (tile_shift b .b)
    | c=>exact (facts .x27 (Z (wheelAddr b 35)+12144) rfl).trans (tile_shift b .c)
  · apply (facts .x22 (Z (dstBase b)+Z 3168) rfl).trans
    apply (BitVec.ofNat_add ..).symm.trans;apply congrArg Z;dsimp [dstBase,nodeAddress,Late.gapOffset];omega

theorem latch (o : Oracle) (s : MachineState) (b : Nat) (small : b<10591) (pc : s.pc=pcAt 138640)
    (regs : Regs b (start 66) s) (e : Env s) :
    let steps:=if b+1<10591 then 6 else 5
    ∃ t,MRun o s steps t steps 0 ∧ t.pc=pcAt (tilePC (b+1)) ∧ t.mem=s.mem ∧ Env t ∧ Regs (b+1) (start 0) t := by
  obtain ⟨u,run,ip,mem,eu,r⟩:=afterRegs o s b pc regs e
  let v:=execInstrBr u (.BEQ .x22 .x20 20)
  have beq_ : MRun o u 1 v 1 0:=DetRun.step1 (hasOp_sound enc.2.2.1 u ip) rfl
  by_cases more : b+1<10591
  · have different : u.getReg .x22 ≠ u.getReg .x20 := by
      rw [r.dest, r.limit]
      intro eq
      have same := congrArg BitVec.toNat eq
      have offset : levelOffset 4 = 1006633152 := by decide
      norm_num [Z, dstBase, nodeAddress, offset, Late.gapOffset, BitVec.toNat_ofNat] at same
      omega
    have vp : v.pc=pcAt 138645:=by
      dsimp only [v,execInstrBr];simp only [beq_iff_eq,if_neg different];exact pc_step_idx u 138644 ip
    let t:=v.setPC (pcAt 131149)
    have jmp : MRun o v 1 t 1 0:=by
      apply DetRun.step1 (hasOp_sound enc.2.2.2 v vp)
      change some (v.setPC (v.pc+_))=some t
      rw [vp];rfl
    have stable (q : Reg) : t.getReg q=u.getReg q:=by change v.getReg q=u.getReg q;dsimp [v,execInstrBr];split <;> rfl
    have same : t.mem=u.mem:=by dsimp [t,v,execInstrBr];split <;> rfl
    rw [if_pos more]
    exact ⟨t,(run.trans beq_).trans jmp,by rw [tilePC,if_pos more];rfl,same.trans mem,Kernel.Env.stable eu (fun q _=>stable q),
      r.stable (fun q _=>stable q)⟩
  · have last : b+1=10591:=by omega
    have vp : v.pc=pcAt (tilePC (b+1)):=by simp [v,tilePC,more,execInstrBr,r.dest,r.limit,last,ip,pcAt] <;> rfl
    have stable (q : Reg) : v.getReg q=u.getReg q:=by dsimp [v,execInstrBr];split <;> rfl
    have same : v.mem=u.mem:=by dsimp [v,execInstrBr];split <;> rfl
    rw [if_neg more]
    exact ⟨v,run.trans beq_,vp,same.trans mem,Kernel.Env.stable eu (fun q _=>stable q),r.stable (fun q _=>stable q)⟩
end CommitGolfCandidate.RungA.Rot
