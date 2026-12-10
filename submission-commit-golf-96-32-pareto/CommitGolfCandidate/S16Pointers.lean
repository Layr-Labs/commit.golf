import CommitGolfCandidate.S16Memory
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late RungA.Kernel
set_option Elab.async false
set_option maxHeartbeats 1400000
def useSrc (lane : Nat) : Source→Reg
  | .leaf j=>wheelReg ((27*lane+j)/44)
  | .scratch _=>.x0
def useImm (lane : Nat) : Source→BitVec 12
  | .leaf j=>imm (slotDelta ((27*lane+j)%44)) 1984
  | .scratch n=>BitVec.ofNat 12 (32*n)
def dstReg : Dest→Reg | .output=>.x22 | .scratch _=>.x0
def outputImm (lane : Nat) : Dest→BitVec 12
  | .output=>BitVec.ofNat 12 ((32*(lane%60)+4096-1024)%4096)
  | .scratch n=>BitVec.ofNat 12 (32*n)
theorem wheel_stable (w : Nat) : stableReg (wheelReg w) := by
  unfold wheelReg;split
  · unfold stableReg;decide
  · split <;> unfold stableReg <;> decide

structure Prepared (tile lane size : Nat) (s : MachineState) : Prop where
  wheels : ∀ j,j<size → s.getReg (wheelReg ((27*lane+j)/44))=
    Z (rowBase+327888*tile+4048*((27*lane+j)/44)+1984)
  dest : s.getReg .x22=Z (5070451840+4224*tile+1920*(lane/60)+1024)

theorem Prepared.stable {t l k s u} (p : Prepared t l k s) (h : Stable s u) : Prepared t l k u :=
  ⟨fun j hj=>(h _ (wheel_stable _)).trans (p.wheels j hj),(h _ (by unfold stableReg;decide)).trans p.dest⟩

theorem srcValue {t l : Nat} {c : Group} {s : MachineState} (p : Prepared t l c.limit s) (grp : c.index=132*t+l)
    (src : Source) (ok : SourceOK c src) :
    s.getReg (useSrc l src)+signExtend12 (useImm l src)=Z (address c src) := by
  cases src with
  | scratch i =>
    change i+2<32 at ok
    simpa only [useSrc,useImm,address,c_getReg_x0,Nat.zero_add] using add_signExtend12_ofNat_small 0 (32*i) (by omega)
  | leaf j =>
    let k:=27*l+j
    have sign : Z 1984+signExtend12 (useImm l (.leaf j))=Z (slotDelta (k%44)) :=
      (by decide +kernel : ∀ v : Fin 44,Z 1984+signExtend12 (imm (slotDelta v.val) 1984)=Z (slotDelta v.val)) ⟨k%44,Nat.mod_lt _ (by decide)⟩
    change s.getReg (wheelReg (k/44))+_=_
    rw [p.wheels j ok]
    change BitVec.ofNat 64 (rowBase+327888*t+4048*(k/44)+1984)+signExtend12 (useImm l (.leaf j))=_
    rw [BitVec.ofNat_add,BitVec.add_assoc,sign]
    apply (BitVec.ofNat_add ..).symm.trans
    apply congrArg Z
    dsimp [address,slotDelta,k];rw [grp];omega

theorem dstValue {t l : Nat} {c : Group} {s : MachineState} (p : Prepared t l c.limit s) (grp : c.index=132*t+l)
    (dst : Dest) (ok : DestOK dst) :
    s.getReg (dstReg dst)+signExtend12 (outputImm l dst)=Z (location c dst) := by
  cases dst with
  | scratch i =>
    change i<32 at ok
    simpa only [dstReg,outputImm,location,c_getReg_x0,Nat.zero_add] using add_signExtend12_ofNat_small 0 (32*i) (by omega)
  | output =>
    have sign : Z 1024+signExtend12 (outputImm l .output)=Z (32*(l%60)) :=
      (by decide +kernel : ∀ v : Fin 60,Z 1024+signExtend12 (BitVec.ofNat 12 ((32*v.val+4096-1024)%4096))=Z (32*v.val)) ⟨l%60,Nat.mod_lt _ (by decide)⟩
    change s.getReg .x22+signExtend12 (outputImm l .output)=_
    rw [p.dest]
    change BitVec.ofNat 64 (5070451840+4224*t+1920*(l/60)+1024)+_=_
    rw [BitVec.ofNat_add,BitVec.add_assoc,sign]
    apply (BitVec.ofNat_add ..).symm.trans
    apply congrArg Z
    dsimp [location];rw [grp];omega
end CommitGolfCandidate.S16.Fusion
