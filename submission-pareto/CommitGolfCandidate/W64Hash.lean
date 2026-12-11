import CommitGolfCandidate.TwoPermutationCheckerCompression
import CommitGolfCandidate.TwoPermutationPackedParentMask
import CommitGolfCandidate.TwoPermutationCommitSetup

namespace CommitGolfCandidate.W64.Hash
open CommitGolf CommitGolf.Riscv CommitGolfCandidate OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] execute writeBits readBuffer

structure Inputs (s : MachineState) (src dst : Nat) : Prop where
  source : s.getReg .x10=wordAddress src
  target : s.getReg .x12=wordAddress dst
  srcRange : src+8≤2^33
  dstRange : dst+4≤2^33
  mode : s.getReg .x5=0
  width : s.getReg .x11=64
  kind : s.getReg .x13=0

def maskedState (s : MachineState) (dst : Nat) (answer : BitVec 256) :=
  execInstrBr (writeBits s (wordAddress dst) answer) (.SH .x12 .x0 30)

theorem plain (im : Image) (s : MachineState) (src dst fuel : Nat) (r : Inputs s src dst)
    (f : fetch im s = some (.base .ECALL)) :
    execute im (fuel+1) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute im fuel (writeBits s (wordAddress dst) y) true
      return z.charge 8 1) := by
  have inp := Checker.oracle_input_compression s src dst r.srcRange r.dstRange r.source r.target r.width r.kind
  simp only [execute,f,r.mode,ite_true,inp,r.target,writeOracleAnswer,oracleCycles,COMPRESSION_CYCLES]

private theorem maskAddress (s : MachineState) (dst : Nat) (answer : BitVec 256)
    (reg : s.getReg .x12=wordAddress dst) :
    (writeBits s (wordAddress dst) answer).getReg .x12+signExtend12 30=BitVec.ofNat 64 (8*dst+30) := by
  rw [writeBits_register,reg,wordAddress,BitVec.ofNat_add]
  rfl

theorem masked_memory (s : MachineState) (dst : Nat) (answer : BitVec 256)
    (reg : s.getReg .x12=wordAddress dst) (bound : dst+4≤2^33) :
    (maskedState s dst answer).mem=(writeBits s (wordAddress dst) (projectReply answer)).mem := by
  have zero : ((writeBits s (wordAddress dst) answer).getReg .x0).truncate 16=0 := rfl
  change ((writeBits s (wordAddress dst) answer).setHalfword _ _).mem = _
  rw [maskAddress s dst answer reg,zero]
  exact masked_reply_memory s (8*dst) answer (by omega) (by omega)

theorem short (im : Image) (s : MachineState) (src dst fuel : Nat) (r : Inputs s src dst)
    (f : fetch im s = some (.base .ECALL))
    (mask : ∀ y : BitVec 256, fetch im (writeBits s (wordAddress dst) y)=some (.base (.SH .x12 .x0 30))) :
    execute im (fuel+2) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute im fuel (maskedState s dst y) true
      return z.charge 9 1) := by
  rw [plain im s src dst (fuel+1) r f]
  apply bind_congr;intro y
  let t := writeBits s (wordAddress dst) y
  have ea := maskAddress s dst y r.target
  have valid : accessValid (BitVec.ofNat 64 (8*dst+30)) 2=true := by
    have bound := r.dstRange
    have val : (BitVec.ofNat 64 (8*dst+30)).toNat = 8*dst+30 :=
      Nat.mod_eq_of_lt (by omega)
    simp [accessValid,rangeValid,val,MEMORY_BYTES]
    omega
  have step : ordinaryStep t (.base (.SH .x12 .x0 30))=some (maskedState s dst y) := by
    change (if accessValid (t.getReg .x12+signExtend12 30) 2 then some (maskedState s dst y) else none) = _
    rw [show t.getReg .x12+signExtend12 30=BitVec.ofNat 64 (8*dst+30) from ea,valid]
    rfl
  rw [execute_ordinary_step im (.base (.SH .x12 .x0 30)) t _ fuel true (mask y) step]
  simp only [bind_assoc,pure_bind]
  apply bind_congr;intro z;apply congrArg pure
  cases z;simp [Execution.charge,instructionCycles];omega

end CommitGolfCandidate.W64.Hash
