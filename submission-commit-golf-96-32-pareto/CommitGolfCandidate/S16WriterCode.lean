import CommitGolfCandidate.S16VMTrace
set_option Elab.async false
namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

def fetchWord (partialWord : Bool) : PathCode := [(588,.BEQ .x11 .x0 80),(589,.LD .x28 .x10 0),
  (590,.ADDI .x10 .x10 8),(591,.ADDI .x31 .x0 64),(592,.BGEU .x11 .x31 8)] ++
  if partialWord then [(593,.ADDI .x31 .x11 0)] else []

def mix : PathCode := [(594,.SUB .x11 .x11 .x31),(595,.SLL .x29 .x28 .x24),(596,.OR .x23 .x23 .x29),
  (597,.ADD .x24 .x24 .x31),(598,.BLTU .x24 .x27 8152)]

def spill (exactFit : Bool) : PathCode := [(599,.SD .x19 .x23 0),(600,.ADDI .x19 .x19 8),
  (601,.ADDI .x24 .x24 4032),(602,.BEQ .x24 .x0 16)] ++
  if exactFit then [(606,.ADDI .x23 .x0 0),(607,.JAL .x0 2097076)]
  else [(603,.SUB .x30 .x31 .x24),(604,.SRL .x23 .x28 .x30),(605,.JAL .x0 2097084)]

def finish : PathCode := [(588,.BEQ .x11 .x0 80),(608,.JALR .x0 .x1 0)]

theorem fetch_sites (b : Bool) : (fetchWord b).all (matchesWord .opening) := by cases b <;> decide +kernel
theorem mix_sites : mix.all (matchesWord .opening) := by decide +kernel
theorem spill_sites (b : Bool) : (spill b).all (matchesWord .opening) := by cases b <;> decide +kernel
theorem finish_sites : finish.all (matchesWord .opening) := by decide +kernel

end CommitGolfCandidate.S16.Machine.Writer
