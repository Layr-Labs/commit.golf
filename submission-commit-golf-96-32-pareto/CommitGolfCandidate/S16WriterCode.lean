import CommitGolfCandidate.S16VMTrace

namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

/-- Every batch field starts at a word boundary and has a whole number of words. -/
def copyWord : PathCode :=
  [(588, .BEQ .x11 .x0 80), (589, .LD .x28 .x10 0), (590, .ADDI .x10 .x10 8),
   (591, .SD .x19 .x28 0), (592, .ADDI .x19 .x19 8), (593, .ADDI .x11 .x11 4032),
   (594, .JAL .x0 2097128)]

def finish : PathCode := [(588, .BEQ .x11 .x0 80), (608, .JALR .x0 .x1 0)]

theorem copy_sites : copyWord.all (matchesWord .opening) := by decide +kernel
theorem finish_sites : finish.all (matchesWord .opening) := by decide +kernel

end CommitGolfCandidate.S16.Machine.Writer
