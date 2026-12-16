import CommitGolfCandidate.S10Schedule
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def capMath : List Op := [.shl .x7 .x7 1,.add .x6 .x6 .x7,.shl .x6 .x6 3,.add .x6 .x28 .x6,.ld .x12 .x6 0 0]
def capPrep (p : Nat) : List Instr := [.LBU .x6 .x24 (imm12 (2*p)), .LBU .x7 .x24 (imm12 (2*p+1))]++capMath.map Op.code
def capBytes (p : Nat) := 8*((230*p%64+230)/64)
def capCode (p : Nat) := capPrep p++emitCode 230 (230*p%64)++[Instr.ADDI .x19 .x19 (imm12 (capBytes p)),.ADDI .x28 .x28 32]
def capProg := (List.range 171).flatMap capCode
end CommitGolfCandidate.S10
