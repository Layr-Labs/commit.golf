import CommitGolfCandidate.S10Schedule
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
/-- The lookup pointer advances every 35 slots. A signed store
    offset covers 70 slots, so the output pointer advances half as often. -/
def capOut (p : Nat) := 8*((515328+231*(70*(p/70)))/64)
def capOff (p : Nat) := (231*(70*(p/70)))%64+231*(p-70*(p/70))
def capMath (p : Nat) : List Op := [.add .x6 .x28 .x6,.ld .x12 .x6 (48*(p%35)) 0]
def capPrep (p : Nat) : List Instr := [.LHU .x6 .x0 (imm12 (512+2*p))]++(capMath p).map Op.code
def capBump (p : Nat) : List Instr :=
  if p%70=69 then [.ADDI .x19 .x19 (imm12 (capOut (p+1)-capOut p)),.ADDI .x28 .x28 (imm12 1680)]
  else if p%35=34 then [.ADDI .x28 .x28 (imm12 1680)] else []
def capCode (p : Nat) := capPrep p++emitCode 231 (capOff p)++capBump p
def capProg := (List.range 171).flatMap capCode
end CommitGolfCandidate.S10
