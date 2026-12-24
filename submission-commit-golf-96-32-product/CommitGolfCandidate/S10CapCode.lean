import CommitGolfCandidate.S10Schedule
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
/-- Cap slots are grouped by 35: `x19`/`x28` stay at the group start and the in-group offsets ride in the immediates. -/
def capOut (p : Nat) := 8*((515328+231*(if p=171 then 171 else 35*(p/35)))/64)
def capOff (p : Nat) := (231*(35*(p/35)))%64+231*(p-35*(p/35))
def capMath (p : Nat) : List Op := [.shl .x6 .x6 3,.add .x6 .x28 .x6,.ld .x12 .x6 (48*(p%35)) 0]
def capPrep (p : Nat) : List Instr := [.LHU .x6 .x24 (imm12 (2*p))]++(capMath p).map Op.code
def capBump (p : Nat) : List Instr :=
  if p=170 then [.ADDI .x19 .x19 (imm12 (capOut 171-capOut 170))]
  else if p%35=34 then [.ADDI .x19 .x19 (imm12 (capOut (p+1)-capOut p)),.ADDI .x28 .x28 (imm12 1680)] else []
def capCode (p : Nat) := capPrep p++emitCode 231 (capOff p)++capBump p
def capProg := (List.range 171).flatMap capCode
end CommitGolfCandidate.S10
