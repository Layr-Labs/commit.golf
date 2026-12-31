import CommitGolfCandidate.S10Schedule
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
/-- Cap output slots use 70-cap `x19` windows; cap lookup slots use pre-biased `x28 = capBase + 2032` with signed 12-bit `LD` offsets across 3 windows (`0..84`, `85..127`, `128..170`). -/
def capOut (p : Nat) := 8*((515328+231*(70*(p/70)))/64)
def capOff (p : Nat) := (231*(70*(p/70)))%64+231*(p-70*(p/70))
def capLook (p : Nat) := if p<85 then 2032 else if p<128 then 4076 else 6120
def capDisp (p : Nat) := ((4096+48*p)-capLook p)%4096
def capPrep (p : Nat) : List Instr :=
  [.LHU .x6 .x0 (imm12 (512+2*p)),.ADD .x6 .x28 .x6,.LD .x12 .x6 (imm12 (capDisp p))]
def capBump19Code (p : Nat) : List Instr :=
  if p%70=69 then [.ADDI .x19 .x19 (imm12 (capOut (p+1)-capOut p))] else []
def capBump28Code (p : Nat) : List Instr :=
  if p=84 ∨ p=127 then [.ADDI .x28 .x28 (imm12 2044)] else []
def capBump (p : Nat) : List Instr := capBump19Code p ++ capBump28Code p
def capCode (p : Nat) := capPrep p++emitCode 231 (capOff p)++capBump p
def capProg := (List.range 171).flatMap capCode
end CommitGolfCandidate.S10
