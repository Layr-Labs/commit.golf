import CommitGolfCandidate.S10Inputs
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W byte)

def tableBase : Nat := 68719460304
def holeBase : Nat := tableBase-384
def capBase : Nat := tableBase-10608
def topBase : Nat := 68718747648

def topWord (k : Nat) : Nat :=
  if k < 87384 then
    let b := k / 8
    let u := k % 8
    if u < 5 then
      rowAddress (10 + u) (b / 2^(u + 1)) + 32 * (1 - (b / 2^u) % 2)
    else 0
  else 0

def packedTopByte (n : Nat) : Byte :=
  if h : n < 729088 then Artifact.openingData.get 8 ⟨n, h⟩ else 0

def packedTopWord (k : Nat) : Word := BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
    (packedTopByte (8*k+j)).toNat * 2^(8*j))

end CommitGolfCandidate.S10
