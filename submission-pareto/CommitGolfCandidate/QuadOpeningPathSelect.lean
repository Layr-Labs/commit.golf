import CommitGolfCandidate.QuadOpeningRecordData

/-! # The block table pointer

`x17` holds the copy-block table's address, set once in the setup. The record chains no longer
select a block per record (each chain is specialised to its record class), but the cap stage
still indexes the table through `x17`. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

/-- `x17` holds the block table's address (set once in the setup). -/
def splitPath : Nat := 4096+4*tableWord

end TwoPermutationPrototype.QuadOpening
