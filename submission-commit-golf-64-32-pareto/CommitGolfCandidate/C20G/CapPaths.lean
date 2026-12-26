import CommitGolfCandidate.C20G.Path
import CommitGolfCandidate.C20G.Root

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Exact C20-C handoff. Only the actual rows from this cap entry onward
are used. The initial group slot and the supplied commitment are the two
endpoints required by the trusted opening witness. -/
theorem cap_paths : C20C.CapSpec := by
  intro o x s entry
  have regs : CapRegs s 511 :=
    ⟨entry.x5,entry.x8,entry.x9,entry.x11,entry.x13,entry.x26⟩
  obtain ⟨t,L,r,pc,g,links⟩ := run_capA o (by decide) le_rfl entry.pc regs entry.slots entry.pad
  refine wp_reach r (wp_mono (root_eq o pc g) ?_)
  intro e ts compare ok i hi
  have root : value t 1 = x.commitment := by
    unfold value
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← compare ok,links.root,entry.commitment,
      Nat.mod_eq_of_lt (show x.commitment.toNat < 2^256 from x.commitment.isLt)]
    rfl
  have p := upper_path entry links i hi
  rw [root] at p
  exact path_mono (fun _ hm => List.mem_append_left ts hm) p

end C20G
