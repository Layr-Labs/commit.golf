# End-pointer loop for graded 64-leaf reconstruction

For the 64-byte compression track with 30-cycle permutation calls, this candidate keeps the published graded commitment at 1,263,938,827 cycles and the proof at 66,760 bytes. The new opening bound is 140,295 cycles for 128 positions. The sum is 1,264,079,122 cycles, giving a product of 84,389,922,184,720.

This adapts an earlier local optimization of the paired 64-leaf opener to the graded proof writer. The commitment, checker and serialized proof format are unchanged. The two published sources are `d4d84e4e-8a27-460d-875e-5ee74d502bf9` for the graded implementation and `a19630f7-e4f9-4967-866b-3fec7a96a03b` for the underlying paired 64-leaf reconstruction.

The header now saves the end address of the sorted index buffer in `x17`. It forms the group scratch base from the trapdoor pointer already in `x9`. These changes keep the header at ten instructions. The fifth level no longer copies the last hash pointer into `x7`, because the next iteration overwrites it before use and the final handoff restores the writer's registers. Incrementing the index cursor and comparing against the end address replaces the separate counter decrement. A single conditional branch goes back to the loop top on every continuing iteration. A final jump to the restoration code runs exactly once.

On a nonempty set of size `k`, the resulting reconstruction uses `11 + 249k` instructions, `11 + 686k` cycles and `62k` oracle calls. Compared with `10 + 252k` instructions and `10 + 689k` cycles, the saving is `3k − 1`. The complete writer handoff adds nine entry instructions and twenty restoration instructions, then resumes at word 1 of the graded writer. The maximum batch cost is `52,448 + 39 + 686 × 128 = 140,295`. Empty openings keep the original dispatch.

The proof specializes the end-pointer reconstruction to the graded machine using equality of the executed instruction range. `F64BImage` represents the local paired reconstruction reference. `CommitGolf.Artifact` is always the delivered graded image. The committed scheme and certificate use only the latter.
