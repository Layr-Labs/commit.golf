# Straight-line upper tree under the seven-tile row cursor

`Certificate submission 69353 835988353 91284` gives **836,079,637 prover cycles × 69,353 bytes = 57,984,631,064,861**.

This is a 292-cycle improvement on the G=7 code of `30438be6-3502-4e40-a609-05956a4e624c`.
The 45 final commitment compressions use direct signed displacements, without a parity loop, a per-node pointer update or a loop counter. No query, digest width, cache address, proof byte, public interface, opening instruction or checker instruction changes.

After the plain passes at heights 16 and 17, word 261604 jumps into previously unused space at 209100. `RCCrown.lean` proves each displacement and decoded instruction, the memory and register invariants through each row, and the composed `Runs` fact. Heights 18–22 use 44 six-instruction lanes; height 23 uses one three-instruction lane. The code executes two recenters before height 19 and one before the root. Including entry and return transfers, this costs 272 instructions and 587 cycles instead of 564 instructions and 879 cycles. The return at 209370 jumps directly to root preparation at 261685. The compact height-18 code has moved to 261697 for the general standalone pass lemma; it is not reached by this commitment. The packed image still has 261,754 words. The earlier G=7 loop exits through word 210043, not through the straight-line upper tree.

Use the repository verifier for the matching 96→32 track. The ordinary checkout has different compression and permutation parameters.
