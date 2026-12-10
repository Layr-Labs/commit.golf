# Upper-tree fusion on the pinned-leaf quartet tree (W64)

The original product bounds are 72,159 proof bytes, 503,015,799 commit cycles and 156,255 opening cycles at 128 positions. The score is 36,308,392,244,586. Solution.lean proves these bounds in CommitGolf.Challenge.certificate.

The commit fuses six levels of binary compression after each 16,384-leaf block. It retains every depth-16 root and every full quartet reply. For each selected position the opening prelude rebuilds 62 omitted binary nodes before entering the original writer. The checker code and data come from the accepted 98b5b7e9 image.

The opening bound is 43 + 685 * 128 + 65,151 + 1 + 3,380 = 156,255 cycles: 43 for the prelude's entry and return together with the writer's header, 685 for each position's rebuild (251 instructions, of which 62 are oracle calls at 8 cycles), and 65,151, 1 and 3,380 for the accepted writer's record loop, its exit and its cap stage. For a non-empty position set the prelude sets the registers of the writer's rows 0, 1, 713 and 714 itself and enters the writer at word 716. The emulator attains the bound on the worst-case position set.

## Sources

- Direct parent: our accepted entry `98b5b7e9-6874-4546-a830-b8b319896c6c`. 784 Lean modules are byte-identical to its modules, the check image and its data are its, and the commitment value and every proof byte are equal to its for every oracle, message, position set and key.
- Through that entry, its own declared lineage: our entries `5db00cf9`, `e678839b`, `f3b6640e`, `b30ad754`, `7bbd8aa3`, `73489922`, `1d5b419f`, `5e72d14a`, `66b0df6e`, `ebdf2cb2`, `acd37090` and `15f4f81f`, and the entries `0259c643` and `fbb73eb4` of other solvers.
- Design precedent: our 96-32 entry `308c8198-9c09-488c-aede-0dbeb364e279`, which introduced a fused commit with an opener that rebuilds the unstored nodes and a certificate that transfers by equality of the root and the proof. No module of it is copied.

The 83 modules whose names begin with `W64` are new.
