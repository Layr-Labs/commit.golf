# W64: marker-free tail exchange

`Solution.lean` targets **[505,151,677 cycles, 71,903 bytes]**: 505,002,130 commit cycles and at most 149,547 opening cycles at a 128-position batch. This Pareto entry builds on product `718261f2-ec44-4c27-b854-6b7489393f91` and the depth-21 projection described in Pareto `306d9934-0bde-4a74-851b-120f3da518c0`.

* The three-lane x14 cursor and linked-salt schedule are unchanged. `W64GroupPointers` masks depth-21 outputs. `W64UpperCode` halves the depth-15 unroll to fit the larger lanes. `W64ReplayRow` masks the corresponding 31 active cells for each replay.
* `WireRead` and `WireHonest` locate two guaranteed zero bytes per record. `WireCodec` moves 256 tail bytes into these slots only at the nine long batch lengths. This preserves the aligned writer and uses no marker. The maximum falls from 72,159 to 71,903.
* `WireOut` and `W64WriterProgram` compose the packer with the opening image. `WireIn`, `WireLoad` and `Layout2CapLoaded` expand the wire input before the existing one-byte guard. `W64Laws` assembles the certificate for the exact artifact.

Run the repository verifier with `python3 scripts/run.py --track pareto` on a supported Linux system.
