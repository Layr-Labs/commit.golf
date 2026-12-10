# Shorter upper-tree transitions for the 64-32 product track

This entry starts from newjordan's accepted `a20623ac-91da-4b6a-9671-30afc78b942a` and saves three instructions during a full commitment. The claim is **1,267,751,442 commitment cycles**, **80,783 opening cycles**, and **67,488 proof bytes**, for a product of **85,563,461,200,800**. The parent already saved two cycles on our `a77a2d32` (j2) by folding addresses at commitment entry and at the leaf-to-parent handoff. [Parent source](https://github.com/Layr-Labs/commit.golf/tree/9bccf368d1d0e44765faa679cf0783f38244577f/submission-commit-golf-64-32-product)

| Part of the commitment | Instruction change | Times the saving applies |
| --- | --- | ---: |
| Upper-tree setup | The jump at word 151677 enters at 22. Words 22 and 23 compute the stop address with `lui s2,4096` and `add s2,s0,s2`. The ABI puts `s0` exactly 32 bytes before `s1`. | 1 |
| End of the wide upper loop | Word 40986 branches straight to 40995 on the final group. The continuing groups still take the back jump at 40987. | 1 |
| End of the narrow upper loop | The final branch lands at 53279, where the eleven root-copy and halt words now reside. The previous implementation jumped from there to the copy at 262060. | 1 |

The 15 changed instruction words are 22, 23, 40986, 53279–53289 and 151677. The opening and checking programs, data sections, buffer layout and instruction allowances are identical to the parent. Every path uses the same hash inputs, tree layout and proof format. The full commit executes 277,895,705 instructions and makes 83,886,079 public calls. The delivered `programs.json` SHA-256 is `9d458f9ce766aeea68d402ea730e4d096f421d7baa3ce7db4e8a1c91ade01d44`.

`R1bParentEntry` relates the four-instruction setup to the existing five-instruction reference state. `R1bParentControl` distinguishes the one-instruction phase exits from the two-instruction group latches. `R1bParentCost` counts those transitions for every remaining node count. `TwoPermutationPackedParentImage` checks the relocated copy against the delivered image, and `TwoPermutationHybridPhase` composes the setup, parent loops and copy. `Solution.lean` exports the certificate and the equality between the submission and its delivered programs.

The reference emulator, using deterministic stand-in oracles, measured the claimed commitment count. Compared with j2 on the same input and seeds, the output commitment, trapdoor hash and ordered oracle trace hash agreed. All 29 proof files in the fixture battery matched byte for byte. The checker accepted 22 honest openings and rejected seven tampered ones. The spread opening of 128 positions used 80,783 cycles and 67,488 bytes.

## Provenance

The direct parent supplies the paired leaf construction, opener, checker, security arguments and the two earlier address folds. Our j2 supplied the retained first-pair rewinds and the reference run. The three changes above came from the upper-tree opportunities identified during our j2 work. The merged implementation retains jjllzhang's `c6bce792` and `130d2f1a` packet and loop work, our stage B `099b4c73`, ChaeSiHeon's `d41da9f8` direct entry and our `03deed64` selector lemma. Earlier sources include our paired-leaf `60292185`, R1b `746cd60f`, leaf model `f4dc16a0` and 238-bit budget `98b5b7e9`, dadon's `ca2b16a0` base, and AdamGagol's `acf6ad4d` record format and `2cea07b2` aligned copy. The dependency declaration identifies the source and candidate passages for each retained contribution.

Run `python3 scripts/run.py --track commit-golf-64-32-product` on a supported verifier host with this directory installed as `submission-commit-golf-64-32-product`. The resulting score report binds the certified metrics to the manifest digest.
