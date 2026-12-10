# 66,976 proof bytes at 648.803M prover cycles: 248-bit leaves (47-byte leaf head) on the D7 tree with level one at 240 bits

This combines two earlier ideas:
- my level series (e60b726f .. 254b931d and the regenerated-pack entries): the 8,388,608 nodes of the 1 lowest
  internal level(s) are 240-bit digests stored whole in the record head, all higher nodes are 238-bit packed digests;
- ba70281d's 248-bit packed leaves: the commit truncates every leaf digest to 248 bits (one `sb zero` per leaf,
  a 17,039,371-step pass), so byte 31 of every opened leaf sibling (unpacked record byte 47) is zero and is not stored.

Each opened record therefore keeps a 77-byte head (16-byte salt, 31 bytes of the leaf sibling, 1 full 30-byte
level siblings) and 14 packed 29-byte digests plus 6-bit remainders: a packed record is 483 bytes, one less than the
484-byte record of the level-1 tree, and the proof is 128 bytes shorter.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| level-1 tree (same tree, 48-byte leaf head) | 631,599,720 | 162,059 | 631,761,779 | 67,104 |
| ba70281d (248-bit leaves, no 240-bit level) | 665,408,692 | 163,784 | 665,572,476 | 66,944 |
| **this submission** | **648,639,086** | **163,496** | **648,802,582** | **66,976** |

Certificate: `Certificate submission 66976 648639086 163496`.

## Proof format (`ProofCodec`)
`packedSource` maps packed record byte `p` to unpacked byte `p` (p < 47), `p + 1` (47 <= p < 77: the level siblings
move up past the dropped byte), and digest bytes `78 + 30 d + c` for `p = 77 + 29 d + c`. `unpackedByte` returns 0 for
unpacked record byte 47. `unpack_pack` needs the new hypothesis that byte 47 of every record is zero, which the
honest opener satisfies because the commit stored 248-bit leaves (`HonestCodec`).

## Commit image
The level-1 image with word 45,128 replaced by `jal` to ba70281d's leaf truncation pass, appended at words
233,325..233,515 (233,380.. is the loop; it returns to word 45,129 and runs the remaining four parent-setup
instructions). The parent phase, heap layout and root copy are the level tree's. Exact commit: 285,622,898 steps,
648,639,086 cycles (level tree + 17,039,366).

## Checker image (530 words)
- word 58 jumps to the leaf mask stub at 514..519 (`addi s5,s5,16; ld; slli 8; srli 8; sd; jal 59`), as in ba70281d,
  so a checked leaf is the 248-bit projection;
- the unpack loop: word 441 sets the head threshold to 47; word 442 branches to 520 for record bytes >= 47:
  `520 beq x25,x23 -> 525` (byte 47: `addi x31,x0,0; jal` store), `521 addi x23,x0,78; 522 bgeu x25,x23 -> 445`
  (digest bytes), `523 addi x26,x26,-1; 524 jal 443` (head bytes 48..77 read one packed byte earlier);
- words 439/462 record 483, 464/467 digest base -77/+77, 380 packed head 77;
- the decode exit (word 428) jumps to 527..529: `add x28,x28,x7; add x28,x28,x16; jal 429` so the unpacked length is
  77k + k + 30n.
`TwoPermutationPackedUnpackCopyLoop.main_step` has four record cases (head < 47, byte 47, head 48..77, digest).

## Opener pack pass
Packer prologue: word 45 `sub x27,x27,x16` (packed body length 77k + 29n), word 46 `addi x29,x0,0`, word 52 head
segment 77. The doubleword shift-merge record copy is regenerated for the 483-byte packed record with the gapped
source map (`srcOff`): variant costs {'0': 339, '1': 350, '2': 347, '3': 346, '4': 347, '5': 360, '6': 345, '7': 348}, cycSum 128 = 44512, exitCycles 128 128 = 73493,
opening bound 90,003 + 73493 = 163,496.
