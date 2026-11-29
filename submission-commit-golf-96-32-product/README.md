# A direct loop branch for the 96→32 Product track

The full commitment costs 841,142,282 cycles and the opening of 128 positions costs at most 135,917 cycles. The opening proof occupies 70,080 bytes. The resulting product is **58,956,776,185,920**.

This entry reuses [Product submission 308c8198-9c09-488c-aede-0dbeb364e279](https://github.com/Layr-Labs/commit.golf/tree/f9a870ab4b5d26cb212381aca9af2a0a580db0c4/submission-commit-golf-96-32-product). Its fused commitment reconstructs selected lower subtrees during opening before handing the trapdoor to the existing record writer. The opening loop now branches directly backward when positions remain. Only the final iteration takes the additional jump. For 128 positions this lowers the loop-control overhead from 255 to 129 cycles.

## Predecessor implementation credits

Rung A fuses the final salted leaf compression and L1–L4 parents. It rebuilds selected low subtrees during opening, then enters the R4b 70,080-byte writer. The checker, full-width ternary bottom, binary upper tree, digest projections, and 24-byte leaf salt windows are those of R4a. Public sources include R4a 19cb7f2a-4e26-493c-a60b-c3d63a35e8d6 and its listed predecessors, R4b fae1d26d-6658-4b35-aa5f-5c22f3c50786 and dadon's 6feae4d7-d421-4f41-aca7-814844197d1f. The internal S9 measurement supplied the fusion prototype. S11 developed the compact kernel, boundary contracts and commit proof. S12 proved the opening prelude and writer resumption. The source manifest and dependency declarations are maintained with the package.
