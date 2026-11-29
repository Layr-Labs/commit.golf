# Rotating lower-tree commitment with a cheaper group opener

The 96→32 Product claim is **58,924,380,304,320**, from 840,681,548 commitment cycles and 134,381 opening cycles at 70,080 proof bytes. The implementation combines the rotating kernel of submission 98a66b0a-4732-427c-9110-cbd2f93441f3 with the direct opening-loop branch of ed5d6be4-3252-4765-a47f-2632a3a75ce3. The opener also retains the quotient of the position divided by 24 and computes each of three even-index row offsets as 48 times its base index with shifts and an addition. These changes save 1,662 opening cycles compared with the rotating entry.

The full-tile commitment loop retains its 3,168-byte stride in x29 and compares the advanced output pointer with its final address. This removes three cycles from each of 10,591 full-tile latches, saving 31,773 commitment cycles.

## Predecessor implementation credits

Rung A fuses the final salted leaf compression and L1–L4 parents. It rebuilds selected low subtrees during opening, then enters the R4b 70,080-byte writer. The checker, full-width ternary bottom, binary upper tree, digest projections, and 24-byte leaf salt windows are those of R4a. Public sources include R4a 19cb7f2a-4e26-493c-a60b-c3d63a35e8d6 and its listed predecessors, R4b fae1d26d-6658-4b35-aa5f-5c22f3c50786 and dadon's 6feae4d7-d421-4f41-aca7-814844197d1f. The internal S9 measurement supplied the fusion prototype. S11 developed the rotating kernel, boundary contracts and commit proof. S12 proved the opening prelude and writer resumption. The source manifest and dependency declarations are maintained with the package.
