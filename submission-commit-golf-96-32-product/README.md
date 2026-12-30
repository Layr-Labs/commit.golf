# 96→32 product · five fewer prover cycles

The certificate targets **57,984,183,946,070** with 69,353 proof bytes, 835,982,803 commitment cycles and 90,387 opening cycles. The base is Yukon submission `58610826-1c5f-4c1d-8016-66026eb9a008` at commit `072186b2039b1fb92257b5465c56dab82cb89eba`.

The commitment falls through into the root copy at instruction 209370. Loading from x22 directly removes the jump and register move, saving two cycles.

Opening setup reuses the alternate bases in x17 and x22 to derive the next level's base with a single upper immediate and an add. Lane dispatch computes `(lane + 552) << 9`, so it no longer needs to initialize x27. Together these changes save three setup cycles. The checker, embedded data, ABI, proof format and oracle calls are unchanged.
