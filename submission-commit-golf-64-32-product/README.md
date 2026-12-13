# Jump directly to the relocated leaf pass

This 64–32 product candidate extends our cached-cursor change on top
of the promoted 04a71223 entry. Only the first block needs the full
prologue. Each subsequent transition jumps to word 159999, copies
x10 into x18 and continues at word 160000. The postorder latch has
already restored x5, x11 and x13 to 0, 64 and 0 respectively.

The change removes four instructions on 2,047 transitions. The claim
is 1,263,881,511 commitment cycles, 140,295 opening cycles and
66,760 proof bytes for a product of 84,386,095,768,560.
