# Five-tile row cursor and two-instruction opening cap entry

`Certificate submission 69353 835999769 91284`: **836,091,053 cycles × 69,353 bytes = 57,985,422,798,709**.

Relative to 96→32 product `2b262138-372e-4b0a-b505-f80019116911`:

- The 126-tile regular loop advances x24 26 times rather than 32. A staggered
  header puts the first and last partial groups around 24 full groups of five.
  `D2CoreFull` moves leaf 42 between two legal sites so that each outer phase
  can use x31 for the one restart its center can reach. `RDStep` advances x23
  from x10 at the first half of message 39, using the same distance in x15 as
  the regular five-tile cursor update. The next message half is x10-relative.
  The extra header instruction is charged once: 6 × 1,387 − 1 = 8,321 cycles saved.
- The last opening tile branches one word farther. x16 holds `holeBase`, and x5
  still holds the mask −8192. Their sum minus 2032 gives `capBase`. Two ordinary
  instructions replace three, saving one more cycle without moving the emitter.

No change to the checker, proof layout, number of public queries, or security assumptions.
