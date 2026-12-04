import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 43 of the old record body). -/
def nonceWord : List Nat := [1446, 1769, 2238, 2651]

/-- Nonce advance `addi x21,16` (word 62 of the old record body). -/
def nonceAdvanceWord : List Nat := [1453, 1783, 2249, 2664]

/-- Leaf group `srli; mul; add; slli` (word 63 of the old record body). -/
def leafGroupWord : List Nat := [1454, 1784, 2250, 2665]

/-- Leaf mate heads (words 67+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1458, 1470, 1482], [1788, 1813, 1838], [2254, 2274, 2294], [2669, 2691, 2713]]

/-- Leaf mate tails (words 102+36j of the old record body). -/
def leafTailWords : List (List Nat) := [[1469, 1481, 1493], [1812, 1837, 1862], [2273, 2293, 2313], [2690, 2712, 2734]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 175 of the old record body). -/
def leafEntryWord : List Nat := [1494, 1863, 2314, 2735]

/-- Quad group (word 177 of the old record body). -/
def quadGroupWord : List Nat := [1496, 1865, 2316, 2737]

/-- Quad mate heads (words 181+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1500, 1512, 1524], [1869, 1894, 1919], [2320, 2340, 2360], [2741, 2763, 2785]]

/-- Quad mate tails (words 216+36j of the old record body). -/
def quadTailWords : List (List Nat) := [[1511, 1523, 1535], [1893, 1918, 1943], [2339, 2359, 2379], [2762, 2784, 2806]]

/-- Quad exit `srli x6,7` (word 289 of the old record body). -/
def quadExitWord : List Nat := [1536, 1944, 2380, 2807]

/-- Quad2 group (word 290 of the old record body). -/
def quad2GroupWord : List Nat := [1537, 1945, 2381, 2808]

/-- Quad2 mate heads (words 294+36j of the old record body). -/
def quad2HeadWords : List (List Nat) := [[1541, 1553, 1565], [1949, 1974, 1999], [2385, 2405, 2425], [2812, 2834, 2856]]

/-- Quad2 mate tails (words 329+36j of the old record body). -/
def quad2TailWords : List (List Nat) := [[1552, 1564, 1576], [1973, 1998, 2023], [2404, 2424, 2444], [2833, 2855, 2877]]

/-- Quad2 exit `srli x6,7` (word 402 of the old record body). -/
def quad2ExitWord : List Nat := [1577, 2024, 2445, 2878]


end TwoPermutationPrototype.QuadOpening
