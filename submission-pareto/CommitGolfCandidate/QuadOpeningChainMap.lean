import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 43 of the old record body). -/
def nonceWord : List Nat := [1447, 2567, 2171, 1753]

/-- Leaf group `srli; mul; add; slli` (word 63 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1454, 2581, 2182, 1766]

/-- Leaf mate heads (words 67+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1458, 1469, 1480], [2585, 2609, 2633], [2186, 2205, 2224], [1770, 1791, 1812]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 175 of the old record body). -/
def leafEntryWord : List Nat := [1491, 2657, 2243, 1833]

/-- Quad group (word 177 of the old record body). -/
def quadGroupWord : List Nat := [1493, 2659, 2245, 1835]

/-- Quad mate heads (words 181+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1497, 1508, 1519], [2663, 2687, 2711], [2249, 2268, 2287], [1839, 1860, 1881]]

/-- Quad exit `srli x6,7` (word 289 of the old record body). -/
def quadExitWord : List Nat := [1530, 2735, 2306, 1902]

/-- Quad2 group (word 290 of the old record body). -/
def quad2GroupWord : List Nat := [1531, 2736, 2307, 1903]

/-- Quad2 mate heads (words 294+36j of the old record body). -/
def quad2HeadWords : List (List Nat) := [[1535, 1546, 1557], [2740, 2764, 2788], [2311, 2330, 2349], [1907, 1928, 1949]]

/-- Quad2 exit `srli x6,7` (word 402 of the old record body). -/
def quad2ExitWord : List Nat := [1568, 2812, 2368, 1970]


end TwoPermutationPrototype.QuadOpening
