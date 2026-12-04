import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 43 of the old record body). -/
def nonceWord : List Nat := [1446, 1750, 2200, 2594]

/-- Leaf group `srli; mul; add; slli` (word 63 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1453, 1764, 2211, 2607]

/-- Leaf mate heads (words 67+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1457, 1468, 1479], [1768, 1792, 1816], [2215, 2234, 2253], [2611, 2632, 2653]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 175 of the old record body). -/
def leafEntryWord : List Nat := [1490, 1840, 2272, 2674]

/-- Quad group (word 177 of the old record body). -/
def quadGroupWord : List Nat := [1492, 1842, 2274, 2676]

/-- Quad mate heads (words 181+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1496, 1507, 1518], [1846, 1870, 1894], [2278, 2297, 2316], [2680, 2701, 2722]]

/-- Quad exit `srli x6,7` (word 289 of the old record body). -/
def quadExitWord : List Nat := [1529, 1918, 2335, 2743]

/-- Quad2 group (word 290 of the old record body). -/
def quad2GroupWord : List Nat := [1530, 1919, 2336, 2744]

/-- Quad2 mate heads (words 294+36j of the old record body). -/
def quad2HeadWords : List (List Nat) := [[1534, 1545, 1556], [1923, 1947, 1971], [2340, 2359, 2378], [2748, 2769, 2790]]

/-- Quad2 exit `srli x6,7` (word 402 of the old record body). -/
def quad2ExitWord : List Nat := [1567, 1995, 2397, 2811]


end TwoPermutationPrototype.QuadOpening
