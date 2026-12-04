import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 43 of the old record body). -/
def nonceWord : List Nat := [1447, 2570, 2173, 1754]

/-- Leaf group `srli; mul; add; slli` (word 63 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1454, 2584, 2184, 1767]

/-- Leaf mate heads (words 67+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1458, 1469, 1480], [2588, 2612, 2636], [2188, 2207, 2226], [1771, 1792, 1813]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 175 of the old record body). -/
def leafEntryWord : List Nat := [1491, 2660, 2245, 1834]

/-- Quad group (word 177 of the old record body). -/
def quadGroupWord : List Nat := [1493, 2662, 2247, 1836]

/-- Quad mate heads (words 181+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1497, 1508, 1519], [2666, 2690, 2714], [2251, 2270, 2289], [1840, 1861, 1882]]

/-- Quad exit `srli x6,7` (word 289 of the old record body). -/
def quadExitWord : List Nat := [1530, 2738, 2308, 1903]

/-- Quad2 group (word 290 of the old record body). -/
def quad2GroupWord : List Nat := [1531, 2739, 2309, 1904]

/-- Quad2 mate heads (words 294+36j of the old record body). -/
def quad2HeadWords : List (List Nat) := [[1535, 1546, 1557], [2743, 2767, 2791], [2313, 2332, 2351], [1908, 1929, 1950]]

/-- Quad2 exit `srli x6,7` (word 402 of the old record body). -/
def quad2ExitWord : List Nat := [1568, 2815, 2370, 1971]


end TwoPermutationPrototype.QuadOpening
