import CommitGolfCandidate.LateHidingTree
import CommitGolfCandidate.LateHidingSalts

namespace CommitGolfCandidate.S16
open CommitGolf OracleComp OracleSpec
open Late (Digest SaltTape Levels)

abbrev top : Nat := 21
abbrev cap : Nat := 12
abbrev Words := LateHiding.PairIndex → Late.PairCoins
def radix (h : Nat) : Nat := if h<6 then 3 else 2
def width : Nat → Nat
  | 0 => LENGTH
  | h+1 => (width h + radix h - 1) / radix h

def span : Nat → Nat
  | 0 => 1
  | h+1 => span h * radix h

def atLevel (i h : Nat) := i / span h

/-- Children occupy low, middle, high lanes respectively. Missing lanes read zero. -/
def parentRow (h : Nat) (xs : List Digest) (p : Nat) : Late.Block :=
  let k := radix h * p
  let third : Digest := if h<6 then xs[k+2]?.getD 0 else 0
  third ++ (xs[k+1]?.getD 0) ++ (xs[k]?.getD 0)

def parents (H : Compression) (h : Nat) (xs : List Digest) :=
  (List.range (width (h+1))).map fun p => H (parentRow h xs p)

def levels (H : Compression) : Nat → List Digest → Levels
  | 0, xs => [xs]
  | d+1, xs => xs :: levels H d (parents H (20-d) xs)

def tree (H : Compression) (m : Message) (s : SaltTape) : Levels :=
  levels H top (LateHiding.leafLayer H m s)

def parentsM {M : Type → Type} [Monad M] (hash : Late.Block → M Digest) (h : Nat) (xs : List Digest) :=
  (List.range (width (h+1))).mapM fun p => hash (parentRow h xs p)

def levelsM {M : Type → Type} [Monad M] (hash : Late.Block → M Digest) : Nat → List Digest → M Levels
  | 0, xs => pure [xs]
  | d+1, xs => do
    let upper ← parentsM hash (20-d) xs
    return xs :: (← levelsM hash d upper)

def treeM {M : Type → Type} [Monad M] (hash : Late.Block → M Digest) (m : Message) (s : SaltTape) : M Levels := do
  let leaves ← (List.finRange LENGTH).mapM fun i => Late.leafM hash (i.val.testBit 0) (s i) (m i)
  levelsM hash top leaves

def parentCost : Nat → Nat
  | 0 => 0
  | d+1 => width (20-d+1) + parentCost d

theorem geometry : width top=1 ∧ width cap=360 ∧ width (cap+1)=180 ∧
    parentCost top=8400126 := by decide

def peer (t : Levels) (i : Index) (h n : Nat) : Digest :=
  let j := atLevel i.val h
  let a := radix h
  Late.node t h (a*(j/a)+(j%a+n+1)%a)

def record (t : Levels) (s : SaltTape) (i : Index) (batch : Bool) : Proof :=
  Late.bytes (n:=24) (s i) ++ (List.range (if batch then cap else top)).flatMap fun h =>
    (List.range (radix h-1)).flatMap fun n => Late.bytes (n:=32) (peer t i h n)

def slot (t : Levels) (xs : List Index) (p : Nat) : Digest :=
  let left := xs.any fun i => atLevel i.val cap == 2*p
  let right := xs.any fun i => atLevel i.val cap == 2*p+1
  if left || right then Late.node t cap (2*p + (if left && !right then 1 else 0))
  else Late.node t (cap+1) p

def opening (t : Levels) (s : SaltTape) (ps : Positions) : Proof :=
  let xs := ps.sort (· ≤ ·)
  if ps.card=BATCH then xs.flatMap (fun i => record t s i true) ++
    (List.range 180).flatMap (fun p => Late.bytes (n:=32) (slot t xs p))
  else xs.flatMap (fun i => record t s i false)

def treeOfWords (o : Oracle) (m : Message) (w : Words) : Levels :=
  tree o.compression m (LateHiding.unpackTape w)

def honestView (o : Oracle) (m : Message) (w : Words) (ps : Positions) : Commitment × Proof :=
  let t := treeOfWords o m w
  (Late.node t top 0, opening t (LateHiding.unpackTape w) ps)

def scheme (check : Late.Checker) : Scheme where
  Trapdoor := Levels × SaltTape
  commit m := do
    let s ← Late.sampleSalts
    let t ← treeM Late.hash m s
    return (Late.node t top 0,t,s)
  opening td ps := pure (opening td.1 td.2 ps)
  check := check

def transcript (machine : Scheme) (m : Message) (ps : Positions) : OracleComp World (Commitment × Proof) := do
  let (root,td) ← machine.commit m
  return (root,← machine.opening td ps)

def TranscriptLaw (machine : Scheme) : Prop :=
  ∀ o m ps, fixedOracleRun o (transcript machine m ps) =ᵈ
    (($ᵗ Words) >>= fun w => (pure (honestView o m w ps) : ProbComp (Commitment × Proof)))

end CommitGolfCandidate.S16
