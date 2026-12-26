import CommitGolfCandidate.RDCache
import CommitGolfCandidate.S4RawProof
set_option Elab.async false
namespace CommitGolfCandidate.RungD
open CommitGolf
/-- The wire has exactly radix-1 sibling slots: no path node is read. -/
structure Reads (o : Oracle) (m : Message) (r : Tape) (after : Late.Trapdoor) (ps : Positions) : Prop where
  salts : ∀ i : Index,Late.slice after (Late.sharedSaltAddr i) 24=R4.pairSalts r i
  sibling : ∀ i ∈ ps, ∀ h n,h<24 → n<S4.radix h-1 → Late.slice after (S4.Open.siblingAddress i h n) 32=S4.sibling (tree o m r) i.val h n
  cap : ∀ h j,h=15 ∨ h=16 → j<Late.levelCount h → Late.slice after (Late.nodeAddress h j) 32=Late.node (tree o m r) h j
/-- What the S10 batch writer needs: leaf siblings come straight from the commit's row cache. -/
structure BatchReads (o : Oracle) (m : Message) (r : Tape) (after : Late.Trapdoor) (ps : Positions) : Prop where
  salts : ∀ i : Index,Late.slice after (Late.sharedSaltAddr i) 24=R4.pairSalts r i
  leaves : ∀ j,j<LENGTH+2 → Late.slice after (cache j) 32=Late.node (tree o m r) 0 j
  sibling : ∀ i ∈ ps, ∀ h n,0<h → h<24 → n<S4.radix h-1 → Late.slice after (S4.Open.siblingAddress i h n) 32=S4.sibling (tree o m r) i.val h n
  cap : ∀ h j,h=15 ∨ h=16 → j<Late.levelCount h → Late.slice after (Late.nodeAddress h j) 32=Late.node (tree o m r) h j
/-- All 16 cached triples feed level one. Higher levels omit the three
    nodes on our own path. The ragged group retains its short full rebuild. -/
def perOpen (i : Index) := if i.val ≥ 16777200 then 12 else 27
def openCalls (ps : Positions) := ps.sum perOpen

theorem openCalls_le (ps : Positions) : openCalls ps ≤ OPEN_BUDGET ps.card := by
  calc
    _ ≤ ps.sum (fun _ => 100) := by
      apply Finset.sum_le_sum; intro i _; unfold perOpen; split <;> decide
    _ = _ := by change _ = 100 * ps.card; simp [Nat.mul_comm]
end CommitGolfCandidate.RungD
