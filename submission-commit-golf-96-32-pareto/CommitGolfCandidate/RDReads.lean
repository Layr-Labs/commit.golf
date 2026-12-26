import CommitGolfCandidate.RDCache
import CommitGolfCandidate.S4RawProof
set_option Elab.async false
namespace CommitGolfCandidate.RungD
open CommitGolf
structure Reads (o : Oracle) (m : Message) (r : Tape) (after : Late.Trapdoor) (ps : Positions) : Prop where
  salts : ∀ i : Index,Late.slice after (Late.sharedSaltAddr i) 24=R4.pairSalts r i
  sibling : ∀ i ∈ ps, ∀ h n,h<24 → Late.slice after (S4.Open.siblingAddress i h n) 32=S4.sibling (tree o m r) i.val h n
  cap : ∀ h j,h=15 ∨ h=16 → j<Late.levelCount h → Late.slice after (Late.nodeAddress h j) 32=Late.node (tree o m r) h j
/-- What the S10 batch writer needs: leaf siblings come straight from the commit's row cache. -/
structure BatchReads (o : Oracle) (m : Message) (r : Tape) (after : Late.Trapdoor) (ps : Positions) : Prop where
  salts : ∀ i : Index,Late.slice after (Late.sharedSaltAddr i) 24=R4.pairSalts r i
  leaves : ∀ j,j<LENGTH+2 → Late.slice after (cache j) 32=Late.node (tree o m r) 0 j
  sibling : ∀ i ∈ ps, ∀ h n,0<h → h<24 → Late.slice after (S4.Open.siblingAddress i h n) 32=S4.sibling (tree o m r) i.val h n
  cap : ∀ h j,h=15 ∨ h=16 → j<Late.levelCount h → Late.slice after (Late.nodeAddress h j) 32=Late.node (tree o m r) h j
end CommitGolfCandidate.RungD
