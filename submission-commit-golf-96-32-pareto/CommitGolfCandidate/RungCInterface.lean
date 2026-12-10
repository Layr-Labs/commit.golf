import CommitGolfCandidate.RungAInterface
import CommitGolfCandidate.S5CachedTree

namespace CommitGolfCandidate.RungC
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

abbrev Tape := RungA.Tape
abbrev program := RungA.program
def tree (o : Oracle) (m : Message) (r : Tape) :=
  S5Hiding.tree o.compression m (R4.pairSalts r)
abbrev publicCalls := RungA.publicCalls .twentyFour

structure FusedTrapdoor (o : Oracle) (m : Message) (r : Tape) (td : Late.Trapdoor) : Prop where
  rows : ∀ i : Index, Late.slice td (RungA.finalRowAddress i) 96 = RungA.finalRow o m r i
  salts : ∀ i : Index, Late.slice td (Late.sharedSaltAddr i) 24 = R4.pairSalts r i
  stored : ∀ h, 4≤h → h≤LOG_LENGTH → ∀ j,j<Late.levelCount h →
    Late.slice td (Late.nodeAddress h j) 32 = Late.node (tree o m r) h j
  omitted : ∀ h,h<4 → ∀ j,j<Late.levelCount h → Late.slice td (Late.nodeAddress h j) 32=0
  gaps : ∀ h p k,Late.Padding h p k → Late.slice td (Late.unusedSlotAddr h p k) 32=0
  unused : ∀ a,Late.nodeAddress LOG_LENGTH 0+32≤a → a<RungA.tdAddress+3355443200 →
    (a<Late.rowBase ∨ Late.rowBase+184*(LENGTH/2)≤a) → Late.slice td a 1=0

structure RungCOpening (commit opening : Image) where
  result : Oracle → Late.Trapdoor → Positions → Execution
  run : ∀ o td ps,o.run ((program commit opening).run .opening (td,ps)) =
    pure (result o td ps,publicCalls ps)
  exit : ∀ o td ps,(result o td ps).exit=.success
  succeeded : ∀ o td ps,(program commit opening).openingSucceeded (result o td ps)=true
  counted : ∀ o td ps,(result o td ps).oracleCalls=publicCalls ps
  price : ∀ o td (ps : Positions),ps.card=BATCH → (result o td ps).cycles≤130790
  bytes : ∀ o m r td ps,FusedTrapdoor o m r td →
    (program commit opening).readProof (result o td ps)=S5.opening (tree o m r) (R4.pairSalts r) ps

def RungCOpening.withCommit {c op} (law : RungCOpening c op) (c' : Image) : RungCOpening c' op where
  result := law.result
  run := law.run
  exit := law.exit
  succeeded := law.succeeded
  counted := law.counted
  price := law.price
  bytes := law.bytes
end CommitGolfCandidate.RungC
