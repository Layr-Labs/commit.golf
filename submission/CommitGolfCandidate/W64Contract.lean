import CommitGolfCandidate.W64GroupRoot
import CommitGolf.Artifact
import CommitGolfCandidate.Layout2Closing

namespace CommitGolfCandidate.W64

open CommitGolf CommitGolf.Riscv OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.GroupedOpening

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode

abbrev actual := CommitGolf.Artifact.submission
abbrev TD := BitVec (8 * actual.sizes.trapdoor)
noncomputable abbrev root (o : Oracle) (m : Message) (k : BitVec 192) :=
  QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) 1

structure Retained (o : Oracle) (m : Message) (k : BitVec 192) (td : TD) : Prop where
  cached : ∀ g, 65536≤g → g<131072 → ∀ i, i<11 →
    td.extractLsb' (256*(g+Slots.indexSlot g i)) 256 =
      QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (Slots.indexAt g (Slots.localNode i))
  nodes : ∀ n, 0 < n → n < 131072 →
    Opening.trapdoorHeap (s := actual) td n =
      QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n
  replies : ∀ g, g < 4194304 → Grouped.trapdoorGroupReply td g =
    o.permutation (quartetEncode (Quartet.quartetPayload
      (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)) g))
  key : ∀ j : Fin 3, Grouped.savedKey td j = k.extractLsb' (64 * j.val) 64

local instance {α : Type} : MeasurableSpace α := ⊤

structure CommitLaw (stash : Oracle → Message → BitVec 192 → TD) : Prop where
  retained : ∀ o m k, Retained o m k (stash o m k)
  distribution : ∀ o m, fixedOracleRun o (actual.scheme.commit m) =ᵈ
    (do let k ← $ᵗ BitVec 192
        pure (root o m k, stash o m k))
  runs : ∀ m z, z ∈ support (actual.run .commit m) →
    z.exit = .success ∧ z.cycles = 502897632 ∧ z.oracleCalls = 43470847

structure OpeningLaw (proofOf : Oracle → TD → Positions → Proof) : Prop where
  fixed : ∀ o td p, fixedOracleRun o (actual.scheme.opening td p) = pure (proofOf o td p)
  honest : ∀ o m k td p, Retained o m k td →
    proofOf o td p = Layout2V2.obEnc p (Quartet.honestView Quartet.builder
      o.compression (BiPermutation.equiv Block o.permutation) m p
      (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2
  runs : ∀ td p z, z ∈ support (actual.run .opening (td,p)) →
    z.exit = .success ∧ actual.openingSucceeded z = true ∧
    (p.card = BATCH → z.cycles ≤ 109816 ∧ (actual.readProof z).length ≤ 72159) ∧
    z.oracleCalls ≤ 97 * p.card

end CommitGolfCandidate.W64
