import CommitGolfCandidate.PairedSaltDraws
import CommitGolfCandidate.C3PLeafModel
import CommitGolf.Statements

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling

local instance {α : Type} : MeasurableSpace α := ⊤
set_option Elab.async false
set_option autoImplicit false

/-- The node numbering and the wire builder are the donor's own definitions. -/
structure Reference where
  heap : Compression → DigestTape → Nat → BitVec 256
  wire : TranscriptBuilder
  root : ∀ H ps salts leaves, (wire H ps salts leaves).1 = heap H leaves 1

def heap (r : Reference) (o : Oracle) (m : Message) (s : CompleteSaltTape) :=
  r.heap o.compression (c3pFullLeafDigests o.compression (BiPermutation.equiv Block o.permutation) m s)

def view (r : Reference) (o : Oracle) (m : Message) (ps : Positions) (s : CompleteSaltTape) :=
  c3pHonestView r.wire o.compression (BiPermutation.equiv Block o.permutation) m ps s

def reply (o : Oracle) (m : Message) (s : CompleteSaltTape) (i : Index) : Block :=
  o.permutation (c3pPermInput o.compression i (saltWords (s i)) (messageWords m i))

abbrev replyOffset : Nat := 536871080
abbrev tdBytes : Nat := 3892318208

/-- Logical slices relative to the beginning of the serialized trapdoor, little endian. -/
def slice {w : Nat} (td : BitVec w) (off n : Nat) : BitVec (8*n) :=
  td.extractLsb' (8*off) (8*n)

structure Stored {w : Nat} (r : Reference) (o : Oracle) (m : Message)
    (salts : CompleteSaltTape) (td : BitVec w) : Prop where
  nodes : ∀ n, 0 < n → n < 2^19 → slice td (32*n) 32 = heap r o m salts n
  replies : ∀ i : Index, slice td (replyOffset + 200*i.val) 200 = reply o m salts i
  reserved : ∀ a, a < tdBytes →
    (a < 32 ∨ (32*(2^19+17) ≤ a ∧ a < replyOffset) ∨
      replyOffset+200*LENGTH ≤ a) → slice td a 1 = 0

/-- All groups contain 64 leaves, including the one containing the final position. -/
theorem last_group : (LENGTH-1)/64*64+64 = LENGTH := by decide

def selected (ps : Positions) (h j : Nat) : Prop :=
  1 ≤ h ∧ h ≤ 5 ∧ ∃ i ∈ ps, j / 2^(6-h) = i.val/64

def publicCalls (ps : Positions) := 63*ps.card

theorem callBudget (ps : Positions) : publicCalls ps ≤ OPEN_BUDGET ps.card :=
  Nat.mul_le_mul_right _ (by decide : 63 ≤ 100)

/-- The two replacement images inherit all six buffer addresses, both capacities,
all three fuel limits and the complete checker, including its data section. -/
def program (donor : Submission) (commit opening : Image) : Submission :=
  {donor with image := fun | .commit => commit | .opening => opening | .check => donor.image .check}

theorem sameCheck (donor : Submission) (c p : Image) (input : CheckInput) :
    (program donor c p).run .check input = donor.run .check input := rfl

theorem sameBinding (donor : Submission) (c p : Image) :
    (program donor c p).scheme.Binding ↔ donor.scheme.Binding := Iff.rfl

def commitOutput (s : Submission) (e : Execution) : Commitment × s.scheme.Trapdoor := s.readCommit e

structure CommitLaw (r : Reference) (s : Submission) (price calls : Nat) where
  finish : Oracle → Message → CompleteSaltTape → Execution
  dist : ∀ o m, fixedOracleRun o (s.scheme.commit m) =ᵈ
    (sampleCompleteSaltTape >>= fun salts => pure (commitOutput s (finish o m salts)))
  resources : ∀ (o : Oracle) (m : Message) (p : Execution × Nat), p ∈ support (o.run (s.run .commit m)) →
    p.1.exit = .success ∧ p.1.cycles = price ∧ p.1.oracleCalls = calls
  root : ∀ o m salts, (s.readCommit (finish o m salts)).1 = heap r o m salts 1
  stored : ∀ o m salts, Stored r o m salts (s.readCommit (finish o m salts)).2

structure OpeningLaw (r : Reference) (s : Submission) (price bytes : Nat) where
  finish : Oracle → s.scheme.Trapdoor → Positions → Execution
  run : ∀ o td ps, fixedOracleRun o (s.run .opening (td,ps)) = pure (finish o td ps)
  resources : ∀ (o : Oracle) (td : s.scheme.Trapdoor) (ps : Positions) (p : Execution × Nat),
    p ∈ support (o.run (s.run .opening (td,ps))) →
    p.1.exit = .success ∧ s.openingSucceeded p.1 = true ∧ p.1.oracleCalls = publicCalls ps ∧
      (ps.card = BATCH → p.1.cycles ≤ price ∧ (s.readProof p.1).length ≤ bytes)
  wire : ∀ o m salts td ps, Stored r o m salts td →
    s.readProof (finish o td ps) = (view r o m ps salts).2

theorem sameTranscript {r s cc calls oc bytes}
    (c : CommitLaw r s cc calls) (op : OpeningLaw r s oc bytes)
    (o : Oracle) (m : Message) (ps : Positions) (salts : CompleteSaltTape) :
    let output := s.readCommit (c.finish o m salts)
    (output.1, s.readProof (op.finish o output.2 ps)) = view r o m ps salts := by
  exact Prod.ext ((c.root o m salts).trans (r.root ..).symm) (op.wire _ _ _ _ _ (c.stored ..))

theorem refines {r s cc calls oc bytes}
    (c : CommitLaw r s cc calls) (op : OpeningLaw r s oc bytes) :
    C3PTranscriptRefines s.scheme r.wire := by
  intro o m ps
  unfold executableTranscript
  rw [fixed_oracle_run_bind]
  refine ((c.dist o m).bind_left _).trans ?_
  rw [bind_assoc]
  apply EvalDistEq.bind_right
  intro salts
  simp only [pure_bind]
  rw [fixed_oracle_run_bind]
  change (fixedOracleRun o (s.readProof <$> s.run .opening (_,ps)) >>= _) =ᵈ _
  rw [fixed_oracle_run_map]
  erw [op.run o (commitOutput s (c.finish o m salts)).2 ps]
  rw [map_pure, pure_bind, fixed_oracle_run_pure]
  apply EvalDistEq.of_evalDist_eq
  exact congrArg (fun x : Commitment × Proof => evalDist (pure x : ProbComp _))
    (sameTranscript c op o m ps salts)

end CommitGolfCandidate.F64
