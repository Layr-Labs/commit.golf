import CommitGolfCandidate.C20B.Pre93
import CommitGolfCandidate.C20B.Readout
import CommitGolfCandidate.C20B.FieldCutM

/-! P93 hole 1 (`OpenMeaning93`) reduced to the record loop and the writer.
`pre_cut93` (proved) takes every positive opening to the record loop entry (`AtLive93`,
word 4396) with the cap frontier queued; what is left is
* `RecordsCut93`: record loop 4396 → 4863 (writer entry), streams = P93 records;
* `WriterCut93`: writer 4863 → 4914 (`ReadyToFlush`), streams = records ++ frontier nodes. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false

open GradedParent.P93 in
/-- The record part of `fields93`. -/
def records93 (o : Oracle) (d : TD) (p : Positions) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun i => record93 (sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block
      o.permutation) i.val)

/-- Writer entry (word 4863): stored trapdoor, streams = P93 records, queue = cap frontier,
`x20/x21` = queue bounds, `x25` = reported length, `x14` = the 48-bit tag mask (as R1's `Consts`),
at most 256 frontier nodes. -/
def AtFront93 (td : TD) (o : Oracle) (p : Positions) (s : MachineState) : Prop :=
  At 4863 s ∧ Front td (slowBase (fields93 o td p)) (encodeFields (fields93 o td p)).length
    8192 (records93 o td p) (GradedParent.P93.capFrontier655 (sortedGroups p)) s ∧
  s.getReg .x14 = tagMask ∧ (GradedParent.P93.capFrontier655 (sortedGroups p)).length ≤ 256

/-- Remaining: from the record loop entry to the end of everything (records + writer). -/
def LiveCut93 : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (r : Published),
    Matches93 o m salts r → ∀ p : Positions, 0 < p.card → ∀ s, AtLive93 r.2 p s →
      Reaches o s (fun t => ReadyToFlush t (fields93 o r.2 p))

def RecordsCut93 : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (r : Published),
    Matches93 o m salts r → ∀ p : Positions, 0 < p.card → ∀ s, AtLive93 r.2 p s →
      Reaches o s (AtFront93 r.2 o p)

def WriterCut93 : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (r : Published),
    Matches93 o m salts r → ∀ p : Positions, 0 < p.card → ∀ s, AtFront93 r.2 o p s →
      Reaches o s (fun t => ReadyToFlush t (fields93 o r.2 p))

theorem live_cut93 (rc : RecordsCut93) (wc : WriterCut93) : LiveCut93 :=
  fun o m salts r ok p pos s h => (rc o m salts r ok p pos s h).bind (wc o m salts r ok p pos)

theorem flush_cut93_of_live (cut : LiveCut93) : FlushCut93 :=
  fun o m salts r ok p pos => (pre_cut93 o r.2 p pos).bind (cut o m salts r ok p pos)

theorem open_meaning93_of_live (cut : LiveCut93) : OpenMeaning93 :=
  open_meaning93_of_flush (flush_cut93_of_live cut)

/-- **Hole 1 from the two remaining cuts.** -/
theorem open_meaning93_of_cuts (rc : RecordsCut93) (wc : WriterCut93) : OpenMeaning93 :=
  open_meaning93_of_live (live_cut93 rc wc)

end C20B
