import CommitGolfCandidate.C19B.Semantics
import CommitGolfCandidate.GradedReference.Execution
import CommitGolfCandidate.C20B.Fixed
import CommitGolfCandidate.C20B.Streams
import CommitGolfCandidate.C19B.OpenRecordsQ
import CommitGolfCandidate.P93.Semantics93

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def finalState (o : Oracle) (s : MachineState) (fuel : Nat) :=
  (checkEvaluation o (execute im fuel s false)).1.state

/-- It suffices to propagate the value of the final machine state.
The support theorem already supplies the success flag. -/
theorem FixedCut.state {o : Oracle} {s : MachineState} {n c q : Nat} {P : MachineState → Prop}
    (cut : FixedCut o s n c q P) (fuel : Nat) :
    ∃ t, P t ∧ finalState o s (fuel+n) = finalState o t fuel := by
  obtain ⟨t, post, run⟩ := cut
  have eq := congrArg Execution.state (run fuel)
  exact ⟨t, post, eq⟩

structure ReadyToFlush (s : MachineState) (fs : Fields) : Prop where
  pc : At 4914 s
  streams : Streams s (slowBase fs) fs
  win : Window (cursorAt (slowBase fs) (slowBits fs))
  reported : (s.getReg .x25).toNat = (encodeFields fs).length

theorem at_halt (o : Oracle) {s : MachineState} (pc : At 4918 s)
    (tag : s.getReg .x5 = 1) (fuel : Nat) : finalState o s (fuel+1) = s := by
  have fetch := fetchO (i := .ECALL) pc rfl
  simp only [finalState, execute, fetch, tag, show (1 : Word) ≠ 0 by decide,
    ↓reduceIte, check_evaluation_pure]

theorem flush_state (o : Oracle) {s : MachineState} {fs : Fields}
    (h : ReadyToFlush s fs) (fuel : Nat) : finalState o s (fuel+5) = seq s flush := by
  have ok := offset8 (i := 0) (x := 0) h.streams.cursor.slow rfl
    (by have := h.win.2.1; omega) h.win.2.2 (by decide)
  have valid : linearOK s flush := by
    simp only [flush,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  obtain ⟨t,⟨pt,rfl⟩,run⟩ := (fixedStraight (o := o) h.pc flush_code valid).state (fuel+1)
  exact run.trans (at_halt o pt rfl fuel)

theorem readout {e : Execution} {s : MachineState} {fs : Fields} (o : Oracle) (fuel : Nat)
    (h : ReadyToFlush s fs) (state : e.state = finalState o s (fuel+5))
    (ok : Artifact.submission.openingSucceeded e = true) :
    Artifact.submission.readProof e = encodeFields fs := by
  rw [flush_state o h fuel] at state
  have size : s.getReg .x25 = bv (encodeFields fs).length := by
    rw [← h.reported, bv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨a,b⟩ := flush_streams h.streams (by have := h.win.2.1; omega) size
  apply read_proof ok
  · rw [state, (flush_values h.streams.cursor.slow size).2, ← size, h.reported]
  · rw [state]; exact a
  · rw [state]; exact b

def fields (o : Oracle) (d : TD) (p : Positions) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun i => record (sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block
      o.permutation) i.val) ++
  (capFrontierNodes (sortedGroups p) 1 9).map (fun n => (capWidth n, nodes (sparse d) o.compression n))

def Reaches (o : Oracle) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ∃ n c q, FixedCut o s n c q P

theorem FixedCut.reaches {o : Oracle} {s : MachineState} {n c q : Nat} {P : MachineState → Prop}
    (h : FixedCut o s n c q P) : Reaches o s P := ⟨n,c,q,h⟩

theorem Reaches.bind {o : Oracle} {s : MachineState} {P Q : MachineState → Prop}
    (h : Reaches o s P) (k : ∀ t, P t → Reaches o t Q) : Reaches o s Q := by
  obtain ⟨n,c,q,t,pt,run⟩ := h
  obtain ⟨m,d,r,hv⟩ := k t pt
  have a : FixedCut o s n c q (· = t) := ⟨t,rfl,run⟩
  exact (a.bind (fun _ eq => eq.symm ▸ hv)).reaches

theorem Reaches.imp {o : Oracle} {s : MachineState} {P Q : MachineState → Prop}
    (h : Reaches o s P) (k : ∀ t, P t → Q t) : Reaches o s Q := by
  obtain ⟨n,c,q,h⟩ := h
  exact (h.imp k).reaches

/-- The remaining loop invariant is phrased at the entry to the final SD. -/
def FlushCut : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (r : Published),
    Matches o m salts r → ∀ p : Positions, 0 < p.card →
      Reaches o (init r.2 p)
        (fun t => ReadyToFlush t (fields o r.2 p))

open GradedParent.P93 in
/-- P93: the fields of the opener's proof (records with the P93 widths, then the 6/5/5 cap frontier). -/
def fields93 (o : Oracle) (d : TD) (p : Positions) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun i => record93 (sparse d) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block
      o.permutation) i.val) ++
  (capFrontier655 (sortedGroups p)).map (fun n => (capW93 n, nodes93 (sparse d) o.compression n))

/-- P93: the remaining loop invariant, at the entry to the final SD. -/
def FlushCut93 : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (r : Published),
    Matches93 o m salts r → ∀ p : Positions, 0 < p.card →
      Reaches o (init r.2 p)
        (fun t => ReadyToFlush t (fields93 o r.2 p))

open GradedParent.P93 in
theorem open_meaning93_of_flush (cut : FlushCut93) : OpenMeaning93 := by
  intro o m salts r ok p pos
  obtain ⟨n,c,q,h⟩ := cut o m salts r ok p pos
  let fuel := 1099511627776
  obtain ⟨s,ready,run⟩ := h.state (fuel+5)
  have stop := execute_extra_fuel im 1099511627776 (5+n) (init r.2 p) false (by
    intro e he
    rw [(enabled93 false recordsKeepQueue r.2 p pos e he).1]
    decide)
  unfold finalState at run
  rw [Nat.add_assoc,stop] at run
  have good := (opening93_final r.2 p _
    (check_evaluation_support o (Artifact.submission.run .opening (r.2,p)))).2.1
  rw [reconstruct93, ite_eq_right pos.ne']
  unfold output
  apply readout o fuel ready _ good
  rw [coin_free recordsKeepQueue]
  exact run

end C20B
