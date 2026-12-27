import CommitGolfCandidate.W64WriterContext
import CommitGolfCandidate.W64WriterProgram
import CommitGolfCandidate.W64Empty
import CommitGolfCandidate.W64Virtual

set_option pp.maxSteps 180

-- W64WriterHeader
namespace CommitGolfCandidate.W64.WriterFrame
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready Regs header2 cursorRows)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
attribute [local irreducible] execute ArtifactEncoding.decode

private theorem visible_nat (a : Nat) (lo : 352≤ a) (hi : a<2^64) (alg : a%8=0) : visible (BitVec.ofNat 64 a) := by
  simp only [visible,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi];exact ⟨alg,Or.inr lo⟩

private theorem visible_word (w : Nat) (lo : 44≤ w) (hi : w<2^61) : visible (wordAddress w) := by
  apply visible_nat <;> omega

private theorem marks {s t} (h : Rel s t) (i : Nat) (hi : i<256) :
    s.getByte (BitVec.ofNat 64 (Opening.markBase+256+i))=t.getByte (BitVec.ofNat 64 (Opening.markBase+256+i)) := by
  unfold MachineState.getByte
  have addr:=table_align_eq (Opening.markBase+256+i) (by unfold Opening.markBase;omega)
  rw [addr,h.mem _ (visible_nat _ (by unfold Opening.markBase;omega) (by unfold Opening.markBase;omega) (by omega))]

private theorem marksOn {D : List Reg} {s t : MachineState} (h : RelOn D s t) (i : Nat) (hi : i<256) :
    s.getByte (BitVec.ofNat 64 (Opening.markBase+256+i))=t.getByte (BitVec.ofNat 64 (Opening.markBase+256+i)) := by
  unfold MachineState.getByte
  have addr:=table_align_eq (Opening.markBase+256+i) (by unfold Opening.markBase;omega)
  rw [addr,h.mem _ (visible_nat _ (by unfold Opening.markBase;omega) (by unfold Opening.markBase;omega) (by omega))]

theorem ready {s t : MachineState} (td : BitVec (8*GroupedOpening.actual.sizes.trapdoor)) (p : Positions)
    (h : RelOn outAfter s t) (old : Ready td p (keyOf td) t 0) : Ready td p (keyOf td) s 0 := by
  have rr : Regs s 0 (p.card-0) := by
    obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,q,u,v,w⟩:=old.toRegs
    constructor <;> rw [h.regs _ (by decide)] <;> assumption
  refine ⟨rr,h.pc.trans old.pc,(h.regs .x21 (by decide)).trans old.dest,fun bad => False.elim (bad rfl),?_,?_,?_,?_,?_⟩
  · intro a lo hi alg
    exact (h.mem _ (visible_nat _ (by change 4294971424≤ a at lo;omega) (by change a<13824430176 at hi;omega) alg)).trans
      (old.input a lo hi alg)
  · intro e he j hj
    exact (h.mem _ (visible_word (tableWord e+j) (by unfold tableWord;omega) (by unfold tableWord;omega))).trans
      (old.table e he j hj)
  · intro j lo hi
    exact (h.mem _ (visible_word (128+j) (by omega) (by omega))).trans (old.keyFrame j lo hi)
  · intro i hi;exact (marksOn h i hi).trans (old.marked i hi)
  · intro i hi;omega

private def simple : Instr → Bool
  | .ADDI .. | .ADD .. | .SUB .. | .LUI .. | .SLLI .. | .SRLI .. | .JAL .. | .BNE .. | .SD .. => true
  | _ => false
private theorem simple_safe (s : MachineState) (op : Instr) (yes : simple op=true) : Safe s op := by
  cases op <;> simp_all [simple,Safe]
private theorem straight (rows : List Row) (h : rows.all (fun row => simple row.2)=true) (s : MachineState) :
    safeRows rows s := by
  induction rows generalizing s with
  | nil => trivial
  | cons a b ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact ⟨simple_safe _ _ h.1,ih h.2 _⟩

private theorem safe_join (xs ys : List Row) (s : MachineState) (a : safeRows xs s) (b : safeRows ys (walkRows s xs)) :
    safeRows (xs++ys) s := by
  induction xs generalizing s with
  | nil => exact b
  | cons x xs ih => exact ⟨a.1,ih _ a.2 b⟩

private theorem key_safe (s : MachineState) (salt : s.getReg .x22=9126809632) : safeRows keyRows s := by
  simp [keyRows,safeRows,Safe,visible,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,
    Opening.getReg_setMem,salt,signExtend12] <;> decide

private theorem safe_header (td : BitVec (8*GroupedOpening.actual.sizes.trapdoor)) (p : Positions) (nz : 0< p.card) :
    safeRows (headerRows++cursorRows) (GroupedOpening.actual.initialState .opening (td,p)) := by
  let s:=GroupedOpening.actual.initialState .opening (td,p)
  let l:=walkRows s layoutRows
  let c:=walkRows l configRows
  have saltl : l.getReg .x22=9126809632 := by
    rw [show l=(setupPrefix s 15).setPC (address 725) from layout_sem s rfl (nonempty_count p nz),MachineState.getReg_setPC]
    exact (original_base td p nz).2.1
  have saltc : c.getReg .x22=9126809632 := by
    simpa [c,configRows,walkRows,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg] using saltl
  simp only [headerRows,List.append_assoc]
  apply safe_join _ _ _ (straight layoutRows (by decide) s)
  apply safe_join _ _ _ (straight configRows (by decide) l)
  apply safe_join _ _ _ (key_safe c saltc)
  exact straight _ (by decide) _

def writerStart (s : MachineState) := walkRows s tailRows

attribute [local irreducible] walkRows

private theorem split_rows : headerRows++cursorRows=headRows++tailRows := (List.take_append_drop 22 _).symm

private theorem old_walk (s : MachineState) : walkRows (pre6 s) tailRows=header2 s := by
  unfold pre6
  rw [←walk_join,←split_rows,walk_join]
  rfl


theorem begin (td : BitVec (8*GroupedOpening.actual.sizes.trapdoor)) (p : Positions) (nz : 0< p.card)
    (s : MachineState) (r : RelOn dirty s (pre6 (GroupedOpening.actual.initialState .opening (td,p)))) :
    legal tailRows s ∧ Ready td p (keyOf td) (writerStart s) 0 := by
  let init:=GroupedOpening.actual.initialState .opening (td,p)
  have old:=Layout2F.header_valid td p nz
  have safe:=safe_header td p nz
  rw [split_rows] at old safe
  obtain ⟨leg,rel⟩:=walkOn tailRows r (safe_split init headRows tailRows safe) tail_clean
    (legal_split init headRows tailRows old.1).2
  rw [tail_out] at rel
  have rel' : RelOn outAfter (writerStart s) (header2 init) := by
    rw [←old_walk init];exact rel
  exact ⟨leg,ready td p rel' old.2⟩

theorem run (s : MachineState) (l : legal tailRows s) (fuel : Nat) :
    execute WriterImage.im (12+fuel) s true =
      (do let z ← execute WriterImage.im fuel (writerStart s) true;return z.charge 12 0) := by
  have old : presentRows (headerRows++cursorRows) :=
    fun q hq => (List.mem_append.mp hq).elim (header_fetch q) (Layout2F.cursor_fetch q)
  have p : WriterImage.present tailRows := WriterImage.transfer_rows _ (fun q hq => old q (List.mem_of_mem_drop hq))
    (WriterImage.checked_bounds _ (by decide +kernel))
  exact w64_walk_rows_run s tailRows l p fuel true

end CommitGolfCandidate.W64.WriterFrame

-- W64OpeningZero
namespace CommitGolfCandidate.W64.OpeningZero
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] execute ArtifactEncoding.decode

private theorem finish (td : TD) (p : Positions) (s : MachineState)
    (run : W64.actual.run .opening (td,p)=Pure.pure ⟨.success,s,11,0⟩)
    (len : s.getReg .x11=0) :
    ∃ z, W64.actual.run .opening (td,p)=Pure.pure z ∧ z.exit=.success ∧ W64.actual.openingSucceeded z=true ∧
      z.cycles=11 ∧ z.oracleCalls=0 ∧ W64.actual.readProof z=[] := by
  refine ⟨_,run,rfl,?_,rfl,rfl,?_⟩
  · simp [Submission.openingSucceeded,len]
  · simp [Submission.readProof,Submission.openingSucceeded,len]

private theorem open_eq (a : Submission) (td : BitVec (8*a.sizes.trapdoor)) (p : Positions) :
    a.run .opening (td,p)=execute (a.image .opening) (a.steps .opening) (a.initialState .opening (td,p)) true := rfl

theorem result (td : TD) (p : Positions) (empty : p.card=0) :
    ∃ z, W64.actual.run .opening (td,p)=Pure.pure z ∧ z.exit=.success ∧ W64.actual.openingSucceeded z=true ∧
      z.cycles=11 ∧ z.oracleCalls=0 ∧ W64.actual.readProof z=[] := by
  let s:=W64.actual.initialState .opening (td,p)
  have e : s.getReg .x16=0 := by change BitVec.ofNat 64 p.card=0;rw [empty] <;> rfl
  apply finish td p _ _ (Empty.empty_length s e)
  have fuel : W64.actual.steps .opening=11+(549755813888-11) := by decide
  have steps:=congrArg (fun n => execute (W64.actual.image .opening) n s true) fuel
  exact (open_eq W64.actual td p).trans (steps.trans (Empty.empty_run s rfl e (549755813888-11)))

theorem fixed (o : Oracle) (td : TD) (p : Positions) (empty : p.card=0) :
    fixedOracleRun o (W64.actual.scheme.opening td p)=Pure.pure (proofOf o td p) := by
  have donor:=donor_open o td p
  obtain ⟨z,run,_,_,_,_,read⟩:=result td p empty
  obtain ⟨other,ran,_,_,_,_,oldRead⟩:=TwoPermutationPrototype.GroupedOpening.Layout2V2.empty_result (virtual o td p) p empty
  change fixedOracleRun o (W64.actual.readProof <$> W64.actual.run .opening (td,p))=_
  change fixedOracleRun o (K1Artifact.submission.readProof <$>
    K1Artifact.submission.run .opening (virtual o td p,p))=_ at donor
  rw [run,map_pure,read,fixed_oracle_run_pure]
  rwa [ran,map_pure,oldRead,fixed_oracle_run_pure] at donor

end CommitGolfCandidate.W64.OpeningZero
