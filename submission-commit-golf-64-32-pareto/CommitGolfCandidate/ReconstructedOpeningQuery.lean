import CommitGolfCandidate.ReconstructedOpeningOps
import CommitGolfCandidate.ReconstructedLeafTape

namespace CommitGolfCandidate.Reconstruction.OpeningQuery
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel LeafSteps Generator CommitWindows
open TwoPermutationPrototype.RV64 OpeningOps
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode execute

abbrev frame : Nat := 68719476336
abbrev indexWord (ord : Nat) := 738198020+ord
abbrev saveCount : Nat := 8589934271
abbrev savePtr : Nat := 8589934270

structure Entry (m : Model) (ord : Nat) (i : Index) : Prop where
  room : ord<2^24
  zero : m.reg .x0=0
  base : m.reg .x8=68719476336
  tag : m.reg .x31=2051
  pointer : m.reg .x11=wordAddress (indexWord ord)
  position : m.mem (indexWord ord)=BitVec.ofNat 64 i.val
  reciprocal : m.mem 8589934254=2863333376
  mask : m.mem 8589934253=65535
  generator : m.mem 8589934258=5637148520

def saveOps (ord : Nat) : List Op :=
  [.reg .x10 (.lui 1),
   .reg .x10 (.sub .x8 .x10),
   .sd .x10 .x12 1928 saveCount,
   .reg .x10 (.lui 1),
   .reg .x10 (.sub .x8 .x10),
   .sd .x10 .x11 1920 savePtr,
   .ld .x15 .x11 0 (indexWord ord)]

def after (m : Model) (ops : List Op) := ops.foldl (fun a i => i.apply a) m
def saves (m : Model) := (m.store saveCount (m.reg .x12)).store savePtr (m.reg .x11)

private theorem index_separate (ord : Nat) (small : ord<2^24) :
    indexWord ord ≠ saveCount ∧ indexWord ord ≠ savePtr := by dsimp [indexWord,saveCount,savePtr];omega

theorem saved (m : Model) (ord : Nat) (i : Index) (h : Entry m ord i) :
    let s := after m (saveOps ord)
    Checked m (saveOps ord) ∧ s.reg .x15=BitVec.ofNat 64 i.val ∧ s.mem=(saves m).mem ∧
      (∀ r, r≠.x15 → r≠.x10 → s.reg r=m.reg r) := by
  let index := index_separate ord h.room
  have room : indexWord ord < 2^33 := by dsimp [indexWord];have := h.room;omega
  constructor
  · simp [saveOps,Checked,Op.Valid,Op.apply,Expr.eval,Model.set,Model.store,h.base,h.pointer,wordAddress,signExtend12,saveCount,savePtr]
    exact room
  constructor
  · change (if indexWord ord=savePtr then m.reg .x11 else
       if indexWord ord=saveCount then m.reg .x12 else m.mem (indexWord ord))=_
    rw [ite_eq_right index.2,ite_eq_right index.1,h.position]
  exact ⟨rfl,fun r a b => by simp [after,saveOps,Op.apply,Model.set,Model.store,a.symm,b.symm]⟩

/-- Lane F salt read (words 150..155, then `jal x0,w201` at 156): `x11 := T+120+16 i` from the
frame constant at word 8589934258 (= 5,637,148,520), and `x12 := ` word 0 of table slot `i`. -/
def tableOps (i : Index) : List Op :=
  [.reg .x11 (.slli .x15 4),
   .reg .x12 (.lui 1),
   .reg .x12 (.sub .x8 .x12),
   .ld .x12 .x12 1824 8589934258,
   .reg .x11 (.add .x11 .x12),
   .ld .x12 .x11 3976 (SaltTable.base+2*i.val)]

def records (ord : Nat) (i : Index) := saveOps ord ++ tableOps i
def atTable (m : Model) (ord : Nat) (i : Index) := after (after m (saveOps ord)) (tableOps i)

private theorem back (a n : Nat) (imm : BitVec 12) (h : wordAddress n + signExtend12 imm = 0) :
    wordAddress (a+n) + signExtend12 imm = wordAddress a := by
  rw [wordAddress_add, BitVec.add_assoc, h];exact BitVec.add_zero _

private theorem slot_address (i : Index) :
    (BitVec.ofNat 64 i.val <<< (4:Nat)) + (5637148520 : Word) = wordAddress (SaltTable.base+2*i.val+15) := by
  have h := i.isLt
  simp only [LENGTH, LOG_LENGTH] at h
  have v : (5637148520 : Word).toNat = 5637148520 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, v, wordAddress, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  unfold SaltTable.base
  omega

/-- Model: 9f1819fe `saved`/`prepared` (this file). -/
theorem tabled (m : Model) (ord : Nat) (i : Index) (h : Entry m ord i) :
    let t := atTable m ord i
    Checked (after m (saveOps ord)) (tableOps i) ∧
    t.reg .x12=m.mem (SaltTable.base+2*i.val) ∧
    t.reg .x11=wordAddress (SaltTable.base+2*i.val+15) ∧
    t.reg .x15=BitVec.ofNat 64 i.val ∧ t.mem=(saves m).mem ∧
    (∀ r, r≠.x10 → r≠.x11 → r≠.x12 → r≠.x15 → t.reg r=m.reg r) := by
  obtain ⟨_,ai,am,ar⟩ := saved m ord i h
  have small := i.isLt
  simp only [LENGTH, LOG_LENGTH] at small
  have abase : (after m (saveOps ord)).reg .x8=68719476336 := (ar _ (by decide) (by decide)).trans h.base
  have agen : (after m (saveOps ord)).mem 8589934258=5637148520 := by rw [am];exact h.generator
  have pointer : (after m (saveOps ord)).reg .x15 <<< (4:Nat) + (after m (saveOps ord)).mem 8589934258 =
      wordAddress (SaltTable.base+2*i.val+15) := by rw [ai,agen];exact slot_address i
  have entry : (after m (saveOps ord)).mem (SaltTable.base+2*i.val)=m.mem (SaltTable.base+2*i.val) := by
    rw [am];simp only [saves,Model.store,TwoPermutationPrototype.writeWord,savePtr,saveCount,SaltTable.base]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨⟨trivial,trivial,trivial,⟨by decide,?_⟩,trivial,⟨by simp only [SaltTable.base];omega,?_⟩,trivial⟩,
    ?_,?_,?_,am,?_⟩
  · change (after m (saveOps ord)).reg .x8 - ((1#20).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 1824=_
    rw [abase];decide
  · change (after m (saveOps ord)).reg .x15 <<< (4:Nat) + (after m (saveOps ord)).mem 8589934258 +
      signExtend12 3976=_
    rw [pointer];exact back _ 15 3976 (by decide)
  · exact entry
  · exact pointer
  · exact ai
  · intro r a b c d
    have e := ar r d a
    simp only [atTable,after,tableOps,List.foldl,Op.apply,Model.set] at e ⊢
    simp [b.symm,c.symm,e]

def tableCode := (records 0 ⟨0,by decide⟩).map Op.instr

private theorem code_same (ord : Nat) (i : Index) : (records ord i).map Op.instr = tableCode := rfl

private theorem fetched : HonestMachine.Fetched (Artifact.submission.image .opening) (consecutive 143 tableCode) := by
  exact HonestMachine.fetched_of_packed _ _ Artifact.openingCode rfl (by decide) (by change ∀ k : Fin 13, _;decide) (by
    change ∀ k : Fin 13, _;intro k;fin_cases k <;> rfl)

private theorem jump (o : Oracle) (s : MachineState) (pc : s.pc=CommitBlocks.addr 156) :
    CommitExact.Segment o (Artifact.submission.image .opening) 1 s (s.setPC (CommitBlocks.addr 201)) := by
  apply CommitExact.plain o _ _ _ (.base (.JAL .x0 180))
    (by rw [fetch_packed _ Artifact.openingCode rfl 156 (by decide) (by omega) s pc];rfl)
  change some (s.setPC (s.pc+signExtend21 180))=_
  rw [pc];rfl

/-- Model: 9f1819fe `query_run` (this file; `fetched` for words 143..155) and `OpeningBranch.jump`
for the `jal` at word 156. -/
theorem table_run (o : Oracle) (m : Model) (ord : Nat) (i : Index) (h : Entry m ord i)
    (s : MachineState) (loc : s.pc=CommitBlocks.addr 143) (fits : Fits s m) :
    ∃ u, CommitExact.Segment o (Artifact.submission.image .opening) 14 s u ∧ u.pc=CommitBlocks.addr 201 ∧
      Fits u (atTable m ord i) := by
  obtain ⟨cs,_⟩ := saved m ord i h
  obtain ⟨ct,_⟩ := tabled m ord i h
  have run : Contract o ((records ord i).map Op.instr) m (atTable m ord i) := by
    unfold records;rw [List.map_append]
    exact LeafModel.combine (checked_run o m _ cs) (checked_run o _ _ ct)
  obtain ⟨u,trace,afterFit⟩ := run s fits
  rw [code_same] at trace
  have seg := segment o _ tableCode s u 143 loc trace fetched
  have pc := trace.next_pc 143 loc
  exact ⟨u.setPC (CommitBlocks.addr 201),CommitExact.compose seg (jump o u pc),rfl,afterFit.pc _⟩

end CommitGolfCandidate.Reconstruction.OpeningQuery
