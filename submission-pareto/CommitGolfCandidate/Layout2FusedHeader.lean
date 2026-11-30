import CommitGolfCandidate.GroupOpenHeaderCore
import CommitGolfCandidate.Layout2FusedLoop

/-! Fused opener, the header: rows 0..2, 716..738 (`liveHeaderRows`) and the jump at 739 to the first phase at 4097;
row 731 sets `s9 = s1` (the cap stage's heap base) and the dead `addi x14,x8,0` of the reference is gone; `Ready` for
ordinal 0 at word 4097, 27 cycles. The proof first establishes `Ready` for the reference header (`headerRows`, rows
0..2 and 713..739, then the row 4096 `addi x25,x9,0`, 32 cycles; rows 713..715 and 4096 are no longer reached) and
then carries it to the delivered one, whose final state differs only in `a4`, `s2`, `a2` and `a3`, four registers
`Ready` does not mention. -/
namespace TwoPermutationPrototype.GroupedOpening.Layout2F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

/-- Word 4096: `addi x25,x9,0`. -/
def cursorRows : List Row := [(4096,.ADDI .x25 .x9 0)]

theorem cursor_fetch : presentRows cursorRows := by apply rows_present; decide +kernel

/-- The reference header: `headerRows`, then row 4096. -/
def oldHeader2 (s : MachineState) := walkRows (header s) cursorRows

/-- The delivered header: `liveHeaderRows` (it ends at 4097). -/
def header2 (s : MachineState) := walkRows s liveHeaderRows

attribute [local irreducible] setupPrefix walkRows keyCopy header
private theorem key_outside (s : MachineState) (w : Word) (a : w≠1032) (b : w≠1040) (c : w≠1048) :
    (keyCopy s).getMem w=s.getMem w := by
  unfold keyCopy
  exact (MachineState.getMem_setMem_ne c).trans ((MachineState.getMem_setMem_ne b).trans (MachineState.getMem_setMem_ne a))

private theorem key_cell (s : MachineState) (j : Fin 3) : memoryView (keyCopy s) (129+j.val)=
    s.getMem (BitVec.ofNat 64 (9126809640+8*j.val)) := by
  fin_cases j <;> unfold memoryView keyCopy <;> rfl

attribute [local semireducible] walkRows
private theorem cursor_step (t : MachineState) (pc : t.pc=address 4096) :
    legal cursorRows t ∧ (walkRows t cursorRows).pc=address 4097 ∧ (walkRows t cursorRows).mem=t.mem ∧
      (walkRows t cursorRows).getReg .x25=t.getReg .x9 ∧
      (∀ k, k≠.x25 → (walkRows t cursorRows).getReg k=t.getReg k) := by
  refine ⟨⟨pc,rfl,trivial⟩,?_,?_,?_,?_⟩
  · simp [cursorRows,walkRows,execInstrBr,pc,address,pc_of_set]
  · simp [cursorRows,walkRows,execInstrBr,mem_of_set,mem_of_reg]
  · simp [cursorRows,walkRows,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC,show signExtend12 0#12=0#64 by decide]
  · intro k h; simp [cursorRows,walkRows,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC,Ne.symm h]
attribute [local irreducible] walkRows

theorem old_header_valid (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (nz : 0<p.card) :
    let init:=actual.initialState .opening (td,p)
    legal (headerRows++cursorRows) init ∧ Ready td p (keyOf td) (oldHeader2 init) 0 := by
  let init:=actual.initialState .opening (td,p)
  let t:=header init
  have nr : init.getReg .x16≠0#64 := nonempty_count p nz
  obtain ⟨b,salt,marks,mem0⟩:=original_base td p nz
  have shift0 : (setupPrefix init 15).getReg .x25=BitVec.ofNat 64 (8*p.card) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h25,_,_,_⟩ := setup_registers init
    rw [h25, show init.getReg .x16 = BitVec.ofNat 64 p.card from rfl]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have sp0 : init.getReg .x2=BitVec.ofNat 64 tableBase := by rw [← actual_data_base]; rfl
  obtain ⟨valid,⟨regs⟩,mem⟩:=header_core init p rfl nr b salt marks shift0 nz mem0 rfl sp0
  obtain ⟨cl,cpc,cmem,c25,ckeep⟩ := cursor_step t regs.pc
  have hk (k : Reg) (h : k≠.x25 := by decide) : (oldHeader2 init).getReg k=t.getReg k := ckeep k h
  have hmem : (oldHeader2 init).mem=(keyCopy init).mem := cmem.trans mem
  have rr := regs.r
  have bb := regs.b
  have card := Layout2V2.card_le p
  have viewH (w : Nat) (fit : w<2^33) (away : w≠129 ∧ w≠130 ∧ w≠131) :
      memoryView (oldHeader2 init) w=memoryView init w := by
    have neq (j : Nat) (hj : 129≤j ∧ j≤131) (ne : w≠j) : wordAddress w≠wordAddress j :=
      fun h => ne (wordAddress_injective_of_bound (by omega) (by omega) h)
    change (oldHeader2 init).mem _=_;rw [hmem]
    change (keyCopy init).getMem (wordAddress w)=_
    exact key_outside init _ (neq 129 (by decide) away.1) (neq 130 (by decide) away.2.1) (neq 131 (by decide) away.2.2)
  refine ⟨?_,⟨⟨(hk .x5).trans rr.selector,(hk .x11).trans rr.width,(hk .x8).trans bb.indices,by rw [hk .x17, rr.endReg]; simp,
      (hk .x22).trans rr.salt,(hk .x26).trans rr.base,(hk .x9).trans bb.heap,
      c25.trans bb.heap,(hk .x19).trans bb.leaves,(hk .x20).trans bb.start,(hk .x23).trans bb.mark,
      (hk .x24).trans bb.slots,(hk .x27).trans bb.capLeaves,(hk .x2).trans regs.sp,(hk .x1).trans regs.mask⟩,
    ?_,?_,fun h => absurd rfl h,?_,?_,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  · have th : t=walkRows init headerRows := by show header init=_; unfold header; rfl
    exact legal_append _ _ _ valid (th ▸ cl)
  · rw [show loopPC p 0=address 4097 by simp [loopPC,Nat.ne_of_lt nz,fphaseWord]]; exact cpc
  · rw [hk .x21, bb.dest]; rfl
  · intro a lo hi al
    have tb : trapdoorBase=4294971424 := rfl
    have ea : BitVec.ofNat 64 a=wordAddress (a/8) := by unfold wordAddress; congr 1; omega
    rw [ea]
    have pb : proofBase=13824430176 := rfl
    exact viewH (a/8) (by omega) (by omega)
  · intro e he h hh
    rw [viewH _ (by simp only [tableWord]; omega) (by simp only [tableWord]; omega)]
    exact initial_table td p e he h hh
  · intro j lo hi;change (oldHeader2 init).mem _=_;rw [hmem]
    by_cases stored : j≤3
    · let ix : Fin 3 := ⟨j-1,by omega⟩
      change memoryView (keyCopy init) (128+j)=_
      rw [show 128+j=129+ix.val by dsimp [ix];omega,key_cell init ix]
      exact key_words td p ix
    · have neq (n : Nat) (hn : 129≤n ∧ n≤131) : wordAddress (128+j)≠wordAddress n :=
        fun h => (by have :=wordAddress_injective_of_bound (by omega) (by omega) h;omega : False)
      change (keyCopy init).getMem (wordAddress (128+j))=_
      rw [key_outside init _ (neq 129 (by decide)) (neq 130 (by decide)) (neq 131 (by decide))]
      change memoryView init (128+j)=_
      rw [low_zero td p _ (by omega)]
      apply BitVec.eq_of_getLsbD_eq;intro b hb
      simp [keyBlock,hb,show 192≤64*(j-1)+b by omega]
  · -- the byte marks start at zero: their dwords are zero in the loaded input and the header leaves them
    intro i hi
    have hn : 32+i/8<512 := by omega
    have stable := viewH (512+(32+i/8)) (by omega) (by omega)
    have z := initial_mark_word actual actual_layout image_actual td p (32+i/8) hn
    have addr : BitVec.ofNat 64 (Opening.markBase+8*(32+i/8))=wordAddress (512+(32+i/8)) := by
      unfold Opening.markBase wordAddress;congr 1 <;> omega
    have zz : memoryView init (512+(32+i/8))=0 := by simpa only [addr,memoryView] using z
    have w0 : (oldHeader2 init).getMem (BitVec.ofNat 64 (Opening.markBase+8*(32+i/8)))=0 := by
      rw [addr]; exact stable.trans zz
    have al : alignToDword (BitVec.ofNat 64 (Opening.markBase+256+i))=BitVec.ofNat 64 (Opening.markBase+8*(32+i/8)) := by
      rw [table_align_eq (Opening.markBase+256+i) (by unfold Opening.markBase; omega)]; congr 1; unfold Opening.markBase; omega
    unfold MachineState.getByte
    rw [al, w0]
    simp [Opening.groupsBefore, Sampling.capIsMarked, extractByte]

/-! ### The delivered header against the reference -/

attribute [local semireducible] walkRows setupPrefix header

/-- Equal program counters and memories, equal registers outside `D`. -/
structure SameOn (D : List Reg) (s t : MachineState) : Prop where
  pc : s.pc=t.pc
  regs : ∀ q : Reg, q∉D → s.getReg q=t.getReg q
  mem : s.mem=t.mem

/-- Registers a header instruction reads. -/
def srcs : Instr → List Reg
  | .ADDI _ a _ | .SLLI _ a _ | .SRLI _ a _ | .LD _ a _ => [a]
  | .ADD _ a b | .BNE a b _ | .SD a b _ => [a,b]
  | _ => []

/-- Registers a header instruction writes. -/
def dsts : Instr → List Reg
  | .ADDI d _ _ | .SLLI d _ _ | .SRLI d _ _ | .LD d _ _ | .ADD d _ _ | .LUI d _ | .JAL d _ => [d]
  | _ => []

/-- The instructions `SameOn.compatible` covers. -/
def headerKind : Instr → Bool
  | .ADDI .. | .ADD .. | .LUI .. | .SLLI .. | .SRLI .. | .JAL .. | .BNE .. | .SD .. | .LD .. => true
  | _ => false

theorem SameOn.mono {D E : List Reg} {s t} (h : SameOn D s t) (sub : ∀ q, q∉E → q∉D) : SameOn E s t :=
  ⟨h.pc,fun q hq => h.regs q (sub q hq),h.mem⟩

theorem SameOn.atPC {D s t} (h : SameOn D s t) (p : Word) : SameOn D (s.setPC p) (t.setPC p) :=
  ⟨rfl,fun q hq => by simpa only [MachineState.getReg_setPC] using h.regs q hq,
    by rw [mem_of_set,mem_of_set];exact h.mem⟩

theorem SameOn.atReg {D s t} (h : SameOn D s t) (d : Reg) (v : Word) :
    SameOn (D.filter (fun q => q∉[d])) (s.setReg d v) (t.setReg d v) := by
  refine ⟨by cases d <;> exact h.pc,?_,by rw [mem_of_reg,mem_of_reg];exact h.mem⟩
  intro q hq
  rw [Opening.getReg_setReg,Opening.getReg_setReg]
  by_cases e : d=q
  · subst e
    by_cases z : d=.x0
    · subst z;rfl
    · simp [z]
  · simp only [e,false_and,ite_false]
    exact h.regs q (fun m => hq (List.mem_filter.mpr ⟨m,by simpa using Ne.symm e⟩))

theorem SameOn.atMem {D s t} (h : SameOn D s t) (dst v : Word) : SameOn D (s.setMem dst v) (t.setMem dst v) := by
  refine ⟨h.pc,fun q hq => (Opening.getReg_setMem s dst v q).trans ((h.regs q hq).trans (Opening.getReg_setMem t dst v q).symm),?_⟩
  unfold MachineState.setMem;rw [h.mem]

private theorem keep_all (D : List Reg) (q : Reg) (h : q∉D.filter (fun q => q∉([] : List Reg))) : q∉D := by
  simpa using h

theorem SameOn.compatible {D s t} (h : SameOn D s t) (op : Instr) (kind : headerKind op=true)
    (clean : ∀ q∈srcs op, q∉D) :
    SameOn (D.filter (fun q => q∉dsts op)) (execInstrBr s op) (execInstrBr t op) := by
  have r (q : Reg) (m : q∈srcs op) : s.getReg q=t.getReg q := h.regs q (clean q m)
  have gm (a : Word) : s.getMem a=t.getMem a := congrFun h.mem a
  cases op <;> simp only [headerKind] at kind <;> try contradiction
  all_goals simp only [srcs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at r
  all_goals simp only [dsts]
  all_goals simp only [execInstrBr]
  · rw [r.1,r.2,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [h.pc];exact (h.atReg _ _).atPC _
  · rw [r,gm,h.pc];exact (h.atReg _ _).atPC _
  · rw [r.1,r.2,h.pc];exact ((h.atMem _ _).atPC _).mono (keep_all D)
  · rw [r.1,r.2,h.pc];split <;> exact (h.atPC _).mono (keep_all D)
  · rw [h.pc];exact (h.atReg _ _).atPC _

theorem SameOn.ord {D s t} (h : SameOn D s t) (op : Instr) (kind : headerKind op=true) (clean : ∀ q∈srcs op, q∉D)
    (old : ordinaryStep t (.base op)=some (execInstrBr t op)) :
    ordinaryStep s (.base op)=some (execInstrBr s op) := by
  have r (q : Reg) (m : q∈srcs op) : s.getReg q=t.getReg q := h.regs q (clean q m)
  have eq : memoryArgumentsValid s op=memoryArgumentsValid t op := by
    cases op <;> simp only [headerKind] at kind <;> try contradiction
    all_goals simp only [srcs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at r
    all_goals simp [memoryArgumentsValid,memAccess,r]
  have plainOp : plain op=true := by cases op <;> simp [plain,headerKind] at *
  exact (ord_iff _ _ plainOp).2 (eq.trans ((ord_iff _ _ plainOp).1 old))

def after (D : List Reg) (op : Instr) := D.filter (fun q => q∉dsts op)

/-- Every row is a header instruction that reads only related registers. -/
def cleanRows : List Reg → List Row → Bool
  | _,[] => true
  | D,p::ps => headerKind p.2 && (srcs p.2).all (fun q => q∉D) && cleanRows (after D p.2) ps

def finalOut : List Reg → List Row → List Reg
  | D,[] => D
  | D,p::ps => finalOut (after D p.2) ps

theorem walkSame {D s t} (rows : List Row) (h : SameOn D s t) (clean : cleanRows D rows=true)
    (old : legal rows t) : legal rows s ∧ SameOn (finalOut D rows) (walkRows s rows) (walkRows t rows) := by
  induction rows generalizing D s t with
  | nil => exact ⟨trivial,h⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩:=old
    simp only [cleanRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at clean
    have ⟨r,v⟩:=ih (h.compatible p.2 clean.1.1 clean.1.2) clean.2 c
    exact ⟨⟨h.pc.trans a,h.ord _ clean.1.1 clean.1.2 b,r⟩,v⟩

theorem legal_split (s : MachineState) (xs ys : List Row) (h : legal (xs++ys) s) :
    legal xs s ∧ legal ys (walkRows s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩:=h
    exact ⟨⟨a,b,(ih _ c).1⟩,(ih _ c).2⟩

private theorem addi_regs (t : MachineState) (d a q : Reg) (k : BitVec 12) :
    (execInstrBr t (.ADDI d a k)).getReg q=if d=q ∧ d≠.x0 then t.getReg a+signExtend12 k else t.getReg q := by
  simp only [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg]

private theorem bne_regs (t : MachineState) (a b : Reg) (o : BitVec 13) (q : Reg) :
    (execInstrBr t (.BNE a b o)).getReg q=t.getReg q := by
  simp only [execInstrBr];split <;> simp [MachineState.getReg_setPC]

private theorem lui_regs (t : MachineState) (d q : Reg) (k : BitVec 20) :
    (execInstrBr t (.LUI d k)).getReg q=if d=q ∧ d≠.x0 then ((k.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
      else t.getReg q := by
  simp only [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg]

private theorem addi_mem (t : MachineState) (d a : Reg) (k : BitVec 12) : (execInstrBr t (.ADDI d a k)).mem=t.mem := by
  simp only [execInstrBr,mem_of_set,mem_of_reg]
private theorem lui_mem (t : MachineState) (d : Reg) (k : BitVec 20) : (execInstrBr t (.LUI d k)).mem=t.mem := by
  simp only [execInstrBr,mem_of_set,mem_of_reg]
private theorem bne_mem (t : MachineState) (a b : Reg) (o : BitVec 13) : (execInstrBr t (.BNE a b o)).mem=t.mem := by
  simp only [execInstrBr];split <;> simp [mem_of_set]

private theorem lead_pc (s : MachineState) (pc : s.pc=address 0) (nz : s.getReg .x16≠0#64) :
    (walkRows s liveLayoutRows).pc=address 717 ∧ (walkRows s oldLeadRows).pc=address 717 := by
  have z (t : MachineState) : t.getReg .x0=0 := rfl
  constructor <;>
  simp [liveLayoutRows,oldLeadRows,walkRows,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC,pc_of_set,pc,nz,
    z,address] <;> decide

/-- Rows 0, 1, 2, 716 against rows 0, 1, 2, 713, 714, 715, 716: the delivered header has not yet set `s0` and
`s3` and never sets `s2`. -/
theorem lead_same (s : MachineState) (pc : s.pc=address 0) (nz : s.getReg .x16≠0#64) :
    SameOn [.x8,.x18,.x19] (walkRows s liveLayoutRows) (walkRows s oldLeadRows) := by
  have e1 : walkRows s liveLayoutRows=execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.ADDI .x20 .x15 0))
      (.ADDI .x21 .x15 0)) (.BNE .x16 .x0 2856)) (.ADDI .x9 .x12 0) := rfl
  have e2 : walkRows s oldLeadRows=execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr
      (execInstrBr s (.ADDI .x20 .x15 0)) (.ADDI .x21 .x15 0)) (.BNE .x16 .x0 2844)) (.ADDI .x8 .x13 0))
      (.ADDI .x9 .x12 0)) (.LUI .x18 2)) (.LUI .x19 1024) := rfl
  have ⟨p1,p2⟩:=lead_pc s pc nz
  refine ⟨p1.trans p2.symm,?_,?_⟩
  · intro q hq
    rw [e1,e2]
    simp only [addi_regs,bne_regs,lui_regs]
    cases q <;> simp at hq ⊢
  · rw [e1,e2];simp only [addi_mem,bne_mem,lui_mem]

/-- Rows 726..728 of both headers: `s3` (set earlier by the reference) and `s0` catch up; `a2` and `a3` keep the
values the reference overwrites. -/
theorem mid_same (s t : MachineState) (h : SameOn [.x8,.x18,.x19] s t) (x19 : t.getReg .x19=4194304)
    (x8 : t.getReg .x8=t.getReg .x13) :
    SameOn [.x18,.x12,.x13] (walkRows s liveMidRows) (walkRows t oldMidRows) := by
  have e1 : walkRows s liveMidRows=execInstrBr (execInstrBr (execInstrBr s (.LUI .x19 1024)) (.ADDI .x11 .x0 200))
      (.ADDI .x8 .x13 0) := rfl
  have e2 : walkRows t oldMidRows=execInstrBr (execInstrBr (execInstrBr t (.ADDI .x12 .x0 1536))
      (.ADDI .x11 .x0 200)) (.ADDI .x13 .x0 1) := rfl
  have x13 : s.getReg .x13=t.getReg .x13 := h.regs .x13 (by decide)
  have z (u : MachineState) : u.getReg .x0=0 := rfl
  have se0 : signExtend12 (0#12)=(0#64) := by decide
  refine ⟨?_,?_,?_⟩
  · rw [e1,e2];simp only [execInstrBr,pc_of_set,h.pc]
  · intro q hq
    rw [e1,e2]
    simp only [addi_regs,lui_regs]
    by_cases a : q=.x19
    · subst q;simp [x19] <;> decide
    by_cases b : q=.x8
    · subst q;simp [x8,x13,se0]
    have c : q∉[.x8,.x18,.x19] := by simp at hq ⊢;exact ⟨b,hq.1,a⟩
    have := h.regs q c
    cases q <;> simp [z] at a b hq ⊢ <;> exact this
  · rw [e1,e2];simp only [addi_mem,lui_mem];exact h.mem

private theorem setup_x13 (s : MachineState) : (setupPrefix s 15).getReg .x13=s.getReg .x13 := by
  have z (u : MachineState) : u.getReg .x0=0 := rfl
  by_cases empty : s.getReg .x16=0#64 <;>
    simp [setupPrefix,setupInstructions,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC,beq_iff_eq,empty,z]

/-- The reference state at row 726. -/
private theorem old_at_726 (s : MachineState) (pc : s.pc=address 0) (nz : s.getReg .x16≠0#64) :
    let t:=walkRows (walkRows s oldLeadRows) sharedRows
    t.getReg .x19=4194304 ∧ t.getReg .x8=t.getReg .x13 := by
  intro t
  have e : t=execInstrBr ((setupPrefix s 15).setPC (address 725)) (.ADDI .x10 .x0 1024) := by
    show walkRows (walkRows s oldLeadRows) sharedRows=_
    rw [←walk_join,←layout_pieces,walk_join,layout_sem s pc nz];rfl
  obtain ⟨_,_,h8,_,_,h19,_⟩:=setup_registers s
  rw [e]
  simp only [addi_regs,MachineState.getReg_setPC]
  refine ⟨?_,?_⟩
  · simp [h19,LENGTH,LOG_LENGTH]
  · simp [h8,setup_x13]

private theorem full_pieces : headerRows++cursorRows=
    oldLeadRows++(sharedRows++(oldMidRows++(lateRows++keyRows++markRows++cursorRows))) := by
  rw [header_pieces];simp only [List.append_assoc]
private theorem live_pieces : liveHeaderRows=
    liveLayoutRows++(sharedRows++(liveMidRows++(liveLateRows++(keyRows++liveMarkRows)))) := by
  simp only [liveHeaderRows,List.append_assoc]

theorem shared_clean : cleanRows [.x8,.x18,.x19] sharedRows=true := by decide
theorem shared_out : finalOut [.x8,.x18,.x19] sharedRows=[.x8,.x18,.x19] := by decide
theorem late_clean : cleanRows [.x18,.x12,.x13] (lateRows++keyRows++markRows++cursorRows)=true := by decide
theorem late_out : finalOut [.x18,.x12,.x13] (lateRows++keyRows++markRows++cursorRows)=[.x18,.x12,.x13] := by decide
theorem key_clean : cleanRows [.x14,.x25] keyRows=true := by decide
theorem key_out : finalOut [.x14,.x25] keyRows=[.x14,.x25] := by decide

theorem SameOn.chain {D E : List Reg} {s t u : MachineState} (a : SameOn D s t) (b : SameOn E t u) :
    SameOn (D++E) s u :=
  ⟨a.pc.trans b.pc,fun q hq => (a.regs q (fun m => hq (List.mem_append_left _ m))).trans
    (b.regs q (fun m => hq (List.mem_append_right _ m))),a.mem.trans b.mem⟩

private theorem add_regs (t : MachineState) (d a b q : Reg) :
    (execInstrBr t (.ADD d a b)).getReg q=if d=q ∧ d≠.x0 then t.getReg a+t.getReg b else t.getReg q := by
  simp only [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg]
private theorem srli_regs (t : MachineState) (d a q : Reg) (k : BitVec 6) :
    (execInstrBr t (.SRLI d a k)).getReg q=if d=q ∧ d≠.x0 then t.getReg a >>> k.toNat else t.getReg q := by
  simp only [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg]
private theorem add_mem (t : MachineState) (d a b : Reg) : (execInstrBr t (.ADD d a b)).mem=t.mem := by
  simp only [execInstrBr,mem_of_set,mem_of_reg]
private theorem srli_mem (t : MachineState) (d a : Reg) (k : BitVec 6) : (execInstrBr t (.SRLI d a k)).mem=t.mem := by
  simp only [execInstrBr,mem_of_set,mem_of_reg]

/-- Rows 729..732: the delivered rows end where the reference rows end, up to `a4` (which only the reference writes)
and `s9` (which only the delivered rows write, as `s9 = s1`). -/
theorem late_same (u : MachineState) (pc : u.pc=address 729) :
    legal liveLateRows u ∧ SameOn [.x14,.x25] (walkRows u liveLateRows) (walkRows u lateRows) ∧
      (walkRows u liveLateRows).getReg .x25=(walkRows u liveLateRows).getReg .x9 := by
  have e1 : walkRows u liveLateRows=execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.ADDI .x4 .x0 (-1)))
      (.ADD .x17 .x8 .x25)) (.ADDI .x25 .x9 0)) (.SRLI .x1 .x4 48) := rfl
  have e2 : walkRows u lateRows=execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.ADDI .x4 .x0 (-1)))
      (.ADDI .x14 .x8 0)) (.ADD .x17 .x8 .x25)) (.SRLI .x1 .x4 48) := rfl
  have z (v : MachineState) : v.getReg .x0=0 := rfl
  have se0 : signExtend12 (0#12)=(0#64) := by decide
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · simp [liveLateRows,legal,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,address,pc_of_set]
  · rw [e1,e2];simp only [execInstrBr,pc_of_set]
  · intro q hq
    rw [e1,e2]
    simp only [addi_regs,add_regs,srli_regs]
    cases q <;> simp [z] at hq ⊢
  · rw [e1,e2];simp only [addi_mem,add_mem,srli_mem]
  · rw [e1];simp [addi_regs,add_regs,srli_regs,z,se0]

private theorem key_keep (t : MachineState) (k : Reg) (ne : k≠.x31) : (walkRows t keyRows).getReg k=t.getReg k := by
  simp [walkRows,keyRows,execInstrBr,Opening.getReg_setReg,Opening.getReg_setMem,MachineState.getReg_setPC,Ne.symm ne]

theorem live_mark_frame (s : MachineState) (pc : s.pc=address 739) :
    legal liveMarkRows s ∧ (walkRows s liveMarkRows).pc=address 4097 ∧ (walkRows s liveMarkRows).mem=s.mem ∧
      ∀ k, (walkRows s liveMarkRows).getReg k=s.getReg k := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [liveMarkRows,legal,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,address]
    all_goals decide
  · simp [walkRows,liveMarkRows,execInstrBr,pc,address,pc_of_set]
    all_goals decide
  · simp [walkRows,liveMarkRows,execInstrBr,mem_of_set,mem_of_reg]
  · intro k;simp [walkRows,liveMarkRows,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC]

/-- The delivered header ends in the reference header's state, up to `a4`, `s2`, `a2` and `a3`. -/
theorem header_same (s : MachineState) (pc : s.pc=address 0) (nz : s.getReg .x16≠0#64)
    (old : legal (headerRows++cursorRows) s) :
    legal liveHeaderRows s ∧ SameOn ([.x14]++[.x18,.x12,.x13]) (header2 s) (oldHeader2 s) := by
  rw [full_pieces] at old
  obtain ⟨_,o1⟩:=legal_split _ _ _ old
  obtain ⟨o2,o3⟩:=legal_split _ _ _ o1
  obtain ⟨o4,o5⟩:=legal_split _ _ _ o3
  have h1:=lead_same s pc nz
  obtain ⟨l2,h2⟩:=walkSame sharedRows h1 shared_clean o2
  rw [shared_out] at h2
  have ⟨v19,v8⟩:=old_at_726 s pc nz
  have h3:=mid_same _ _ h2 v19 v8
  obtain ⟨l4,h4⟩:=walkSame (lateRows++keyRows++markRows++cursorRows) h3 late_clean o5
  rw [late_out] at h4
  have p726 : (walkRows (walkRows s liveLayoutRows) sharedRows).pc=address 726 := h2.pc.trans o4.1
  have l3 : legal liveMidRows (walkRows (walkRows s liveLayoutRows) sharedRows) := by
    simp [liveMidRows,legal,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,p726,address,pc_of_set]
  have l1 : legal liveLayoutRows s := by
    have z (t : MachineState) : t.getReg .x0=0 := rfl
    simp [liveLayoutRows,legal,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,address,beq_iff_eq,nz,z,
      pc_of_set,Opening.getReg_setReg,MachineState.getReg_setPC,show signExtend13 2856#13=2856#64 by decide]
  have eO : oldHeader2 s=walkRows (walkRows (walkRows (walkRows s oldLeadRows) sharedRows) oldMidRows)
      (lateRows++keyRows++markRows++cursorRows) := by
    show walkRows (walkRows s headerRows) cursorRows=_
    rw [←walk_join,full_pieces,walk_join,walk_join,walk_join]
  have eN : header2 s=walkRows (walkRows (walkRows (walkRows (walkRows (walkRows s liveLayoutRows) sharedRows)
      liveMidRows) liveLateRows) keyRows) liveMarkRows := by
    unfold header2;rw [live_pieces,walk_join,walk_join,walk_join,walk_join,walk_join]
  set u:=walkRows (walkRows (walkRows s liveLayoutRows) sharedRows) liveMidRows with hu
  -- the reference rows from the delivered state at 729
  have l4' : legal (lateRows++(keyRows++(markRows++cursorRows))) u := by simpa only [List.append_assoc] using l4
  obtain ⟨lL,r1⟩:=legal_split _ _ _ l4'
  obtain ⟨lK,r2⟩:=legal_split _ _ _ r1
  obtain ⟨lM,_⟩:=legal_split _ _ _ r2
  have p729 : u.pc=address 729 := lL.1
  obtain ⟨dL,sL,eq25⟩:=late_same u p729
  obtain ⟨dK,sK⟩:=walkSame keyRows sL key_clean lK
  rw [key_out] at sK
  have pA : (walkRows (walkRows u liveLateRows) keyRows).pc=address 739 := sK.pc.trans lM.1
  obtain ⟨dM,mpc,mmem,mregs⟩:=live_mark_frame _ pA
  obtain ⟨bpc,bmem,bregs⟩:=mark_frame (walkRows (walkRows u lateRows) keyRows) lM.1
  obtain ⟨_,cpc,cmem,c25,ckeep⟩:=cursor_step (walkRows (walkRows (walkRows u lateRows) keyRows) markRows) bpc
  have a25 : (walkRows (walkRows u liveLateRows) keyRows).getReg .x25=
      (walkRows (walkRows u liveLateRows) keyRows).getReg .x9 := by
    rw [key_keep _ _ (by decide),key_keep _ _ (by decide)];exact eq25
  have tail : SameOn [.x14] (walkRows (walkRows (walkRows u liveLateRows) keyRows) liveMarkRows)
      (walkRows (walkRows (walkRows (walkRows u lateRows) keyRows) markRows) cursorRows) := by
    refine ⟨mpc.trans cpc.symm,?_,mmem.trans (sK.mem.trans (bmem.symm.trans cmem.symm))⟩
    intro q hq
    rw [mregs]
    by_cases e : q=.x25
    · subst e;rw [c25,bregs,a25];exact sK.regs .x9 (by decide)
    · rw [ckeep q e,bregs];exact sK.regs q (by simp at hq ⊢;exact ⟨hq,e⟩)
  have eR : walkRows u (lateRows++keyRows++markRows++cursorRows)=
      walkRows (walkRows (walkRows (walkRows u lateRows) keyRows) markRows) cursorRows := by
    rw [walk_join,walk_join,walk_join]
  refine ⟨?_,?_⟩
  · rw [live_pieces]
    exact legal_append _ _ _ l1 (legal_append _ _ _ l2 (legal_append _ _ _ l3 (legal_append _ _ _ dL
      (legal_append _ _ _ dK dM))))
  · rw [eN,eO];rw [eR] at h4;exact tail.chain h4

theorem ready_of_same {s t : MachineState} (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (key : BitVec 192)
    (h : SameOn ([.x14]++[.x18,.x12,.x13]) s t) (old : Ready td p key t 0) : Ready td p key s 0 := by
  have gm (a : Word) : s.getMem a=t.getMem a := congrFun h.mem a
  have rr : Regs s 0 (p.card-0) := by
    obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,q,u⟩:=old.toRegs
    constructor <;> rw [h.regs _ (by decide)] <;> assumption
  refine ⟨rr,h.pc.trans old.pc,(h.regs .x21 (by decide)).trans old.dest,fun bad => False.elim (bad rfl),?_,?_,?_,?_,?_⟩
  · intro a lo hi alg;exact (gm _).trans (old.input a lo hi alg)
  · intro e he j hj;exact (gm _).trans (old.table e he j hj)
  · intro j lo hi;exact (gm _).trans (old.keyFrame j lo hi)
  · intro i hi;unfold MachineState.getByte;rw [gm];exact old.marked i hi
  · intro i hi;omega

theorem header_valid (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (nz : 0<p.card) :
    let init:=actual.initialState .opening (td,p)
    legal liveHeaderRows init ∧ Ready td p (keyOf td) (header2 init) 0 := by
  intro init
  have old:=old_header_valid td p nz
  obtain ⟨leg,same⟩:=header_same init rfl (nonempty_count p nz) old.1
  exact ⟨leg,ready_of_same td p _ same old.2⟩

theorem header_run (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (nz : 0<p.card) (fuel : Nat) :
    let s:=actual.initialState .opening (td,p)
    execute openingImage (27+fuel) s true=(do let z ←execute openingImage fuel (header2 s) true;return z.charge 27 0) := by
  intro s
  have run := walk_rows_run _ liveHeaderRows (header_valid td p nz).1 header_fetch fuel true
  rw [show liveHeaderRows.length=27 by decide, show price liveHeaderRows=27 by decide] at run
  exact run

end TwoPermutationPrototype.GroupedOpening.Layout2F
