import CommitGolfCandidate.W64Contract
import CommitGolfCandidate.Layout2FusedHeader

set_option pp.maxSteps 180

-- W64OpenLoader
namespace CommitGolfCandidate.W64.OpenLoader
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
attribute [local irreducible] ArtifactEncoding.decode

private def load (sizes : Sizes) (layout : Layout) (data_ : List Byte)
    (td : BitVec (8*sizes.trapdoor)) (p : Positions) : MachineState :=
  let canonical : Submission := ⟨sizes,layout,fun _ => ⟨[],data_⟩,fun _ => 0⟩
  canonical.initialState .opening (td,p)

private theorem fields (a : Submission) (td : BitVec (8*a.sizes.trapdoor)) (p : Positions) :
    a.initialState .opening (td,p)=load a.sizes a.layout (a.image .opening).data td p := rfl

private theorem same_data : (Artifact.submission.image .opening).data=(K1Artifact.submission.image .opening).data :=
  congrArg (ArtifactEncoding.decode 8) (show Artifact.openingData=K1Artifact.openingData from rfl)

private def fixedLoad (td : TD) (p : Positions) (bytes : List Byte) :=
  load ⟨5100273664,8959041024⟩ ⟨4096,4294971392,4294971424,9395245088,9529462880,13824430176⟩ bytes td p

theorem eq (td : TD) (p : Positions) :
    W64.actual.initialState .opening (td,p)=K1Artifact.submission.initialState .opening (td,p) := by
  have a : W64.actual.initialState .opening (td,p)=fixedLoad td p (W64.actual.image .opening).data :=
    fields W64.actual td p
  have b : K1Artifact.submission.initialState .opening (td,p)=fixedLoad td p (K1Artifact.submission.image .opening).data :=
    fields K1Artifact.submission td p
  exact a.trans ((congrArg (fixedLoad td p) same_data).trans b.symm)

end CommitGolfCandidate.W64.OpenLoader

-- W64WriterFrame
namespace CommitGolfCandidate.W64.WriterFrame
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000

abbrev first (s : MachineState) := execInstrBr s (.ADDI .x20 .x15 0)

def visible (a : Word) := a.toNat%8=0 ∧ (a.toNat<80 ∨ 352≤ a.toNat)

structure Rel (s t : MachineState) : Prop where
  pc : s.pc=t.pc
  regs : ∀ q : Reg, s.getReg q=t.getReg q
  mem : ∀ a : Word, visible a → s.getMem a=t.getMem a

theorem Rel.atPC {s t} (h : Rel s t) (p : Word) : Rel (s.setPC p) (t.setPC p) :=
  ⟨rfl,h.regs,h.mem⟩

theorem Rel.atReg {s t} (h : Rel s t) (d : Reg) (v : Word) : Rel (s.setReg d v) (t.setReg d v) := by
  refine ⟨by cases d <;> exact h.pc,?_,?_⟩
  · intro q;simp only [Opening.getReg_setReg,h.regs]
  · intro a ha;simpa only [MachineState.getMem_setReg] using h.mem a ha

theorem Rel.atMem {s t} (h : Rel s t) (dst v : Word) : Rel (s.setMem dst v) (t.setMem dst v) := by
  refine ⟨h.pc,fun q => (Opening.getReg_setMem s dst v q).trans ((h.regs q).trans (Opening.getReg_setMem t dst v q).symm),?_⟩
  intro a ha
  by_cases eq : a=dst
  · subst a;simp
  · exact (MachineState.getMem_setMem_ne eq).trans ((h.mem a ha).trans (MachineState.getMem_setMem_ne eq).symm)

/-- The donor header only reads memory through its three aligned key loads. -/
def Safe (s : MachineState) : Instr → Prop
  | .LD _ base off => visible (s.getReg base+signExtend12 off)
  | .ADDI .. | .ADD .. | .SUB .. | .LUI .. | .SLLI .. | .SRLI .. | .JAL .. | .BNE .. | .SD .. => True
  | _ => False

theorem compatible {s t} (h : Rel s t) (op : Instr) (safe : Safe t op) :
    Rel (execInstrBr s op) (execInstrBr t op) := by
  cases op <;> simp only [Safe] at safe <;> try contradiction
  all_goals simp only [execInstrBr,h.regs,h.pc]
  all_goals first
    | exact (h.atReg _ _).atPC _
    | exact (h.atMem _ _).atPC _
    | (split <;> exact h.atPC _)
    | (rw [h.mem _ safe];exact (h.atReg _ _).atPC _)

theorem ord {s t} (h : Rel s t) (op : Instr) (safe : Safe t op)
    (old : ordinaryStep t (.base op)=some (execInstrBr t op)) :
    ordinaryStep s (.base op)=some (execInstrBr s op) := by
  have eq : memoryArgumentsValid s op=memoryArgumentsValid t op := by
    cases op <;> simp [memoryArgumentsValid,memAccess,h.regs]
  have plainOp : plain op=true := by cases op <;> simp [plain,Safe] at *
  exact (ord_iff _ _ plainOp).2 (eq.trans ((ord_iff _ _ plainOp).1 old))

def safeRows : List Row → MachineState → Prop
  | [],_ => True
  | p::ps,s => Safe s p.2 ∧ safeRows ps (execInstrBr s p.2)

theorem walk {s t : MachineState} (rows : List Row) (h : Rel s t) (safe : safeRows rows t) (old : legal rows t) :
    legal rows s ∧ Rel (walkRows s rows) (walkRows t rows) := by
  induction rows generalizing s t with
  | nil => exact ⟨trivial,h⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩:=old
    have ⟨r,v⟩:=ih (compatible h p.2 safe.1) safe.2 c
    exact ⟨⟨h.pc.trans a,ord h _ safe.1 b,r⟩,v⟩

end CommitGolfCandidate.W64.WriterFrame

-- W64WriterRelOn: the handoff relation up to registers the donor header overwrites before reading
namespace CommitGolfCandidate.W64.WriterFrame
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2F (cursorRows)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000

/-- `Rel` except on the registers in `D`. -/
structure RelOn (D : List Reg) (s t : MachineState) : Prop where
  pc : s.pc=t.pc
  regs : ∀ q : Reg, q∉D → s.getReg q=t.getReg q
  mem : ∀ a : Word, visible a → s.getMem a=t.getMem a

/-- Registers an instruction of the donor header reads. -/
def srcs : Instr → List Reg
  | .ADDI _ a _ | .SLLI _ a _ | .SRLI _ a _ | .LD _ a _ => [a]
  | .ADD _ a b | .SUB _ a b | .BNE a b _ | .SD a b _ => [a,b]
  | _ => []

/-- Registers an instruction of the donor header writes. -/
def dsts : Instr → List Reg
  | .ADDI d _ _ | .SLLI d _ _ | .SRLI d _ _ | .LD d _ _ | .ADD d _ _ | .SUB d _ _ | .LUI d _ | .JAL d _ => [d]
  | _ => []

theorem RelOn.mono {D E : List Reg} {s t} (h : RelOn D s t) (sub : ∀ q, q∉E → q∉D) : RelOn E s t :=
  ⟨h.pc,fun q hq => h.regs q (sub q hq),h.mem⟩

theorem RelOn.atPC {D s t} (h : RelOn D s t) (p : Word) : RelOn D (s.setPC p) (t.setPC p) :=
  ⟨rfl,fun q hq => by simpa only [MachineState.getReg_setPC] using h.regs q hq,h.mem⟩

theorem RelOn.atReg {D s t} (h : RelOn D s t) (d : Reg) (v : Word) :
    RelOn (D.filter (fun q => q∉[d])) (s.setReg d v) (t.setReg d v) := by
  refine ⟨by cases d <;> exact h.pc,?_,?_⟩
  · intro q hq
    rw [Opening.getReg_setReg,Opening.getReg_setReg]
    by_cases e : d=q
    · subst e
      by_cases z : d=.x0
      · subst z;rfl
      · simp [z]
    · simp only [e,false_and,ite_false]
      exact h.regs q (fun m => hq (List.mem_filter.mpr ⟨m,by simpa using Ne.symm e⟩))
  · intro a ha;simpa only [MachineState.getMem_setReg] using h.mem a ha

theorem RelOn.atMem {D s t} (h : RelOn D s t) (dst v : Word) : RelOn D (s.setMem dst v) (t.setMem dst v) := by
  refine ⟨h.pc,fun q hq => (Opening.getReg_setMem s dst v q).trans ((h.regs q hq).trans (Opening.getReg_setMem t dst v q).symm),?_⟩
  intro a ha
  by_cases eq : a=dst
  · subst a;simp
  · exact (MachineState.getMem_setMem_ne eq).trans ((h.mem a ha).trans (MachineState.getMem_setMem_ne eq).symm)

private theorem keep_all (D : List Reg) (q : Reg) (h : q∉D.filter (fun q => q∉([] : List Reg))) : q∉D := by
  simpa using h

theorem RelOn.compatible {D s t} (h : RelOn D s t) (op : Instr) (safe : Safe t op) (clean : ∀ q∈srcs op, q∉D) :
    RelOn (D.filter (fun q => q∉dsts op)) (execInstrBr s op) (execInstrBr t op) := by
  have r (q : Reg) (m : q∈srcs op) : s.getReg q=t.getReg q := h.regs q (clean q m)
  cases op <;> simp only [Safe] at safe <;> try contradiction
  all_goals simp only [srcs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at r
  all_goals simp only [dsts]
  all_goals simp only [execInstrBr]
  · rw [r.1,r.2,h.pc];exact (h.atReg _ _).atPC _
  · rw [r.1,r.2,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.pc];exact (h.atReg _ _).atPC _
  · rw [h.pc];exact (h.atReg _ _).atPC _
  · rw [r,h.mem _ safe,h.pc];exact (h.atReg _ _).atPC _
  · rw [r.1,r.2,h.pc];exact ((h.atMem _ _).atPC _).mono (keep_all D)
  · rw [r.1,r.2,h.pc];split <;> exact (h.atPC _).mono (keep_all D)
  · rw [h.pc];exact (h.atReg _ _).atPC _

theorem RelOn.ord {D s t} (h : RelOn D s t) (op : Instr) (safe : Safe t op) (clean : ∀ q∈srcs op, q∉D)
    (old : ordinaryStep t (.base op)=some (execInstrBr t op)) :
    ordinaryStep s (.base op)=some (execInstrBr s op) := by
  have r (q : Reg) (m : q∈srcs op) : s.getReg q=t.getReg q := h.regs q (clean q m)
  have eq : memoryArgumentsValid s op=memoryArgumentsValid t op := by
    cases op <;> simp only [Safe] at safe <;> try contradiction
    all_goals simp only [srcs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at r
    all_goals simp [memoryArgumentsValid,memAccess,r]
  have plainOp : plain op=true := by cases op <;> simp [plain,Safe] at *
  exact (ord_iff _ _ plainOp).2 (eq.trans ((ord_iff _ _ plainOp).1 old))

/-- The registers left out of the relation after a row. -/
def after (D : List Reg) (op : Instr) := D.filter (fun q => q∉dsts op)

/-- Every row reads only related registers. -/
def cleanRows : List Reg → List Row → Bool
  | _,[] => true
  | D,p::ps => (srcs p.2).all (fun q => q∉D) && cleanRows (after D p.2) ps

def finalOut : List Reg → List Row → List Reg
  | D,[] => D
  | D,p::ps => finalOut (after D p.2) ps

theorem walkOn {D s t} (rows : List Row) (h : RelOn D s t) (safe : safeRows rows t) (clean : cleanRows D rows=true)
    (old : legal rows t) : legal rows s ∧ RelOn (finalOut D rows) (walkRows s rows) (walkRows t rows) := by
  induction rows generalizing D s t with
  | nil => exact ⟨trivial,h⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩:=old
    simp only [cleanRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at clean
    have ⟨r,v⟩:=ih (h.compatible p.2 safe.1 clean.1) safe.2 clean.2 c
    exact ⟨⟨h.pc.trans a,h.ord _ safe.1 clean.1 b,r⟩,v⟩

theorem legal_split (s : MachineState) (xs ys : List Row) (h : legal (xs++ys) s) :
    legal xs s ∧ legal ys (walkRows s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩:=h
    exact ⟨⟨a,b,(ih _ c).1⟩,(ih _ c).2⟩

theorem safe_split (s : MachineState) (xs ys : List Row) (h : safeRows (xs++ys) s) :
    safeRows ys (walkRows s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ h.2

/-- Donor rows 0, 1, 2, 713..731, which W64 does not execute (its prologue and epilogue do their live work)… -/
abbrev headRows := (headerRows++cursorRows).take 23
/-- …and donor rows 733..739 and 4096, which W64 executes from its epilogue's jump. -/
abbrev tailRows := (headerRows++cursorRows).drop 23

theorem head_rows : headRows=[(0,.ADDI .x20 .x15 0),(1,.ADDI .x21 .x15 0),(2,.BNE .x16 .x0 2844),
    (713,.ADDI .x8 .x13 0),(714,.ADDI .x9 .x12 0),(715,.LUI .x18 2),(716,.LUI .x19 1024),
    (717,.LUI .x6 131072),(718,.ADD .x24 .x9 .x6),(719,.SLLI .x6 .x6 3),(720,.ADD .x22 .x24 .x6),
    (721,.ADDI .x23 .x0 1),(722,.SLLI .x25 .x16 3),(723,.LUI .x26 1),(724,.ADDI .x27 .x0 256),
    (725,.ADDI .x10 .x0 1024),(726,.ADDI .x12 .x0 1536),(727,.ADDI .x11 .x0 200),(728,.ADDI .x13 .x0 1),
    (729,.ADDI .x4 .x0 4095),(730,.ADDI .x14 .x8 0),(731,.ADD .x17 .x8 .x25),(732,.SRLI .x1 .x4 48)] := rfl

/-- The donor's state at row 733. -/
def pre6 (s : MachineState) := walkRows s headRows

theorem pre6_pc (s : MachineState) (pc : s.pc=address 0) (nz : s.getReg .x16≠0#64) : (pre6 s).pc=address 733 := by
  have z (t : MachineState) : t.getReg .x0=0 := rfl
  rw [pre6,head_rows]
  simp [walkRows,execInstrBr,Opening.getReg_setReg,MachineState.getReg_setPC,pc_of_set,pc,nz,z,address] <;> decide

theorem pre6_mem (s : MachineState) : (pre6 s).mem=s.mem := by
  rw [pre6,head_rows]
  simp only [walkRows,List.foldl_cons,List.foldl_nil,execInstrBr,mem_of_set,mem_of_reg]
  split <;> simp only [mem_of_set,mem_of_reg]

private theorem bne_regs (t : MachineState) (a b : Reg) (o : BitVec 13) (q : Reg) :
    (execInstrBr t (.BNE a b o)).getReg q=t.getReg q := by
  simp only [execInstrBr];split <;> simp [MachineState.getReg_setPC]

/-- The donor's registers at row 732 (other than `x18`, which row 715 sets and nothing reads before the loop writes it). -/
def at732 (s : MachineState) (q : Reg) : Word :=
  if q=.x20 ∨ q=.x21 then s.getReg .x15 else if q=.x8 then s.getReg .x13 else
  if q=.x9 then s.getReg .x12 else if q=.x19 then 4194304 else if q=.x6 then 4294967296 else
  if q=.x24 then s.getReg .x12+536870912 else if q=.x22 then s.getReg .x12+536870912+4294967296 else
  if q=.x23 then 1 else if q=.x25 then s.getReg .x16 <<< (3:Nat) else
  if q=.x26 then 4096 else if q=.x27 then 256 else if q=.x10 then 1024 else if q=.x12 then 1536 else
  if q=.x11 then 200 else if q=.x13 then 1 else if q=.x4 then 18446744073709551615 else
  if q=.x1 then 65535 else
  if q=.x14 then s.getReg .x13 else if q=.x17 then s.getReg .x13+(s.getReg .x16 <<< (3:Nat)) else s.getReg q

theorem pre6_regs (s : MachineState) (q : Reg) (h : q≠.x18) : (pre6 s).getReg q=at732 s q := by
  have e : pre6 s=walkRows (execInstrBr (execInstrBr (execInstrBr s
      (.ADDI .x20 .x15 0)) (.ADDI .x21 .x15 0)) (.BNE .x16 .x0 2844)) (headRows.drop 3) := by rw [pre6,head_rows];rfl
  have e2 : ∀ t : MachineState, walkRows t (headRows.drop 3)=
      execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr
      (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr
      (execInstrBr (execInstrBr t (.ADDI .x8 .x13 0)) (.ADDI .x9 .x12 0)) (.LUI .x18 2)) (.LUI .x19 1024))
      (.LUI .x6 131072)) (.ADD .x24 .x9 .x6)) (.SLLI .x6 .x6 3)) (.ADD .x22 .x24 .x6)) (.ADDI .x23 .x0 1))
      (.SLLI .x25 .x16 3)) (.LUI .x26 1)) (.ADDI .x27 .x0 256)) (.ADDI .x10 .x0 1024)) (.ADDI .x12 .x0 1536))
      (.ADDI .x11 .x0 200)) (.ADDI .x13 .x0 1)) (.ADDI .x4 .x0 4095)) (.ADDI .x14 .x8 0)) (.ADD .x17 .x8 .x25)) (.SRLI .x1 .x4 48) := by
    intro t;rw [head_rows];rfl
  have z (t : MachineState) : t.getReg .x0=0 := rfl
  rw [e,e2]
  generalize hb : execInstrBr (execInstrBr (execInstrBr s (.ADDI .x20 .x15 0)) (.ADDI .x21 .x15 0)) (.BNE .x16 .x0 2844)=b
  have b20 : b.getReg .x20=s.getReg .x15 := by
    rw [←hb,bne_regs];simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,signExtend12]
  have b21 : b.getReg .x21=s.getReg .x15 := by
    rw [←hb,bne_regs];simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,signExtend12]
  have bq : ∀ r : Reg, r≠.x20 → r≠.x21 → b.getReg r=s.getReg r := by
    intro r a c;rw [←hb,bne_regs];simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,Ne.symm a,Ne.symm c]
  cases q <;> simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,at732,b20,b21,z,
    bq .x12 (by decide) (by decide),bq .x13 (by decide) (by decide),bq .x16 (by decide) (by decide),signExtend12] at h ⊢ <;>
    first | rfl | decide | (apply bq <;> decide) | skip

/-- The registers W64 leaves out of the relation at row 733: the loop's scratch, stride, pair base and end pointer, and
`s2`, which donor row 715 sets to 8192 and nothing reads before the loop writes it; and `a4`, which donor row 730
sets to `s0` but which neither the remaining header rows nor the writer's invariant `Ready` reads.
The first position has no incoming carry (x4) and writes x12 and x13 before its first call. -/
abbrev dirty : List Reg := [.x18,.x7,.x28,.x29,.x30,.x31,.x14,.x1,.x3,.x6,.x16,.x25,.x4,.x12,.x13]

/-- The registers `RelOn` leaves out after donor rows 733..739 and 4096..4099: none of them is in `Ready`. -/
abbrev outAfter : List Reg := [.x18,.x7,.x28,.x29,.x30,.x14,.x1,.x3,.x6,.x16,.x4,.x12,.x13]

theorem tail_clean : cleanRows dirty tailRows=true := by decide
theorem tail_out : finalOut dirty tailRows=outAfter := by decide

end CommitGolfCandidate.W64.WriterFrame
