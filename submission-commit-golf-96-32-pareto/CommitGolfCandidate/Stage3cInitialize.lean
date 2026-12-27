import CommitGolfCandidate.Stage3cRngDraws
import CommitGolfCandidate.Stage3cCode
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The register setup as one straight list (the machine runs it with a detour through the
offset draw after the ninth instruction; the detour leaves the same registers, plus `x30`). -/
def initializeOps : List Instr :=
  [.ADDI .x8 .x10 0,.ADDI .x9 .x11 0,.ADDI .x18 .x12 0,
   .LUI .x6 393216,.ADD .x19 .x18 .x6,.LUI .x6 192,.SLLI .x6 .x6 12,
   .ADD .x24 .x18 .x6,.ADDI .x5 .x0 2,.ADDI .x10 .x19 72,.ADDI .x11 .x0 40,.LUI .x20 2]

def headOps : List Instr :=
  [.ADDI .x8 .x10 0,.ADDI .x9 .x11 0,.ADDI .x18 .x12 0,
   .LUI .x6 393216,.ADD .x19 .x18 .x6,.LUI .x6 192,.SLLI .x6 .x6 12,
   .ADD .x24 .x18 .x6,.ADDI .x5 .x0 2]
def tailOps : List Instr := [.ADDI .x10 .x19 88,.ADDI .x11 .x0 8]
def backOps : List Instr := [.ADDI .x11 .x0 40,.LUI .x20 2]

def start (m : Message) := Artifact.submission.initialState .commit m

def beforeFrom (q : MachineState) :=
  tailOps.foldl execInstrBr (execInstrBr (headOps.foldl execInstrBr q) (.JAL .x0 51808))
theorem before_from_mem (q : MachineState) : (beforeFrom q).mem = q.mem := rfl
/-- Before the offset draw (pc at word 12963). -/
def beforeOffset (m : Message) := beforeFrom (start m)
/-- After the offset draw has been written. -/
def drawnOffset (m : Message) (g : BitVec 64) :=
  writeBits (beforeOffset m) ((beforeOffset m).getReg .x10) g
/-- The machine state at the first pair (pc at word 12). -/
def actualStart (m : Message) (g : BitVec 64) :=
  backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr (drawnOffset m g)
    (.LD .x30 .x10 0)) (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))
/-- The same registers over the untouched initial memory. Pair 0 overwrites the only
doubleword where the two differ. -/
def prepared (m : Message) (g : BitVec 64) : MachineState := withMem (actualStart m g) (start m).mem

set_option maxHeartbeats 12000000 in
private theorem prefix_decode :
    decoded 0 = some (.base (.ADDI .x8 .x10 0)) ∧ decoded 1 = some (.base (.ADDI .x9 .x11 0)) ∧
    decoded 2 = some (.base (.ADDI .x18 .x12 0)) ∧ decoded 3 = some (.base (.LUI .x6 393216)) ∧
    decoded 4 = some (.base (.ADD .x19 .x18 .x6)) ∧ decoded 5 = some (.base (.LUI .x6 192)) ∧
    decoded 6 = some (.base (.SLLI .x6 .x6 12)) ∧ decoded 7 = some (.base (.ADD .x24 .x18 .x6)) ∧
    decoded 8 = some (.base (.ADDI .x5 .x0 2)) ∧ decoded 9 = some (.base (.JAL .x0 51808)) ∧
    decoded 10 = some (.base (.ADDI .x11 .x0 40)) ∧ decoded 11 = some (.base (.LUI .x20 2)) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
private theorem offset_decode :
    decodeInstruction (offsetWord ⟨0,by decide⟩) = some (.base (.ADDI .x10 .x19 88)) ∧
    decodeInstruction (offsetWord ⟨1,by decide⟩) = some (.base (.ADDI .x11 .x0 8)) ∧
    decodeInstruction (offsetWord ⟨2,by decide⟩) = some (.base .ECALL) ∧
    decodeInstruction (offsetWord ⟨3,by decide⟩) = some (.base (.LD .x30 .x10 0)) ∧
    decodeInstruction (offsetWord ⟨4,by decide⟩) = some (.base (.ADDI .x10 .x19 72)) ∧
    decodeInstruction (offsetWord ⟨5,by decide⟩) = some (.base (.JAL .x0 2045328)) := by
  decide +kernel

private theorem head_sites (i : Nat) (bound : i < headOps.length) : Site .commit (0+i) headOps[i] := by
  change i<9 at bound
  have d := prefix_decode
  rw [Nat.zero_add]
  interval_cases i
  · exact decoded_site (by decide) d.1
  · exact decoded_site (by decide) d.2.1
  · exact decoded_site (by decide) d.2.2.1
  · exact decoded_site (by decide) d.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.2.2.2.2.1

private theorem tail_sites (i : Nat) (bound : i < tailOps.length) : Site .commit (12961+i) tailOps[i] := by
  change i<2 at bound
  have d := offset_decode
  interval_cases i
  · exact offset_site (by decide) d.1
  · exact offset_site (by decide) d.2.1

private theorem back_sites (i : Nat) (bound : i < backOps.length) : Site .commit (10+i) backOps[i] := by
  change i<2 at bound
  have d := prefix_decode
  interval_cases i
  · exact decoded_site (by decide) d.2.2.2.2.2.2.2.2.2.2.1
  · exact decoded_site (by decide) d.2.2.2.2.2.2.2.2.2.2.2

private theorem head_straight : ∀ op ∈ headOps, straight op := by
  intro op member
  simp only [headOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> exact ⟨rfl,rfl,rfl⟩

private theorem tail_straight : ∀ op ∈ tailOps, straight op := by
  intro op member
  simp only [tailOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> intro s <;> exact ⟨rfl,rfl,rfl⟩

private theorem back_straight : ∀ op ∈ backOps, straight op := by
  intro op member
  simp only [backOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> intro s <;> exact ⟨rfl,rfl,rfl⟩

private theorem fold_pc (ops : List Instr) (plain : ∀ op ∈ ops, straight op) (s : MachineState) (n : Nat)
    (pc : s.pc = pcAt n) : (ops.foldl execInstrBr s).pc = pcAt (n+ops.length) := by
  induction ops generalizing s n with
  | nil => simpa using pc
  | cons op ops ih =>
    obtain ⟨_,_,inc⟩ := plain op (List.mem_cons_self ..) s
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (fun o h => plain o (List.mem_cons_of_mem _ h)) _ (n+1) (by rw [inc,pc,pc_succ]),
      show n+1+ops.length = n+(ops.length+1) by omega]

private theorem before_regs_generic (s : MachineState) (td : s.getReg .x12 = 4294975488) :
    (beforeFrom s).getReg .x10 = 5905588312 ∧ (beforeFrom s).getReg .x11 = 8 ∧
    (beforeFrom s).getReg .x5 = 2 ∧ (beforeFrom s).getReg .x19 = 5905588224 := by
  have t : s.regs .x12 = 4294975488 := td
  refine ⟨?_,?_,?_,?_⟩ <;> simp [beforeFrom,headOps,tailOps,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,signExtend12,t] <;> rfl

/-- Register values at the offset draw. -/
theorem before_regs (m : Message) :
    (beforeOffset m).getReg .x10 = 5905588312 ∧ (beforeOffset m).getReg .x11 = 8 ∧
    (beforeOffset m).getReg .x5 = 2 ∧ (beforeOffset m).getReg .x19 = 5905588224 :=
  before_regs_generic (start m) rfl

theorem before_pc (m : Message) : (beforeOffset m).pc = pcAt 12963 := by
  have h := fold_pc headOps head_straight (start m) 0 rfl
  have j : (execInstrBr (headOps.foldl execInstrBr (start m)) (.JAL .x0 51808)).pc = pcAt 12961 := by
    change (headOps.foldl execInstrBr (start m)).pc + signExtend21 51808 = _
    rw [h]; decide
  exact fold_pc tailOps tail_straight _ 12961 j

private theorem back_x30 (u : MachineState) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).getReg .x30 = u.getMem (u.getReg .x10 + signExtend12 0) := by
  simp [backOps, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

attribute [local irreducible] writeBits in
theorem offset_loaded (m : Message) (g : BitVec 64) :
    (actualStart m g).getReg .x30 = g := by
  have a : (drawnOffset m g).getReg .x10 = 5905588312 :=
    (writeBits_register _ _ g .x10).trans (before_regs m).1
  have w := write_bits_word (beforeOffset m) 5905588312 (by decide) g
  have addr : (beforeOffset m).getReg .x10 = BitVec.ofNat 64 5905588312 := (before_regs m).1
  have mem : (drawnOffset m g).mem ((drawnOffset m g).getReg .x10 + signExtend12 0) = g := by
    rw [a]; unfold drawnOffset; rw [addr]; exact w
  exact (back_x30 _).trans mem

private theorem chain_mem (u : MachineState) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).mem = u.mem := rfl

private theorem chain_reg (u : MachineState) (r : Reg) (h0 : r ≠ .x0) (h1 : r ≠ .x30) (h2 : r ≠ .x10)
    (h3 : r ≠ .x11) (h4 : r ≠ .x20) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).getReg r = u.getReg r := by
  simp only [backOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h3),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h4)]

private theorem chain_x10 (u : MachineState) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).getReg .x10 = u.getReg .x19 + signExtend12 72 := by
  simp only [backOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x20 ≠ .x10),
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x10),
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x0 ≠ .x10),
    MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0),
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x19)]

private theorem chain_x11 (u : MachineState) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).getReg .x11 = 40 := by
  simp only [backOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x20 ≠ .x11),
    MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0)]
  rfl

private theorem chain_x20 (u : MachineState) :
    (backOps.foldl execInstrBr (execInstrBr (execInstrBr (execInstrBr u (.LD .x30 .x10 0))
      (.ADDI .x10 .x19 72)) (.JAL .x0 2045328))).getReg .x20 = 8192 := by
  simp only [backOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x20 ≠ .x0)]
  rfl

private theorem before_fixed_generic (s : MachineState) (m : s.getReg .x10 = 4096)
    (r : s.getReg .x11 = 4294971392) (t : s.getReg .x12 = 4294975488) (z : s.getReg .x27 = 0) :
    (beforeFrom s).getReg .x8 = 4096 ∧ (beforeFrom s).getReg .x9 = 4294971392 ∧
    (beforeFrom s).getReg .x18 = 4294975488 ∧ (beforeFrom s).getReg .x19 = 5905588224 ∧
    (beforeFrom s).getReg .x24 = 7516200960 ∧ (beforeFrom s).getReg .x27 = 0 := by
  have m' : s.regs .x10 = 4096 := m
  have r' : s.regs .x11 = 4294971392 := r
  have t' : s.regs .x12 = 4294975488 := t
  have z' : s.regs .x27 = 0 := z
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [beforeFrom,headOps,tailOps,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,signExtend12,m',r',t',z'] <;> rfl

theorem before_fixed (m : Message) :
    (beforeOffset m).getReg .x8 = 4096 ∧ (beforeOffset m).getReg .x9 = 4294971392 ∧
    (beforeOffset m).getReg .x18 = 4294975488 ∧ (beforeOffset m).getReg .x19 = 5905588224 ∧
    (beforeOffset m).getReg .x24 = 7516200960 ∧ (beforeOffset m).getReg .x27 = 0 :=
  before_fixed_generic (start m) rfl rfl rfl rfl

/-- The registers the rest of the commit reads, at the first pair. -/
theorem actual_fixed (m : Message) (g : BitVec 64) :
    (actualStart m g).getReg .x8 = 4096 ∧ (actualStart m g).getReg .x9 = 4294971392 ∧
    (actualStart m g).getReg .x18 = 4294975488 ∧ (actualStart m g).getReg .x19 = 5905588224 ∧
    (actualStart m g).getReg .x24 = 7516200960 ∧ (actualStart m g).getReg .x27 = 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := before_fixed m
  have k (r : Reg) (h0 : r ≠ .x0) (h1 : r ≠ .x30) (h2 : r ≠ .x10) (h3 : r ≠ .x11) (h4 : r ≠ .x20) :
      (actualStart m g).getReg r = (beforeOffset m).getReg r :=
    (chain_reg _ r h0 h1 h2 h3 h4).trans (writeBits_register _ _ g r)
  exact ⟨(k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a,
    (k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans b,
    (k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans c,
    (k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans d,
    (k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e,
    (k _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans f⟩

theorem actual_pc (m : Message) (g : BitVec 64) : (actualStart m g).pc = pcAt 12 := by
  have d : (drawnOffset m g).pc = pcAt 12964 := by
    change (beforeOffset m).pc + 4 = _; rw [before_pc]; rfl
  have j : (execInstrBr (execInstrBr (execInstrBr (drawnOffset m g) (.LD .x30 .x10 0)) (.ADDI .x10 .x19 72))
      (.JAL .x0 2045328)).pc = pcAt 10 := by
    change (drawnOffset m g).pc + 4 + 4 + signExtend21 2045328 = _
    rw [d]; decide
  exact fold_pc backOps back_straight _ 10 j

theorem ready_actual (m : Message) (g : BitVec 64) : AtPair (actualStart m g) 0 g := by
  have x19 : (drawnOffset m g).getReg .x19 = 5905588224 :=
    (writeBits_register _ _ g .x19).trans (before_regs m).2.2.2
  have x5 : (drawnOffset m g).getReg .x5 = 2 :=
    (writeBits_register _ _ g .x5).trans (before_regs m).2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, offset_loaded m g⟩
  · rw [actual_pc]; rfl
  · exact (chain_x20 _).trans rfl
  · exact (chain_reg _ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans x5
  · exact chain_x11 _
  · exact (chain_x10 _).trans (by rw [x19]; rfl)

theorem at_pair_mem {s : MachineState} {p : Nat} {g : BitVec 64} (M : Word → Word) (a : AtPair s p g) :
    AtPair (withMem s M) p g := ⟨a.pc, a.counter, a.selector, a.bytes, a.dest, a.offset⟩

theorem ready (m : Message) (g : BitVec 64) : AtPair (prepared m g) 0 g :=
  at_pair_mem (start m).mem (ready_actual m g)

theorem before_valid (m : Message) : randomArgumentsValid (beforeOffset m) = true := by
  simp only [randomArgumentsValid, rangeValid, (before_regs m).1, (before_regs m).2.1]; decide

theorem write_bits_pc {bits : Nat} (s : MachineState) (a : Word) (v : BitVec bits) :
    (writeBits s a v).pc = s.pc + 4 := by unfold writeBits; rfl

def loadState (m : Message) (g : BitVec 64) := execInstrBr (drawnOffset m g) (.LD .x30 .x10 0)
def addState (m : Message) (g : BitVec 64) := execInstrBr (loadState m g) (.ADDI .x10 .x19 72)
def backState (m : Message) (g : BitVec 64) := execInstrBr (addState m g) (.JAL .x0 2045328)

attribute [local irreducible] writeBits in
/-- The machine's prefix: nine setup instructions, the jump to the offset draw, the draw,
the load into `x30`, the jump back and the last two setup instructions. -/
theorem prefix_run (m : Message) (fuel : Nat) :
    execute commitImage (fuel+18) (start m) true =
      (do let g ← Late.drawOffset
          let r ← execute commitImage fuel (actualStart m g) true
          return r.charge 19 0) := by
  have p9 := fold_pc headOps head_straight (start m) 0 rfl
  have p10 : (execInstrBr (headOps.foldl execInstrBr (start m)) (.JAL .x0 51808)).pc = pcAt 12961 := by
    change (headOps.foldl execInstrBr (start m)).pc + signExtend21 51808 = _
    rw [p9]; decide
  have d := prefix_decode
  have t := offset_decode
  have f9 : fetch commitImage (headOps.foldl execInstrBr (start m)) = some (.base (.JAL .x0 51808)) :=
    decoded_site (by decide) d.2.2.2.2.2.2.2.2.2.1 _ p9
  have r1 := execute_linear .commit true headOps 0 (start m) (fuel+9) rfl head_straight head_sites
  have r2 := execute_ordinary_step commitImage _ _ _ (fuel+8) true f9 rfl
  have r3 := execute_linear .commit true tailOps 12961 _ (fuel+6) p10 tail_straight tail_sites
  have bp : (beforeOffset m).pc = pcAt 12963 := before_pc m
  have fe : fetch commitImage (beforeOffset m) = some (.base .ECALL) := offset_site (by decide) t.2.2.1 _ bp
  have r4 : execute commitImage ((fuel+5)+1)
      (tailOps.foldl execInstrBr (execInstrBr (headOps.foldl execInstrBr (start m)) (.JAL .x0 51808))) true =
      (do let g ← Late.drawOffset
          let r ← execute commitImage (fuel+5) (drawnOffset m g) true
          return r.charge 2 0) :=
    offset_call (beforeOffset m) fe (before_regs m).2.2.1 (before_regs m).2.1 (before_valid m) (fuel+5)
  rw [show fuel+18 = (fuel+9)+headOps.length by rfl, r1, show fuel+9 = (fuel+8)+1 by rfl, r2,
    show fuel+8 = (fuel+6)+tailOps.length by rfl, r3, show fuel+6 = (fuel+5)+1 by rfl, r4]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro g
  have up : (drawnOffset m g).pc = pcAt 12964 := by
    unfold drawnOffset; rw [write_bits_pc, bp]; rfl
  have ux10 : (drawnOffset m g).getReg .x10 = 5905588312 := (writeBits_register _ _ g .x10).trans (before_regs m).1
  have vp : (loadState m g).pc = pcAt 12965 := by change (drawnOffset m g).pc + 4 = _; rw [up]; rfl
  have wp : (addState m g).pc = pcAt 12966 := by change (loadState m g).pc + 4 = _; rw [vp]; rfl
  have zp : (backState m g).pc = pcAt 10 := by
    change (addState m g).pc + signExtend21 2045328 = _; rw [wp]; decide
  have fu : fetch commitImage (drawnOffset m g) = some (.base (.LD .x30 .x10 0)) := offset_site (by decide) t.2.2.2.1 _ up
  have fv : fetch commitImage (loadState m g) = some (.base (.ADDI .x10 .x19 72)) :=
    offset_site (by decide) t.2.2.2.2.1 _ vp
  have fw : fetch commitImage (addState m g) = some (.base (.JAL .x0 2045328)) := offset_site (by decide) t.2.2.2.2.2 _ wp
  have ld : ordinaryStep (drawnOffset m g) (.base (.LD .x30 .x10 0)) = some (loadState m g) := by
    have ok : accessValid ((drawnOffset m g).getReg .x10 + signExtend12 0) 8 = true := by rw [ux10]; decide
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, ok, ite_true]; rfl
  have r5 : execute commitImage ((fuel+4)+1) (drawnOffset m g) true =
      (do let r ← execute commitImage (fuel+4) (loadState m g) true; return r.charge 1 0) :=
    execute_ordinary_step commitImage _ _ _ (fuel+4) true fu ld
  have r6 : execute commitImage ((fuel+3)+1) (loadState m g) true =
      (do let r ← execute commitImage (fuel+3) (addState m g) true; return r.charge 1 0) :=
    execute_ordinary_step commitImage _ _ _ (fuel+3) true fv rfl
  have r7 := execute_ordinary_step commitImage _ (addState m g) (backState m g) (fuel+2) true fw
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true]; rfl)
  have r8 : execute commitImage (fuel+2) (backState m g) true =
      (do let r ← execute commitImage fuel (actualStart m g) true; return r.charge 2 0) :=
    execute_linear .commit true backOps 10 (backState m g) fuel zp back_straight back_sites
  rw [show fuel+5 = (fuel+4)+1 by rfl, r5, show fuel+4 = (fuel+3)+1 by rfl, r6,
    show fuel+3 = (fuel+2)+1 by rfl, r7, r8]
  simp [bind_assoc, Execution.charge, instructionCycles, ← Nat.add_assoc, headOps, tailOps]

def draws := (List.range pairCount).mapM fun _=>draw40

/-- Pair 0's tag recovers the offset. -/
def offsetOf (ws : List Draw40) : BitVec 64 :=
  (ws[0]?.getD 0).extractLsb' 128 64 - BitVec.ofNat 64 Late.TAG_BASE

theorem offset_of_tagged (g : BitVec 64) (w : Draw40) (ws : List Draw40) :
    offsetOf (taggedFrom g 0 (w::ws)) = g := by
  simp only [offsetOf, taggedFrom, List.getElem?_cons_zero, Option.getD_some, tagged40_mid, Late.tagOf,
    Nat.mul_zero, Nat.add_zero, BitVec.add_sub_cancel]

def sampled (m : Message) (ws : List Draw40) := applyPairs 0 (prepared m (offsetOf ws)) ws
def sampledActual (m : Message) (g : BitVec 64) (ws : List Draw40) := applyPairs 0 (actualStart m g) ws

attribute [local irreducible] writeBits in
/-- A pair draw overwrites the whole doubleword where the actual and the prepared state differ. -/
theorem first_pair_same (m : Message) (g : BitVec 64) (w : Draw40) :
    randomStep (actualStart m g) w = randomStep (prepared m g) w := by
  let s := actualStart m g
  let A : Nat := 5905588296
  have dest : s.getReg .x10 = BitVec.ofNat 64 A := (ready_actual m g).dest
  have hole : ∀ q, q ≠ BitVec.ofNat 64 A + 16#64 → s.mem q = (start m).mem q := by
    intro q hq
    rw [show (actualStart m g).mem = (drawnOffset m g).mem from chain_mem _]
    unfold drawnOffset
    rw [(before_regs m).1]
    have keep := write_bits_other_word (beforeOffset m) 5905588312 (by decide) g q (by
      intro e; apply hq; rw [e]; decide)
    exact keep.trans (congrFun (before_from_mem (start m)) q)
  exact random_step_mem_congr s (start m).mem A (by decide) dest hole w

attribute [local irreducible] actualStart prepared randomStep in
theorem sampled_eq (m : Message) (g : BitVec 64) (w : Draw40) (ws : List Draw40) :
    sampledActual m g (taggedFrom g 0 (w::ws)) = sampled m (taggedFrom g 0 (w::ws)) := by
  unfold sampled sampledActual
  rw [offset_of_tagged]
  have e : nextPair 0 (actualStart m g) (tagged40 g 0 w) = nextPair 0 (prepared m g) (tagged40 g 0 w) := by
    unfold nextPair
    simp only [show ¬ (0%1024=1023) by decide, if_false]
    exact first_pair_same m g _
  simp only [taggedFrom, applyPairs, e]

theorem commit_sampling (m : Message) (fuel : Nat) :
    execute commitImage (fuel+33579025) (start m) true =
      (do let g←Late.drawOffset;let ws←draws;let r←execute commitImage fuel (sampledActual m g (taggedFrom g 0 ws)) true
          return r.charge 75522066 0) := by
  rw [show fuel+33579025=(fuel+33579007)+18 by omega,prefix_run]
  apply bind_congr; intro g
  have run:=execute_pairs (List.range pairCount) 0 (actualStart m g) (ready_actual m g)
    (by simp only [List.length_range,Nat.zero_add];rfl) fuel
  simp only [List.length_range] at run
  rw [show samplingSteps 0 pairCount=33579007 by decide,show samplingCycles 0 pairCount=75522047 by decide] at run
  rw [run]
  simp [draws,sampledActual,bind_assoc,Execution.charge,←Nat.add_assoc]

end CommitGolfCandidate.Chained.BinaryMachine
