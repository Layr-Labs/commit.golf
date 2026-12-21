import CommitGolfCandidate.Stage3cOpenInitial
import CommitGolfCandidate.Stage3cTagStore
import CommitGolfCandidate.Stage3cMemory
import CommitGolfCandidate.Stage3cMaskMemory

/-! On the batch path only the low 152 bits of each salt are emitted; the zero byte and the
32-bit tag that complete an honest salt are public. Before emitting, the record clears the tag
word and byte 19 in the trapdoor copy, so the emitter reads a zero-padded 152-bit value for
every trapdoor. The batch invariant therefore tracks only the low 19 bytes of each salt. -/
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolfCandidate.Late (Levels SaltTape)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def lowSalt (salt : SaltTape) (i : Index) : BitVec 152 := (salt i).extractLsb' 0 152

structure BatchSources (s : MachineState) (xs : List Index) (tree : Levels) (salt : SaltTape) : Prop where
  index : ∀ r < xs.length, wordAt s (indexBase+8*r)=BitVec.ofNat 64 (ix xs r).val
  node : ∀ d ≤ LOG_LENGTH, ∀ j < levelCount d, readBuffer s (nodeAddress d j) 32 = Late.node tree d j
  salts : ∀ i : Index, readBuffer s (saltAddress i) 19 = lowSalt salt i

theorem Sources.batch {s xs tree salt} (src : Sources s xs tree salt) : BatchSources s xs tree salt := by
  refine ⟨src.index,src.node,fun i=>?_⟩
  have h := read_buffer_slice s (saltAddress i) 24 0 19 (by decide)
  rw [Nat.add_zero,src.salts i] at h
  exact h.symm

theorem BatchSources.after {s t : MachineState} {xs : List Index} {tree : Levels} {salt : SaltTape}
    (src : BatchSources s xs tree salt) (size : xs.length≤LENGTH) (a n : Nat)
    (changeMem : Outside s t a n) (high : proofBase≤a) (al : a%8=0) (nl : n%8=0) : BatchSources t xs tree salt := by
  have cap : xs.length≤16777216 := size
  constructor
  · intro r hr
    apply (changeMem _ (by unfold indexBase MEMORY_BYTES;omega) (by unfold indexBase;omega)
      (Or.inl (by unfold proofBase at high; unfold indexBase;omega))).trans (src.index r hr)
  · intro d hd j hj
    have e := (node_ok d j hj).2.1; unfold tdEnd at e
    exact (outside_read changeMem al nl _ _ (by unfold MEMORY_BYTES;omega)
      (Or.inl (by unfold proofBase at high;omega))).trans (src.node d hd j hj)
  · intro i
    have e := (salt_ok i).2.1; unfold tdEnd at e
    exact (outside_read changeMem al nl _ _ (by unfold MEMORY_BYTES;omega)
      (Or.inl (by unfold proofBase at high;omega))).trans (src.salts i)

theorem BatchSources.after_low {s t xs tree salt} (src : BatchSources s xs tree salt) (size : xs.length≤LENGTH)
    (a n : Nat) (outside : Outside s t a n) (low : a+n≤tdBase) (aligned : a%8=0) (len : n%8=0) :
    BatchSources t xs tree salt := by
  have bound : xs.length≤16777216:=size
  constructor
  · intro r hr;exact (outside _ (by unfold indexBase MEMORY_BYTES;omega) (by unfold indexBase;omega)
      (Or.inr (by unfold indexBase tdBase at *;omega))).trans (src.index r hr)
  · intro d hd j hj;obtain ⟨lo,up,_⟩:=node_ok d j hj
    exact (outside_read outside aligned len _ 32 (up.trans (by decide)) (Or.inr (low.trans lo))).trans (src.node d hd j hj)
  · intro i;obtain ⟨lo,up,_⟩:=salt_ok i
    exact (outside_read outside aligned len _ 19 (by have := up.trans (by decide : tdEnd ≤ MEMORY_BYTES); omega) (Or.inr (low.trans lo))).trans (src.salts i)

theorem BatchSources.same_mem {s t : MachineState} {xs tree salt} (src : BatchSources s xs tree salt) (eq : t.mem=s.mem) :
    BatchSources t xs tree salt := by
  constructor
  · intro r hr;simpa only [wordAt,MachineState.getMem,eq] using src.index r hr
  · exact fun d hd j hj => (read_congr_mem _ _ _ _ eq).trans (src.node d hd j hj)
  · exact fun i => (read_congr_mem _ _ _ _ eq).trans (src.salts i)

/-- The memory after the batch path clears a salt slot's top five bytes: the tag word at
`+20` and byte `+19`, both inside the doubleword at `saltAddress i + 16`. -/
private theorem tail_word_mem {t u : MachineState} (same : t.mem=u.mem) (A : Word) (v : BitVec 32) :
    (t.setWord32 A v).mem=(u.setWord32 A v).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [same]

def zeroTail (u : MachineState) (i : Index) : MachineState :=
  (u.setWord32 (W (saltAddress i+20)) 0).setByte (W (saltAddress i+19)) 0

theorem zero_tail_mem {t u : MachineState} (same : t.mem=u.mem) (i : Index) :
    (zeroTail t i).mem=(zeroTail u i).mem := by
  unfold zeroTail MachineState.setByte MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [same]

/-- Zeroing the tag word and byte 19 touches only the doubleword at `saltAddress i + 16`. -/
theorem zero_tag_outside (u : MachineState) (i : Index) :
    Outside u (zeroTail u i) (saltAddress i+16) 8 := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  intro a inside aa away
  have dw : ∀ k, k < 8 → alignToDword (W (saltAddress i+16+k))=W (saltAddress i+16) := by
    intro k hk
    unfold W; rw [align_nat _ (by omega)]; congr 1; omega
  have ne : W a≠W (saltAddress i+16) := by
    intro eq;have h:=congrArg BitVec.toNat eq
    change a<2^36 at inside
    simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a<2^64 by omega),
      Nat.mod_eq_of_lt (show saltAddress i+16<2^64 by omega)] at h;omega
  have n20 : W a≠alignToDword (W (saltAddress i+20)) := by
    rw [show saltAddress i+20=saltAddress i+16+4 by omega, dw 4 (by decide)]; exact ne
  have n19 : W a≠alignToDword (W (saltAddress i+19)) := by
    rw [show saltAddress i+19=saltAddress i+16+3 by omega, dw 3 (by decide)]; exact ne
  unfold zeroTail wordAt
  simp only [MachineState.setByte]
  exact (MachineState.getMem_setMem_ne n19).trans (MachineState.getMem_setMem_ne n20)

theorem zero_tail_byte (u : MachineState) (i : Index) (j : Nat) (hj : j < 24) :
    (zeroTail u i).getByte (W (saltAddress i+j)) =
      if j < 19 then u.getByte (W (saltAddress i+j)) else 0 := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  unfold zeroTail
  rw [set_byte_read]
  by_cases e : j = 19
  · subst e; rw [if_pos rfl, if_neg (by omega)]
  · have ne : W (saltAddress i+j) ≠ W (saltAddress i+19) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show saltAddress i+j<2^64 by omega),
        Nat.mod_eq_of_lt (show saltAddress i+19<2^64 by omega)] at this; omega
    rw [if_neg ne]
    unfold W
    rw [sw_byte _ _ _ _ (by omega) (by omega) (by omega)]
    by_cases c : j < 19
    · rw [if_neg (by omega), if_pos c]
    · rw [if_pos (by omega), if_neg c]; simp

theorem zero_tag_low (u : MachineState) (i : Index) :
    readBuffer (zeroTail u i) (saltAddress i) 19 = readBuffer u (saltAddress i) 19 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat _)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have := zero_tail_byte u i j (by omega)
  rw [if_pos hj'] at this
  unfold W at this
  rw [this]

theorem tail_salt_byte (y : BitVec 152) (j : Nat) (hj : j < 24) :
    (0#40 ++ y).extractLsb' (8*j) 8 = if j < 19 then y.extractLsb' (8*j) 8 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  by_cases c : j < 19
  · rw [if_pos c]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
      show 8*j+b < 152 by omega, ite_true]
  · rw [if_neg c]
    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_append,
      show ¬ (8*j+b < 152) by omega, ite_false, BitVec.getLsbD_zero]
    simp

/-- After zeroing, the full 24-byte salt slot reads as the zero-padded low salt. -/
theorem zero_tag_read (u : MachineState) (i : Index) (salt : SaltTape)
    (low : readBuffer u (saltAddress i) 19 = lowSalt salt i) :
    readBuffer (zeroTail u i) (saltAddress i) 24 = 0#40 ++ lowSalt salt i := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  suffices key : readBuffer (zeroTail u i) (saltAddress i) 24 =
      (0#40 ++ lowSalt salt i).extractLsb' (8*0) (8*24) by
    rw [key]; exact BitVec.extractLsb'_eq_self
  apply read_serialized_slice (value := 0#40 ++ lowSalt salt i) (offset := 0)
  intro j hj
  rw [Nat.zero_add, tail_salt_byte _ j hj]
  have := zero_tail_byte u i j hj
  unfold W at this
  rw [this]
  by_cases c : j < 19
  · rw [if_pos c, if_pos c, ← low, read_buffer_byte u _ 19 j c]
  · rw [if_neg c, if_neg c]

def tagCall : Instr := .JAL .x7 3208
def tagZero : Instr := .SW .x10 .x0 20
def byteZero : Instr := .SB .x10 .x0 19
def tagReturn : Instr := .JALR .x0 .x7 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The batch path jumps to a three-word tail appended to the opening image: it clears the tag
word and byte 19 of the salt slot, then returns through `x7`. -/
theorem zero_tag_run (u : MachineState) (i : Index) (pc : u.pc=pcAt 137)
    (ptr : u.getReg .x10=W (saltAddress i)) :
    ∃ t, Runs u t 4 4 ∧ t.pc=pcAt 138 ∧ t.mem=(zeroTail u i).mem ∧
      ∀ r, r ≠ .x7 → t.getReg r=u.getReg r := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  let t1 := execInstrBr u tagCall
  have t1pc : t1.pc=pcAt 939 := by change u.pc+signExtend21 3208=_; rw [pc]; rfl
  have t1x10 : t1.getReg .x10=W (saltAddress i) := by
    change ((u.setReg .x7 (u.pc+4)).setPC _).getReg .x10=_
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact ptr
  have t1x7 : t1.getReg .x7=pcAt 138 := by
    change ((u.setReg .x7 (u.pc+4)).setPC _).getReg .x7=_
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), pc]; rfl
  have t1regs : ∀ r, r ≠ .x7 → t1.getReg r=u.getReg r := by
    intro r hr
    change ((u.setReg .x7 (u.pc+4)).setPC _).getReg r=_
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have t1mem : t1.mem=u.mem := rfl
  let t2 := execInstrBr t1 tagZero
  have dst : t1.getReg .x10+signExtend12 20=W (saltAddress i+20) := by
    rw [t1x10];exact (BitVec.ofNat_add ..).symm
  have ok2 : memoryArgumentsValid t1 tagZero=true := by
    change accessValid (t1.getReg .x10+signExtend12 20) 4=true;rw [dst]
    apply access_ok <;> first | omega | (change _≤2^36;omega)
  have t2pc : t2.pc=pcAt 940 := by change t1.pc+4=_; rw [t1pc]; rfl
  have t2regs : ∀ r, t2.getReg r=t1.getReg r := fun r => MachineState.getReg_setPC.trans rfl
  have t2mem : t2.mem=(u.setWord32 (W (saltAddress i+20)) 0).mem := by
    change (t1.setWord32 (t1.getReg .x10+signExtend12 20) ((t1.getReg .x0).truncate 32)).mem=_
    rw [dst]; exact tail_word_mem t1mem _ _
  let t3 := execInstrBr t2 byteZero
  have dst3 : t2.getReg .x10+signExtend12 19=W (saltAddress i+19) := by
    rw [t2regs, t1x10];exact (BitVec.ofNat_add ..).symm
  have ok3 : memoryArgumentsValid t2 byteZero=true := by
    change accessValid (t2.getReg .x10+signExtend12 19) 1=true;rw [dst3]
    simp only [accessValid, rangeValid, W, BitVec.toNat_ofNat, Nat.mod_one, decide_eq_true_eq,
      Bool.and_eq_true, show MEMORY_BYTES = 2^36 from rfl]
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, trivial⟩
  have t3pc : t3.pc=pcAt 941 := by change t2.pc+4=_; rw [t2pc]; rfl
  have t3regs : ∀ r, t3.getReg r=t1.getReg r := fun r => MachineState.getReg_setPC.trans (t2regs r)
  have t3mem : t3.mem=(zeroTail u i).mem := by
    change (t2.setByte (t2.getReg .x10+signExtend12 19) ((t2.getReg .x0).truncate 8)).mem=_
    rw [dst3, show (t2.getReg .x0).truncate 8 = (0 : BitVec 8) from rfl]
    unfold zeroTail MachineState.setByte MachineState.setMem MachineState.getMem
    rw [t2mem]
  let t4 := execInstrBr t3 tagReturn
  have t4pc : t4.pc=pcAt 138 := by
    change ((t3.getReg .x7 + signExtend12 0) &&& ~~~1#64)=_
    rw [t3regs, t1x7]; rfl
  have c1 : Site .opening 137 tagCall := site (by decide) (by rfl)
  have c2 : Site .opening 939 tagZero := site (by decide) (by rfl)
  have c3 : Site .opening 940 byteZero := site (by decide) (by rfl)
  have c4 : Site .opening 941 tagReturn := site (by decide) (by rfl)
  refine ⟨t4, ?_, t4pc, rfl.trans t3mem, ?_⟩
  · intro fuel
    have s1 : ordinaryStep u (.base tagCall)=some t1 := rfl
    have s2 : ordinaryStep t1 (.base tagZero)=some t2 := by
      unfold tagZero at ok2 ⊢; simp only [ordinaryStep,ok2,↓reduceIte]; rfl
    have s3 : ordinaryStep t2 (.base byteZero)=some t3 := by
      unfold byteZero at ok3 ⊢; simp only [ordinaryStep,ok3,↓reduceIte]; rfl
    have s4 : ordinaryStep t3 (.base tagReturn)=some t4 := rfl
    rw [show fuel+4=((fuel+1)+1+1)+1 by omega, execute_ordinary_step _ _ _ _ _ _ (c1 u pc) s1,
      execute_ordinary_step _ _ _ _ _ _ (c2 t1 t1pc) s2, execute_ordinary_step _ _ _ _ _ _ (c3 t2 t2pc) s3,
      execute_ordinary_step _ _ _ _ _ _ (c4 t3 t3pc) s4]
    simp [Execution.charge,instructionCycles,tagCall,tagZero,byteZero,tagReturn,bind_assoc,←Nat.add_assoc]
  · intro r hr
    exact (MachineState.getReg_setPC.trans (t3regs r)).trans (t1regs r hr)
end CommitGolfCandidate.Chained.BinaryMachine.Open
