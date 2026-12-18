import CommitGolfCandidate.Stage3cOpenInitial
import CommitGolfCandidate.Stage3cTagStore
import CommitGolfCandidate.Stage3cMemory
import CommitGolfCandidate.Stage3cMaskMemory

/-! On the batch path only the low 160 bits of each salt are emitted; the 32-bit tag that
completes the salt is a public function of the leaf index. Before emitting, the record
zeroes the tag word in the trapdoor copy so the emitter reads a zero-padded 160-bit value.
The batch invariant therefore tracks only the low 20 bytes of each salt. -/
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolfCandidate.Late (Levels SaltTape)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def lowSalt (salt : SaltTape) (i : Index) : BitVec 160 := (salt i).extractLsb' 0 160

structure BatchSources (s : MachineState) (xs : List Index) (tree : Levels) (salt : SaltTape) : Prop where
  index : ∀ r < xs.length, wordAt s (indexBase+8*r)=BitVec.ofNat 64 (ix xs r).val
  node : ∀ d ≤ LOG_LENGTH, ∀ j < levelCount d, readBuffer s (nodeAddress d j) 32 = Late.node tree d j
  salts : ∀ i : Index, readBuffer s (saltAddress i) 20 = lowSalt salt i

theorem Sources.batch {s xs tree salt} (src : Sources s xs tree salt) : BatchSources s xs tree salt := by
  refine ⟨src.index,src.node,fun i=>?_⟩
  have h := read_buffer_slice s (saltAddress i) 24 0 20 (by decide)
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
    exact (outside_read outside aligned len _ 20 (by have := up.trans (by decide : tdEnd ≤ MEMORY_BYTES); omega) (Or.inr (low.trans lo))).trans (src.salts i)

theorem BatchSources.same_mem {s t : MachineState} {xs tree salt} (src : BatchSources s xs tree salt) (eq : t.mem=s.mem) :
    BatchSources t xs tree salt := by
  constructor
  · intro r hr;simpa only [wordAt,MachineState.getMem,eq] using src.index r hr
  · exact fun d hd j hj => (read_congr_mem _ _ _ _ eq).trans (src.node d hd j hj)
  · exact fun i => (read_congr_mem _ _ _ _ eq).trans (src.salts i)

/-- Zeroing the tag word touches only the doubleword at `saltAddress i + 16`. -/
theorem zero_tag_outside (u : MachineState) (i : Index) :
    Outside u (u.setWord32 (W (saltAddress i+20)) 0) (saltAddress i+16) 8 := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  intro a inside aa away
  have ne : W a≠alignToDword (W (saltAddress i+20)) := by
    rw [show alignToDword (W (saltAddress i+20))=W (saltAddress i+16) by
      unfold W; rw [align_nat _ (by omega)]; congr 1; omega]
    intro eq;have h:=congrArg BitVec.toNat eq
    change a<2^36 at inside
    simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a<2^64 by omega),
      Nat.mod_eq_of_lt (show saltAddress i+16<2^64 by omega)] at h;omega
  exact MachineState.getMem_setMem_ne ne

theorem zero_tag_low (u : MachineState) (i : Index) :
    readBuffer (u.setWord32 (W (saltAddress i+20)) 0) (saltAddress i) 20 = readBuffer u (saltAddress i) 20 := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  unfold readBuffer
  apply congrArg (BitVec.ofNat _)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  unfold W
  rw [sw_byte _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega)]

/-- After zeroing, the full 24-byte salt slot reads as the zero-padded low salt. -/
theorem zero_tag_read (u : MachineState) (i : Index) (salt : SaltTape)
    (low : readBuffer u (saltAddress i) 20 = lowSalt salt i) :
    readBuffer (u.setWord32 (W (saltAddress i+20)) 0) (saltAddress i) 24 = 0#32 ++ lowSalt salt i := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  suffices key : readBuffer (u.setWord32 (W (saltAddress i+20)) 0) (saltAddress i) 24 =
      (0#32 ++ lowSalt salt i).extractLsb' (8*0) (8*24) by
    rw [key]; exact BitVec.extractLsb'_eq_self
  apply read_serialized_slice (value := 0#32 ++ lowSalt salt i) (offset := 0)
  intro j hj
  rw [Nat.zero_add, salt_byte _ _ j hj]
  unfold W
  by_cases c : j < 20
  · rw [if_pos c, sw_byte _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega), ← low,
      read_buffer_byte u _ 20 j c]
  · rw [if_neg c, sw_byte _ _ _ _ (by omega) (by omega) (by omega), if_pos (by omega)]
    simp

def tagZero : Instr := .SW .x10 .x0 20

theorem zero_tag_run (u : MachineState) (i : Index) (pc : u.pc=pcAt 137)
    (ptr : u.getReg .x10=W (saltAddress i)) :
    let t:=execInstrBr u tagZero
    Runs u t 1 1 ∧ t.pc=pcAt 138 ∧ t.mem=(u.setWord32 (W (saltAddress i+20)) 0).mem ∧
      ∀ r,t.getReg r=u.getReg r := by
  obtain ⟨_,up,al⟩ := salt_ok i
  unfold tdEnd at up
  have dst : u.getReg .x10+signExtend12 20=W (saltAddress i+20) := by
    rw [ptr];exact (BitVec.ofNat_add ..).symm
  have ok : memoryArgumentsValid u (.SW .x10 .x0 20)=true := by
    change accessValid (u.getReg .x10+signExtend12 20) 4=true;rw [dst]
    apply access_ok <;> first | omega | (change _≤2^36;omega)
  have store : ordinaryStep u (.base (.SW .x10 .x0 20))=some (execInstrBr u (.SW .x10 .x0 20)) := by
    simp only [ordinaryStep,ok,↓reduceIte]
  have code : Site .opening 137 tagZero := site (by decide) (by rfl)
  refine ⟨fun fuel=>execute_ordinary_step _ _ _ _ _ _ (code u pc) store,?_,?_,?_⟩
  · change u.pc+4=_;rw [pc];rfl
  · change (u.setWord32 (u.getReg .x10+signExtend12 20) ((u.getReg .x0).truncate 32)).mem=_
    rw [dst];rfl
  · intro r;exact MachineState.getReg_setPC.trans rfl
end CommitGolfCandidate.Chained.BinaryMachine.Open
