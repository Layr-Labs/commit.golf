import CommitGolfCandidate.ReconstructedLeafTrace
import CommitGolfCandidate.ReconstructedYLeafBits

/-! # Lane Y leaf: placed instruction contracts

`Exec o ops m n`: wherever the commit image holds the instruction list `ops` (`LeafCode.matchOps`),
a machine state that fits model `m` and sits at its first word runs in `ops.length` steps to a state
that fits `n` at the word after it. Lane F's `LeafModel.Contract`s lift to `Exec`; this file adds the
compression call, `SB` of a register into the top byte of a word, `XOR`, `SRLI` and `ADD`. -/

namespace CommitGolfCandidate.Reconstruction.YLeafExec
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype (Memory Words window writeWindow writeWord)
open LeafModel LeafSteps CommitBlocks CommitSetup CommitExact YLeafBits

set_option maxRecDepth 8192

def Exec (o : Oracle) (ops : List Instr) (m n : Model) : Prop :=
  ∀ w, LeafCode.matchOps w ops = true → ∀ s : MachineState, Fits s m → s.pc = addr w →
    ∃ t, Segment o im ops.length s t ∧ Fits t n ∧ t.pc = addr (w + ops.length)

theorem matchOps_append (a b : List Instr) (w : Nat) :
    LeafCode.matchOps w (a++b) = (LeafCode.matchOps w a && LeafCode.matchOps (w+a.length) b) := by
  induction a generalizing w with
  | nil => simp [LeafCode.matchOps]
  | cons op rest ih =>
    simp only [List.cons_append, LeafCode.matchOps, ih, Bool.and_assoc, List.length_cons,
      show w+1+rest.length = w+(rest.length+1) by omega]

theorem Exec.combine {o : Oracle} {a b : List Instr} {m n p : Model}
    (left : Exec o a m n) (right : Exec o b n p) : Exec o (a++b) m p := by
  intro w ok s fits pc
  rw [matchOps_append, Bool.and_eq_true] at ok
  obtain ⟨t,seg,ft,pt⟩ := left w ok.1 s fits pc
  obtain ⟨u,seg',fu,pu⟩ := right (w+a.length) ok.2 t ft pt
  refine ⟨u,?_,fu,?_⟩
  · rw [List.length_append]; exact compose seg seg'
  · rw [pu,List.length_append,Nat.add_assoc]

theorem Exec.ofContract {o : Oracle} {ops : List Instr} {m n : Model} (h : Contract o ops m n) :
    Exec o ops m n := by
  intro w ok s fits pc
  obtain ⟨t,run,ft⟩ := h s fits
  exact ⟨t,run.segment w pc ok,ft,run.next_pc w pc⟩

theorem Exec.empty (o : Oracle) (m : Model) : Exec o [] m m :=
  fun w _ s fits pc => ⟨s,CommitExact.empty _ _ _,fits,by simpa using pc⟩

/-! ## Register-only instructions -/

theorem addReg (o : Oracle) (m : Model) (rd rs1 rs2 : Reg) :
    Contract o [.ADD rd rs1 rs2] m (m.set rd (m.reg rs1 + m.reg rs2)) := by
  intro s fits
  let t := (s.setReg rd (m.reg rs1 + m.reg rs2)).setPC (s.pc+4)
  have step : ordinaryStep s (.base (.ADD rd rs1 rs2)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,fits.registers,t]
  exact ⟨t,Run.one (.ordinary _ _ _ step rfl),(fits.reg rd _).pc _⟩

theorem xorReg (o : Oracle) (m : Model) (rd rs1 rs2 : Reg) :
    Contract o [.XOR rd rs1 rs2] m (m.set rd (m.reg rs1 ^^^ m.reg rs2)) := by
  intro s fits
  let t := (s.setReg rd (m.reg rs1 ^^^ m.reg rs2)).setPC (s.pc+4)
  have step : ordinaryStep s (.base (.XOR rd rs1 rs2)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,fits.registers,t]
  exact ⟨t,Run.one (.ordinary _ _ _ step rfl),(fits.reg rd _).pc _⟩

theorem srli (o : Oracle) (m : Model) (rd rs : Reg) (sh : BitVec 6) :
    Contract o [.SRLI rd rs sh] m (m.set rd (m.reg rs >>> sh.toNat)) := by
  intro s fits
  let t := (s.setReg rd (m.reg rs >>> sh.toNat)).setPC (s.pc+4)
  have step : ordinaryStep s (.base (.SRLI rd rs sh)) = some t := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,fits.registers,t]
  exact ⟨t,Run.one (.ordinary _ _ _ step rfl),(fits.reg rd _).pc _⟩

/-! ## The top byte of a word -/

private theorem byte_offset (w j : Nat) (small : j < 8) :
    byteOffset (BitVec.ofNat 64 (8*w+j)) = j := by
  unfold byteOffset
  rw [BitVec.toNat_and,BitVec.toNat_ofNat]
  change ((8*w+j)%2^64) &&& (2^3-1) = j
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem byte_align (w j : Nat) (small : j < 8) :
    alignToDword (BitVec.ofNat 64 (8*w+j)) = wordAddress w := by
  have div := alignToDword_add_byteOffset (BitVec.ofNat 64 (8*w+j))
  rw [byte_offset w j small,BitVec.ofNat_add] at div
  have cancel := congrArg (fun a : Word => a - BitVec.ofNat 64 j) div
  simpa only [BitVec.add_sub_cancel,wordAddress,BitVec.ofNat_add] using cancel

theorem set_top_byte (s : MachineState) (dst w : Nat) (b : BitVec 8) (h : dst < 2^61) (hw : w < 2^61) :
    memoryView (s.setByte (BitVec.ofNat 64 (8*dst+7)) b) w =
      writeWord (memoryView s) dst (replaceByte (memoryView s dst) 7 b) w := by
  unfold MachineState.setByte
  rw [byte_align dst 7 (by decide),byte_offset dst 7 (by decide),memory_at_store h hw]
  rfl

private theorem byte_ok (w : Nat) (room : w < 2^33) : accessValid (BitVec.ofNat 64 (8*w+7)) 1 = true := by
  simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*w+7 < 2^64 by omega)]
  omega

theorem storeTop (o : Oracle) (m : Model) (rs rv : Reg) (imm : BitVec 12) (w : Nat) (room : w < 2^33)
    (addr : m.reg rs + signExtend12 imm = BitVec.ofNat 64 (8*w+7)) :
    Contract o [.SB rs rv imm] m (m.store w (replaceByte (m.mem w) 7 ((m.reg rv).truncate 8))) := by
  intro s fits
  let t := s.setByte (BitVec.ofNat 64 (8*w+7)) ((m.reg rv).truncate 8)
  have step : ordinaryStep s (.base (.SB rs rv imm)) = some (t.setPC (s.pc+4)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,fits.registers,addr,
      byte_ok w room,ite_true,t]
  refine ⟨_,Run.one (.ordinary _ _ _ step rfl),Fits.pc ?_ _⟩
  constructor
  · intro r
    exact (show t.getReg r = s.getReg r by cases r <;> rfl).trans (fits.registers r)
  · intro j hj
    rw [show memoryView t j = _ from set_top_byte s w j _ (by omega) (by omega),fits.memory w room]
    exact LeafMemory.write_word fits.memory _ _ j hj

/-! ## The compression call -/

theorem read_key (s : MachineState) (src : Nat) :
    readBuffer s (8*src) 64 = packKey (window (memoryView s) src) := by
  rw [read_compression_halves s (8*src) (by omega),read_digest_words s _ (by omega),
    read_digest_words s _ (by omega)]
  rw [show 8*src+32+24 = 8*(src+7) by omega,show 8*src+32+16 = 8*(src+6) by omega,
    show 8*src+32+8 = 8*(src+5) by omega,show 8*src+32 = 8*(src+4) by omega,
    show 8*src+24 = 8*(src+3) by omega,show 8*src+16 = 8*(src+2) by omega,
    show 8*src+8 = 8*(src+1) by omega]
  rfl

theorem oracle_input_compression (s : MachineState) (src dst : Nat)
    (srcBound : src+8 ≤ 2^33) (dstBound : dst+4 ≤ 2^33)
    (input : s.getReg .x10 = wordAddress src) (output : s.getReg .x12 = wordAddress dst)
    (size : s.getReg .x11 = 64) (primitive : s.getReg .x13 = 0) :
    oracleInput s = some (.inl (packKey (window (memoryView s) src))) := by
  have srcValue := word_address_value (word := src) (by omega)
  have dstValue := word_address_value (word := dst) (by omega)
  have fitsSrc : 8*src+64 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have fitsDst : 8*dst+32 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have kind : (s.getReg .x13).toNat = 0 := by rw [primitive]; rfl
  unfold oracleInput
  dsimp only
  rw [kind]
  simp [input,output,size,srcValue,dstValue,rangeValid,fitsSrc,fitsDst,
    COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,read_key]

/-- The compression oracle on plain bit vectors. -/
def cmp (o : Oracle) (x : BitVec 512) : BitVec 256 := o.compression x

/-- The permutation oracle on plain bit vectors. -/
def prm (o : Oracle) (x : BitVec 1600) : BitVec 1600 := o.permutation x

/-- The compression call with its input at word `src` and its 4-word answer at word `dst`. -/
def compressM (o : Oracle) (m : Model) (src dst : Nat) : Model :=
  {m with mem := writeWindow m.mem dst (digestWords (cmp o (packKey (window m.mem src))))}

theorem compression (o : Oracle) (m : Model) (src dst : Nat) (srcRoom : src+8 ≤ 2^33)
    (dstRoom : dst+4 ≤ 2^33) (source : m.reg .x10 = wordAddress src) (out : m.reg .x12 = wordAddress dst)
    (mode : m.reg .x5 = 0) (len : m.reg .x11 = 64) (kind : m.reg .x13 = 0) :
    Exec o [.ECALL] m (compressM o m src dst) := by
  intro w ok s fits pc
  have f : fetch im s = some (.base .ECALL) :=
    LeafCode.fetch_word w .ECALL (by simpa [LeafCode.matchOps] using ok) s pc
  have args := oracle_input_compression s src dst srcRoom dstRoom ((fits.registers _).trans source)
    ((fits.registers _).trans out) ((fits.registers _).trans len) ((fits.registers _).trans kind)
  have seg := call o im s _ f ((fits.registers _).trans mode) args
  rw [(fits.registers _).trans out] at seg
  let y : BitVec 256 := o.compression (packKey (window (memoryView s) src))
  refine ⟨writeBits s (wordAddress dst) y,seg,⟨fun r => (writeBits_register ..).trans (fits.registers r),?_⟩,?_⟩
  · intro v hv
    have inputs : (window (memoryView s) src : Words 8) = window m.mem src :=
      LeafMemory.window_congr fits.memory srcRoom
    refine (CommitWrite.words s 4 dst v y dstRoom hv).trans ?_
    refine (LeafMemory.write_window fits.memory dst _ v hv).trans ?_
    change _ = writeWindow m.mem dst (digestWords (cmp o (packKey (window m.mem src)))) v
    rw [← inputs]
    rfl
  · change s.pc+4 = _
    rw [pc,← addr_next]
    rfl

end CommitGolfCandidate.Reconstruction.YLeafExec
