import CommitGolfCandidate.ReconstructedCheckProgram
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Lane Y: check words 197..237 (the Y leaf block) as symbolic operations.

The block uses three byte stores (`sb`) for the position tags, which the word-level engine of
`CheckSpecial` does not model. `Op` extends `CheckSpecial.Op` with `sb`: a byte store into an allowed
aligned doubleword is the word write `replaceByte old k byte`, kept as the term `sbWord`. -/

namespace CommitGolfCandidate.Reconstruction.YCheckLeafImage
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding Binding.Machine CheckValues CheckRecorded
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

inductive Op where
  | sp (op : CheckSpecial.Op)
  | sb (base src : Reg) (imm : BitVec 12)
  deriving Repr

def Op.instr : Op→Instruction
  | .sp op=>op.instr
  | .sb b r i=>.base (.SB b r i)

/-- The doubleword written by a byte store of `v` at byte `k` of a doubleword holding `old`. -/
def sbWord (old v : Term) (k : Nat) : Term :=
  .bin .bitOr (.bin .bitAnd old (.lit (~~~(0xFF#64 <<< (k*8)))))
    (.bin .shl (.bin .shr (.bin .shl v (.lit 56)) (.lit 56)) (.lit (BitVec.ofNat 64 (k*8))))

/-- The aligned doubleword holding byte address `a`. -/
def wordLoc (a : Loc) : Loc := {a with offset:=a.offset-BitVec.ofNat 64 (a.offset.toNat%8)}

def step (tab : Tables) (m : State) : Op→Option State
  | .sp op=>CheckSpecial.step tab m op
  | .sb b r i=>do
    let a ← address (CheckOrdinary.operand m b i)
    guard (tab.allowed (wordLoc a))
    let w := wordLoc a
    let k := a.offset.toNat%8
    return {m with writes:=(w,sbWord (look tab w m.writes) (m.get r) k)::m.writes,pc:=m.pc+4}

private theorem op_addr (env : Env) (m : State) (s : MachineState) (h : Matches env m s)
    (rs : Reg) (off : BitVec 12) {a : Loc} (eq : address (CheckOrdinary.operand m rs off)=some a) :
    s.getReg rs+signExtend12 off=physical env a := by
  rw [address_sound env eq,CheckOrdinary.operand,op_sound];change _=(m.get rs).val env+signExtend12 off
  rw [h.regs]

private theorem low_byte (v : Word) : (v.truncate 8).zeroExtend 64=(v <<< (56 : Nat)) >>> (56 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h : j<8
  · have h2 : 56+j<64 := by omega
    simp [h,h2,hj]
  · have h2 : ¬ 56+j<64 := by omega
    simp [h,h2,hj]

theorem byte_value (env : Env) (o v : Word) (k : Nat) (hk : k<8) :
    replaceByte o k (v.truncate 8)=(sbWord (.lit o) (.lit v) k).val env := by
  have s56 : (56 : BitVec 64).toNat%64=56 := by decide
  have sk : (BitVec.ofNat 64 (k*8)).toNat%64=k*8 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [replaceByte,sbWord,Term.val,Bin.run,s56,sk,low_byte]

private theorem aligned_add (P : Word) (k : Nat) (hP : P.toNat%8=0) (hk : k<8) (room : P.toNat+8≤2^64) :
    alignToDword (P+BitVec.ofNat 64 k)=P ∧ byteOffset (P+BitVec.ofNat 64 k)=k ∧
      (P+BitVec.ofNat 64 k).toNat=P.toNat+k := by
  have sum : (P+BitVec.ofNat 64 k).toNat=P.toNat+k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k<2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  have off : byteOffset (P+BitVec.ofNat 64 k)=k := by
    unfold byteOffset
    rw [BitVec.toNat_and,sum]
    change (P.toNat+k) &&& (2^3-1)=k
    rw [Nat.and_two_pow_sub_one_eq_mod];omega
  refine ⟨?_,off,sum⟩
  have parts := alignToDword_add_byteOffset (P+BitVec.ofNat 64 k)
  rw [off] at parts
  exact (BitVec.add_left_inj _).1 parts

theorem sb_sound (o : Oracle) (env : Env) (tab : Tables) (layout : Layout env tab)
    (m n : State) (s : MachineState) (h : Matches env m s) (safe : Safe tab m.writes)
    (b r : Reg) (i : BitVec 12) (found : fetch image s=some (Op.sb b r i).instr) (next : step tab m (.sb b r i)=some n) :
    ∃ t, Segment o 1 s t [] ∧ Matches env n t ∧ Safe tab n.writes := by
  cases eq : address (CheckOrdinary.operand m b i) with
  | none => simp [step,eq] at next
  | some a =>
    by_cases valid : tab.allowed (wordLoc a)=true
    · simp [step,eq,valid] at next
      subst n
      have hk : a.offset.toNat%8<8 := Nat.mod_lt _ (by decide)
      have acc := layout.safe _ valid
      simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at acc
      obtain ⟨room,al⟩ := acc
      have value := look_sound env tab layout m.writes (wordLoc a) valid safe
      have addr := op_addr env m s h b i eq
      set k := a.offset.toNat%8 with hkdef
      set P := physical env (wordLoc a) with hP
      have room' : P.toNat+8≤2^64 := by unfold MEMORY_BYTES at room;omega
      obtain ⟨align,offs,sum⟩ := aligned_add P k al hk room'
      have pa : physical env a=P+BitVec.ofNat 64 k := by
        simp only [hP,physical,wordLoc,hkdef,BitVec.add_assoc,BitVec.sub_add_cancel]
      have mv : memoryArgumentsValid s (.SB b r i)=true := by
        show accessValid (s.getReg b+signExtend12 i) 1=true
        rw [addr,pa]
        simp only [accessValid,rangeValid,sum,Nat.mod_one,decide_true,Bool.and_true,decide_eq_true_eq]
        omega
      have run0 : ordinaryStep s (Op.sb b r i).instr=some ((s.setMem P
          (replaceByte (s.getMem P) k ((s.getReg r).truncate 8))).setPC (m.pc+4)) := by
        show (if memoryArgumentsValid s (.SB b r i) then some (execInstrBr s (.SB b r i)) else none)=_
        rw [if_pos mv]
        show some ((s.setByte (s.getReg b+signExtend12 i) ((s.getReg r).truncate 8)).setPC (s.pc+4))=_
        rw [addr,pa,h.pc]
        simp only [MachineState.setByte,align,offs]
      have val : replaceByte (s.getMem P) k ((s.getReg r).truncate 8)=
          (sbWord (look tab (wordLoc a) m.writes) (m.get r) k).val env := by
        rw [byte_value env _ _ k hk]
        simp only [sbWord,Term.val]
        rw [h.regs r,h.mem P,value]
      rw [val] at run0
      refine ⟨_,plain o _ _ _ found run0,set_word env m s h _ _ _,?_⟩
      intro p hp;rcases List.mem_cons.1 hp with rfl|rest
      · exact valid
      · exact safe _ rest
    · simp [step,eq,valid] at next

theorem sound (o : Oracle) (env : Env) (tab : Tables) (layout : Layout env tab)
    (m n : State) (s : MachineState) (h : Matches env m s) (safe : Safe tab m.writes)
    (op : Op) (found : fetch image s=some op.instr) (next : step tab m op=some n) :
    ∃ t, Segment o 1 s t [] ∧ Matches env n t ∧ Safe tab n.writes := by
  cases op with
  | sp op=>exact CheckSpecial.sound o env tab layout m n s h safe op found next
  | sb b r i=>exact sb_sound o env tab layout m n s h safe b r i found next

structure Hit where
  ticks : Nat
  state : State

def run (tab : Tables) (lookup : Word→Option Op) (target : Word) : Nat→State→Option Hit
  | 0,_=>none
  | n+1,m=>if m.pc=target then some ⟨0,m⟩ else do
    let op ← lookup m.pc
    let next ← step tab m op
    let hit ← run tab lookup target n next
    return {hit with ticks:=hit.ticks+1}

theorem run_sound (o : Oracle) (env : Env) (tab : Tables) (layout : Layout env tab)
    (lookup : Word→Option Op)
    (decoded : ∀ s : MachineState, ∀ op, lookup s.pc=some op → fetch image s=some op.instr)
    (target : Word) (fuel : Nat) (m : State) (s : MachineState) (matched : Matches env m s) (safe : Safe tab m.writes)
    (hit : Hit) (receipt : run tab lookup target fuel m=some hit) :
    ∃ t, Segment o hit.ticks s t [] ∧ Matches env hit.state t ∧ Safe tab hit.state.writes ∧ t.pc=target := by
  induction fuel generalizing m s hit with
  | zero=>cases receipt
  | succ n ih=>
    by_cases stop : m.pc=target
    · simp [run,stop] at receipt;subst hit;exact ⟨s,empty _ _,matched,safe,matched.pc.trans stop⟩
    · cases found : lookup m.pc with
      | none=>simp [run,stop,found] at receipt
      | some op=>
        cases next : step tab m op with
        | none=>simp [run,stop,found,next] at receipt
        | some v=>
          cases rest : run tab lookup target n v with
          | none=>simp [run,stop,found,next,rest] at receipt
          | some r=>
            simp [run,stop,found,next,rest] at receipt;subst hit
            obtain ⟨u,one,hu,uv⟩ := sound o env tab layout m v s matched safe op
              (decoded s op (matched.pc ▸ found)) next
            obtain ⟨t,tail,ht,vt,pc⟩ := ih v u hu uv r rest
            exact ⟨t,by simpa [Nat.add_comm] using compose one tail,ht,vt,pc⟩

/-- Check words 197..237 of the Y image (`none` at the three `ecall`s, words 212, 215 and 227). -/
def code : Array (Option Op) := #[
  some (.sp (.basic (.ld .x5 .x13 0))),
  some (.sp (.basic (.sd .x17 .x5 0))),
  some (.sp (.basic (.arith (.addi .x17 .x17 8)))),
  some (.sp (.basic (.arith (.addi .x13 .x13 8)))),
  some (.sp (.bnePtr .x17 .x7 8176)),
  some (.sp (.basic (.arith (.slli .x11 .x11 32)))),
  some (.sp (.basic (.arith (.srli .x25 .x11 32)))),
  some (.sp (.basic (.arith (.slli .x12 .x12 32)))),
  some (.sp (.basic (.arith (.srli .x18 .x12 32)))),
  some (.sp (.andi .x27 .x10 63)),
  some (.sp (.basic (.arith (.addi .x11 .x0 64)))),
  some (.sp (.basic (.arith (.addi .x12 .x6 4080)))),
  some (.sp (.basic (.arith (.addi .x13 .x0 0)))),
  some (.sp (.basic (.arith (.addi .x10 .x6 0)))),
  some (.sp (.basic (.arith (.addi .x5 .x0 0)))),
  none,
  some (.sp (.basic (.arith (.addi .x10 .x6 192)))),
  some (.sp (.basic (.arith (.addi .x12 .x6 16)))),
  none,
  some (.sp (.basic (.sd .x6 .x14 48))),
  some (.sp (.basic (.sd .x6 .x15 56))),
  some (.sb .x6 .x16 15),
  some (.sp (.basic (.arith (.srli .x10 .x16 8)))),
  some (.sb .x6 .x10 47),
  some (.sp (.basic (.arith (.srli .x10 .x16 16)))),
  some (.sb .x6 .x10 63),
  some (.sp (.basic (.arith (.addi .x10 .x6 4088)))),
  some (.sp (.basic (.arith (.addi .x11 .x0 200)))),
  some (.sp (.basic (.arith (.addi .x12 .x8 3784)))),
  some (.sp (.basic (.arith (.addi .x13 .x0 1)))),
  none,
  some (.sp (.basic (.ld .x10 .x6 4080))),
  some (.sp (.basic (.ld .x12 .x8 3784))),
  some (.sp (.basic (.arith (.rr .bitXor .x12 .x12 .x10)))),
  some (.sp (.basic (.ld .x13 .x8 3792))),
  some (.sp (.basic (.ld .x14 .x8 3800))),
  some (.sp (.basic (.ld .x10 .x8 3808))),
  some (.sp (.basic (.arith (.slli .x10 .x10 16)))),
  some (.sp (.basic (.arith (.srli .x11 .x10 16)))),
  some (.sp (.basic (.arith (.addi .x0 .x0 0)))),
  some (.sp (.basic (.arith (.addi .x0 .x0 0))))]

private def same : Option Instruction→Instruction→Bool
  | some (.base x),.base y=>decide (x=y)
  | _,_=>false

private theorem matched {op : Option Instruction} {want : Instruction} (h : same op want=true) : op=some want := by
  cases op with
  | none=>cases want <;> contradiction
  | some a=>cases a <;> cases want <;> simp_all [same]

def entry (i : Fin 41) := code[i.val]'i.isLt

private theorem words : ∀ i : Fin 41, (match entry i with
  | some op=>same (decodeInstruction (Artifact.checkCode.get 32 ⟨197+i.val,by have:=i.isLt;omega⟩)) op.instr
  | none=>true)=true := by decide

def lookup (pc : Word) : Option Op := do
  let idx := (pc.toNat-4096)/4-197
  if bound : idx<41 then
    if pc=CommitBlocks.addr (197+idx) then entry ⟨idx,bound⟩ else none
  else none

theorem decoded (s : MachineState) (op : Op) (ok : lookup s.pc=some op) :
    fetch image s=some op.instr := by
  unfold lookup at ok;dsimp only at ok
  split at ok <;> try contradiction
  rename_i bound
  split at ok <;> try contradiction
  rename_i pc
  let i : Fin 41:=⟨_,bound⟩
  have reflect := words i
  change entry i=some op at ok
  rw [ok] at reflect
  rw [fetch_packed image Artifact.checkCode rfl _ (by have:=i.isLt;omega :197+i.val<796) (by have:=i.isLt;omega) s pc]
  exact matched reflect

end CommitGolfCandidate.Reconstruction.YCheckLeafImage
