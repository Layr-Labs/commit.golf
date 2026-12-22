import CommitGolfCandidate.W64ReplayCore
import CommitGolfCandidate.W64SymbolicBank
import CommitGolfCandidate.W64OpenEntry

set_option pp.maxSteps 180

-- W64ReplaySetup
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
attribute [local irreducible] execute ArtifactEncoding.decode

def setupPC (v : Fin 32) (r : Fin 5) := base v r-(if r.val=0 then 2 else if r.val=2 then 2 else 3)
def baseReg (r : Fin 5) : Reg := match r.val with | 0 => .x26 | 1 => .x27 | 2 => .x14 | 3 => .x21 | _ => .x18
def basePlusReg (r : Fin 5) : Reg := match r.val with | 0 => .x6 | 1 => .x25 | 2 => .x23 | 3 => .x16 | _ => .x19
def useBase (v : Fin 32) (r : Fin 5) : Reg := if holeOf v r = 0 then basePlusReg r else baseReg r
def back (v : Fin 32) (r : Fin 5) : Nat := OpeningCode.stageBack v.val r.val

def shiftCmds (v : Fin 32) (r : Fin 5) : List Cmd := match r.val with
  | 0 => [.slli .x29 .x7 2, .add .x12 (useBase v r) .x29]
  | 1 => [.slli .x29 .x7 1, .add .x12 (useBase v r) .x29]
  | 2 => [.add .x12 (useBase v r) .x7]
  | 3 => [.srli .x29 .x7 1, .add .x12 (useBase v r) .x29]
  | _ => [.srli .x29 .x7 2, .add .x12 (useBase v r) .x29]

def setupOps (v : Fin 32) (r : Fin 5) : List Cmd :=
  (if r.val=0 then [] else [.addi .x10 .x12 (BitVec.ofNat 12 (4096-back v r))])++
  shiftCmds v r

private def checked (w : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  OpeningCode.appended[w+j-12329]? == (ops cs)[j]?

theorem appended_listed (w : Nat) (cs : List Cmd) (lo : 12329≤ w)
    (h : checked w cs=true) : Listed image (wordPC w) (ops cs) := by
  intro j hj s pc
  have lim : j< cs.length := by simpa [ops] using hj
  simp only [checked,List.all_eq_true,beq_iff_eq] at h
  have eq:=h j (List.mem_range.mpr lim)
  rw [List.getElem?_eq_getElem hj] at eq
  exact OpeningCode.fetchAt _ _ eq s (by rw [pc,OpeningCode.wpc_succ];apply congrArg wordPC;omega)

private def restChecked (v : Fin 32) (off : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  (OpeningCode.variantRest v.val)[off+j]? == (ops cs)[j]?

theorem rest_listed (v : Fin 32) (off : Nat) (cs : List Cmd) (fit : off+cs.length≤204)
    (h : restChecked v off cs=true) : Listed image (wordPC (OpeningCode.V+256*v.val+off)) (ops cs) := by
  intro j hj s pc
  have lim : j< cs.length := by simpa [ops] using hj
  simp only [restChecked,List.all_eq_true,beq_iff_eq] at h
  have eq:=h j (List.mem_range.mpr lim)
  have f:=OpeningCode.fetchVariant v.val (off+j) v.isLt (by omega) s
    (by rw [pc,OpeningCode.wpc_succ];apply congrArg wordPC;omega)
  rw [eq,List.getElem?_eq_getElem hj] at f;exact f

/-- Offset of stage `r`'s setup inside `variantRest`. -/
def setupOff (r : Fin 5) := offset r-(if r.val=0 then 2 else if r.val=2 then 2 else 3)

theorem setup_listed (v : Fin 32) (r : Fin 5) : Listed image (wordPC (setupPC v r)) (ops (setupOps v r)) := by
  have checks : ∀ u : Fin 32, ∀ i : Fin 5, setupOff i+(setupOps u i).length≤204 ∧ restChecked u (setupOff i) (setupOps u i)=true := by
    decide +kernel
  have pc : setupPC v r=OpeningCode.V+256*v.val+setupOff r := by
    fin_cases r <;> simp [setupPC,setupOff,base,offset]
  rw [pc];exact rest_listed v _ _ (checks v r).1 (checks v r).2

theorem setup_run (v : Fin 32) (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC v r)) :
    Runs image s (Pure.pure (seq s (setupOps v r))) (setupOps v r).length 0 :=
  Straight.run image s (setupOps v r) (pc ▸ setup_listed v r)

theorem setup_mem (v : Fin 32) (r : Fin 5) (s : MachineState) : (seq s (setupOps v r)).mem=s.mem := by
  have check : ∀ u : Fin 32, ∀ i : Fin 5, ∀ q j, Cmd.save q j ∉ setupOps u i := by
    intro u i q j;fin_cases i <;> simp [setupOps,shiftCmds]
  exact noStore s _ (check v r)

theorem setup_end (v : Fin 32) (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC v r)) :
    (seq s (setupOps v r)).pc=wordPC (ip v r 0) := by
  have geom : ∀ u : Fin 32, ∀ i : Fin 5, setupPC u i + (setupOps u i).length = ip u i 0 := by
    decide +kernel
  rw [seq_pc, pc, OpeningCode.wpc_succ, geom v r]

def shifted (v : Fin 32) (r : Fin 5) : Sym.Expr := match r.val with
  | 0 => .plus (.reg (useBase v r)) (.shl (.reg .x7) 2)
  | 1 => .plus (.reg (useBase v r)) (.shl (.reg .x7) 1)
  | 2 => .plus (.reg (useBase v r)) (.reg .x7)
  | 3 => .plus (.reg (useBase v r)) (.shr (.reg .x7) 1)
  | _ => .plus (.reg (useBase v r)) (.shr (.reg .x7) 2)

private theorem shift_256 (r : Fin 5) (g : Nat) (hg : g < 65536) :
    (match r.val with
      | 0 => (BitVec.ofNat 64 (256*g) <<< (2:Nat))
      | 1 => (BitVec.ofNat 64 (256*g) <<< (1:Nat))
      | 2 => BitVec.ofNat 64 (256*g)
      | 3 => (BitVec.ofNat 64 (256*g) >>> (1:Nat))
      | _ => (BitVec.ofNat 64 (256*g) >>> (2:Nat))) = BitVec.ofNat 64 (2^(10-r.val)*g) := by
  fin_cases r <;> (
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : 256*g < 2^64)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    omega)

theorem setup_targets (v : Fin 32) (r : Fin 5) (s : MachineState) (g : Nat) (hg : g < 65536)
    (group_ : s.getReg .x7=BitVec.ofNat 64 (256*g))
    (bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0))
    (basesPlus : ∀ i : Fin 5, s.getReg (basePlusReg i)=wordAddress (target i 0 1)) :
    (seq s (setupOps v r)).getReg .x12=wordAddress (target r g (startCell v r)) := by
  have check : ∀ u : Fin 32, ∀ i : Fin 5, (Sym.sym (setupOps u i)).reg .x12=shifted u i := by decide +kernel
  have a:=Sym.reg s _ _ _ (check v r)
  have ub : s.getReg (useBase v r) = wordAddress (target r 0 (startCell v r)) := by
    unfold useBase startCell; split
    · exact basesPlus r
    · exact bases r
  have eq : Sym.value (snap s) (shifted v r)=wordAddress (target r g (startCell v r)) := by
    have step1 : Sym.value (snap s) (shifted v r) = s.getReg (useBase v r) + BitVec.ofNat 64 (2^(10-r.val)*g) := by
      have s256 := shift_256 r g hg
      fin_cases r <;> (simp only [shifted,Sym.value,snap] at s256 ⊢; rw [group_,s256])
    rw [step1,ub,wordAddress,wordAddress,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64)
    fin_cases r <;> simp [target,node,width,treeWord] <;> omega
  exact a.trans eq

theorem setup_source (v : Fin 32) (r : Fin 5) (s : MachineState) (pos : 0< r.val) :
    (seq s (setupOps v r)).getReg .x10=s.getReg .x12+BitVec.ofNat 64 (18446744073709551616-back v r) := by
  have check : ∀ u : Fin 32, ∀ i : Fin 5, 0< i.val → (Sym.sym (setupOps u i)).reg .x10=
      .plus (.reg .x12) (.val (BitVec.ofNat 64 (18446744073709551616-back u i))) := by decide +kernel
  exact Sym.reg s _ _ _ (check v r pos)

theorem setup_source_zero (v : Fin 32) (r : Fin 5) (s : MachineState) (zero : r.val=0) :
    (seq s (setupOps v r)).getReg .x10=s.getReg .x10 := by
  have check : ∀ u : Fin 32, ∀ i : Fin 5, i.val=0 → (Sym.sym (setupOps u i)).reg .x10=.reg .x10 := by decide +kernel
  exact Sym.reg s _ _ _ (check v r zero)

theorem setup_index (v : Fin 32) (r : Fin 5) (s : MachineState) :
    (seq s (setupOps v r)).getReg .x17=s.getReg .x17 := by
  have check : ∀ u : Fin 32, ∀ i : Fin 5, (Sym.sym (setupOps u i)).reg .x17=.reg .x17 := by decide +kernel
  exact Sym.reg s _ _ _ (check v r)

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayReturn
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] execute ArtifactEncoding.decode

def wild : List Reg := [.x1,.x3,.x4,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x16,.x17,.x18,.x19,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

structure ABI (origin s : MachineState) : Prop where
  s1 : s.getReg .x9=origin.getReg .x12
  s0 : s.getReg .x8=origin.getReg .x13
  stable : ∀ q, q∉wild → q≠.x8 → q≠.x9 → q≠.x20 → q≠.x21 → s.getReg q=origin.getReg q

def returnOps : List Cmd := [.addi .x20 .x15 0,.addi .x21 .x15 0,.lui .x26 1,.addi .x27 .x0 256,.addi .x10 .x0 1024,
  .addi .x12 .x0 1536,.addi .x11 .x0 200,.addi .x13 .x0 1,.addi .x4 .x0 4095,.addi .x23 .x0 1,.lui .x19 1024]

abbrev midState (s : MachineState) := seq s returnOps

/-- The donor-equivalent state at row 732 (the epilogue's state before its copies of rows 732..738). -/
def returned (s : MachineState) := (midState s).setPC (wordPC 732)

theorem mid_run (s : MachineState) (pc : s.pc=wordPC 13143) :
    Runs image s (Pure.pure (midState s)) 11 0 := by
  have listed : Listed image (wordPC 13143) (ops returnOps) :=
    appended_listed _ _ (by decide) (by decide +kernel)
  exact Straight.run image s returnOps (pc ▸ listed)

theorem mid_pc (s : MachineState) (pc : s.pc=wordPC 13143) : (midState s).pc=wordPC 13154 := by
  rw [show (midState s).pc=s.pc+BitVec.ofNat 64 (4*returnOps.length) from seq_pc ..,pc] <;> rfl

theorem return_mem (s : MachineState) : (returned s).mem=s.mem :=
  noStore s returnOps (by intro r j;simp [returnOps])

/-- Registers the epilogue sets to constants. -/
abbrev newRegs : List Reg := [.x26,.x27,.x10,.x12,.x11,.x13,.x4,.x23,.x19]

private def resultExpr (q : Reg) : Sym.Expr :=
  if q=.x0 then .val 0 else if q=.x20 then .plus (.reg .x15) (.val 0) else
  if q=.x21 then .plus (.reg .x15) (.val 0) else if q=.x26 then .val 4096 else if q=.x27 then .val 256 else
  if q=.x10 then .val 1024 else if q=.x12 then .val 1536 else if q=.x11 then .val 200 else
  if q=.x13 then .val 1 else if q=.x4 then .val 18446744073709551615 else
  if q=.x23 then .val 1 else if q=.x19 then .val 4194304 else .reg q

private theorem result_value (s : MachineState) (q : Reg) :
    (returned s).getReg q=Sym.value (snap s) (resultExpr q) := by
  have code : ∀ q : Reg, (Sym.sym returnOps).reg q=resultExpr q := by intro r;cases r <;> decide +kernel
  unfold returned
  rw [MachineState.getReg_setPC]
  exact Sym.reg s returnOps q (resultExpr q) (code q)

def atRow732 (origin : MachineState) (q : Reg) : Word :=
  if q=.x20 ∨ q=.x21 then origin.getReg .x15 else if q=.x8 then origin.getReg .x13 else
  if q=.x9 then origin.getReg .x12 else if q=.x26 then 4096 else if q=.x27 then 256 else
  if q=.x10 then 1024 else if q=.x12 then 1536 else if q=.x11 then 200 else
  if q=.x13 then 1 else if q=.x4 then 18446744073709551615 else
  if q=.x23 then 1 else if q=.x19 then 4194304 else origin.getReg q

theorem return_other (s : MachineState) (q : Reg) (z : q≠.x0) (b : q≠.x20) (c : q≠.x21) (n : q∉newRegs) :
    (returned s).getReg q=s.getReg q := by
  apply (result_value s q).trans
  simp only [newRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9⟩:=n
  have e : resultExpr q=.reg q := by simp [resultExpr,z,b,c,n1,n2,n3,n4,n5,n6,n7,n8,n9]
  rw [e];rfl

theorem return_regs (origin s : MachineState) (abi : ABI origin s) (q : Reg) (w : q∈newRegs ∨ q∉wild) :
    (returned s).getReg q=atRow732 origin q := by
  apply (result_value s q).trans
  have x15 : s.getReg .x15=origin.getReg .x15 := abi.stable .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases z : q=.x0
  · subst q;rfl
  by_cases b : q=.x20
  · subst q;show s.getReg .x15+0=origin.getReg .x15;exact (BitVec.add_zero _).trans x15
  by_cases c : q=.x21
  · subst q;show s.getReg .x15+0=origin.getReg .x15;exact (BitVec.add_zero _).trans x15
  by_cases n : q∈newRegs
  · simp only [newRegs,List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with h|h|h|h|h|h|h|h|h <;> subst h <;> rfl
  have w' : q∉wild := by rcases w with h|h;exact absurd h n;exact h
  simp only [newRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9⟩:=n
  have e : resultExpr q=.reg q := by simp [resultExpr,z,b,c,n1,n2,n3,n4,n5,n6,n7,n8,n9]
  rw [e]
  by_cases a : q=.x9
  · subst q;simp only [atRow732];exact abi.s1
  by_cases d : q=.x8
  · subst q;simp only [atRow732];exact abi.s0
  · have f : atRow732 origin q=origin.getReg q := by simp [atRow732,a,b,c,d,n1,n2,n3,n4,n5,n6,n7,n8,n9]
    rw [f];exact abi.stable q w' d a b c

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayEnter
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open OpeningCode Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
attribute [local irreducible] execute ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local simp] GroupedOpening.setup_pc_setPC GroupedOpening.setup_zero GroupedOpening.mem_of_set GroupedOpening.mem_of_reg

theorem entry_memory (s : MachineState) (nz : s.getReg .x16≠0#64) : (entryState s 33).mem=s.mem := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12]

theorem entry_outside (s : MachineState) (nz : s.getReg .x16≠0#64) (a : Word) (_h : a≠96) :
    (entryState s 33).getMem a=s.getMem a := by
  change (entryState s 33).mem a=_
  rw [entry_memory s nz];rfl

theorem entry_abi (s : MachineState) (nz : s.getReg .x16≠0#64) : ABI s (entryState s 33) := by
  refine ⟨saved_abi s nz,entry_s0 s nz,?_⟩
  intro q w s8 s9 s20 s21
  have ne : ∀ r ∈ wild, r ≠ q := fun r hr h => by subst h; exact w hr
  have x3 := ne .x3 (by decide)
  have x4 := ne .x4 (by decide)
  have x6 := ne .x6 (by decide)
  have x11 := ne .x11 (by decide)
  have x13 := ne .x13 (by decide)
  have x14 := ne .x14 (by decide)
  have x16 := ne .x16 (by decide)
  have x17 := ne .x17 (by decide)
  have x18 := ne .x18 (by decide)
  have x19 := ne .x19 (by decide)
  have x22 := ne .x22 (by decide)
  have x23 := ne .x23 (by decide)
  have x24 := ne .x24 (by decide)
  have x25 := ne .x25 (by decide)
  have x26 := ne .x26 (by decide)
  have x27 := ne .x27 (by decide)
  have x28 := ne .x28 (by decide)
  have x29 := ne .x29 (by decide)
  have x30 := ne .x30 (by decide)
  have x31 := ne .x31 (by decide)
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,x3,x4,x6,x11,x13,x14,x16,x17,x18,x19,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31,
    Ne.symm s8,Ne.symm s9,Ne.symm s20,Ne.symm s21]

theorem run_enter (s : MachineState) (pc : s.pc=4096) (nz : s.getReg .x16≠0#64) :
    Runs image s (Pure.pure (entryState s 33)) 33 0 := deterministic (enter s pc nz)

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayIndex
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] execute ArtifactEncoding.decode

def indexOps (v : Fin 32) : List Cmd := [.slli .x10 .x7 8, .add .x10 .x10 (if v.val=0 then .x20 else .x28)]
def pickOps : List Cmd := [.slli .x29 .x29 7,.add .x29 .x29 .x3]
/-- The path variant of position `i`: its depth-21 pair within the group. -/
def variantOf (i : Index) : Fin 32 := ⟨i.val/8%32,Nat.mod_lt _ (by decide)⟩
def loadIndex (c : Fin OpeningCode.K) (s : MachineState) := execInstrBr s (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val)))
def picked (c : Fin OpeningCode.K) (s : MachineState) := seq (execInstrBr (loadIndex c s) (.ANDI .x29 .x7 248)) pickOps
def called (c : Fin OpeningCode.K) (s : MachineState) := execInstrBr (picked c s) (.JALR .x1 .x29 0)
def masked (c : Fin OpeningCode.K) (s : MachineState) := execInstrBr (called c s) (.ANDI .x7 .x7 3840)
def indexed (c : Fin OpeningCode.K) (v : Fin 32) (s : MachineState) := seq (masked c s) (indexOps v)
def copyPC (c : Fin OpeningCode.K) := OpeningCode.A0+5*c.val

private theorem load_offset (c : Fin OpeningCode.K) : signExtend12 (BitVec.ofNat 12 (8*c.val))=BitVec.ofNat 64 (8*c.val) := by
  revert c;decide +kernel

private theorem single (s t : MachineState) (op : Instr) (code : fetch image s=some (.base op))
    (step : ordinaryStep s (.base op)=some t) (cyc : instructionCycles (.base op)=1) : Runs image s (Pure.pure t) 1 0 := by
  apply deterministic;intro fuel
  rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code step,cyc]

private theorem chain {s t u : MachineState} {a b : Nat} (x : Runs image s (Pure.pure t) a 0) (y : Runs image t (Pure.pure u) b 0) :
    Runs image s (Pure.pure u) (a+b) 0 := by
  have h:=compose (next:=fun _ => Pure.pure u) x (by intro v hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst v;exact y)
  simpa only [pure_bind] using h

private theorem path_bits (n : Nat) (h : n<16777216) :
    (BitVec.ofNat 64 n &&& signExtend12 (248#12)) <<< (7:Nat)=BitVec.ofNat 64 (1024*(n/8%32)) := by
  have m : signExtend12 (248#12)=BitVec.ofNat 64 248 := by decide
  rw [m];apply BitVec.eq_of_toNat_eq
  have low : ∀ x, x<256 → x &&& 248=8*(x/8) := by decide +kernel
  have e : n &&& 248=8*(n/8%32) := by
    have a : n &&& 248=(n &&& 255) &&& 248 := by
      have f : (255:Nat) &&& 248=248 := by decide
      rw [Nat.land_assoc,f]
    have b : n &&& 255=n%256 := Nat.and_two_pow_sub_one_eq_mod n 8
    have c := low (n%256) (Nat.mod_lt _ (by decide))
    rw [a,b,c];omega
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n<2^64 by omega),Nat.mod_eq_of_lt (show (248:Nat)<2^64 by decide),e]
  have q : n/8%32<32 := Nat.mod_lt _ (by decide)
  generalize n/8%32=t at q ⊢
  have p : (2:Nat)^7=128 := by decide
  have p64 : (2:Nat)^64=18446744073709551616 := by decide
  rw [p,p64,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega

theorem even_pc (n : Nat) : wordPC n &&& ~~~1#64=wordPC n := by
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hk,decide_true,Bool.true_and]
  by_cases k0 : k=0
  · subst k0
    have ev : (wordPC n).getLsbD 0=false := by
      simp only [wordPC,BitVec.getLsbD_ofNat,Nat.testBit_zero];simp;omega
    rw [ev,Bool.false_and]
  · have one : (1#64).getLsbD k=false := by simp [BitVec.getLsbD_one,k0]
    rw [one];simp

theorem index_run (c : Fin OpeningCode.K) (i : Index) (s : MachineState) (pc : s.pc=wordPC (copyPC c))
    (valid : accessValid (s.getReg .x17+BitVec.ofNat 64 (8*c.val)) 8=true)
    (val : s.getMem (s.getReg .x17+BitVec.ofNat 64 (8*c.val))=BitVec.ofNat 64 i.val)
    (table : s.getReg .x3=wordPC OpeningCode.V) :
    Runs image s (Pure.pure (indexed c (variantOf i) s)) 8 0 ∧
      (indexed c (variantOf i) s).pc=wordPC (setupPC (variantOf i) 0) ∧
      (called c s).getReg .x1=wordPC (copyPC c+5) := by
  have lim := c.isLt
  have small: i.val<16777216 := i.isLt
  let v:=variantOf i
  have code : fetch image s=some (.base (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val)))) := by
    exact OpeningCode.fetchBody c.val 0 c.isLt (by decide) s (by rw [pc];rfl)
  have op : ordinaryStep s (.base (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val))))=some (loadIndex c s) := by
    change (if accessValid (s.getReg .x17+signExtend12 (BitVec.ofNat 12 (8*c.val))) 8 then some (loadIndex c s) else none)=_
    rw [load_offset,valid] <;> rfl
  have a1 := single _ _ _ code op rfl
  let s1:=loadIndex c s
  have p1 : s1.pc=wordPC (copyPC c+1) := by
    change s.pc+4=_;rw [pc];exact OpeningCode.wpc_succ _ 1
  have got : s1.getReg .x7=BitVec.ofNat 64 i.val := by
    change s.getMem (s.getReg .x17+signExtend12 (BitVec.ofNat 12 (8*c.val)))=_
    rw [load_offset,val]
  let s2:=execInstrBr s1 (.ANDI .x29 .x7 248)
  have a2 := single s1 s2 _ (OpeningCode.fetchBody c.val 1 c.isLt (by decide) s1 p1) rfl rfl
  have p2 : s2.pc=wordPC (copyPC c+2) := by
    change s1.pc+4=_;rw [p1];exact OpeningCode.wpc_succ _ 1
  have listed : Listed image (wordPC (copyPC c+2)) (ops pickOps) := by
    intro j hj t tp
    have lim2 : j<2 := by simpa [ops,pickOps] using hj
    have f:=OpeningCode.fetchBody c.val (2+j) c.isLt (by omega) t
      (by rw [tp,OpeningCode.wpc_succ];apply congrArg wordPC;unfold copyPC;omega)
    interval_cases j <;> exact f
  have a3:=Straight.run image s2 pickOps (p2 ▸ listed)
  let s3:=picked c s
  have p3 : s3.pc=wordPC (copyPC c+4) := by
    rw [show s3=seq s2 pickOps from rfl,seq_pc,p2,OpeningCode.wpc_succ];rfl
  have x29 : s3.getReg .x29=wordPC (OpeningCode.V+256*v.val) := by
    have r:=Sym.reg s2 pickOps .x29 (.plus (.shl (.reg .x29) 7) (.reg .x3)) (by decide +kernel)
    change _=(s2.getReg .x29 <<< (7:Nat))+s2.getReg .x3 at r
    rw [show s3=seq s2 pickOps from rfl,r]
    change ((s1.getReg .x7 &&& signExtend12 (248#12)) <<< (7:Nat))+s.getReg .x3=_
    rw [got,path_bits _ small,table,wordPC,wordPC,BitVec.add_comm,←BitVec.ofNat_add];apply congrArg;simp only [v,variantOf];omega
  let s4:=called c s
  have a4 := single s3 s4 _ (OpeningCode.fetchBody c.val 4 c.isLt (by decide) s3 p3) rfl rfl
  have p4 : s4.pc=wordPC (OpeningCode.V+256*v.val+0) := by
    change (s3.getReg .x29+signExtend12 0) &&& ~~~1#64=_
    have z : signExtend12 (0 : BitVec 12)=0#64 := rfl
    rw [x29,z,BitVec.add_zero,even_pc];rfl
  let s5:=masked c s
  have a5 := single s4 s5 _ (OpeningCode.fetchVariant v.val 0 v.isLt (by decide) s4 p4) rfl rfl
  have p5 : s5.pc=wordPC (OpeningCode.V+256*v.val+1) := by
    change s4.pc+4=_;rw [p4];exact OpeningCode.wpc_succ _ 1
  have chk : ∀ u : Fin 32, restChecked u 1 (indexOps u)=true := by decide +kernel
  have fit : (1 : Nat) + (indexOps v).length ≤ 204 := by simp [indexOps]
  have site : Listed image (wordPC (OpeningCode.V+256*v.val+1)) (ops (indexOps v)) := rest_listed v 1 (indexOps v) fit (chk v)
  have a6:=Straight.run image s5 (indexOps v) (p5 ▸ site)
  refine ⟨chain (chain (chain (chain (chain a1 a2) a3) a4) a5) a6,?_,?_⟩
  · rw [show indexed c v s=seq s5 (indexOps v) from rfl,seq_pc,p5,OpeningCode.wpc_succ]
    simp [indexOps,setupPC,base,offset]; rfl
  · change s3.pc+4=_;rw [p3];exact OpeningCode.wpc_succ _ 1

theorem index_mem (c : Fin OpeningCode.K) (v : Fin 32) (s : MachineState) : (indexed c v s).mem=s.mem := rfl

private theorem mask_low8 (n : Nat) (hn : n < 16777216) :
    (BitVec.ofNat 64 n &&& signExtend12 (3840#12)) = BitVec.ofNat 64 (256 * (n / 256)) := by
  have c : signExtend12 (3840#12)=18446744073709551360#64 := by decide
  have sh : ((BitVec.ofNat 64 n >>> (8 : Nat)) <<< (8 : Nat)) = BitVec.ofNat 64 (256 * (n / 256)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← sh, c]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · interval_cases k <;> simp <;> (try (intro _; decide))
  · rw [show 8 + (k - 8) = k by omega]
    have bit : (18446744073709551360 : Nat).testBit k = true := by
      interval_cases k <;> decide
    simp [bit, h8, hk]

private theorem called_keep (c : Fin OpeningCode.K) (s : MachineState) (q : Reg) (a : Reg.x7≠q) (b : Reg.x29≠q) (d : Reg.x1≠q) :
    (called c s).getReg q=s.getReg q := by
  have k:=keep (execInstrBr (loadIndex c s) (.ANDI .x29 .x7 248)) pickOps q (by simp [pickOps,dest,b])
  change ((picked c s).setReg .x1 ((picked c s).pc+4)).getReg q=_
  rw [Opening.getReg_setReg,if_neg (fun h => d h.1),show (picked c s).getReg q=_ from k]
  exact (MachineState.getReg_setReg_ne _ _ _ _ b).trans ((MachineState.getReg_setReg_ne _ _ _ _ a))

private theorem masked_keep (c : Fin OpeningCode.K) (s : MachineState) (q : Reg) (a : Reg.x7≠q) :
    (masked c s).getReg q=(called c s).getReg q := by
  change (((called c s).setReg .x7 _).setPC _).getReg q=_
  rw [MachineState.getReg_setPC,Opening.getReg_setReg,if_neg (fun h => a h.1)]

theorem index_regs (c : Fin OpeningCode.K) (s : MachineState) (i : Index)
    (val : s.getMem (s.getReg .x17+BitVec.ofNat 64 (8*c.val))=BitVec.ofNat 64 i.val)
    (base : s.getReg .x28=4831842472) (base1 : s.getReg .x20=4831844520) :
    let v := variantOf i
    (indexed c v s).getReg .x7=BitVec.ofNat 64 (256*(i.val/256)) ∧
    (indexed c v s).getReg .x10=wordAddress (source 0 (i.val/256) (startCell v 0)) := by
  let v := variantOf i
  have small: i.val<16777216 := i.isLt
  have got : (called c s).getReg .x7=BitVec.ofNat 64 i.val := by
    have k:=keep (execInstrBr (loadIndex c s) (.ANDI .x29 .x7 248)) pickOps .x7 (by simp [pickOps,dest])
    change ((picked c s).setReg .x1 ((picked c s).pc+4)).getReg .x7=_
    rw [Opening.getReg_setReg,if_neg (by decide),show (picked c s).getReg .x7=_ from k]
    change s.getMem (s.getReg .x17+signExtend12 (BitVec.ofNat 12 (8*c.val)))=_
    rw [load_offset,val]
  have m7 : (masked c s).getReg .x7=BitVec.ofNat 64 (256*(i.val/256)) := by
    change (called c s).getReg .x7 &&& signExtend12 (3840#12)=_
    rw [got,mask_low8 i.val small]
  have chk7 : ∀ u : Fin 32, (Sym.sym (indexOps u)).reg .x7 = .reg .x7 := by decide +kernel
  have chk10 : ∀ u : Fin 32, (Sym.sym (indexOps u)).reg .x10 =
      .plus (.shl (.reg .x7) 8) (.reg (if u.val=0 then .x20 else .x28)) := by decide +kernel
  have reg7 := Sym.reg (masked c s) (indexOps v) .x7 (.reg .x7) (chk7 v)
  have reg10 := Sym.reg (masked c s) (indexOps v) .x10 _ (chk10 v)
  change _=(masked c s).getReg .x7 at reg7
  change _=((masked c s).getReg .x7 <<< (8:Nat))+(masked c s).getReg (if v.val=0 then .x20 else .x28) at reg10
  rw [m7] at reg7 reg10
  refine ⟨reg7,reg10.trans ?_⟩
  by_cases hv0 : v.val = 0
  · have sc : startCell (variantOf i) 0 = 1 := by simp [startCell, holeOf, v, hv0]
    simp only [hv0, ite_true, sc]
    rw [show (masked c s).getReg .x20=s.getReg .x20 from
      (masked_keep c s .x20 (by decide)).trans (called_keep c s .x20 (by decide) (by decide) (by decide)),
      base1,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (256*(i.val/256))*BitVec.ofNat 64 256+BitVec.ofNat 64 4831844520=BitVec.ofNat 64 _
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64)
    unfold source; dsimp; omega
  · have sc : startCell (variantOf i) 0 = 0 := by simp [startCell, holeOf, v, hv0]
    simp only [hv0, ite_false, sc]
    rw [show (masked c s).getReg .x28=s.getReg .x28 from
      (masked_keep c s .x28 (by decide)).trans (called_keep c s .x28 (by decide) (by decide) (by decide)),
      base,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (256*(i.val/256))*BitVec.ofNat 64 256+BitVec.ofNat 64 4831842472=BitVec.ofNat 64 _
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64)
    unfold source; dsimp; omega

theorem index_keep (c : Fin OpeningCode.K) (v : Fin 32) (s : MachineState) (q : Reg) (a : Reg.x7≠q) (b : Reg.x10≠q)
    (d : Reg.x29≠q) (e : Reg.x1≠q) : (indexed c v s).getReg q=s.getReg q := by
  have k:=keep (masked c s) (indexOps v) q (by simp [indexOps,dest,a,b])
  exact k.trans ((masked_keep c s q a).trans (called_keep c s q a d e))

theorem index_link (c : Fin OpeningCode.K) (v : Fin 32) (s : MachineState) : (indexed c v s).getReg .x1=(called c s).getReg .x1 := by
  have k:=keep (masked c s) (indexOps v) .x1 (by simp [indexOps,dest])
  exact k.trans (masked_keep c s .x1 (by decide))

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayLatch
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
attribute [local irreducible] execute ArtifactEncoding.decode

/-- The copy that processes the position with `left` positions to go (counting it): copy `K-1` ends each group. -/
def copyOf (left : Nat) : Fin OpeningCode.K := ⟨(128-left%128)%128,Nat.mod_lt _ (by decide)⟩
def loopPC (left : Nat) := wordPC (if left=0 then 13143 else copyPC (copyOf left))
def bumped (s : MachineState) := execInstrBr s (.ADDI .x17 .x17 1024)
def latched (s : MachineState) (left : Nat) := (bumped s).setPC (loopPC (left-1))
/-- The latch exits after two instructions on the last group and loops back after three otherwise. -/
def latchSteps (left : Nat) := if left=1 then 2 else 3

theorem latch_run (s : MachineState) (j left : Nat) (pc : s.pc=wordPC 13140)
    (idx : (bumped s).getReg .x17=GroupedOpening.indexAt (j+1)) (endp : s.getReg .x31=GroupedOpening.indexAt (j+left))
    (nz : 0< left) (lim : j+left≤16777216) (three : left%128=1) : Runs image s (Pure.pure (latched s left)) (latchSteps left) 0 := by
  have code0 : fetch image s=some (.base (.ADDI .x17 .x17 1024)) := OpeningCode.fetchAt 811 _ (by decide +kernel) s pc
  have a : Runs image s (Pure.pure (bumped s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code0 rfl] <;> rfl
  let t:=bumped s
  have tp : t.pc=wordPC 13141 := by change s.pc+4=_;rw [pc] <;> rfl
  have code : fetch image t=some (.base (.BEQ .x17 .x31 8)) := OpeningCode.fetchAt 812 _ (by decide +kernel) t tp
  have t31 : t.getReg .x31=s.getReg .x31 := rfl
  have eqiff : t.getReg .x17=t.getReg .x31 ↔ left-1=0 := by
    rw [idx,t31,endp];unfold GroupedOpening.indexAt;constructor
    · intro e;have v:=congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v;omega
    · intro h;rw [show j+left=j+1 by omega]
  have back : copyOf (left-1)=⟨0,by decide⟩ := by apply Fin.ext;simp only [copyOf];omega
  by_cases h : left-1=0
  · have branch : ordinaryStep t (.base (.BEQ .x17 .x31 8))=some (latched s left) := by
      change some (if t.getReg .x17 == t.getReg .x31 then t.setPC (t.pc+signExtend13 8) else t.setPC (t.pc+4))=_
      rw [tp,eqiff.mpr h]
      simp only [beq_self_eq_true,ite_true,latched,loopPC,ite_eq_left h] <;> rfl
    have b : Runs image t (Pure.pure (latched s left)) 1 0 := by
      apply deterministic;intro fuel
      rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code branch] <;> rfl
    have both:=compose (next:=fun _ => Pure.pure (latched s left)) a
      (by intro v h;simp only [support_pure,Set.mem_singleton_iff] at h;subst v;exact b)
    rw [latchSteps,if_pos (by omega)]
    simpa only [pure_bind] using both
  · have neq : t.getReg .x17≠t.getReg .x31 := fun z => h (eqiff.mp z)
    let u:=t.setPC (t.pc+4)
    have branch : ordinaryStep t (.base (.BEQ .x17 .x31 8))=some u := by
      change some (if t.getReg .x17 == t.getReg .x31 then t.setPC (t.pc+signExtend13 8) else t.setPC (t.pc+4))=_
      have test : (t.getReg .x17 == t.getReg .x31)=false := by simp [beq_iff_eq,neq]
      rw [test];rfl
    have up : u.pc=wordPC 13142 := by change t.pc+4=_;rw [tp] <;> rfl
    have code2 : fetch image u=some (.base (.JAL .x0 2094584)) := OpeningCode.fetchAt 813 _ (by decide +kernel) u up
    have jump : ordinaryStep u (.base (.JAL .x0 2094584))=some (latched s left) := by
      change some ((u.setReg .x0 (u.pc+4)).setPC (u.pc+signExtend21 2094584))=_
      rw [show u.setReg .x0 (u.pc+4)=u from rfl,up]
      simp only [latched,loopPC,ite_eq_right h,back,u] <;> rfl
    have b : Runs image t (Pure.pure u) 1 0 := by
      apply deterministic;intro fuel
      rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code branch] <;> rfl
    have c : Runs image u (Pure.pure (latched s left)) 1 0 := by
      apply deterministic;intro fuel
      rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code2 jump] <;> rfl
    have bc:=compose (next:=fun _ => Pure.pure (latched s left)) b
      (by intro v h;simp only [support_pure,Set.mem_singleton_iff] at h;subst v;exact c)
    have both:=compose (next:=fun _ => Pure.pure (latched s left)) a
      (by intro v h;simp only [support_pure,Set.mem_singleton_iff] at h;subst v;simpa only [pure_bind] using bc)
    rw [latchSteps,if_neg (by omega)]
    simpa only [pure_bind] using both

theorem latch_mem (s : MachineState) (left : Nat) : (latched s left).mem=s.mem := rfl
theorem latch_index (s : MachineState) (left : Nat) : (latched s left).getReg .x17=s.getReg .x17+1024 := by
  change (execInstrBr s (.ADDI .x17 .x17 1024)).getReg .x17=_
  simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg] <;> rfl
theorem latch_reg (s : MachineState) (left : Nat) (q : Reg) (h : q≠.x17) : (latched s left).getReg q=s.getReg q := by
  change (execInstrBr s (.ADDI .x17 .x17 1024)).getReg q=_
  simp [execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,Ne.symm h]

end CommitGolfCandidate.W64.ReplayStep
