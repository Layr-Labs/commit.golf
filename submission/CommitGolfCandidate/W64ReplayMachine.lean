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

def setupPC (c : Fin OpeningCode.K) (r : Fin 5) := base r+223*c.val-(if r.val=0 then 2 else if r.val=2 then 2 else 3)
def baseReg (r : Fin 5) : Reg := match r.val with | 0 => .x26 | 1 => .x27 | 2 => .x14 | 3 => .x21 | _ => .x18
def back (r : Fin 5) : Nat := match r.val with | 1 => 992 | 2 => 480 | 3 => 224 | _ => 96
def shiftCmds (r : Fin 5) : List Cmd := match r.val with
  | 0 => [.slli .x29 .x7 2, .add .x12 (baseReg r) .x29]
  | 1 => [.slli .x29 .x7 1, .add .x12 (baseReg r) .x29]
  | 2 => [.add .x12 (baseReg r) .x7]
  | 3 => [.srli .x29 .x7 1, .add .x12 (baseReg r) .x29]
  | _ => [.srli .x29 .x7 2, .add .x12 (baseReg r) .x29]
def setupOps (r : Fin 5) : List Cmd :=
  (if r.val=0 then [] else [.addi .x10 .x12 (BitVec.ofNat 12 (4096-back r))])++
  shiftCmds r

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

private def restChecked (off : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  OpeningCode.bodyRest[off+j]? == (ops cs)[j]?

theorem rest_listed (c : Fin OpeningCode.K) (off : Nat) (cs : List Cmd) (fit : off+cs.length≤222)
    (h : restChecked off cs=true) : Listed image (wordPC (OpeningCode.A0+223*c.val+1+off)) (ops cs) := by
  intro j hj s pc
  have lim : j< cs.length := by simpa [ops] using hj
  simp only [restChecked,List.all_eq_true,beq_iff_eq] at h
  have eq:=h j (List.mem_range.mpr lim)
  have f:=OpeningCode.fetchRest c.val (off+j) c.isLt (by omega) s
    (by rw [pc,OpeningCode.wpc_succ];apply congrArg wordPC;omega)
  rw [eq,List.getElem?_eq_getElem hj] at f;exact f

/-- Offset of stage `r`'s setup inside `bodyRest`. -/
def setupOff (r : Fin 5) := offset r-(if r.val=0 then 2 else if r.val=2 then 2 else 3)

theorem setup_listed (c : Fin OpeningCode.K) (r : Fin 5) : Listed image (wordPC (setupPC c r)) (ops (setupOps r)) := by
  have checks : ∀ i : Fin 5, setupOff i+(setupOps i).length≤222 ∧ restChecked (setupOff i) (setupOps i)=true ∧
      setupPC c i=OpeningCode.A0+223*c.val+1+setupOff i := by
    intro i;refine ⟨?_,?_,?_⟩
    · revert i;decide +kernel
    · revert i;decide +kernel
    · fin_cases i <;> simp [setupPC,setupOff,base,offset] <;> omega
  rw [(checks r).2.2];exact rest_listed c _ _ (checks r).1 (checks r).2.1

theorem setup_run (c : Fin OpeningCode.K) (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC c r)) :
    Runs image s (Pure.pure (seq s (setupOps r))) (setupOps r).length 0 :=
  Straight.run image s (setupOps r) (pc ▸ setup_listed c r)

theorem setup_mem (r : Fin 5) (s : MachineState) : (seq s (setupOps r)).mem=s.mem := by
  have check : ∀ i : Fin 5, ∀ q j, Cmd.save q j ∉ setupOps i := by
    intro i q j;fin_cases i <;> simp [setupOps,shiftCmds]
  exact noStore s _ (check r)

theorem setup_end (c : Fin OpeningCode.K) (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC c r)) :
    (seq s (setupOps r)).pc=wordPC (ip c r 0) := by
  rw [seq_pc,pc]
  rw [OpeningCode.wpc_succ];apply congrArg wordPC
  fin_cases r <;> simp [setupPC,ip,base,offset,setupOps,shiftCmds,back] <;> omega

def shifted (r : Fin 5) : Sym.Expr := match r.val with
  | 0 => .plus (.reg (baseReg r)) (.shl (.reg .x7) 2)
  | 1 => .plus (.reg (baseReg r)) (.shl (.reg .x7) 1)
  | 2 => .plus (.reg (baseReg r)) (.reg .x7)
  | 3 => .plus (.reg (baseReg r)) (.shr (.reg .x7) 1)
  | _ => .plus (.reg (baseReg r)) (.shr (.reg .x7) 2)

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

theorem setup_targets (r : Fin 5) (s : MachineState) (g : Nat) (hg : g < 65536)
    (group_ : s.getReg .x7=BitVec.ofNat 64 (256*g))
    (bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)) :
    (seq s (setupOps r)).getReg .x12=wordAddress (target r g 0) := by
  have check : ∀ i : Fin 5, (Sym.sym (setupOps i)).reg .x12=shifted i := by decide +kernel
  have a:=Sym.reg s _ _ _ (check r)
  have eq : Sym.value (snap s) (shifted r)=wordAddress (target r g 0) := by
    have step1 : Sym.value (snap s) (shifted r) = s.getReg (baseReg r) + BitVec.ofNat 64 (2^(10-r.val)*g) := by
      have s256 := shift_256 r g hg
      fin_cases r <;> (simp only [shifted,Sym.value,snap] at s256 ⊢; rw [group_,s256])
    rw [step1,bases r,wordAddress,wordAddress,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64)
    fin_cases r <;> simp [target,node,width,treeWord] <;> omega
  exact a.trans eq

theorem setup_source (r : Fin 5) (s : MachineState) (pos : 0< r.val) :
    (seq s (setupOps r)).getReg .x10=s.getReg .x12+BitVec.ofNat 64 (18446744073709551616-back r) := by
  have check : ∀ i : Fin 5, 0< i.val → (Sym.sym (setupOps i)).reg .x10=
      .plus (.reg .x12) (.val (BitVec.ofNat 64 (18446744073709551616-back i))) := by decide +kernel
  exact Sym.reg s _ _ _ (check r pos)

theorem setup_source_zero (r : Fin 5) (s : MachineState) (zero : r.val=0) :
    (seq s (setupOps r)).getReg .x10=s.getReg .x10 := by
  have check : ∀ i : Fin 5, i.val=0 → (Sym.sym (setupOps i)).reg .x10=.reg .x10 := by decide +kernel
  exact Sym.reg s _ _ _ (check r zero)

theorem setup_index (r : Fin 5) (s : MachineState) :
    (seq s (setupOps r)).getReg .x17=s.getReg .x17 := by
  have check : ∀ i : Fin 5, (Sym.sym (setupOps i)).reg .x17=.reg .x17 := by decide +kernel
  exact Sym.reg s _ _ _ (check r)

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

def wild : List Reg := [.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x17,.x18,.x19,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

structure ABI (origin s : MachineState) : Prop where
  s1 : s.getReg .x9=origin.getReg .x12
  s0 : s.getReg .x8=origin.getReg .x13
  stable : ∀ q, q∉wild → q≠.x8 → q≠.x9 → q≠.x20 → q≠.x21 → s.getReg q=origin.getReg q

def returnOps : List Cmd := [.addi .x20 .x15 0,.addi .x21 .x15 0,.lui .x26 1,.addi .x27 .x0 256,.addi .x10 .x0 1024,
  .addi .x12 .x0 1536,.addi .x11 .x0 200,.addi .x13 .x0 1,.addi .x4 .x0 4095,.addi .x14 .x8 0]

/-- The epilogue does the work of donor rows 723..730 itself and enters the header at row 732: the loop cursor
`x17` already holds the end of the index list, which donor row 731 would compute. -/
def returned (s : MachineState) := (seq s returnOps).setPC (wordPC 732)

theorem return_run (s : MachineState) (pc : s.pc=wordPC 41040) :
    Runs image s (Pure.pure (returned s)) 11 0 := by
  have listed : Listed image (wordPC 41040) (ops returnOps) :=
    appended_listed _ _ (by decide) (by decide +kernel)
  have a:=Straight.run image s returnOps (pc ▸ listed)
  let t:=seq s returnOps
  have tp : t.pc=wordPC 41050 := by rw [show t.pc=s.pc+BitVec.ofNat 64 (4*returnOps.length) from seq_pc ..,pc] <;> rfl
  have code : fetch image t=some (.base (.JAL .x0 1935880)) :=
    OpeningCode.fetchAt 28721 _ (by decide +kernel) t tp
  have jump : ordinaryStep t (.base (.JAL .x0 1935880))=some (returned s) := by
    change some ((t.setReg .x0 (t.pc+4)).setPC (t.pc+signExtend21 1935880))=_
    rw [show t.setReg .x0 (t.pc+4)=t from rfl,tp] <;> rfl
  have b : Runs image t (Pure.pure (returned s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code jump] <;> rfl
  have both:=compose (next:=fun _ => Pure.pure (returned s)) a
    (by intro v h;simp only [support_pure,Set.mem_singleton_iff] at h;subst v;exact b)
  simpa only [pure_bind,Nat.zero_add,show returnOps.length+1=11 by decide] using both

theorem return_mem (s : MachineState) : (returned s).mem=s.mem :=
  noStore s returnOps (by intro r j;simp [returnOps])

/-- Registers the epilogue sets to constants (or, for `x14`, to `s0`). -/
abbrev newRegs : List Reg := [.x26,.x27,.x10,.x12,.x11,.x13,.x4,.x14]

private def resultExpr (q : Reg) : Sym.Expr :=
  if q=.x0 then .val 0 else if q=.x20 then .plus (.reg .x15) (.val 0) else
  if q=.x21 then .plus (.reg .x15) (.val 0) else if q=.x26 then .val 4096 else if q=.x27 then .val 256 else
  if q=.x10 then .val 1024 else if q=.x12 then .val 1536 else if q=.x11 then .val 200 else
  if q=.x13 then .val 1 else if q=.x4 then .val 18446744073709551615 else
  if q=.x14 then .plus (.reg .x8) (.val 0) else .reg q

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
  if q=.x14 then origin.getReg .x13 else origin.getReg q

theorem return_other (s : MachineState) (q : Reg) (z : q≠.x0) (b : q≠.x20) (c : q≠.x21) (n : q∉newRegs) :
    (returned s).getReg q=s.getReg q := by
  apply (result_value s q).trans
  simp only [newRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8⟩:=n
  have e : resultExpr q=.reg q := by simp [resultExpr,z,b,c,n1,n2,n3,n4,n5,n6,n7,n8]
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
    rcases n with h|h|h|h|h|h|h|h <;> subst h <;> try rfl
    show s.getReg .x8+0=origin.getReg .x13;exact (BitVec.add_zero _).trans abi.s0
  have w' : q∉wild := by rcases w with h|h;exact absurd h n;exact h
  simp only [newRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8⟩:=n
  have e : resultExpr q=.reg q := by simp [resultExpr,z,b,c,n1,n2,n3,n4,n5,n6,n7,n8]
  rw [e]
  by_cases a : q=.x9
  · subst q;simp only [atRow732];exact abi.s1
  by_cases d : q=.x8
  · subst q;simp only [atRow732];exact abi.s0
  · have f : atRow732 origin q=origin.getReg q := by simp [atRow732,a,b,c,d,n1,n2,n3,n4,n5,n6,n7,n8]
    rw [f];exact abi.stable q w' d a b c

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayEnter
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open OpeningCode Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
attribute [local irreducible] execute ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local simp] GroupedOpening.setup_pc_setPC GroupedOpening.setup_zero GroupedOpening.mem_of_set GroupedOpening.mem_of_reg

theorem entry_memory (s : MachineState) (nz : s.getReg .x16≠0#64) : (entryState s 25).mem=s.mem := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12]

theorem entry_outside (s : MachineState) (nz : s.getReg .x16≠0#64) (a : Word) (_h : a≠96) :
    (entryState s 25).getMem a=s.getMem a := by
  change (entryState s 25).mem a=_
  rw [entry_memory s nz];rfl

theorem entry_abi (s : MachineState) (nz : s.getReg .x16≠0#64) : ABI s (entryState s 25) := by
  refine ⟨saved_abi s nz,entry_s0 s nz,?_⟩
  intro q w s8 s9 s20 s21
  have x19 : Reg.x19≠q := by intro h;subst q;exact w (by decide)
  have x6 : Reg.x6≠q := by intro h;subst q;exact w (by decide)
  have x14 : Reg.x14≠q := by intro h;subst q;exact w (by decide)
  have x17 : Reg.x17≠q := by intro h;subst q;exact w (by decide)
  have x26 : Reg.x26≠q := by intro h;subst q;exact w (by decide)
  have x27 : Reg.x27≠q := by intro h;subst q;exact w (by decide)
  have x30 : Reg.x30≠q := by intro h;subst q;exact w (by decide)
  have x11 : Reg.x11≠q := by intro h;subst q;exact w (by decide)
  have x13 : Reg.x13≠q := by intro h;subst q;exact w (by decide)
  have x18 : Reg.x18≠q := by intro h;subst q;exact w (by decide)
  have x22 : Reg.x22≠q := by intro h;subst q;exact w (by decide)
  have x23 : Reg.x23≠q := by intro h;subst q;exact w (by decide)
  have x24 : Reg.x24≠q := by intro h;subst q;exact w (by decide)
  have x25 : Reg.x25≠q := by intro h;subst q;exact w (by decide)
  have x28 : Reg.x28≠q := by intro h;subst q;exact w (by decide)
  have x31 : Reg.x31≠q := by intro h;subst q;exact w (by decide)
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,x19,x6,x14,x17,x26,x27,x30,x11,x13,x18,x22,x23,x24,x25,x28,x31,
    Ne.symm s8,Ne.symm s9,Ne.symm s20,Ne.symm s21]

theorem run_enter (s : MachineState) (pc : s.pc=4096) (nz : s.getReg .x16≠0#64) :
    Runs image s (Pure.pure (entryState s 25)) 25 0 := deterministic (enter s pc nz)

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayIndex
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] execute ArtifactEncoding.decode

def indexOps : List Cmd := [.slli .x10 .x7 8,.add .x10 .x10 .x28]
/-- Copy `c` of the unrolled loop loads its index from `8*c` bytes past the cursor. -/
def loadIndex (c : Fin OpeningCode.K) (s : MachineState) := execInstrBr s (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val)))
def masked (c : Fin OpeningCode.K) (s : MachineState) := execInstrBr (loadIndex c s) (.ANDI .x7 .x7 3840)
def indexed (c : Fin OpeningCode.K) (s : MachineState) := seq (masked c s) indexOps
def copyPC (c : Fin OpeningCode.K) := OpeningCode.A0+223*c.val

private theorem load_offset (c : Fin OpeningCode.K) : signExtend12 (BitVec.ofNat 12 (8*c.val))=BitVec.ofNat 64 (8*c.val) := by
  revert c;decide +kernel

theorem index_run (c : Fin OpeningCode.K) (s : MachineState) (pc : s.pc=wordPC (copyPC c))
    (valid : accessValid (s.getReg .x17+BitVec.ofNat 64 (8*c.val)) 8=true) :
    Runs image s (Pure.pure (indexed c s)) 4 0 := by
  have lim := c.isLt
  have code : fetch image s=some (.base (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val)))) := by
    exact OpeningCode.fetchBody c.val 0 c.isLt (by decide) s (by rw [pc];rfl)
  have op : ordinaryStep s (.base (.LD .x7 .x17 (BitVec.ofNat 12 (8*c.val))))=some (loadIndex c s) := by
    change (if accessValid (s.getReg .x17+signExtend12 (BitVec.ofNat 12 (8*c.val))) 8 then some (loadIndex c s) else none)=_
    rw [load_offset,valid] <;> rfl
  have a : Runs image s (Pure.pure (loadIndex c s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code op] <;> rfl
  have p : (loadIndex c s).pc=wordPC (copyPC c+1) := by
    change s.pc+4=_;rw [pc];exact OpeningCode.wpc_succ _ 1
  have code2 : fetch image (loadIndex c s)=some (.base (.ANDI .x7 .x7 3840)) := by
    exact OpeningCode.fetchRest c.val 0 c.isLt (by decide) (loadIndex c s) (by rw [p];rfl)
  have op2 : ordinaryStep (loadIndex c s) (.base (.ANDI .x7 .x7 3840))=some (masked c s) := rfl
  have a2 : Runs image (loadIndex c s) (Pure.pure (masked c s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code2 op2] <;> rfl
  have p2 : (masked c s).pc=wordPC (copyPC c+2) := by
    change (loadIndex c s).pc+4=_;rw [p];exact OpeningCode.wpc_succ _ 1
  have site : Listed image (wordPC (copyPC c+2)) (ops indexOps) := by
    have l := rest_listed c 1 indexOps (by decide) (by decide +kernel)
    rwa [show OpeningCode.A0+223*c.val+1+1=copyPC c+2 by unfold copyPC;omega] at l
  have b:=Straight.run image (masked c s) indexOps (p2 ▸ site)
  have ab:=compose (next:=fun t => pure (masked c s)) a
    (by intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact a2)
  have combined:=compose (next:=fun t => pure (seq t indexOps)) (by simpa only [pure_bind] using ab)
    (by intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact b)
  simpa only [indexed,pure_bind,Nat.zero_add,show 1+1+indexOps.length=4 by decide] using combined

theorem index_pc (c : Fin OpeningCode.K) (s : MachineState) (pc : s.pc=wordPC (copyPC c)) : (indexed c s).pc=wordPC (copyPC c+4) := by
  rw [indexed,seq_pc];change ((s.pc+4)+4)+8=_;rw [pc]
  rw [show (8:Word)=BitVec.ofNat 64 (4*2) from rfl,show (4:Word)=BitVec.ofNat 64 (4*1) from rfl,
    OpeningCode.wpc_succ,OpeningCode.wpc_succ,OpeningCode.wpc_succ]
theorem index_mem (c : Fin OpeningCode.K) (s : MachineState) : (indexed c s).mem=s.mem := rfl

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

theorem index_regs (c : Fin OpeningCode.K) (s : MachineState) (i : Index)
    (val : s.getMem (s.getReg .x17+BitVec.ofNat 64 (8*c.val))=BitVec.ofNat 64 i.val) (base : s.getReg .x28=4831842472) :
    (indexed c s).getReg .x7=BitVec.ofNat 64 (256*(i.val/256)) ∧ (indexed c s).getReg .x10=wordAddress (source 0 (i.val/256) 0) := by
  have small: i.val<16777216 := i.isLt
  have got : (loadIndex c s).getReg .x7=BitVec.ofNat 64 i.val := by
    change s.getMem (s.getReg .x17+signExtend12 (BitVec.ofNat 12 (8*c.val)))=_
    rw [load_offset,val]
  have m7 : (masked c s).getReg .x7=BitVec.ofNat 64 (256*(i.val/256)) := by
    change (loadIndex c s).getReg .x7 &&& signExtend12 (3840#12)=_
    rw [got,mask_low8 i.val small]
  have reg7 := Sym.reg (masked c s) indexOps .x7 (.reg .x7) (by decide +kernel)
  have reg10 := Sym.reg (masked c s) indexOps .x10 (.plus (.shl (.reg .x7) 8) (.reg .x28)) (by decide +kernel)
  change _=(masked c s).getReg .x7 at reg7
  change _=((masked c s).getReg .x7 <<< (8:Nat))+(masked c s).getReg .x28 at reg10
  rw [m7] at reg7 reg10
  refine ⟨reg7,reg10.trans ?_⟩
  rw [show (masked c s).getReg .x28=s.getReg .x28 from rfl,base,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (256*(i.val/256))*BitVec.ofNat 64 256+BitVec.ofNat 64 4831842472=BitVec.ofNat 64 _
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64)
  change _=8*(603980309+8192*(i.val/256)+256*0);omega

theorem index_keep (c : Fin OpeningCode.K) (s : MachineState) (q : Reg) (a : Reg.x7≠q) (b : Reg.x10≠q) : (indexed c s).getReg q=s.getReg q := by
  have k:=keep (masked c s) indexOps q (by simp [indexOps,dest,a,b])
  exact k.trans ((MachineState.getReg_setReg_ne _ _ _ _ a).trans (MachineState.getReg_setReg_ne _ _ _ _ a))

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
def loopPC (left : Nat) := wordPC (if left=0 then 41040 else copyPC (copyOf left))
def bumped (s : MachineState) := execInstrBr s (.ADDI .x17 .x17 1024)
def latched (s : MachineState) (left : Nat) := (bumped s).setPC (loopPC (left-1))
/-- The latch exits after two instructions on the last group and loops back after three otherwise. -/
def latchSteps (left : Nat) := if left=1 then 2 else 3

theorem latch_run (s : MachineState) (j left : Nat) (pc : s.pc=wordPC 41037)
    (idx : (bumped s).getReg .x17=GroupedOpening.indexAt (j+1)) (endp : s.getReg .x31=GroupedOpening.indexAt (j+left))
    (nz : 0< left) (lim : j+left≤16777216) (three : left%128=1) : Runs image s (Pure.pure (latched s left)) (latchSteps left) 0 := by
  have code0 : fetch image s=some (.base (.ADDI .x17 .x17 1024)) := OpeningCode.fetchAt 28708 _ (by decide +kernel) s pc
  have a : Runs image s (Pure.pure (bumped s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code0 rfl] <;> rfl
  let t:=bumped s
  have tp : t.pc=wordPC 41038 := by change s.pc+4=_;rw [pc] <;> rfl
  have code : fetch image t=some (.base (.BEQ .x17 .x31 8)) := OpeningCode.fetchAt 28709 _ (by decide +kernel) t tp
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
    have up : u.pc=wordPC 41039 := by change t.pc+4=_;rw [tp] <;> rfl
    have code2 : fetch image u=some (.base (.JAL .x0 1982968)) := OpeningCode.fetchAt 28710 _ (by decide +kernel) u up
    have jump : ordinaryStep u (.base (.JAL .x0 1982968))=some (latched s left) := by
      change some ((u.setReg .x0 (u.pc+4)).setPC (u.pc+signExtend21 1982968))=_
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
