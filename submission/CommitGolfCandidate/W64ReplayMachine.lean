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
set_option maxHeartbeats 550000
attribute [local irreducible] execute ArtifactEncoding.decode

def setupPC (r : Fin 5) := base r-(if r.val=0 then 7 else 8)
def top (r : Fin 5) : Nat := match r.val with | 0 => 260 | 1 => 258 | 2 => 257 | 3 => 257 | _ => 256
def bias (r : Fin 5) : Nat := match r.val with | 3 => 2049 | 4 => 1025 | _ => 1
def setupOps (r : Fin 5) : List Cmd :=
  [.lui .x28 (BitVec.ofNat 20 (top r)),.addi .x28 .x28 (BitVec.ofNat 12 (bias r)),
   .slli .x28 .x28 12,.addi .x28 .x28 32,.slli .x29 .x7 (BitVec.ofNat 6 (10-r.val)),
   .add .x12 .x28 .x29]++(if r.val=0 then [] else [.addi .x10 .x30 0])++
  [if r.val=4 then .addi .x21 .x21 8 else .addi .x30 .x12 0]

private def checked (w : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  OpeningCode.appended[w+j-12329]? == (ops cs)[j]?

theorem appended_listed (w : Nat) (cs : List Cmd) (lo : 12329≤ w) (hi : w+cs.length≤12610)
    (h : checked w cs=true) : Listed image (wordPC w) (ops cs) := by
  intro j hj s pc
  have lim : j< cs.length := by simpa [ops] using hj
  let i : Fin 281 := ⟨w+j-12329,by omega⟩
  have atPC : s.pc=wordPC (12329+i.val) := by
    rw [pc,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;dsimp [i];omega
  have f:=OpeningCode.fetchAppended i s atPC
  simp only [checked,List.all_eq_true,beq_iff_eq] at h
  have eq:=h j (List.mem_range.mpr lim)
  rw [List.getElem?_eq_getElem hj] at eq
  simpa only [i,eq,Option.getD_some] using f

theorem setup_listed (r : Fin 5) : Listed image (wordPC (setupPC r)) (ops (setupOps r)) := by
  have checks : ∀ i : Fin 5, 12329≤ setupPC i ∧ setupPC i+(setupOps i).length≤12610 ∧
      checked (setupPC i) (setupOps i)=true := by decide +kernel
  exact appended_listed _ _ (checks r).1 (checks r).2.1 (checks r).2.2

theorem setup_run (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC r)) :
    Runs image s (Pure.pure (seq s (setupOps r))) (setupOps r).length 0 :=
  Straight.run image s (setupOps r) (pc ▸ setup_listed r)

theorem setup_mem (r : Fin 5) (s : MachineState) : (seq s (setupOps r)).mem=s.mem := by
  have check : ∀ i : Fin 5, ∀ q j, Cmd.save q j ∉ setupOps i := by
    intro i q j;fin_cases i <;> simp [setupOps]
  exact noStore s _ (check r)

theorem setup_end (r : Fin 5) (s : MachineState) (pc : s.pc=wordPC (setupPC r)) :
    (seq s (setupOps r)).pc=wordPC (ip r 0) := by
  rw [seq_pc,pc]
  exact (show ∀ i : Fin 5, wordPC (setupPC i)+BitVec.ofNat 64 (4*(setupOps i).length)=wordPC (ip i 0)
    by decide +kernel) r

def shifted (r : Fin 5) : Sym.Expr := .plus (.val (wordAddress (target r 0 0))) (.shl (.reg .x7) (10-r.val))
theorem setup_targets (r : Fin 5) (s : MachineState) (g : Nat) (group_ : s.getReg .x7=BitVec.ofNat 64 g) :
    let t:=seq s (setupOps r)
    t.getReg .x12=wordAddress (target r g 0) ∧ (r.val≠4 → t.getReg .x30=wordAddress (target r g 0)) := by
  have check : ∀ i : Fin 5, (Sym.sym (setupOps i)).reg .x12=shifted i ∧
      (i.val≠4 → (Sym.sym (setupOps i)).reg .x30=.plus (shifted i) (.val 0)) := by decide +kernel
  have a:=Sym.reg s _ _ _ (check r).1
  have eq : Sym.value (snap s) (shifted r)=wordAddress (target r g 0) := by
    change wordAddress (target r 0 0)+(s.getReg .x7 <<< (10-r.val))=_
    rw [group_]
    have pow (k : Nat) : BitVec.twoPow 64 k=BitVec.ofNat 64 (2^k) := by
      apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]
    rw [BitVec.shiftLeft_eq_mul_twoPow,pow,←BitVec.ofNat_mul,wordAddress,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64)
    fin_cases r <;> simp [target,node,width,treeWord] <;> omega
  exact ⟨a.trans eq,fun h => (Sym.reg s _ _ _ ((check r).2 h)).trans
    (by change Sym.value (snap s) (shifted r)+0=_;simpa using eq)⟩

/-- The last stage's setup advances the index cursor by one entry; the others leave it. -/
theorem setup_index (r : Fin 5) (s : MachineState) :
    (seq s (setupOps r)).getReg .x21=s.getReg .x21+(if r.val=4 then 8 else 0) := by
  have check : ∀ i : Fin 5, (Sym.sym (setupOps i)).reg .x21=
      (if i.val=4 then .plus (.reg .x21) (.val 8) else .reg .x21) := by decide +kernel
  have v:=Sym.reg s _ _ _ (check r)
  by_cases h : r.val=4
  · rw [if_pos h] at v ⊢;exact v
  · rw [if_neg h] at v ⊢;exact v.trans (BitVec.add_zero _).symm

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

/-- Registers that the prologue and the replay change and the epilogue does not restore. The donor header rows
716..739 and 4096 write `a0`..`a3` and `s3` before reading them and never read the others before the loop writes them;
`WriterFrame.RelOn` carries this. -/
def wild : List Reg := [.x7,.x10,.x11,.x12,.x13,.x19,.x28,.x29,.x30]

structure ABI (origin s : MachineState) : Prop where
  saved : s.getMem (wordAddress 12)=origin.getReg .x12
  s0 : s.getReg .x8=origin.getReg .x13
  stable : ∀ q, q∉wild → q≠.x8 → q≠.x9 → q≠.x20 → q≠.x21 → s.getReg q=origin.getReg q

/-- Words 12595..12597: donor row 714's `s1 = a2` from the save slot, donor rows 0 and 1 (`s4 = s5 = a5`). -/
def returnOps : List Cmd := [.load .x9 12,.addi .x20 .x15 0,.addi .x21 .x15 0]

def returned (s : MachineState) := (seq s returnOps).setPC (wordPC 716)

theorem return_run (s : MachineState) (pc : s.pc=wordPC 12595) :
    Runs image s (Pure.pure (returned s)) 4 0 := by
  have listed : Listed image (wordPC 12595) (ops returnOps) :=
    appended_listed _ _ (by decide) (by decide) (by decide +kernel)
  have a:=Straight.run image s returnOps (pc ▸ listed)
  let t:=seq s returnOps
  have tp : t.pc=wordPC 12598 := by rw [show t.pc=s.pc+BitVec.ofNat 64 (4*returnOps.length) from seq_pc ..,pc] <;> rfl
  have code : fetch image t=some (.base (.JAL .x0 2049624)) :=
    OpeningCode.fetchAppended ⟨269,by decide⟩ t tp
  have jump : ordinaryStep t (.base (.JAL .x0 2049624))=some (returned s) := by
    change some ((t.setReg .x0 (t.pc+4)).setPC (t.pc+signExtend21 2049624))=_
    rw [show t.setReg .x0 (t.pc+4)=t from rfl,tp] <;> rfl
  have b : Runs image t (Pure.pure (returned s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code jump] <;> rfl
  have both:=compose (next:=fun _ => Pure.pure (returned s)) a
    (by intro v h;simp only [support_pure,Set.mem_singleton_iff] at h;subst v;exact b)
  simpa only [pure_bind,Nat.zero_add,show returnOps.length+1=4 by decide] using both

theorem return_mem (s : MachineState) : (returned s).mem=s.mem :=
  noStore s returnOps (by intro r j;simp [returnOps])

private def resultExpr (q : Reg) : Sym.Expr :=
  if q=.x0 then .val 0 else if q=.x9 then .mem 12 else if q=.x20 then .plus (.reg .x15) (.val 0) else
  if q=.x21 then .plus (.reg .x15) (.val 0) else .reg q

private theorem result_value (s : MachineState) (q : Reg) :
    (returned s).getReg q=Sym.value (snap s) (resultExpr q) := by
  have code : ∀ q : Reg, (Sym.sym returnOps).reg q=resultExpr q := by intro r;cases r <;> decide +kernel
  unfold returned
  rw [MachineState.getReg_setPC]
  exact Sym.reg s returnOps q (resultExpr q) (code q)

/-- The donor's registers at row 716 (after rows 0, 1, 2, 713, 714), without row 715's dead `s2 = 8192`. -/
def atRow716 (origin : MachineState) (q : Reg) : Word :=
  if q=.x20 ∨ q=.x21 then origin.getReg .x15 else if q=.x8 then origin.getReg .x13 else
  if q=.x9 then origin.getReg .x12 else origin.getReg q

theorem return_regs (origin s : MachineState) (abi : ABI origin s) (q : Reg) (w : q∉wild) :
    (returned s).getReg q=atRow716 origin q := by
  apply (result_value s q).trans
  have x15 : s.getReg .x15=origin.getReg .x15 := abi.stable .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases z : q=.x0
  · subst q;rfl
  by_cases a : q=.x9
  · subst q;show s.getMem (wordAddress 12)=origin.getReg .x12;exact abi.saved
  by_cases b : q=.x20
  · subst q;show s.getReg .x15+0=origin.getReg .x15;exact (BitVec.add_zero _).trans x15
  by_cases c : q=.x21
  · subst q;show s.getReg .x15+0=origin.getReg .x15;exact (BitVec.add_zero _).trans x15
  have e : resultExpr q=.reg q := by simp [resultExpr,z,a,b,c]
  rw [e]
  by_cases d : q=.x8
  · subst q;show s.getReg .x8=origin.getReg .x13;exact abi.s0
  · have f : atRow716 origin q=origin.getReg q := by simp [atRow716,a,b,c,d]
    rw [f];exact abi.stable q w d a b c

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

def savedState (s : MachineState) := s.setMem 96 (s.getReg .x12)

theorem entry_memory (s : MachineState) (nz : s.getReg .x16≠0#64) : (entryState s 14).mem=(savedState s).mem := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,savedState,signExtend12,GroupedOpening.mem_of_store] <;> rfl

theorem entry_outside (s : MachineState) (nz : s.getReg .x16≠0#64) (a : Word) (h : a≠96) :
    (entryState s 14).getMem a=s.getMem a := by
  change (entryState s 14).mem a=_
  rw [entry_memory s nz]
  exact MachineState.getMem_setMem_ne h

theorem entry_abi (s : MachineState) (nz : s.getReg .x16≠0#64) : ABI s (entryState s 14) := by
  refine ⟨saved_abi s nz,entry_s0 s nz,?_⟩
  intro q w s8 s9 s20 s21
  have x19 : Reg.x19≠q := by intro h;subst q;exact w (by decide)
  have x11 : Reg.x11≠q := by intro h;subst q;exact w (by decide)
  have x13 : Reg.x13≠q := by intro h;subst q;exact w (by decide)
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,x19,x11,x13,Ne.symm s8,Ne.symm s9,Ne.symm s20,
    Ne.symm s21]

theorem run_enter (s : MachineState) (pc : s.pc=4096) (nz : s.getReg .x16≠0#64) :
    Runs image s (Pure.pure (entryState s 14)) 14 0 := deterministic (enter s pc nz)

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayIndex
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open Straight Seg
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] execute ArtifactEncoding.decode

def indexOps : List Cmd := [.srli .x7 .x7 8,.slli .x10 .x7 16,.add .x10 .x10 .x9]
def loadIndex (s : MachineState) := execInstrBr s (.LD .x7 .x21 0)
def indexed (s : MachineState) := seq (loadIndex s) indexOps

theorem index_run (s : MachineState) (pc : s.pc=wordPC 12344) (valid : accessValid (s.getReg .x21) 8=true) :
    Runs image s (Pure.pure (indexed s)) 4 0 := by
  have code : fetch image s=some (.base (.LD .x7 .x21 0)) := OpeningCode.fetchAppended ⟨15,by decide⟩ s pc
  have op : ordinaryStep s (.base (.LD .x7 .x21 0))=some (loadIndex s) := by
    have off : signExtend12 (0#12)=0#64 := rfl
    change (if accessValid (s.getReg .x21+signExtend12 (0#12)) 8 then some (loadIndex s) else none)=_
    rw [off,BitVec.add_zero,valid] <;> rfl
  have a : Runs image s (Pure.pure (loadIndex s)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code op] <;> rfl
  have p : (loadIndex s).pc=wordPC 12345 := by change s.pc+4=_;rw [pc] <;> rfl
  have site : Listed image (wordPC 12345) (ops indexOps) := appended_listed 12345 indexOps (by decide) (by decide) (by decide +kernel)
  have b:=Straight.run image (loadIndex s) indexOps (p ▸ site)
  have combined:=compose (next:=fun t => pure (seq t indexOps)) a
    (by intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact b)
  simpa only [indexed,pure_bind,Nat.zero_add,show 1+indexOps.length=4 by decide] using combined

theorem index_pc (s : MachineState) (pc : s.pc=wordPC 12344) : (indexed s).pc=wordPC 12348 := by
  rw [indexed,seq_pc];change (s.pc+4)+12=_;rw [pc] <;> rfl
theorem index_mem (s : MachineState) : (indexed s).mem=s.mem := rfl

theorem index_regs (s : MachineState) (i : Index)
    (val : s.getMem (s.getReg .x21)=BitVec.ofNat 64 i.val) (base : s.getReg .x9=4831842472) :
    (indexed s).getReg .x7=BitVec.ofNat 64 (i.val/256) ∧ (indexed s).getReg .x10=wordAddress (source 0 (i.val/256) 0) := by
  have small: i.val<16777216 := i.isLt
  have off : signExtend12 (0#12)=0#64 := rfl
  have got : (loadIndex s).getReg .x7=BitVec.ofNat 64 i.val := by
    change s.getMem (s.getReg .x21+signExtend12 (0#12))=_
    rw [off,BitVec.add_zero,val]
  have quotient : (BitVec.ofNat 64 i.val >>> (8:Nat))=BitVec.ofNat 64 (i.val/256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i.val<2^64),
      Nat.mod_eq_of_lt (by omega : i.val/256<2^64),Nat.shiftRight_eq_div_pow]
  have reg7 := Sym.reg (loadIndex s) indexOps .x7 (.shr (.reg .x7) 8) (by decide +kernel)
  have reg10 := Sym.reg (loadIndex s) indexOps .x10 (.plus (.shl (.shr (.reg .x7) 8) 16) (.reg .x9)) (by decide +kernel)
  change _=(loadIndex s).getReg .x7 >>> (8:Nat) at reg7
  change _=(((loadIndex s).getReg .x7 >>> (8:Nat)) <<< (16:Nat))+(loadIndex s).getReg .x9 at reg10
  rw [got,quotient] at reg7 reg10
  refine ⟨reg7,reg10.trans ?_⟩
  rw [show (loadIndex s).getReg .x9=s.getReg .x9 from rfl,base,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (i.val/256)*BitVec.ofNat 64 65536+BitVec.ofNat 64 4831842472=BitVec.ofNat 64 _
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64)
  change _=8*(603980309+8192*(i.val/256)+256*0);omega

theorem index_keep (s : MachineState) (q : Reg) (a : Reg.x7≠q) (b : Reg.x10≠q) : (indexed s).getReg q=s.getReg q := by
  have k:=keep (loadIndex s) indexOps q (by simp [indexOps,dest,a,b])
  exact k.trans (MachineState.getReg_setReg_ne _ _ _ _ a)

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

/-- The latch only counts down; the last stage's setup advanced the index cursor. -/
def latchOps : List Cmd := [.addi .x20 .x20 4095]
def loopPC (left : Nat) := wordPC (if left=0 then 12595 else 12344)
def latched (s : MachineState) (left : Nat) := (seq s latchOps).setPC (loopPC (left-1))

private theorem finish_branch (t : MachineState) (left : Nat) (pc : t.pc=wordPC 12594)
    (zero : t.getReg .x20=0 ↔ left-1=0) :
    ordinaryStep t (.base (.BNE .x20 .x0 7192))=some (t.setPC (loopPC (left-1))) := by
  change some (if t.getReg .x20 != t.getReg .x0 then t.setPC (t.pc+signExtend13 7192) else t.setPC (t.pc+4))=_
  rw [show t.getReg .x0=0 from rfl,pc]
  by_cases h : left-1=0
  · rw [zero.mpr h]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,loopPC,ite_eq_left h] <;> rfl
  · have neq : t.getReg .x20≠0 := fun z => h (zero.mp z)
    have test : (t.getReg .x20 != (0 : Word))=true := by simp [bne,beq_iff_eq,neq] <;> exact neq
    rw [test];simp only [ite_true,loopPC,ite_eq_right h] <;> rfl

theorem latch_run (s : MachineState) (left : Nat) (pc : s.pc=wordPC 12593) (count : s.getReg .x20=BitVec.ofNat 64 left)
    (nz : 0< left) (lim : left≤16777216) : Runs image s (Pure.pure (latched s left)) 2 0 := by
  have listed : Listed image (wordPC 12593) (ops latchOps) := appended_listed 12593 latchOps (by decide) (by decide) (by decide +kernel)
  let t:=seq s latchOps
  have a:=Straight.run image s latchOps (pc ▸ listed)
  have tp : t.pc=wordPC 12594 := by rw [show t.pc=s.pc+BitVec.ofNat 64 (4*latchOps.length) from seq_pc ..,pc] <;> rfl
  have code : fetch image t=some (.base (.BNE .x20 .x0 7192)) := OpeningCode.fetchAppended ⟨265,by decide⟩ t tp
  have c : t.getReg .x20=BitVec.ofNat 64 (left-1) := by
    change s.getReg .x20+signExtend12 4095=_
    cases left with
    | zero => omega
    | succ k => rw [count,show k+1-1=k by omega,BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
  have isZero : t.getReg .x20=0 ↔ left-1=0 := by
    rw [c];constructor
    · intro eq;have v:=congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v;exact v
    · intro eq;rw [eq] <;> rfl
  have branch : ordinaryStep t (.base (.BNE .x20 .x0 7192))=some (latched s left) :=
    finish_branch t left tp isZero
  have b : Runs image t (Pure.pure (latched s left)) 1 0 := by
    apply deterministic;intro fuel
    rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code branch] <;> rfl
  have both:=compose (next:=fun _ => Pure.pure (latched s left)) a
    (by intro u hu;simp only [support_pure,Set.mem_singleton_iff] at hu;subst u;exact b)
  simpa only [pure_bind,Nat.zero_add,show latchOps.length+1=2 by decide] using both

theorem latch_mem (s : MachineState) (left : Nat) : (latched s left).mem=s.mem := rfl
theorem latch_index (s : MachineState) (left : Nat) : (latched s left).getReg .x21=s.getReg .x21 := rfl
theorem latch_count (s : MachineState) (left : Nat) : (latched s left).getReg .x20=s.getReg .x20+signExtend12 4095 := rfl
theorem latch_reg (s : MachineState) (left : Nat) (q : Reg) (a : Reg.x21≠q) (b : Reg.x20≠q) :
    (latched s left).getReg q=s.getReg q :=
  keep s latchOps q (by simp [latchOps,dest,b])

end CommitGolfCandidate.W64.ReplayStep
