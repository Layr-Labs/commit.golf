import CommitGolfCandidate.R4Mask
import CommitGolfCandidate.D2Words
import CommitGolfCandidate.S5Runs
import CommitGolfCandidate.S5HeaderInterpreter
import CommitGolfCandidate.R4ParentCode
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open S5Machine (pcAt Site Runs runs_step runs_comp runs_pure)
open Chained (Height Output calls wireWidth storeReply)
open S4.Machine (W)
abbrev Run (o : Oracle) (s u : MachineState) (n c q : Nat) := Runs .commit true o s u n c q
def Stable (s u : MachineState) := ∀ q : Reg,q≠.x10 → q≠.x12 → q≠.x31 → u.getReg q=s.getReg q
theorem Stable.trans {a b c} (before:Stable a b) (after:Stable b c) : Stable a c :=
  fun q h1 h2 h3=>(after q h1 h2 h3).trans (before q h1 h2 h3)
structure Mode (s : MachineState) : Prop where
  compress:s.getReg .x5=0
  length:s.getReg .x11=96
  kind:s.getReg .x13=0
theorem Mode.stable {s u} (m:Mode s) (stay:Stable s u) : Mode u :=
  ⟨(stay _ (by decide) (by decide) (by decide)).trans m.compress,
   (stay _ (by decide) (by decide) (by decide)).trans m.length,(stay _ (by decide) (by decide) (by decide)).trans m.kind⟩
def tags : List Reg := [.x1,.x3,.x4,.x6,.x7,.x28,.x8,.x9,.x19,.x14,.x15,.x16,.x17,.x26,.x27]
def tagReg (j : Nat) := if j=0 then Reg.x29 else tags[j-1]?.getD .x29
private theorem tagStable : ∀ j:Fin 16,tagReg j≠.x10 ∧ tagReg j≠.x12 ∧ tagReg j≠.x31 := by decide
/-- One unrolled group reuses the same 42-lane address geometry.
    Heights 8 and 9 run ten banks. Heights 10 and 11 run five banks,
    with a short last destination advance. -/
def bankPeriod (d : Height) : Nat :=
  if d.val < 10 then 10 else if d.val < 12 then 5 else if d.val < 15 then 2 else 1
def bankIndex (d : Height) (b : Nat) := b % bankPeriod d
def oddBank (j : Nat) : Bool := decide (j%2=1)
def ahead (d : Height) (b : Nat) := oddBank (bankIndex d b)
def dstBias (back : Bool) : Nat := if back then 2016 else 0
theorem bankIndex_lt (d : Height) (b : Nat) : bankIndex d b < bankPeriod d :=
  Nat.mod_lt _ (by unfold bankPeriod; split_ifs <;> decide)
theorem bankIndex_zero (d : Height) : bankIndex d 0=0 := Nat.zero_mod _

structure LaneRegs (d : Height) (b : Nat) (s : MachineState) extends Mode s : Prop where
  src : s.getReg .x21=W (S5Machine.srcAddr d (42*b)+2048)
  dst : s.getReg .x22=W (S5Machine.dstAddr d (42*b)+dstBias (ahead d b))
  mask : s.getReg .x30=S5Machine.heldMask d
  tag : ∀ j:Fin 16,j.val<calls d → s.getReg (tagReg j)=S5Machine.tagWord d j
  limit : s.getReg .x20=W (S5Machine.srcAddr d (42*(S5Machine.count d/42))+2048)
  stride : s.getReg .x27=4032
  scratch : s.getReg .x24=W 7650410528
theorem LaneRegs.stable {s u d b} (z:LaneRegs d b s) (stay:Stable s u) : LaneRegs d b u := by
  refine ⟨z.toMode.stable stay,(stay _ (by decide) (by decide) (by decide)).trans z.src,
    (stay _ (by decide) (by decide) (by decide)).trans z.dst,(stay _ (by decide) (by decide) (by decide)).trans z.mask,
    ?_,(stay _ (by decide) (by decide) (by decide)).trans z.limit,
    (stay _ (by decide) (by decide) (by decide)).trans z.stride,(stay _ (by decide) (by decide) (by decide)).trans z.scratch⟩
  intro j inside;obtain ⟨a,b,c⟩:=tagStable j;exact (stay _ a b c).trans (z.tag j inside)
attribute [local irreducible] execute readBuffer writeBits
theorem singleStore (o : Oracle) (s : MachineState) (p a : Nat) (base reg : Reg) (off : BitVec 12) (v : Word)
    (ip:s.pc=pcAt p) (site:Site .commit p (.SD base reg off)) (addr:s.getReg base+signExtend12 off=W a)
    (val:s.getReg reg=v) (al:a%8=0) (fit:a+8≤MEMORY_BYTES) :
    let u:=(s.setMem (W a) v).setPC (s.pc+4)
    Run o s u 1 1 0 ∧ u.pc=pcAt (p+1) ∧ (∀ q,u.getReg q=s.getReg q) ∧ u.mem=(s.setMem (W a) v).mem := by
  intro u
  refine ⟨?_,(congrArg (·+4) ip).trans (S5Machine.pc_succ _),fun q=>rfl,rfl⟩
  apply runs_pure;intro fuel
  have step:=S5Machine.sd_run (pg:=.commit) fuel true (site s ip) a addr fit al
  rw [val] at step;exact step
theorem pointer (o : Oracle) (s : MachineState) (p a : Nat) (out base : Reg) (off : BitVec 12) (nz:out≠.x0)
    (ip:s.pc=pcAt p) (site:Site .commit p (.ADDI out base off)) (addr:s.getReg base+signExtend12 off=W a) :
    let u:=(s.setReg out (W a)).setPC (s.pc+4)
    Run o s u 1 1 0 ∧ u.pc=pcAt (p+1) ∧ u.mem=s.mem ∧ u.getReg out=W a ∧ ∀ q,q≠out → u.getReg q=s.getReg q := by
  intro u
  refine ⟨?_,(congrArg (·+4) ip).trans (S5Machine.pc_succ _),?_,MachineState.getReg_setReg_eq nz,?_⟩
  · apply runs_step (site s ip)
    change some ((s.setReg out (s.getReg base+signExtend12 off)).setPC (s.pc+4))=some u
    rw [addr]
  · dsimp [u];cases out <;> rfl
  · intro q ne;exact MachineState.getReg_setReg_ne _ _ _ _ ne.symm
def projected (d : Height) (take : Bool) (v : Output) := if take then storeReply d v else v
def replyOps (last : Bool) : List Instr := [.ECALL]++(if last then [.LHU .x31 .x12 28,.AND .x31 .x31 .x30,.SW .x12 .x31 28] else [])
theorem issue (o : Oracle) (s : MachineState) (p a b : Nat) (d : Height) (cut:S5Machine.chained d) (last : Bool) (w : Output)
    (mode:Mode s) (ip:s.pc=pcAt p) (site:R4.listed p (replyOps last))
    (src:s.getReg .x10=W a) (dst:s.getReg .x12=W b) (ms:s.getReg .x30=S5Machine.heldMask d)
    (af:a+96≤MEMORY_BYTES) (aa:a%8=0) (bf:b+32≤MEMORY_BYTES) (ba:b%8=0) (eq:o.compression (readBuffer s a 96)=w) :
    let n:=(replyOps last).length
    ∃ u,Run o s u n (n+7) 1 ∧ u.pc=pcAt (p+n) ∧ (∀ q,q≠.x31 → u.getReg q=s.getReg q) ∧
      u.mem=(S5Machine.store s b (projected d last w)).mem := by
  intro n;let raw:=writeBits s (W b) w
  have ecall:R4.Site p .ECALL:=by have at0:=R4.listHere site 0 (by simp [replyOps]);simpa [replyOps,R4.Here,R4.Site] using at0
  have one:Run o s raw 1 8 1:=by
    intro fuel;have go:=S5Machine.hash_fixed .commit true o s fuel a b (ecall s ip) mode.compress mode.length mode.kind src dst af aa bf ba
    rw [eq] at go;exact go
  have pc:raw.pc=pcAt (p+1):=(show raw.pc=s.pc+4 from R4.pc_writeBits s (W b) w).trans ((congrArg (·+4) ip).trans (S5Machine.pc_succ _))
  have regs (q:Reg): raw.getReg q=s.getReg q:=writeBits_register ..
  cases last with
  | false=>exact ⟨raw,one,pc,fun q _=>regs q,rfl⟩
  | true=>
    have a1:R4.Site (p+1) (.LHU .x31 .x12 28):=by have a:=R4.listHere site 1 (by decide);simpa [replyOps,R4.Here,R4.Site] using a
    have a2:R4.Site (p+2) (.AND .x31 .x31 .x30):=by have a:=R4.listHere site 2 (by decide);simpa [replyOps,R4.Here,R4.Site] using a
    have a3:R4.Site (p+3) (.SW .x12 .x31 28):=by have a:=R4.listHere site 3 (by decide);simpa [replyOps,R4.Here,R4.Site] using a
    have ptr:raw.getReg .x12=W b:=(regs _).trans dst
    have run:=S5Machine.mask_core_run o raw (p+1) b pc ptr bf ba a1 a2 a3
    have param:=S5Machine.mask_mem raw b _ ptr ((regs _).trans ms)
    have bounds:224≤wireWidth d ∧ wireWidth d≤240:=(show ∀ h:Height,S5Machine.chained h → 224≤wireWidth h ∧ wireWidth h≤240 by decide) d cut
    let u:=S5Machine.maskOut raw
    refine ⟨u,runs_comp one run,?_,?_,param.trans (S5Machine.narrow_reply_memory _ bounds.1 bounds.2 _ _ w ba (bf.trans (by decide)))⟩
    · change u.pc=pcAt (p+4); exact (S5Machine.mask_pc raw).trans ((congrArg (·+12) pc).trans (by unfold pcAt;rw [show (12:Word)=W (4*3) by decide,←BitVec.ofNat_add];apply congrArg W;omega))
    · intro q ne;change (S5Machine.maskAnd raw).getReg q=s.getReg q
      simp only [S5Machine.maskAnd,S5Machine.maskLoad,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne.symm,regs]
end CommitGolfCandidate.RungD.Stream
