import CommitGolf.Artifact
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.WriteMemoryCore
import CommitGolfCandidate.S5Model
import Mathlib.Tactic
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
def pcAt (i : Nat) := BitVec.ofNat 64 (76852+4*i)
theorem pc_succ (n : Nat) : pcAt (n+1) = pcAt n+4 := by
  unfold pcAt
  rw [show 76852+4*(n+1) = (76852+4*n)+4 by omega, BitVec.ofNat_add]; rfl
namespace Machine
inductive Code | opening deriving DecidableEq
def Code.image (_ : Code): Image := Artifact.submission.image .opening
def Code.count (_ : Code) : Nat := 51238
def Code.payload (_ : Code) : ArtifactEncoding.Packed 69884 := Artifact.openingCode
def Code.word (c : Code) (n : Nat) : BitVec 32 :=
  if h : n<c.count then c.payload.get 32 ⟨18189+n,by have : c.count=51238:=rfl;omega⟩ else 0

private theorem packedLookup {m : Nat} (a : ArtifactEncoding.Packed m) (n : Nat) (h : n<m) :
    (ArtifactEncoding.decode 32 a)[n]?=some (a.get 32 ⟨n,h⟩) := by
  simp only [ArtifactEncoding.decode,List.getElem?_ofFn,dif_pos h]
attribute [local irreducible] ArtifactEncoding.decode

theorem fetched (c : Code) (n : Nat) (hi : n<c.count) (s : MachineState) (pc : s.pc=pcAt n) :
    fetch c.image s=decodeInstruction (c.word n) := by
  have atWord : c.image.code[18189+n]?=some (c.word n) := by
    rw [Code.word,dif_pos hi]
    cases c with
    | opening=>exact packedLookup Artifact.openingCode (18189+n) (by change n<51238 at hi;omega)
  have small : c.count<60000:=by cases c <;> decide
  simp only [fetch,pc,pcAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 76852+4*n<2^64 by omega)]
  rw [if_pos (by constructor <;> omega)]
  rw [show (76852+4*n-4096)/4=18189+n by omega,atWord]

def Runs (c : Code) (s t : MachineState) (steps cycles : Nat) := ∀ fuel coins,
  execute c.image (fuel+steps) s coins=(do let r←execute c.image fuel t coins;pure (r.charge cycles 0))

theorem Runs.refl (c : Code) (s : MachineState) : Runs c s s 0 0 := by
  intro fuel coins;simp [Execution.charge]

theorem Runs.trans {c : Code} {s t u : MachineState} {a b m n : Nat}
    (x : Runs c s t a m) (y : Runs c t u b n) : Runs c s u (a+b) (m+n) := by
  intro fuel coins
  rw [show fuel+(a+b)=fuel+b+a by omega,x,y];simp [bind_assoc,Execution.charge,Nat.add_assoc]

theorem one {c : Code} {n : Nat} (hi : n<c.count) {s t : MachineState} (pc : s.pc=pcAt n)
    (op : Instr) (code : decodeInstruction (c.word n)=some (.base op)) (step : ordinaryStep s (.base op)=some t) :
    Runs c s t 1 (instructionCycles (.base op)) :=
  fun fuel coins=>execute_ordinary_step _ _ _ _ fuel coins ((fetched c n hi s pc).trans code) step


abbrev W (a : Nat) := BitVec.ofNat 64 a
def byte (s : MachineState) (a : Nat) := s.getByte (W a)
def proofBase := 12079599648
def indexBase := 7650414624
def valueBase := 7784632352
def Matches (c : Code) (p : Nat) (xs : List Instr) :=
  ∀ j (hj : j<xs.length),decodeInstruction (c.word (p+j))=some (.base xs[j])
def Safe (a n : Nat) := a+n≤MEMORY_BYTES ∧ a%n=0
theorem Safe.valid {a n : Nat} (ok : Safe a n) : accessValid (W a) n=true := by
  have sr:=ok.1;unfold MEMORY_BYTES at sr
  simp only [accessValid,rangeValid,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a<2^64),ok.1,ok.2,decide_true,Bool.true_and]
theorem wordNumber {a b : Nat} (ba : a<2^64) (bb : b<2^64) (e : W a=W b) : a=b := by
  have h:=congrArg BitVec.toNat e
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ba,Nat.mod_eq_of_lt bb] using h

theorem byteWord (s : MachineState) (a : Nat) :
    byte s a=extractByte (s.getMem (W (8*(a/8)))) (a%8) := by
  simpa only [Nat.div_add_mod a 8,Nat.div_eq_of_lt (Nat.mod_lt a (by decide : 0<8)),Nat.mul_zero,Nat.add_zero,
    Nat.mod_eq_of_lt (Nat.mod_lt a (by decide : 0<8)),byte,W] using aligned_byte s (a/8) (a%8) (by omega)

def Wrote (s t : MachineState) (a n : Nat) (val : Nat→Byte) := ∀ q,q<2^64 →
  byte t q=if a≤q ∧ q<a+n then val (q-a) else byte s q

theorem storedFlag (s : MachineState) (a : Nat) (v : Byte) (ba : a<2^64) :
    Wrote s (s.setByte (W a) v) a 1 (fun _=>v) := by
  intro q bq;unfold byte;rw [set_byte_read]
  by_cases eqv : q=a
  · subst q;rw [if_pos rfl,if_pos (by omega)]
  · have distinct : W q≠W a:=fun e=>eqv (wordNumber bq ba e)
    rw [if_neg distinct,if_neg (by omega)]

theorem Wrote.mem {s t t' : MachineState} {a n : Nat} {v : Nat→Byte} (w : Wrote s t a n v)
    (e : t'.mem=t.mem) : Wrote s t' a n v := by
  intro q h;simpa only [byte,MachineState.getByte,MachineState.getMem,e] using w q h

theorem shifted (n k : Nat) : W n <<< k=W (n*2^k) := by
  apply BitVec.eq_of_toNat_eq;simp [W,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_mod]
theorem shr (n k : Nat) (small : n<2^64) : W n >>> k=W (n/2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) small)]
theorem divThree (n : Nat) (small : n<2^64) : rv64_divu (W n) 3=W (n/3) := by
  change W n/(3 : Word)=_;apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change n/3=n/3%2^64;exact (Nat.mod_eq_of_lt (by omega)).symm
theorem modThree (n : Nat) (small : n<2^64) : rv64_remu (W n) 3=W (n%3) := by
  change W n%(3 : Word)=_;apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change n%3=n%3%2^64;exact (Nat.mod_eq_of_lt (by omega)).symm

theorem divSix (n : Nat) (small : n<2^64) : rv64_divu (W n) 6=W (n/6) := by
  change W n/(6 : Word)=_;apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change n/6=n/6%2^64;exact (Nat.mod_eq_of_lt (by omega)).symm
theorem modSix (n : Nat) (small : n<2^64) : rv64_remu (W n) 6=W (n%6) := by
  change W n%(6 : Word)=_;apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change n%6=n%6%2^64;exact (Nat.mod_eq_of_lt (by omega)).symm

theorem prev (n : Nat) (pos : 0<n) : W n+18446744073709551615=W (n-1) := by
  change BitVec.ofNat 64 n+(-1)=_;rw [←BitVec.sub_eq_add_neg];exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) pos
def stands (c : Code) (n : Nat) (op : Instr) : Bool :=
  match decodeInstruction (c.word n) with | some (.base actual)=>decide (actual=op) | _=>false
theorem stood {c : Code} {n : Nat} {op : Instr} (h : stands c n op) : decodeInstruction (c.word n)=some (.base op) := by
  unfold stands at h;split at h
  · next actual e=>rw [e,of_decide_eq_true h]
  · contradiction

inductive Edge | jump | eqv | neq deriving DecidableEq
structure Control where
  pc : Nat
  target : Nat
  kind : Edge
  lhs : Reg:=.x0
  rhs : Reg:=.x0
deriving DecidableEq

def Control.off (e : Control) (width : Nat) := BitVec.ofInt width (4*((e.target : Int)-(e.pc : Int)))
def Control.instr (e : Control) : Instr := match e.kind with
  | .jump=>.JAL .x0 (e.off 21) | .eqv=>.BEQ e.lhs e.rhs (e.off 13) | .neq=>.BNE e.lhs e.rhs (e.off 13)
def Control.taken (e : Control) (s : MachineState) : Bool := match e.kind with
  | .jump=>true | .eqv=>s.getReg e.lhs==s.getReg e.rhs | .neq=>s.getReg e.lhs != s.getReg e.rhs
def Control.dest (e : Control) (s : MachineState) := if e.taken s then e.target else e.pc+1

def Control.valid (c : Code) (e : Control) := e.pc<c.count ∧ stands c e.pc e.instr ∧
  (match e.kind with | .jump=>pcAt e.pc+signExtend21 (e.off 21) | _=>pcAt e.pc+signExtend13 (e.off 13))=pcAt e.target
instance (c : Code) (e : Control) : Decidable (e.valid c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Control.run (e : Control) (c : Code) (s : MachineState) (pc : s.pc=pcAt e.pc) (valid : e.valid c) :
    Runs c s (s.setPC (pcAt (e.dest s))) 1 1 := by
  obtain ⟨hn,enc,target⟩:=valid
  have price : instructionCycles (.base e.instr)=1:=by unfold Control.instr;cases e.kind <;> rfl
  suffices h : Runs c s (s.setPC (pcAt (e.dest s))) 1 (instructionCycles (.base e.instr)) by simpa only [price] using h
  apply one hn pc _ (stood enc)
  unfold Control.dest Control.taken Control.instr
  cases ek : e.kind <;> simp only [ek] at target
  · simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,target,ite_true];rfl
  · change some (if s.getReg e.lhs==s.getReg e.rhs then s.setPC (s.pc+signExtend13 (e.off 13)) else s.setPC (s.pc+4))=_
    rw [pc,target,←pc_succ];split <;> rfl
  · change some (if s.getReg e.lhs != s.getReg e.rhs then s.setPC (s.pc+signExtend13 (e.off 13)) else s.setPC (s.pc+4))=_
    rw [pc,target,←pc_succ];split <;> rfl
abbrev conditional (c : Code) (site destPC : Nat) (a b : Reg) (equal : Bool) :=
  let e : Control:=⟨site,destPC,if equal then .eqv else .neq,a,b⟩
  e.valid c

theorem branch (c : Code) (site destPC : Nat) (a b : Reg) (equal : Bool) (valid : conditional c site destPC a b equal)
    (s : MachineState) (pc : s.pc=pcAt site) :
    Runs c s (s.setPC (pcAt (if ((s.getReg a==s.getReg b)==equal) then destPC else site+1))) 1 1 := by
  let e : Control:=⟨site,destPC,if equal then .eqv else .neq,a,b⟩
  have h:=e.run c s pc valid
  have same : e.taken s=((s.getReg a==s.getReg b)==equal):=by
    cases equal <;> simp [e,Control.taken,bne]
  simpa only [Control.dest,same,e] using h

abbrev directs (c : Code) (site destPC : Nat) := (⟨site,destPC,.jump,.x0,.x0⟩ : Control).valid c
theorem jump (c : Code) (site destPC : Nat) (s : MachineState) (pc : s.pc=pcAt site) (v : directs c site destPC) :
    Runs c s (s.setPC (pcAt destPC)) 1 1 :=
  (⟨site,destPC,.jump,.x0,.x0⟩ : Control).run c s pc v

theorem alternate (c : Code) (site yes no : Nat) (a b : Reg) (equal : Bool)
    (short : conditional c site (site+2) a b equal) (far : directs c (site+1) no)
    (yesPC : yes=site+2) (s : MachineState) (pc : s.pc=pcAt site) :
    let choose:=((s.getReg a==s.getReg b)==equal)
    Runs c s (s.setPC (pcAt (if choose then yes else no))) (if choose then 1 else 2) (if choose then 1 else 2) := by
  have first:=branch c site (site+2) a b equal short s pc
  by_cases pick : ((s.getReg a==s.getReg b)==equal)=true
  · simpa only [pick,ite_true,yesPC] using first
  · have f : Runs c s (s.setPC (pcAt (site+1))) 1 1:=by simpa only [if_neg pick] using first
    have both:=f.trans (jump c (site+1) no (s.setPC (pcAt (site+1))) rfl far)
    simp only [if_neg pick];exact both
theorem alternateFar (c : Code) (site yes no : Nat) (a b : Reg) (equal : Bool)
    (short : conditional c site yes a b equal) (far : directs c (site+1) no)
    (s : MachineState) (pc : s.pc=pcAt site) :
    let choose:=((s.getReg a==s.getReg b)==equal)
    Runs c s (s.setPC (pcAt (if choose then yes else no))) (if choose then 1 else 2) (if choose then 1 else 2) := by
  have first:=branch c site yes a b equal short s pc
  by_cases pick : ((s.getReg a==s.getReg b)==equal)=true
  · simpa only [pick,ite_true] using first
  · have f : Runs c s (s.setPC (pcAt (site+1))) 1 1:=by simpa only [if_neg pick] using first
    have both:=f.trans (jump c (site+1) no (s.setPC (pcAt (site+1))) rfl far)
    simp only [if_neg pick];exact both
theorem stepAdd (c : Code) (s : MachineState) (pc : Nat) (d r : Reg) (imm : BitVec 12)
    (small : pc<c.count) (atPC : s.pc=pcAt pc)
    (code : decodeInstruction (c.word pc)=some (.base (.ADDI d r imm))) :
    Runs c s (execInstrBr s (.ADDI d r imm)) 1 1 := one small atPC _ code rfl
theorem getAfterAdd (s : MachineState) (d r : Reg) (imm : BitVec 12) (nonzero : d≠.x0) :
    (execInstrBr s (.ADDI d r imm)).getReg d=s.getReg r+signExtend12 imm:=by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq nonzero]
theorem keepAdd (s : MachineState) (d r k : Reg) (imm : BitVec 12) (away : d≠k) :
    (execInstrBr s (.ADDI d r imm)).getReg k=s.getReg k :=
  MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ away)
theorem addPC {s : MachineState} (d r : Reg) (imm : BitVec 12) {n : Nat} (h : s.pc=pcAt n) :
    (execInstrBr s (.ADDI d r imm)).pc=pcAt (n+1):=(congrArg (·+4) h).trans (pc_succ n).symm

end Machine
end CommitGolfCandidate.S10
