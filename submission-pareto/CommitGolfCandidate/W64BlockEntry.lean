import CommitGolfCandidate.W64BlockParts
import CommitGolfCandidate.W64SymbolicBank
import CommitGolfCandidate.W64Frame

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open Seg Straight Node Pointers
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 800000

def firstG (b : Nat) := 65536+64*b
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
def Saved (s t : MachineState) : Prop := ∀ p∈saved, t.getMem (wordAddress p.2.val)=s.getReg p.1

theorem reg_seq (s : MachineState) (cs : List Cmd) (r : Reg) :
    (seq s cs).getReg r=(cs.foldl evalCmd (snap s)).reg r :=
  congrArg (fun v : Bank => v.reg r) (snap_seq s cs)

theorem low_seq (s : MachineState) (cs : List Cmd) (i : Fin 32) :
    (seq s cs).getMem (wordAddress i.val)=(cs.foldl evalCmd (snap s)).low i :=
  congrArg (fun v : Bank => v.low i) (snap_seq s cs)

theorem saved_prologue (s : MachineState) : Saved s (seq s prologue) := by
  have check : ∀ p∈saved, (Sym.sym prologue).mem p.2=.reg p.1 := by decide +kernel
  intro p h
  exact Sym.low s prologue p.2 (.reg p.1) (check p h)

theorem restored_saved (s : MachineState) :
    ∀ p∈saved, (seq s restore).getReg p.1=s.getMem (wordAddress p.2.val) := by
  have check : ∀ p∈saved, (Sym.sym restore).reg p.1=.mem p.2 := by decide +kernel
  intro p h
  exact Sym.reg s restore p.1 (.mem p.2) (check p h)

def stable : List Reg := [.x2,.x3,.x4,.x5,.x6,.x7,.x15,.x24,.x28,.x30,.x31]

theorem stable_prologue (s : MachineState) (r : Reg) (h : r∈stable) :
    (seq s prologue).getReg r=s.getReg r := by
  apply keep
  exact (show ∀ r∈stable, ∀ c∈prologue, dest c≠some r by decide +kernel) r h

theorem stable_restore (s : MachineState) (r : Reg) (h : r∈stable) :
    (seq s restore).getReg r=s.getReg r := by
  apply keep
  exact (show ∀ r∈stable, ∀ c∈restore, dest c≠some r by decide +kernel) r h

private theorem subBase (b : Nat) :
    W (4152+4194304*(b+1))-4198456=W (4194304*b) := by
  rw [show 4152+4194304*(b+1)=4194304*b+4198456 by omega]
  unfold W;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel ..

private theorem shifted (b : Nat) (hb : b<1024) :
    W (4152+4194304*(b+1)) >>> (11:Nat) = W (2048*b+2050) := by
  rw [show 4152+4194304*(b+1) = 2048*(2048*b+2050)+56 by omega]
  generalize hn : 2048*b+2050 = n
  have y : n<2^53 := by omega
  apply BitVec.eq_of_toNat_eq
  have x : 2048*n+56<2^64 := by omega
  have y' : n<2^64 := by omega
  simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y',Nat.shiftRight_eq_div_pow]
  omega

private theorem arenaBase (b : Nat) :
    (W 2100254 + (4294967296 : Word)) + W (2048*b+2050) = W 4297069600 + W (2048*b) := by
  show (W 2100254 + W 4294967296) + W (2048*b+2050) = _
  simp only [W, ← BitVec.ofNat_add]
  congr 1; omega

private theorem scaled (b : Nat) (hb : b<1024) :
    W (4194304*b) >>> (11:Nat) = W (2048*b) := by
  apply BitVec.eq_of_toNat_eq
  have x : 4194304*b<2^64 := by omega
  have y : 2048*b<2^64 := by omega
  simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y,Nat.shiftRight_eq_div_pow]
  omega

theorem prologue_regs (s : MachineState) (b : Nat) (hb : b<1024)
    (msg : s.getReg .x10=W (4152+4194304*(b+1))) (sel : s.getReg .x5=0)
    (s0 : s.getReg .x20=wordAddress (slotGap 0)) (lim : s.getReg .x15=4294967296) :
    let t := seq s prologue
    Entry t (firstG b) 0 none ∧ t.getReg .x16=65536 := by
  let t := seq s prologue
  have reply1 : t.getReg .x14=(W 18446744073705388096+s.getReg .x20)+s.getReg .x10 := Sym.reg s prologue .x14
    (.plus (.plus (.val 18446744073705388096) (.reg .x20)) (.reg .x10)) (by decide +kernel)
  have reply0 : t.getReg .x14=W 4831873192+(s.getReg .x10-4198456) := by
    rw [reply1, s0]
    generalize s.getReg .x10 = x
    change (W 18446744073705388096 + W 4831838256) + x = W 4831873192 + (x - 4198456)
    bv_omega
  have arena1 : t.getReg .x17=(W 2100254+s.getReg .x15)+(s.getReg .x10 >>> (11:Nat)) :=
    Sym.reg s prologue .x17
      (.plus (.plus (.val 2100254) (.reg .x15)) (.shr (.reg .x10) 11)) (by decide +kernel)
  have arena0 : t.getReg .x17=W 4297069600+W (2048*b) := by
    rw [arena1, lim, msg, shifted b hb]; exact arenaBase b
  rw [msg,subBase] at reply0
  have reply : t.getReg .x14=wordAddress (replyStart (firstG b))+30720 := by
    rw [reply0]
    change W 4831873192 + W (4194304*b) = W (8*replyStart (firstG b)) + W 30720
    unfold W;rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg;unfold replyStart firstG unitBase unitFirst cellFirst unitStride;omega
  have ea : W 4297068576+W (2048*b)=wordAddress (treeWord (firstG b)) := by
    unfold W wordAddress;rw [←BitVec.ofNat_add];apply congrArg;unfold treeWord firstG;omega
  have arena' : t.getReg .x17 = wordAddress (treeWord (firstG b)) + 1024 := by
    calc
      _ = W 4297069600 + W (2048*b) := arena0
      _ = (W 4297068576 + W (2048*b)) + 1024 := by
        rw [show W 4297069600 = W 4297068576 + 1024 from rfl,
          BitVec.add_assoc, BitVec.add_comm (1024 : Word) (W (2048*b)), ← BitVec.add_assoc]
      _ = _ := congrArg (fun w : Word => w+1024) ea
  have constant (q : Reg) (v : Word) (check : (Sym.sym prologue).reg q=.val v) : t.getReg q=v := Sym.reg s prologue q (.val v) check
  refine ⟨⟨?_,(stable_prologue s .x5 (by decide)).trans sel,?_,?_,?_⟩,?_⟩
  · intro r v hit
    cases r <;> simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hit
    all_goals subst v
    case x14 => exact reply
    case x17 => exact arena'
    case x8 => exact constant .x8 4096 (by decide +kernel)
    case x9 => exact constant .x9 6144 (by decide +kernel)
    case x18 => exact constant .x18 8192 (by decide +kernel)
    case x19 => exact constant .x19 10240 (by decide +kernel)
    case x20 => exact constant .x20 12288 (by decide +kernel)
    case x21 => exact constant .x21 16384 (by decide +kernel)
    case x22 => exact constant .x22 20480 (by decide +kernel)
    case x23 => exact constant .x23 22528 (by decide +kernel)
    case x29 => exact constant .x29 24576 (by decide +kernel)
    case x25 => exact constant .x25 26624 (by decide +kernel)
    case x26 => exact constant .x26 28672 (by decide +kernel)
    case x27 => exact constant .x27 32768 (by decide +kernel)
  · exact constant .x11 64 (by decide +kernel)
  · exact constant .x13 0 (by decide +kernel)
  · exact constant .x1 16383 (by decide +kernel)
  · exact constant .x16 65536 (by decide +kernel)

end CommitGolfCandidate.W64.Block
