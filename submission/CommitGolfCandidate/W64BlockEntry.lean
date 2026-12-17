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

theorem bias_prologue (s : MachineState) (bias : LowBias s) : LowBias (seq s prologue) := by
  have c11 : (Sym.sym prologue).mem 11 = .mem 11 := by decide +kernel
  have c12 : (Sym.sym prologue).mem 12 = .mem 12 := by decide +kernel
  exact ⟨(Sym.low s prologue 11 (.mem 11) c11).trans bias.1,
         (Sym.low s prologue 12 (.mem 12) c12).trans bias.2⟩

theorem restored_saved (s : MachineState) :
    ∀ p∈saved, (seq s restore).getReg p.1=s.getMem (wordAddress p.2.val) := by
  have check : ∀ p∈saved, (Sym.sym restore).reg p.1=.mem p.2 := by decide +kernel
  intro p h
  exact Sym.reg s restore p.1 (.mem p.2) (check p h)

def stable : List Reg := [.x2,.x3,.x5,.x15,.x24,.x28,.x31]

theorem stable_prologue (s : MachineState) (r : Reg) (h : r∈stable) :
    (seq s prologue).getReg r=s.getReg r := by
  apply keep
  exact (show ∀ r∈stable, ∀ c∈prologue, dest c≠some r by decide +kernel) r h

theorem stable_restore (s : MachineState) (r : Reg) (h : r∈stable) :
    (seq s restore).getReg r=s.getReg r := by
  apply keep
  exact (show ∀ r∈stable, ∀ c∈restore, dest c≠some r by decide +kernel) r h

private theorem scaled_bias (b : Nat) (hb : b<1024) :
    (W 8800396378112 + W (4152 + 4194304*(b+1))) >>> (11:Nat) =
      W 2101248 + W 4294967296 + W (2050 + 2048*b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 8800396378112 + (4152 + 4194304*(b+1)) < 2^64 := by omega
  have h2 : 2101248 + 4294967296 + (2050 + 2048*b) < 2^64 := by omega
  unfold W
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add]
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2,Nat.shiftRight_eq_div_pow]
  omega

theorem prologue_regs (s : MachineState) (b : Nat) (hb : b<1024)
    (msg : s.getReg .x10=W (4152+4194304*(b+1))) (sel : s.getReg .x5=0)
    (bias : LowBias s) :
    let t := seq s prologue
    Entry t (firstG b) 0 none ∧ t.getReg .x16=131072 := by
  let t := seq s prologue
  have reply0 : t.getReg .x14=s.getMem (wordAddress 11) + s.getReg .x10 :=
    Sym.reg s prologue .x14 (.plus (.mem 11) (.reg .x10)) (by decide +kernel)
  have arena0 : t.getReg .x17=(s.getMem (wordAddress 12) + s.getReg .x10) >>> (11:Nat) :=
    Sym.reg s prologue .x17 (.shr (.plus (.mem 12) (.reg .x10)) 11) (by decide +kernel)
  change t.getReg .x14 = memoryView s 11 + s.getReg .x10 at reply0
  change t.getReg .x17 = (memoryView s 12 + s.getReg .x10) >>> (11:Nat) at arena0
  rw [msg,bias.1] at reply0
  rw [msg,bias.2] at arena0
  have c12 : (8800396378112 : Word) = W 8800396378112 := rfl
  rw [c12,scaled_bias b hb] at arena0
  have reply : t.getReg .x14=wordAddress (replyStart (firstG b))+67584 := by
    rw [reply0]
    change W 4827711600 + W (4152+4194304*(b+1)) = W (8*replyStart (firstG b)) + W 67584
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold replyStart firstG unitBase unitFirst cellFirst unitStride
    omega
  have arena' : t.getReg .x17 = wordAddress (treeWord (firstG b)) + 2018 := by
    rw [arena0]
    change W 2101248 + W 4294967296 + W (2050+2048*b) = W (8*treeWord (firstG b)) + W 2018
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold treeWord firstG
    omega
  have constant (q : Reg) (v : Word) (check : (Sym.sym prologue).reg q=.val v) : t.getReg q=v := Sym.reg s prologue q (.val v) check
  refine ⟨⟨?_,(stable_prologue s .x5 (by decide)).trans sel,?_,?_,?_⟩,?_⟩
  · intro r v hit
    cases r <;> simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hit
    all_goals subst v
    case x14 => exact reply
    case x17 => exact arena'
    case x8 => exact constant .x8 4096 (by decide +kernel)
    case x9 => exact constant .x9 8192 (by decide +kernel)
    case x18 => exact constant .x18 12288 (by decide +kernel)
    case x19 => exact constant .x19 16384 (by decide +kernel)
    case x20 => exact constant .x20 20480 (by decide +kernel)
    case x21 => exact constant .x21 24576 (by decide +kernel)
    case x22 => exact constant .x22 28672 (by decide +kernel)
    case x23 => exact constant .x23 32768 (by decide +kernel)
    case x25 => exact constant .x25 36864 (by decide +kernel)
    case x26 => exact constant .x26 40960 (by decide +kernel)
    case x27 => exact constant .x27 45056 (by decide +kernel)
    case x29 => exact constant .x29 49152 (by decide +kernel)
    case x30 => exact constant .x30 53248 (by decide +kernel)
    case x4 => exact constant .x4 57344 (by decide +kernel)
    case x7 => exact constant .x7 61440 (by decide +kernel)
    case x6 => exact constant .x6 65536 (by decide +kernel)
  · exact constant .x11 64 (by decide +kernel)
  · exact constant .x13 0 (by decide +kernel)
  · exact constant .x1 16383 (by decide +kernel)
  · exact constant .x16 131072 (by decide +kernel)

end CommitGolfCandidate.W64.Block
