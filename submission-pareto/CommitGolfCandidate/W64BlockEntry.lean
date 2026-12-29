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
theorem reg_seq (s : MachineState) (cs : List Cmd) (r : Reg) :
    (seq s cs).getReg r=(cs.foldl evalCmd (snap s)).reg r :=
  congrArg (fun v : Bank => v.reg r) (snap_seq s cs)

theorem low_seq (s : MachineState) (cs : List Cmd) (i : Fin 32) :
    (seq s cs).getMem (wordAddress i.val)=(cs.foldl evalCmd (snap s)).low i :=
  congrArg (fun v : Bank => v.low i) (snap_seq s cs)

theorem init_readonly : ∀ r j, Cmd.save r j ∉ initOps := by
  intro r j;simp [initOps,constOps]

theorem tail_readonly : ∀ r j, Cmd.save r j ∉ tailOps := by
  intro r j;simp [tailOps]

theorem init_regs (s : MachineState) (msg : s.getReg .x10=W 4294971448) (sel : s.getReg .x5=0)
    (limit : s.getReg .x15=W 4294967296) (counter : s.getReg .x24=W 9126809632) :
    let t := seq s initOps
    Entry t (firstG 0) 0 none ∧ t.getReg .x16=262144 ∧ t.getReg .x24=W 9126809632 ∧
      t.getReg .x15=W 10485760 := by
  let t := seq s initOps
  have reply0 : t.getReg .x14=W 536934512+s.getReg .x10 :=
    Sym.reg s initOps .x14 (.plus (.val 536934512) (.reg .x10)) (by decide +kernel)
  have arena0 : t.getReg .x12=W 2101248+s.getReg .x15 :=
    Sym.reg s initOps .x12 (.plus (.val 2101248) (.reg .x15)) (by decide +kernel)
  rw [msg] at reply0
  rw [limit] at arena0
  have reply : t.getReg .x14=wordAddress (replyStart (firstG 0))+63488 := by
    rw [reply0]
    change W 536934512 + W 4294971448 = W (8*replyStart (firstG 0)) + W 63488
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold replyStart firstG unitBase unitFirst cellFirst unitStride
    omega
  have arena' : t.getReg .x12 = wordAddress (treeWord (firstG 0)) + lead := by
    rw [arena0]
    decide +kernel
  have constant (q : Reg) (v : Word) (check : (Sym.sym initOps).reg q=.val v) : t.getReg q=v := Sym.reg s initOps q (.val v) check
  have same (q : Reg) (check : (Sym.sym initOps).reg q=.reg q) : t.getReg q=s.getReg q := Sym.reg s initOps q (.reg q) check
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,(same .x24 (by decide +kernel)).trans counter,constant .x15 10485760 (by decide +kernel)⟩
  · intro r v hit
    cases r <;> simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hit
    all_goals subst v
    case x14 => exact reply
    case x12 => exact arena'
    case x15 => exact constant .x15 10485760 (by decide +kernel)
    case x3 => exact constant .x3 134217696 (by decide +kernel)
    case x17 => exact constant .x17 136839136 (by decide +kernel)
    case x28 => exact constant .x28 139460608 (by decide +kernel)
    case x31 => exact constant .x31 142082048 (by decide +kernel)
    case x8 => exact constant .x8 65536 (by decide +kernel)
    case x19 => exact constant .x19 69632 (by decide +kernel)
    case x23 => exact constant .x23 73728 (by decide +kernel)
    case x25 => exact constant .x25 77824 (by decide +kernel)
    case x26 => exact constant .x26 81920 (by decide +kernel)
    case x27 => exact constant .x27 86016 (by decide +kernel)
    case x29 => exact constant .x29 90112 (by decide +kernel)
    case x30 => exact constant .x30 94208 (by decide +kernel)
    case x4 => exact constant .x4 98304 (by decide +kernel)
    case x7 => exact constant .x7 102400 (by decide +kernel)
    case x6 => exact constant .x6 106496 (by decide +kernel)
    case x9 => exact constant .x9 110592 (by decide +kernel)
    case x18 => exact constant .x18 114688 (by decide +kernel)
    case x20 => exact constant .x20 118784 (by decide +kernel)
    case x21 => exact constant .x21 122880 (by decide +kernel)
    case x22 => exact constant .x22 126976 (by decide +kernel)
    case x2 => exact constant .x2 18446744073709420544 (by decide +kernel)
  · exact (Sym.reg s initOps .x5 (.reg .x5) (by decide +kernel)).trans sel
  · exact constant .x11 64 (by decide +kernel)
  · exact constant .x13 0 (by decide +kernel)
  · exact constant .x1 16383 (by decide +kernel)
  · rw [reply0]; decide
  · exact constant .x16 262144 (by decide +kernel)

end CommitGolfCandidate.W64.Block
