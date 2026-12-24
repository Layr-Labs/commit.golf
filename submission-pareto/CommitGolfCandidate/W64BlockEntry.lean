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

theorem init_regs (s : MachineState) (msg : s.getReg .x10=W 4294971448) (sel : s.getReg .x5=0) :
    let t := seq s initOps
    Entry t (firstG 0) 0 none ∧ t.getReg .x16=131072 ∧ t.getReg .x24=2048 ∧
      t.getReg .x28=wordAddress (treeWord (firstG 1024))+2018 ∧ t.getReg .x31=W 4294971448 := by
  let t := seq s initOps
  have reply0 : t.getReg .x14=W 536938608+s.getReg .x10 :=
    Sym.reg s initOps .x14 (.plus (.val 536938608) (.reg .x10)) (by decide +kernel)
  have arena0 : t.getReg .x17=W 2099146+s.getReg .x10 :=
    Sym.reg s initOps .x17 (.plus (.val 2099146) (.reg .x10)) (by decide +kernel)
  have bound0 : t.getReg .x28=W 2097152+(W 2099146+s.getReg .x10) :=
    Sym.reg s initOps .x28 (.plus (.val 2097152) (.plus (.val 2099146) (.reg .x10))) (by decide +kernel)
  rw [msg] at reply0 arena0 bound0
  have reply : t.getReg .x14=wordAddress (replyStart (firstG 0))+67584 := by
    rw [reply0]
    change W 536938608 + W 4294971448 = W (8*replyStart (firstG 0)) + W 67584
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold replyStart firstG unitBase unitFirst cellFirst unitStride
    omega
  have arena' : t.getReg .x17 = wordAddress (treeWord (firstG 0)) + 2018 := by
    rw [arena0]
    change W 2099146 + W 4294971448 = W (8*treeWord (firstG 0)) + W 2018
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold treeWord firstG
    omega
  have bound' : t.getReg .x28 = wordAddress (treeWord (firstG 1024)) + 2018 := by
    rw [bound0]
    change W 2097152 + (W 2099146 + W 4294971448) = W (8*treeWord (firstG 1024)) + W 2018
    unfold W
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg
    unfold treeWord firstG
    omega
  have keep31 : t.getReg .x31=s.getReg .x10+signExtend12 0 :=
    Sym.reg s initOps .x31 (.plus (.reg .x10) (.val (signExtend12 0))) (by decide +kernel)
  have constant (q : Reg) (v : Word) (check : (Sym.sym initOps).reg q=.val v) : t.getReg q=v := Sym.reg s initOps q (.val v) check
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,bound',by rw [keep31,msg];rfl⟩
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
  · exact (Sym.reg s initOps .x5 (.reg .x5) (by decide +kernel)).trans sel
  · exact constant .x11 64 (by decide +kernel)
  · exact constant .x13 0 (by decide +kernel)
  · exact constant .x1 16383 (by decide +kernel)
  · exact constant .x16 131072 (by decide +kernel)
  · exact constant .x24 2048 (by decide +kernel)

end CommitGolfCandidate.W64.Block
