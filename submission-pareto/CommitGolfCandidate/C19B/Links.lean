import CommitGolfCandidate.C19B.Leaf
import CommitGolfCandidate.C19B.Group

/-! The two straight joins of build A: the `jal +4` into the leaf loop and the group prologue. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000


/-- A `JAL x0` edge between two sites (f2349aa1 `C19B/Global.lean`). -/
theorem jumpTo {a b : Site} {t t' c q : Nat} {off : BitVec 21} {g : F → F} {s : MachineState}
    (h : Ready a t 0 s) (lt : a.pc < 184061) (jl : read a.pc = .JAL .x0 off)
    (tg : tgt a.pc (signExtend21 off).toNat = some b.pc)
    (edge : link a.env b.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready b t' 0 n → Good n c q) : Good s (1+c) q := by
  apply basic (direct h.1 lt jl (by simp)) (by simp) rfl
    (n := execInstrBr s (.JAL .x0 off)) rfl
  apply next
  exact ⟨pc_branch h.1 (signExtend21 off) rfl tg,
    (link_ok edge (idF t 0) sub h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem jumpLink : link leafJump.env leafStart.env id id = true := by decide +kernel

theorem jumpPath : Path 0 leafJump leafStart 1 0 := by
  intro t ht s h c' q' tail
  obtain rfl : t = 0 := by omega
  rw [Nat.zero_add]
  exact jumpTo (off := 4) h (by decide) rfl rfl jumpLink (idF 0 0) tail

theorem groupPrePath : Path 0 leafExit groupStart 16 0 :=
  plain 16 rfl (by decide) (by decide +kernel)

theorem groupExitLink : link groupExit.env header7.env id id = true := by decide +kernel

end C19B.Prover
