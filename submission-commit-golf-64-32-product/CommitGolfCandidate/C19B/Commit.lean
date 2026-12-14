import CommitGolfCandidate.C19B.Upper


/-! Every supported commitment succeeds with the claimed exact price and query count. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

namespace Prover




theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 6464165 562431 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem latchNext {s : MachineState} {t c q : Nat} (h : Ready tileTest t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → Good n c q) :
    Good s (1+(1+c)) q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x
  have diff : s.getReg .x16 ≠ s.getReg .x18 := by
    intro e
    have eq : regs s .x16 = regs s .x18 := congrArg BitVec.toNat e
    omega
  have jumpPC : At 73987 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply basic (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply basic (direct jumpPC (by decide)
    (show read 73987 = .JAL .x0 1801372 from rfl) (by simp))
    (by simp) rfl (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1801372)) rfl
  apply next
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1801372) rfl (show tgt 73987 _ = some 42 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchDone {s : MachineState} (h : Ready tileTest 4095 0 s) :
    Good s 6464166 562431 := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x18 :=
    BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply basic (c := 6464165) (q := 562431) (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link tileTest.env header7.env id (fixT 0) = true := by decide +kernel
  exact upper ⟨pc_branch h.1 (signExtend13 8) rfl (show tgt tileTest.pc _ = some header7.pc from rfl),
    (link_ok done (idF 4095 0) (fixT_ok 4095 0 0) h.2).same (fun r => by simp)⟩

theorem tiles (k t : Nat) (e : k+t = 4095) (s : MachineState) (h : Ready tile t 0 s) :
    Good s (299090*k + 6763254) (16320*k + 578751) := by
  induction k generalizing t s with
  | zero =>
    have ht : t = 4095 := by omega
    subst t
    exact tilePath 4095 le_rfl s h 6464166 562431 (fun _ g => latchDone g)
  | succ k ih =>
    have g := tilePath t (by omega) s h (1+(1+(299090*k+6763254))) (16320*k+578751)
      (fun n r => latchNext r (by omega) (fun m hm => ih (t+1) (by omega) m hm))
    rw [show 299090*(k+1)+6763254 = 299088+(1+(1+(299090*k+6763254))) by omega,
        show 16320*(k+1)+578751 = 16320+(16320*k+578751) by omega]
    exact g

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl,?_⟩
  intro r v h
  cases r <;> simp [get,entry,lookup] at h <;> subst v <;> rfl

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1231536846 67409151 := by
  apply initPath 0 le_rfl _ (boot m) 1231536804 67409151
  intro n hn
  have start : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact tiles 4095 0 rfl n ⟨hn.1,link_ok start (idF 0 0) (fixT_ok 0 0 0) hn.2⟩

end Prover
end C19B
