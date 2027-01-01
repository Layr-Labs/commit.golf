import CommitGolfCandidate.C19B.Upper
import CommitGolfCandidate.C19B.Links

/-! Build A commitment: exact cycles and oracle calls for every message, coin and oracle reply. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 5293325 473087 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    602678580 52070399 := by
  rw [show (602678580:Nat) = 24+(1+(430260223+(16+(167124991+5293325)))) by rfl,
      show (52070399:Nat) = 0+(0+(35082240+(0+(16515072+473087)))) by rfl]
  apply initPath 0 le_rfl _ (boot m)
  intro n0 h0
  apply jumpPath 0 le_rfl n0 h0
  intro n1 h1
  apply leafPass 0 le_rfl n1 h1
  intro n2 h2
  apply groupPrePath 0 le_rfl n2 h2
  intro n3 h3
  apply groupPass 0 le_rfl n3 h3
  intro n4 h4
  exact upper ⟨h4.1,link_ok groupExitLink (idF 0 0) (idF 0 0) h4.2⟩

end C19B.Prover
