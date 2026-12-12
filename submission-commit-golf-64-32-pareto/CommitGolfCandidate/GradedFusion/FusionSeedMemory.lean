import CommitGolfCandidate.GradedReference.C9OAll
import CommitGolfCandidate.GradedFusion.FusionSeedControl

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation GradedTwoPermutation.RV64
open GradedParent.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out wwin_in)
open GradedParent.C9O (catC catC_lt catC_append bitsOf read_regions)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem fusion_opening_memory (oracle : Oracle) (td : TD) (P : Positions) (seed : MachineState) (hs : Sim seed (oa0 td P)) (hp : seed.pc.toNat = 4096) (fuel : Nat) (enough : oCyc P ≤ fuel) (hK : 1 ≤ P.card) (hc : Canon td P) :
    ∃ (st : MachineState) (cy k : Nat), fixedOracleRun oracle (execute oimg fuel seed true) =
      pure ⟨.success, st, cy, k⟩ ∧ st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧
      ∃ M, MEq st M ∧ FF oracle td P M :=
  fusion_opening_fixed_x oracle td P seed hs hp fuel enough hK (QR oracle td P) (QF oracle td P) (FF oracle td P)
    (fun a ri z => qr0 oracle td P a ri z) (fun j a ri q => qr_succ oracle td P hc j a ri q)
    (fun a _ q => qf0 oracle td P a q) (fun i a fi q => qf_succ oracle td P hc i a fi q)
    (fun a fe q => qF_end oracle td P a fe q)

end GradedParent.C8
