import CommitGolfCandidate.TwoPermutationPackedOpeningCopy
import CommitGolfCandidate.P4WordCopy

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def decodedAt (site : CopySite) (j : Nat) :=
  (openingImage.code[site.start+j]?).bind Opening.decodeBase

private def WordSite (site : CopySite) : Prop :=
  (∀ i : Fin 8,
    decodedAt site (2*i.val) = some (.LWU .x31 .x7 (BitVec.ofNat 12 (4*i.val))) ∧
    decodedAt site (2*i.val+1) = some (.SW .x21 .x31 (BitVec.ofNat 12 (4*i.val)))) ∧
  decodedAt site 16 = some (.JAL .x0 64)

private instance (site : CopySite) : Decidable (WordSite site) := by
  unfold WordSite
  infer_instance

private theorem site_code (site : CopySite) (full : site.halfwords = 16) : WordSite site := by
  cases site with
  | nonce | cap => simp [CopySite.halfwords] at full
  | firstSibling => exact (show WordSite .firstSibling by decide)
  | sibling l =>
    exact (show ∀ k : Fin 15, CopySite.halfwords (.sibling k) = 16 →
      WordSite (.sibling k) by decide) l full

private theorem inside (site : CopySite) (full : site.halfwords = 16) :
    site.start+16 < 685 := by
  have limit := copy_site_inside site ⟨8, by omega⟩
  change site.start+2*8+1 < 685 at limit
  omega

private def wordCode (site : CopySite) (full : site.halfwords = 16) : WordTransfer.CopyCode where
  image := openingImage
  start := site.start
  count := 8
  source := .x7
  dest := .x21
  destOffset := 0
  sourceTemp := by decide
  destTemp := by decide
  offsetBound := by decide
  load := fun j hj s pc =>
    packed_fetch_base s (site.start+2*j) _ (by have := inside site full; omega) pc
      ((site_code site full).1 ⟨j,hj⟩).1
  store := fun j hj s pc => by
    rw [Nat.zero_add]
    rw [Nat.add_assoc site.start (2*j) 1] at pc
    exact packed_fetch_base s (site.start+(2*j+1)) _
      (by have := inside site full; omega) pc ((site_code site full).1 ⟨j,hj⟩).2

def wideState (site : CopySite) (full : site.halfwords = 16) (s : MachineState) : MachineState :=
  (WordTransfer.copyField (wordCode site full) s).setPC
    (BitVec.ofNat 64 (4096+4*(site.start+32)))

theorem wide_register (site : CopySite) (full : site.halfwords = 16)
    (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (wideState site full s).getReg r = s.getReg r := by
  rw [wideState, MachineState.getReg_setPC]
  exact WordTransfer.copy_field_register _ _ _ keep

private theorem wide_jump (site : CopySite) (full : site.halfwords = 16) (s : MachineState)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*(site.start+16))) :
    RunsOpeningBlock s (s.setPC (BitVec.ofNat 64 (4096+4*(site.start+32)))) 1 := by
  intro fuel coins
  have fetched := packed_fetch_base s (site.start+16) (.JAL .x0 64)
    (inside site full) pc (site_code site full).2
  have step : ordinaryStep s (.base (.JAL .x0 64)) =
      some (s.setPC (BitVec.ofNat 64 (4096+4*(site.start+32)))) := by
    change some (s.setPC (s.pc + 64)) = _
    rw [pc, show (64:Word) = BitVec.ofNat 64 64 by rfl, ← BitVec.ofNat_add,
        show 4096+4*(site.start+16)+64 = 4096+4*(site.start+32) by omega]
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched step]
  rfl

private theorem jump_memory (s : MachineState) (pc : Word) : (s.setPC pc).mem = s.mem := rfl

theorem wide_trace {site : CopySite} {s : MachineState} {source target : Nat}
    (input : FieldInputs site s source target) (full : site.halfwords = 16)
    (sa : source%4 = 0) (da : target%4 = 0) :
    RunsOpeningBlock s (wideState site full s) 17 ∧
    (wideState site full s).pc = BitVec.ofNat 64 (4096+4*(site.start+32)) ∧
    ByteCopy s (wideState site full s) source target 32 ∧
    ∀ base address : Nat, address < base → base ≤ target → base%8 = 0 →
      (wideState site full s).getMem (BitVec.ofNat 64 address) =
        s.getMem (BitVec.ofNat 64 address) := by
  let code := wordCode site full
  let copied := WordTransfer.copyField code s
  have apart : source+32 ≤ target := by simpa only [full] using input.disjoint
  have fit : target+32 ≤ MEMORY_BYTES := by simpa only [full] using input.targetFit
  have srcFit : source+32 ≤ MEMORY_BYTES := by omega
  have ready : WordTransfer.CopyReady code s source target 0 := by
    refine ⟨?_,input.sourceReg,?_,srcFit,fit,sa,da⟩
    · simpa only [code, wordCode, Nat.mul_zero, Nat.add_zero] using input.pc
    · simpa [code, wordCode] using input.targetReg
  have run : RunsOpeningBlock s copied 16 :=
    WordTransfer.copy_field_execute code s source target ready
  have pc : copied.pc = BitVec.ofNat 64 (4096+4*(site.start+16)) :=
    WordTransfer.copy_field_pc code s source target ready
  have mem : (wideState site full s).mem =
      (ProjectedHalfword.copyLoopMemory false 16 s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem := by
    rw [wideState, jump_memory]
    exact WordTransfer.copy_field_memory code s source target ready
  have destBound : target+32 ≤ 2^64 := fit.trans (by decide)
  have srcBound : source+32 ≤ 2^64 := srcFit.trans (by decide)
  obtain ⟨values, untouched⟩ := Packed.forward_disjoint_memory 16 s source target
    apart srcBound destBound input.sourceEven input.targetEven
  refine ⟨run.next (wide_jump site full copied pc), rfl, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    simpa only [MachineState.getByte, MachineState.getMem, mem] using values j hj
  · intro address outside
    simpa only [MachineState.getByte, MachineState.getMem, mem] using untouched address outside
  · intro base address low high aligned
    simpa only [MachineState.getMem, mem] using
      copyLoop_words_before 16 s source target base address low high aligned fit

end TwoPermutationPrototype.PackedOpening
