import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationPackedOpeningBytes
import CommitGolfCandidate.TwoPermutationCheckerCopyDigest
import RiscvZkvm.Rv64.Logic.ByteOps

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (copyBlock copyInstructions word_at aligned_access)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def wideCode : List Instr := copyInstructions ++ [.JAL .x0 96]
def widePrefix (s : MachineState) (i : Nat) := (wideCode.take i).foldl execInstrBr s
def wideState (s : MachineState) := widePrefix s 9

private def WideDecoded (site : CopySite) (i : Fin 9) : Prop :=
  (openingImage.code[site.start+i.val]?).bind Opening.decodeBase =
    some (wideCode[i.val]?.getD .EBREAK)

private instance (site : CopySite) (i : Fin 9) : Decidable (WideDecoded site i) := by
  unfold WideDecoded
  infer_instance

private theorem wide_decoded (site : CopySite) (full : site.halfwords = 16) (i : Fin 9) :
    WideDecoded site i := by
  cases site with
  | nonce | cap => simp [CopySite.halfwords] at full
  | firstSibling => exact (show ∀ j : Fin 9, WideDecoded .firstSibling j by decide) i
  | sibling l =>
    exact (show ∀ k : Fin 15, CopySite.halfwords (.sibling k) = 16 →
      ∀ j : Fin 9, WideDecoded (.sibling k) j by decide) l full i

private theorem wide_after (s : MachineState) :
    wideState s = (copyBlock s).setPC ((copyBlock s).pc + 96) := by rfl

theorem wide_register (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (wideState s).getReg r = s.getReg r := by
  rw [wide_after, MachineState.getReg_setPC, Opening.copy_register s r keep]

theorem wide_pc (s : MachineState) (start : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4*start)) :
    (wideState s).pc = BitVec.ofNat 64 (4096 + 4*(start+32)) := by
  rw [wide_after]
  change s.pc+4+4+4+4+4+4+4+4+96 = _
  rw [pc, show 4096+4*(start+32) = 4096+4*start+128 by omega, BitVec.ofNat_add]
  bv_omega

attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem

@[local simp] private theorem pc_after_set (s : MachineState) (p : Word) :
    (s.setPC p).pc = p := rfl

private theorem wide_succ (s : MachineState) (i : Nat) (hi : i < 9) :
    widePrefix s (i+1) = execInstrBr (widePrefix s i) (wideCode[i]?.getD .EBREAK) := by
  have fits : i < wideCode.length := hi
  rw [widePrefix, widePrefix, List.take_succ_eq_append_getElem fits,
      List.foldl_append, List.getElem?_eq_getElem fits]
  rfl

private theorem wide_ordinary (s : MachineState) (i : Fin 9)
    (valid : memoryArgumentsValid s (wideCode[i.val]?.getD .EBREAK) = true) :
    ordinaryStep s (.base (wideCode[i.val]?.getD .EBREAK)) =
      some (execInstrBr s (wideCode[i.val]?.getD .EBREAK)) := by
  fin_cases i <;>
    simp [wideCode, copyInstructions] at valid ⊢ <;>
    exact ite_eq_left valid

theorem wide_run (site : CopySite) (s : MachineState) (full : site.halfwords = 16)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*site.start))
    (source dest : Nat) (src : s.getReg .x7 = BitVec.ofNat 64 source)
    (dst : s.getReg .x21 = BitVec.ofNat 64 dest)
    (alignedSrc : source%8 = 0) (alignedDst : dest%8 = 0)
    (apart : source+32 ≤ dest) (fit : dest+32 ≤ MEMORY_BYTES)
    (fuel : Nat) (coins : Bool) :
    execute openingImage (9+fuel) s coins =
      (do let z ← execute openingImage fuel (wideState s) coins
          return z.charge 9 0) := by
  have valid (a : Nat) (aligned : a%8 = 0) (bound : a+32 ≤ MEMORY_BYTES) (i : Fin 4) :
      accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    rw [word_at]
    have := i.isLt
    exact aligned_access _ (by omega) (by omega)
  have loads := valid source alignedSrc (by omega)
  have stores := valid dest alignedDst fit
  have load0 : accessValid (BitVec.ofNat 64 source) 8 = true := by simpa using loads 0
  have load1 : accessValid (BitVec.ofNat 64 source + 8#64) 8 = true := loads 1
  have load2 : accessValid (BitVec.ofNat 64 source + 16#64) 8 = true := loads 2
  have load3 : accessValid (BitVec.ofNat 64 source + 24#64) 8 = true := loads 3
  have store0 : accessValid (BitVec.ofNat 64 dest) 8 = true := by simpa using stores 0
  have store1 : accessValid (BitVec.ofNat 64 dest + 8#64) 8 = true := stores 1
  have store2 : accessValid (BitVec.ofNat 64 dest + 16#64) 8 = true := stores 2
  have store3 : accessValid (BitVec.ofNat 64 dest + 24#64) 8 = true := stores 3
  apply execute_unit_steps (states := widePrefix s)
  intro i hi
  refine ⟨.base (wideCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · have top := copy_site_inside site ⟨8, by omega⟩
    change site.start+2*8+1 < 689 at top
    apply packed_fetch_base _ (site.start+i) _ (by omega) _ (wide_decoded site full ⟨i,hi⟩)
    rw [show 4096+4*(site.start+i) = (4096+4*site.start)+4*i by omega, BitVec.ofNat_add]
    interval_cases i <;>
      simp [widePrefix, wideCode, copyInstructions, execInstrBr, pc, BitVec.add_assoc]
  · rw [wide_succ s i hi]
    apply wide_ordinary _ ⟨i,hi⟩
    interval_cases i <;>
      simp [memoryArgumentsValid, memAccess, widePrefix, wideCode, copyInstructions, execInstrBr,
        signExtend12, src, dst, load0, load1, load2, load3, store0, store1, store2, store3]
  · interval_cases i <;> rfl

private theorem memory_after_jump (before after : MachineState) (pc addr : Word)
    (same : before.mem = after.mem) :
    (before.setPC pc).getMem addr = after.getMem addr :=
  MachineState.getMem_setPC.trans (congrFun same addr)

attribute [local irreducible] wideState Opening.copyBlock Opening.fourWordStore

theorem wide_memory (s : MachineState) (source dest : Nat)
    (src : s.getReg .x7 = BitVec.ofNat 64 source)
    (dst : s.getReg .x21 = BitVec.ofNat 64 dest)
    (alignedSrc : source%8 = 0) (alignedDst : dest%8 = 0)
    (apart : source+32 ≤ dest) (fit : dest+32 ≤ MEMORY_BYTES) :
    ByteCopy s (wideState s) source dest 32 ∧
      ∀ address < dest, (wideState s).getMem (BitVec.ofNat 64 address) =
        s.getMem (BitVec.ofNat 64 address) := by
  have separated (i j : Fin 4) :
      s.getReg .x7 + BitVec.ofNat 64 (8*i.val) ≠ s.getReg .x21 + BitVec.ofNat 64 (8*j.val) := by
    rw [src, dst]
    exact Opening.separated_words source dest 4 apart fit i j
  have mem := Opening.copy_block_memory s separated
  rw [src, dst] at mem
  have read (w : Word) : (wideState s).getMem w =
      (Opening.fourWordStore s (BitVec.ofNat 64 source) (BitVec.ofNat 64 dest)).getMem w :=
    (congrArg (fun a : MachineState => a.getMem w) (wide_after s)).trans
      (memory_after_jump (copyBlock s) _ ((copyBlock s).pc+96) w mem)
  have stable (w : Word) (outside : ∀ i : Fin 4, w ≠ BitVec.ofNat 64 (dest + 8*i.val)) :
      (wideState s).getMem w = s.getMem w := by
    exact (read w).trans (Opening.four_word_store_outside s (BitVec.ofNat 64 source)
      (BitVec.ofNat 64 dest) w (fun i => by rw [word_at]; exact outside i))
  have bound : dest + 32 ≤ 2^64 := fit.trans (by decide)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have copied (i : Fin 4) :
        (wideState s).getMem (BitVec.ofNat 64 (dest+8*i.val)) =
          s.getMem (BitVec.ofNat 64 (source+8*i.val)) := by
      have result := Checker.four_word_store_word s (BitVec.ofNat 64 source)
        (BitVec.ofNat 64 dest) (dest/8) (by unfold RV64.wordAddress; congr 1; omega) (by omega) i
      rw [word_at, word_at] at result
      exact (read _).trans result
    obtain ⟨x, ex⟩ : ∃ x, source = 8*x := ⟨source/8, by omega⟩
    obtain ⟨y, ey⟩ : ∃ y, dest = 8*y := ⟨dest/8, by omega⟩
    have h := copied ⟨j/8, by omega⟩
    rw [ex, ey] at h ⊢
    rw [aligned_byte _ y j (by omega), aligned_byte _ x j (by omega)]
    exact congrArg (fun w => extractByte w (j%8)) h
  · intro addr outside
    unfold MachineState.getByte
    rw [stable (alignToDword addr) (by
      intro i eq
      have small : byteOffset addr < 8 := byteOffset_lt_8
      have := i.isLt
      apply outside (8*i.val+byteOffset addr) (by omega)
      have e := alignToDword_add_byteOffset addr
      rw [eq, ← BitVec.ofNat_add, Nat.add_assoc] at e
      exact e.symm)]
  · intro address below
    apply stable
    intro i same
    have := i.isLt
    have eq := Opening.nat_address_injective (by omega) (by omega) same
    omega

end TwoPermutationPrototype.PackedOpening
