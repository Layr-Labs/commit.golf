import CommitGolfCandidate.W64OpeningCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] execute ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local simp] GroupedOpening.setup_pc_setPC GroupedOpening.setup_zero
private abbrev im := Artifact.submission.image .opening
def entryOps := [.JAL .x0 49320] ++ prologue
def entryState (s : MachineState) (n : Nat) := (entryOps.take n).foldl execInstrBr s

private theorem entry_pc (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64)
    (i : Nat) (bound : i≤26) :
    (entryState s i).pc=wordPC (if i=0 then 0 else 12329+i) := by
  interval_cases i <;>
    simp [entryState,entryOps,prologue,execInstrBr,initial,nz,beq_iff_eq,wordPC,signExtend13,signExtend21] <;> rfl

private theorem decodedBase (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private def indexOf (i : Nat) := if i=0 then 0 else 12329+i
private theorem entryWords : ∀ i : Fin 26, Manifest.decodeBase (Artifact.openingCode.get 32
    ⟨indexOf i.val,by unfold indexOf;split <;> have := i.isLt <;> omega⟩)=some (entryOps[i.val]?.getD .EBREAK) := by
  decide +kernel

private theorem entryFetch (s : MachineState) (i : Nat) (hi : i<26) (pc : s.pc=wordPC (indexOf i)) :
    fetch im s=some (.base (entryOps[i]?.getD .EBREAK)) := by
  have := OpeningCode.N_eq
  have bound : indexOf i<OpeningCode.N := by unfold indexOf;split <;> omega
  exact (W64.fetched im Artifact.openingCode rfl s (indexOf i) bound (by omega) pc).trans
    (decodedBase _ _ (entryWords ⟨i,hi⟩))

theorem enter (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64) (fuel : Nat) :
    execute im (26+fuel) s true = (do let z ← execute im fuel (entryState s 26) true;return z.charge 26 0) := by
  apply execute_unit_steps (states := entryState s)
  intro i h
  refine ⟨.base (entryOps[i]?.getD .EBREAK),?_,?_,?_⟩
  · exact entryFetch _ i h (entry_pc s initial nz i (by omega))
  · have valid : memoryArgumentsValid (entryState s i) (entryOps[i]?.getD .EBREAK)=true := by
      interval_cases i <;> change memoryArgumentsValid _ _ = true <;>
        simp [entryOps,prologue,memoryArgumentsValid,memAccess]
    interval_cases i <;> simp only [entryOps,prologue,List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at valid ⊢ <;>
      simp only [ordinaryStep,valid,ite_true] <;> rfl
  · interval_cases i <;> rfl

theorem entry_regs (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64)
    (h10 : s.getReg .x10=4096) (h12 : s.getReg .x12=4294971424) :
    let t := entryState s 26
    t.pc=wordPC 12355 ∧ t.getReg .x28=4831842472 ∧ t.getReg .x18=4299165728 ∧
    t.getReg .x26=4362080288 ∧ t.getReg .x27=4328525856 ∧ t.getReg .x14=4311748640 ∧ t.getReg .x21=4303360032 ∧ t.getReg .x30=2048 ∧
    t.getReg .x31=(s.getReg .x16 <<< (3:Nat))+s.getReg .x13 ∧ t.getReg .x17=s.getReg .x13 ∧
    t.getReg .x11=64 ∧ t.getReg .x13=0 ∧ t.getReg .x5=s.getReg .x5 ∧
    t.getReg .x19=4194304 ∧ t.getReg .x6=4294967296 ∧ t.getReg .x24=4831842336 ∧ t.getReg .x22=9126809632 ∧
    t.getReg .x23=1 ∧ t.getReg .x25=s.getReg .x16 <<< (3:Nat) ∧ t.getReg .x3=wordPC V := by
  have p := entry_pc s initial nz 26 (by decide)
  refine ⟨p,?_⟩
  simp [entryState,entryOps,prologue,execInstrBr,nz,h10,h12,beq_iff_eq,signExtend12] <;> decide

theorem entry_s0 (s : MachineState) (nz : s.getReg .x16 ≠ 0#64) :
    (entryState s 26).getReg .x8=s.getReg .x13 := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12]

theorem saved_abi (s : MachineState) (nz : s.getReg .x16 ≠ 0#64) :
    (entryState s 26).getReg .x9=s.getReg .x12 := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12]

/-! ### Batch-size dispatch into the unrolled loop -/

def oddSeq : List Instr := [.SLLI .x7 .x29 3,.ADD .x17 .x17 .x7,.ADDI .x17 .x17 3072,
   .SLLI .x29 .x29 2,.LUI .x7 13,.ADD .x7 .x7 .x29,.JALR .x0 .x7 304]
def dispOps (m : Nat) : List Instr :=
  [.ANDI .x29 .x16 127,.BEQ .x29 .x0 552] ++ (if m=0 then [] else oddSeq ++ [.JAL .x0 (jumpOff m)])
def dispPCs (m : Nat) : List Nat :=
  [12355,12356] ++ (if m=0 then [] else [12357,12358,12359,12360,12361,12362,12363,12364+m])
/-- The copy the dispatch enters, and the word it lands on. -/
def entryCopy (m : Nat) : Nat := (128-m)%128
def dispTarget (m : Nat) : Nat := A0+5*entryCopy m
def dispSteps (m : Nat) := (dispOps m).length
def dispPrefix (s : MachineState) (m i : Nat) := ((dispOps m).take i).foldl execInstrBr s
def dispatched (s : MachineState) (m : Nat) := dispPrefix s m (dispSteps m)

private def dword (j : Nat) : BitVec 32 :=
  if h : j < N then Artifact.openingCode.get 32 ⟨j,h⟩ else 0
private theorem disp_codes : ∀ m : Fin 128, ∀ i : Fin 10, i.val<(dispOps m.val).length →
    Manifest.decodeBase (dword ((dispPCs m.val)[i.val]?.getD 0))=some ((dispOps m.val)[i.val]?.getD .EBREAK) := by
  decide +kernel
private theorem disp_bound : ∀ m : Fin 128, ∀ i : Fin 10, (dispPCs m.val)[i.val]?.getD 0<N := by decide +kernel
private theorem disp_len (m : Nat) : (dispOps m).length=if m=0 then 2 else 10 := by
  unfold dispOps;split <;> rfl
private theorem disp_fetch (m i : Nat) (hm : m<128) (hi : i<(dispOps m).length) (s : MachineState)
    (pc : s.pc=wordPC ((dispPCs m)[i]?.getD 0)) : fetch im s=some (.base ((dispOps m)[i]?.getD .EBREAK)) := by
  have lim : i<10 := by rw [disp_len] at hi;split at hi <;> omega
  have h := disp_bound ⟨m,hm⟩ ⟨i,lim⟩
  have base := disp_codes ⟨m,hm⟩ ⟨i,lim⟩ hi
  simp only [Fin.val_mk,dword,dite_eq_left h] at base
  exact (W64.fetched im Artifact.openingCode rfl s _ h (by have := N_eq;have h' : (dispPCs m)[i]?.getD 0<N := h;omega) pc).trans (decodedBase _ _ base)

theorem low_bits (n : Nat) : BitVec.ofNat 64 n &&& 127#64=BitVec.ofNat 64 (n%128) := by
  apply BitVec.eq_of_toNat_eq
  have t : (127#64).toNat=2^7-1 := rfl
  rw [BitVec.toNat_and,t,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 40000000 in
private theorem disp_pc (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) (i : Nat) (hi : i<(dispOps m).length) :
    (dispPrefix s m i).pc=wordPC ((dispPCs m)[i]?.getD 0) := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases m <;> simp [dispOps,oddSeq] at hi <;> interval_cases i <;>
    simp [dispPrefix,dispOps,oddSeq,jumpOff,dispPCs,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,pc,zero,low,beq_iff_eq] <;> rfl

set_option maxHeartbeats 40000000 in
theorem dispatch_run (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) (fuel : Nat) :
    execute im (dispSteps m+fuel) s true=(do let z ← execute im fuel (dispatched s m) true;return z.charge (dispSteps m) 0) := by
  apply execute_unit_steps (states := dispPrefix s m)
  intro i hi
  refine ⟨.base ((dispOps m)[i]?.getD .EBREAK),disp_fetch m i hm hi _ (disp_pc s m hm pc low i hi),?_,?_⟩
  · have valid : memoryArgumentsValid (dispPrefix s m i) ((dispOps m)[i]?.getD .EBREAK)=true := by
      interval_cases m <;> simp [dispSteps,dispOps,oddSeq] at hi <;> interval_cases i <;>
        simp [dispOps,oddSeq,memoryArgumentsValid,memAccess]
    interval_cases m <;> simp [dispSteps,dispOps,oddSeq] at hi <;> interval_cases i <;>
      simp only [dispOps,oddSeq,List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at valid ⊢ <;>
      simp only [ordinaryStep,valid,ite_true] <;> rfl
  · interval_cases m <;> simp [dispSteps,dispOps,oddSeq] at hi <;> interval_cases i <;> rfl

set_option maxHeartbeats 40000000 in
theorem dispatched_pc (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) :
    (dispatched s m).pc=wordPC (dispTarget m) := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases m <;>
    simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,dispTarget,entryCopy,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,pc,zero,low,beq_iff_eq] <;> rfl

set_option maxHeartbeats 40000000 in
theorem dispatched_cursor (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) :
    (dispatched s m).getReg .x17+BitVec.ofNat 64 (8*entryCopy m)=s.getReg .x17 := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases m <;>
    simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,entryCopy,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,MachineState.getReg_setPC,pc,zero,low,beq_iff_eq] <;> bv_omega

set_option maxHeartbeats 40000000 in
theorem dispatched_reg (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) (q : Reg) (a : q≠.x7) (b : q≠.x17) (c : q≠.x29) :
    (dispatched s m).getReg q=s.getReg q := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases m <;>
    simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,MachineState.getReg_setPC,pc,zero,low,beq_iff_eq,Ne.symm a,Ne.symm b,Ne.symm c]

set_option maxHeartbeats 40000000 in
theorem dispatched_mem (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12355)
    (low : s.getReg .x16 &&& 127#64=BitVec.ofNat 64 m) : (dispatched s m).mem=s.mem := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases m <;>
    simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,MachineState.getReg_setPC,pc,zero,low,beq_iff_eq] <;> rfl

theorem disp_le (m : Nat) : dispSteps m≤10 := by
  unfold dispSteps;rw [disp_len];split <;> omega

end CommitGolfCandidate.W64.OpeningCode
