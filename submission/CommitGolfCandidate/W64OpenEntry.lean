import CommitGolfCandidate.W64OpeningCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] execute ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local simp] GroupedOpening.setup_pc_setPC GroupedOpening.setup_zero
private abbrev im := Artifact.submission.image .opening
def entryOps := [.JAL .x0 49316] ++ prologue
def entryState (s : MachineState) (n : Nat) := (entryOps.take n).foldl execInstrBr s

private theorem entry_pc (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64)
    (i : Nat) (bound : i≤35) :
    (entryState s i).pc=wordPC (if i=0 then 0 else 12328+i) := by
  interval_cases i <;>
    simp [entryState,entryOps,prologue,execInstrBr,initial,nz,beq_iff_eq,wordPC,signExtend13,signExtend21] <;> rfl

private theorem decodedBase (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private def indexOf (i : Nat) := if i=0 then 0 else 12328+i
private theorem entryWords : ∀ i : Fin 35, Manifest.decodeBase (Artifact.openingCode.get 32
    ⟨indexOf i.val,by unfold indexOf;split <;> have := i.isLt <;> omega⟩)=some (entryOps[i.val]?.getD .EBREAK) := by
  decide +kernel

private theorem entryFetch (s : MachineState) (i : Nat) (hi : i<35) (pc : s.pc=wordPC (indexOf i)) :
    fetch im s=some (.base (entryOps[i]?.getD .EBREAK)) := by
  have := OpeningCode.N_eq
  have bound : indexOf i<OpeningCode.N := by unfold indexOf;split <;> omega
  exact (W64.fetched im Artifact.openingCode rfl s (indexOf i) bound (by omega) pc).trans
    (decodedBase _ _ (entryWords ⟨i,hi⟩))

theorem enter (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64) (fuel : Nat) :
    execute im (35+fuel) s true = (do let z ← execute im fuel (entryState s 35) true;return z.charge 35 0) := by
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
    let t := entryState s 35
    t.pc=wordPC 12363 ∧ t.getReg .x28=4831873192 ∧ t.getReg .x20=28672 ∧
    t.getReg .x18=4299165728 ∧ t.getReg .x26=4362080288 ∧ t.getReg .x27=4328525856 ∧
    t.getReg .x14=4311748640 ∧ t.getReg .x21=4303360032 ∧
    t.getReg .x6=8192 ∧ t.getReg .x25=12288 ∧ t.getReg .x23=16384 ∧
    t.getReg .x16=20480 ∧ t.getReg .x19=24576 ∧
    t.getReg .x30=32768 ∧ t.getReg .x4=4096 ∧
    t.getReg .x31=(s.getReg .x16 <<< (3:Nat))+s.getReg .x13 ∧ t.getReg .x17=s.getReg .x13 ∧
    t.getReg .x11=64 ∧ t.getReg .x13=0 ∧ t.getReg .x5=s.getReg .x5 ∧
    t.getReg .x24=5242880 ∧ t.getReg .x22=145227776 ∧
    t.getReg .x9=4437053472 ∧ t.getReg .x8=4439674912 ∧
    t.getReg .x29=(s.getReg .x16 &&& 127#64) ∧ t.getReg .x3=wordPC V := by
  have p := entry_pc s initial nz 35 (by decide)
  refine ⟨p,?_⟩
  have mask127 : signExtend12 (127 : BitVec 12) = 127#64 := by decide
  simp [entryState,entryOps,prologue,execInstrBr,nz,h10,h12,beq_iff_eq,signExtend12,mask127] <;> decide

/-! ### Batch-size dispatch into the unrolled loop -/

def oddSeq : List Instr := [.SLLI .x7 .x29 3,.ADD .x17 .x17 .x7,.ADDI .x17 .x17 3072,
   .SLLI .x29 .x29 2,.LUI .x7 13,.ADD .x7 .x7 .x29,.JALR .x0 .x7 332]
def dispOps (m : Nat) : List Instr :=
  [.BEQ .x29 .x0 552] ++ (if m=0 then [] else oddSeq ++ [.JAL .x0 (jumpOff m)])
def dispPCs (m : Nat) : List Nat :=
  [12363] ++ (if m=0 then [] else [12364,12365,12366,12366+1,12368,12369,12370,12371+m])
/-- The copy the dispatch enters, and the word it lands on. -/
def entryCopy (m : Nat) : Nat := (128-m)%128
def dispTarget (m : Nat) : Nat := A0+5*entryCopy m
def dispSteps (m : Nat) := (dispOps m).length
def dispPrefix (s : MachineState) (m i : Nat) := ((dispOps m).take i).foldl execInstrBr s
def dispatched (s : MachineState) (m : Nat) := dispPrefix s m (dispSteps m)

private def dword (j : Nat) : BitVec 32 :=
  if h : j < N then Artifact.openingCode.get 32 ⟨j,h⟩ else 0
private theorem disp_codes : ∀ m : Fin 128, ∀ i : Fin 9, i.val<(dispOps m.val).length →
    Manifest.decodeBase (dword ((dispPCs m.val)[i.val]?.getD 0))=some ((dispOps m.val)[i.val]?.getD .EBREAK) := by
  decide +kernel
private theorem disp_bound : ∀ m : Fin 128, ∀ i : Fin 9, (dispPCs m.val)[i.val]?.getD 0<N := by decide +kernel
private theorem disp_len (m : Nat) : (dispOps m).length=if m=0 then 1 else 9 := by
  unfold dispOps;split <;> rfl
private theorem disp_fetch (m i : Nat) (hm : m<128) (hi : i<(dispOps m).length) (s : MachineState)
    (pc : s.pc=wordPC ((dispPCs m)[i]?.getD 0)) : fetch im s=some (.base ((dispOps m)[i]?.getD .EBREAK)) := by
  have lim : i<9 := by rw [disp_len] at hi;split at hi <;> omega
  have h := disp_bound ⟨m,hm⟩ ⟨i,lim⟩
  have base := disp_codes ⟨m,hm⟩ ⟨i,lim⟩ hi
  simp only [Fin.val_mk,dword,dite_eq_left h] at base
  exact (W64.fetched im Artifact.openingCode rfl s _ h (by have := N_eq;have h' : (dispPCs m)[i]?.getD 0<N := h;omega) pc).trans (decodedBase _ _ base)

theorem low_bits (n : Nat) : BitVec.ofNat 64 n &&& 127#64=BitVec.ofNat 64 (n%128) := by
  apply BitVec.eq_of_toNat_eq
  have t : (127#64).toNat=2^7-1 := rfl
  rw [BitVec.toNat_and,t,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

/-- Dispatch arithmetic depends only on the masked ordinal, not the input state. -/
private def tablePC (m : Nat) : Word :=
  (53248#64 + (BitVec.ofNat 64 m <<< (2:Nat)) + 332#64) &&& ~~~1#64

private theorem addresses : ∀ m : Fin 128,
    tablePC m.val = wordPC (12371+m.val) ∧
    tablePC m.val + signExtend21 (jumpOff m.val) = wordPC (dispTarget m.val) ∧
    (BitVec.ofNat 64 m.val <<< (3:Nat)) + signExtend12 3072 +
      BitVec.ofNat 64 (8*entryCopy m.val) = (if m.val=0 then signExtend12 3072 else 0) := by
  decide +kernel

private theorem mask_ne (m : Nat) (hm : m<128) (nz : m≠0) : BitVec.ofNat 64 m≠0#64 := by
  intro h
  have v:=congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,BitVec.toNat_zero] at v;omega

private theorem disp_pc (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) (i : Nat) (hi : i<(dispOps m).length) :
    (dispPrefix s m i).pc=wordPC ((dispPCs m)[i]?.getD 0) := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  by_cases hm0 : m = 0
  · subst hm0
    have hi0 : i = 0 := by simpa [dispOps] using hi
    subst hi0
    simp [dispPrefix,dispPCs,pc]
  · have hi9 : i < 9 := by simpa [dispOps,oddSeq,hm0] using hi
    interval_cases i <;>
      simp [dispPrefix,dispOps,oddSeq,dispPCs,execInstrBr,hm0,pc,zero,low,beq_iff_eq,mask_ne m hm hm0] <;>
      first | rfl | exact (addresses ⟨m,hm⟩).1

theorem dispatch_run (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) (fuel : Nat) :
    execute im (dispSteps m+fuel) s true=(do let z ← execute im fuel (dispatched s m) true;return z.charge (dispSteps m) 0) := by
  apply execute_unit_steps (states := dispPrefix s m)
  intro i hi
  refine ⟨.base ((dispOps m)[i]?.getD .EBREAK),disp_fetch m i hm hi _ (disp_pc s m hm pc low i hi),?_,?_⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have hi0 : i = 0 := by simpa [dispSteps,dispOps] using hi
      subst hi0
      simp [dispPrefix,dispOps,ordinaryStep,memoryArgumentsValid,memAccess]
    · have hi9 : i < 9 := by simpa [dispSteps,dispOps,oddSeq,hm0] using hi
      have valid : memoryArgumentsValid (dispPrefix s m i) ((dispOps m)[i]?.getD .EBREAK)=true := by
        interval_cases i <;> simp [dispOps,oddSeq,hm0,memoryArgumentsValid,memAccess]
      interval_cases i <;>
        simp only [dispPrefix,dispOps,oddSeq,hm0,ite_false,List.cons_append,List.nil_append,
          List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at valid ⊢ <;>
        simp only [ordinaryStep,valid,ite_true] <;> rfl
  · by_cases hm0 : m = 0
    · subst hm0
      have hi0 : i = 0 := by simpa [dispSteps,dispOps] using hi
      subst hi0; rfl
    · have hi9 : i < 9 := by simpa [dispSteps,dispOps,oddSeq,hm0] using hi
      interval_cases i <;> simp only [dispOps,oddSeq,hm0,ite_false] <;> rfl

theorem dispatched_pc (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) :
    (dispatched s m).pc=wordPC (dispTarget m) := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  by_cases z : m=0
  · subst m;simp [dispatched,dispSteps,dispPrefix,dispOps,execInstrBr,low,zero,pc];rfl
  · simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,execInstrBr,z,low,zero,pc,beq_iff_eq,mask_ne m hm z]
    exact (addresses ⟨m,hm⟩).2.1

theorem dispatched_cursor (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) :
    (dispatched s m).getReg .x17+BitVec.ofNat 64 (8*entryCopy m)=s.getReg .x17 := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  by_cases z : m=0
  · subst m;simp [dispatched,dispSteps,dispPrefix,dispOps,execInstrBr,low,zero,entryCopy]
  · have off := (addresses ⟨m,hm⟩).2.2
    simp only [ite_eq_right z] at off
    simp [dispatched,dispSteps,dispPrefix,dispOps,oddSeq,execInstrBr,z,low,zero,beq_iff_eq,mask_ne m hm z]
    rw [BitVec.add_assoc,BitVec.add_assoc,←BitVec.add_assoc (BitVec.ofNat 64 m <<< (3:Nat))]
    exact (congrArg (s.getReg .x17 + ·) off).trans (BitVec.add_zero _)

theorem dispatched_reg (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) (q : Reg) (a : q≠.x7) (b : q≠.x17) (c : q≠.x29) :
    (dispatched s m).getReg q=s.getReg q := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  by_cases z : m=0 <;>
    simp [z,dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,MachineState.getReg_setPC,pc,zero,low,beq_iff_eq,Ne.symm a,Ne.symm b,Ne.symm c] <;> split <;> rfl

theorem dispatched_mem (s : MachineState) (m : Nat) (hm : m<128) (pc : s.pc=wordPC 12363)
    (low : s.getReg .x29=BitVec.ofNat 64 m) : (dispatched s m).mem=s.mem := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  by_cases z : m=0 <;>
    simp [z,dispatched,dispSteps,dispPrefix,dispOps,oddSeq,jumpOff,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      Opening.getReg_setReg,MachineState.getReg_setPC,pc,zero,low,beq_iff_eq] <;> first | rfl | (split <;> rfl)

theorem disp_le (m : Nat) : dispSteps m≤9 := by
  unfold dispSteps;rw [disp_len];split <;> omega

end CommitGolfCandidate.W64.OpeningCode
