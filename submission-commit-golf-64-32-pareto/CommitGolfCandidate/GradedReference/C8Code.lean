import CommitGolfCandidate.GradedReference.C8OData
import CommitGolfCandidate.GradedReference.C6Code

/-! # C8: the opening image as an instruction list, checked by the kernel

`oprog` lists the 5,012 instructions of the frozen opening image: the setup, the empty opening and
the group-marking loop (`OData.oFront`, words 0–20), the mark propagation (`C6.mpCode 255`, words
21–1040, the same template as the checker's), the frontier-list head (word 1041), the frontier scan
(`ofsCode C6.fsOrder`, words 1042–4611: the checker's block without the height-16 count) and the
remaining words (`OData.oTail`, 4612–5011: section pointers, record loop, frontier loop, flush).
`oprog_decodes` is decided by the kernel: every word of the official image decodes, under the
official decoder, to the listed instruction. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev oimg : Image := GradedReferenceImage.submission.image .opening

noncomputable def openWords : List (BitVec 32) := ArtifactEncoding.decode 32 GradedReferenceImage.openingCode

theorem open_image_code : oimg.code = openWords := rfl

theorem open_image_data : oimg.data = [] := by decide +kernel

theorem open_length : openWords.length = 5012 := by simp [openWords]

/-- One frontier-scan block of the opener: append `n` to the list at `t1` iff `M[n] < M[n/2]`. -/
def ofsBlock (n : Nat) : List Instr :=
  [.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + n)), .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + n / 2)),
   .SLTU .x30 .x28 .x29, .ADDI .x31 .x0 (BitVec.ofNat 12 n), .SD .x6 .x31 (BitVec.ofNat 12 0),
   .SLLI .x31 .x30 (BitVec.ofNat 6 3), .ADD .x6 .x6 .x31]

def ofsCode : List Nat → List Instr
  | [] => []
  | n :: rest => ofsBlock n ++ ofsCode rest

def oprog : List Instr :=
  OData.oFront ++ (C6.mpCode 255 ++ (OData.oHead ++ (ofsCode C6.fsOrder ++ OData.oTail)))

set_option maxRecDepth 65536 in
theorem oprog_decodes : C6.decOK openWords oprog = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem oprog_length : oprog.length = 5012 := by decide +kernel

/-- **Fetch** at word `k` of the opening image returns the listed instruction. -/
theorem fetch_open (st : MachineState) (k : Nat) (hk : k < 5012) (hpc : st.pc.toNat = 4096 + 4 * k) :
    fetch oimg st = some (.base (oprog.getD k .ECALL)) := by
  have hlen := open_length
  obtain ⟨w, hw⟩ : ∃ w, openWords[k]? = some w := by
    refine ⟨openWords[k]'(by omega), ?_⟩
    exact List.getElem?_eq_getElem (by omega)
  obtain ⟨i, hi, hdec⟩ := C6.decOK_get _ _ oprog_decodes k w hw
  have hget : oprog.getD k .ECALL = i := by
    rw [List.getD_eq_getElem?_getD, hi]; rfl
  unfold fetch
  rw [open_image_code]
  have c1 : 0x1000 ≤ st.pc.toNat ∧ st.pc.toNat % 4 = 0 := by omega
  rw [ite_eq_left c1, show (st.pc.toNat - 0x1000) / 4 = k by omega, hw, hget]
  exact hdec

/-- Beyond the last word nothing is fetched. -/
theorem fetch_open_end (st : MachineState) (k : Nat) (hk : 5012 ≤ k) (hpc : st.pc.toNat = 4096 + 4 * k) :
    fetch oimg st = none := by
  have hlen := open_length
  unfold fetch
  rw [open_image_code]
  have c1 : 0x1000 ≤ st.pc.toNat ∧ st.pc.toNat % 4 = 0 := by omega
  rw [ite_eq_left c1, show (st.pc.toNat - 0x1000) / 4 = k by omega, List.getElem?_eq_none (by omega)]

end GradedParent.C8
