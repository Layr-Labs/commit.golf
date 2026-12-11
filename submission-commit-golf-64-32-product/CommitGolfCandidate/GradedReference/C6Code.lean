import CommitGolfCandidate.GradedReference.C5CheckImage
import CommitGolfCandidate.GradedReference.C6Data

/-! # C6: the check image as an instruction list, checked by the kernel

`prog` lists the 5,830 instructions of the frozen check image: the setup and positions loop
(`Data.progFront`, words 0–30), the mark propagation (`mpCode 255`, words 31–1050), the frontier
scan (`fsHead` and `fsCode fsOrder`, words 1051–4878) and the remaining words (`Data.progA`,
4879–5829). `prog_decodes` is decided by the kernel: every word of the official image decodes,
under the official decoder, to the listed instruction. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

/-- `M[n] := M[2n] | M[2n+1]` (marks at byte `m`, addressed as `s4 - 2048 + m`). -/
def mpBlock (n : Nat) : List Instr :=
  [.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + 2 * n)), .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + 2 * n + 1)),
   .OR .x28 .x28 .x29, .SB .x20 .x28 (BitVec.ofNat 12 (2048 + n))]

/-- Blocks for `n, n-1, …, 1`. -/
def mpCode : Nat → List Instr
  | 0 => []
  | n + 1 => mpBlock (n + 1) ++ mpCode n

def fsHead : List Instr := [.ADDI .x6 .x20 (BitVec.ofNat 12 2560), .ADDI .x7 .x0 (BitVec.ofNat 12 0)]

/-- Append `n` to the frontier list at `t1` and advance `t1` iff `M[n] < M[n/2]`. -/
def fsBlock (n : Nat) : List Instr :=
  [.LBU .x28 .x20 (BitVec.ofNat 12 (2048 + n)), .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + n / 2)),
   .SLTU .x30 .x28 .x29, .ADDI .x31 .x0 (BitVec.ofNat 12 n), .SD .x6 .x31 (BitVec.ofNat 12 0),
   .SLLI .x31 .x30 (BitVec.ofNat 6 3), .ADD .x6 .x6 .x31] ++
  (if 256 ≤ n then [.ADD .x7 .x7 .x30] else [])

def fsCode : List Nat → List Instr
  | [] => []
  | n :: rest => fsBlock n ++ fsCode rest

/-- Depth-first pre-order from `n`, bounded by `fuel` levels, below node 512. -/
def preFrom : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if 512 ≤ n then [] else n :: (preFrom fuel (2 * n) ++ preFrom fuel (2 * n + 1))

/-- Nodes `2 … 511` in pre-order (the root is not scanned). -/
def fsOrder : List Nat := (preFrom 10 1).tail

def progB : List Instr := Data.progFront ++ mpCode 255 ++ fsHead ++ fsCode fsOrder

def prog : List Instr := progB ++ Data.progA

def isBase (w : BitVec 32) (i : Instr) : Bool :=
  match decodeInstruction w with
  | some (.base j) => decide (j = i)
  | _ => false

def decOK : List (BitVec 32) → List Instr → Bool
  | w :: ws, i :: is => isBase w i && decOK ws is
  | [], [] => true
  | _ :: _, [] => false
  | [], _ :: _ => false

set_option maxRecDepth 65536 in
theorem prog_decodes : decOK C5.CheckImage.checkWords prog = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem progB_length : progB.length = 4879 := by decide +kernel

set_option maxRecDepth 65536 in
theorem progA_length : Data.progA.length = 951 := by decide +kernel

set_option maxRecDepth 65536 in
theorem fsOrder_spec : fsOrder.length = 510 ∧ fsOrder.Nodup ∧ ∀ n ∈ fsOrder, 2 ≤ n ∧ n < 512 := by
  decide +kernel

theorem isBase_spec {w : BitVec 32} {i : Instr} (h : isBase w i = true) :
    decodeInstruction w = some (.base i) := by
  unfold isBase at h
  split at h
  · rename_i j hj
    simp only [decide_eq_true_eq] at h
    subst h
    exact hj
  · simp at h

theorem decOK_get : ∀ (ws : List (BitVec 32)) (is : List Instr), decOK ws is = true →
    ∀ (n : Nat) (w : BitVec 32), ws[n]? = some w → ∃ i, is[n]? = some i ∧ decodeInstruction w = some (.base i) := by
  intro ws
  induction ws with
  | nil => intro is _ n w h; simp at h
  | cons w0 ws ih =>
    intro is h n w hw
    cases is with
    | nil => simp [decOK] at h
    | cons i0 is =>
      simp only [decOK, Bool.and_eq_true] at h
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw ⊢
        subst hw
        exact ⟨i0, rfl, isBase_spec h.1⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at hw ⊢
        exact ih is h.2 n w hw

theorem prog_length : prog.length = 5830 := by
  simp only [prog, List.length_append, progB_length, progA_length]

/-- **Fetch** at word `k` of the check image returns the listed instruction. -/
theorem fetch_check (st : MachineState) (k : Nat) (hk : k < 5830) (hpc : st.pc.toNat = 4096 + 4 * k) :
    fetch (GradedReferenceImage.submission.image .check) st = some (.base (prog.getD k .ECALL)) := by
  have hlen := C5.CheckImage.check_length
  obtain ⟨w, hw⟩ : ∃ w, C5.CheckImage.checkWords[k]? = some w := by
    refine ⟨C5.CheckImage.checkWords[k]'(by omega), ?_⟩
    exact List.getElem?_eq_getElem (by omega)
  obtain ⟨i, hi, hdec⟩ := decOK_get _ _ prog_decodes k w hw
  have hget : prog.getD k .ECALL = i := by
    rw [List.getD_eq_getElem?_getD, hi]; rfl
  unfold fetch
  rw [C5.CheckImage.check_image_code]
  have c1 : 0x1000 ≤ st.pc.toNat ∧ st.pc.toNat % 4 = 0 := by omega
  rw [ite_eq_left c1, show (st.pc.toNat - 0x1000) / 4 = k by omega, hw, hget]
  exact hdec

/-- Instructions of the table region. -/
theorem prog_getD_A (k : Nat) : prog.getD (4879 + k) .ECALL = Data.progA.getD k .ECALL := by
  unfold prog
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [progB_length]; omega),
    progB_length, show 4879 + k - 4879 = k by omega]

end GradedParent.C6
