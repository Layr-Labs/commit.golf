import CommitGolfCandidate.GradedReference.C6Code

/-! # C6: the kernel-checked table

`table_ok` is decided by the kernel: every entry of the generated table passes `entryOK` against the
instruction the image holds at that word (`Data.progA`, itself checked against the image in
`C6Code.prog_decodes`). -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

set_option maxRecDepth 65536 in
theorem table_ok : allOK Data.tab Data.manual 0 Data.tab Data.progA = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem tab_length : Data.tab.length = 951 := by decide +kernel

/-- Every table entry passes `entryOK` against its instruction. -/
theorem entry_ok {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) :
    entryOK Data.tab Data.manual (base + k) e (prog.getD (base + k) .ECALL) = true := by
  have hk : k < 951 := by
    have := (List.getElem?_eq_some_iff.mp he).1
    rw [tab_length] at this; exact this
  obtain ⟨i, hi⟩ : ∃ i, Data.progA[k]? = some i :=
    ⟨Data.progA[k]'(by rw [progA_length]; exact hk), List.getElem?_eq_getElem _⟩
  have := allOK_get Data.tab Data.progA 0 table_ok k e i he hi
  rw [show base + 0 + k = base + k by omega] at this
  rw [show base + k = 4879 + k from rfl, prog_getD_A, List.getD_eq_getElem?_getD, hi]
  exact this

end GradedParent.C6
