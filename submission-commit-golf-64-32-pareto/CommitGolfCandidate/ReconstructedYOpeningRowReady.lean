import CommitGolfCandidate.ReconstructedOpeningRowEntry

/-! Y-bin row helpers: the no-op used where the Y opener dropped an address computation,
the word-3 address derived from the word-2 address (`addi rd,rs,8`), and the Y register
contracts between rows d16/d15 and d15/d14 (F1's `Ready15`/`Ready14` plus `x30`, the 30-bit
mask that the Y row d14 reuses). -/

namespace CommitGolfCandidate.Reconstruction.YOpeningRowReady
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel OpeningOps OpeningCursor OpeningPut OpeningRowData
open OpeningRowEntry OpeningHeaderAddress
open TwoPermutationPrototype.RV64

/-- `addi x0,x0,0` leaves the model unchanged. -/
theorem nop (o : Oracle) (m : Model) : Contract o [Expr.instr .x0 (.addi .x0 0)] m m := by
  have h := OpeningLinear.register o m .x0 (.addi .x0 0) (m.reg .x0+signExtend12 0) rfl
  have e : m.set .x0 (m.reg .x0+signExtend12 0)=m := by
    cases m with
    | mk r mem =>
      simp only [LeafModel.Model.set]
      congr 1
      funext n
      simp
  rwa [e] at h

/-- The last (short) word of a row sits one cell after word 2. -/
theorem next_addr (x : Data) : OpeningRowData.addr x 2+signExtend12 8=OpeningRowData.addr x 3 := by
  rw [OpeningRowOps.following x 2]
  unfold OpeningRowData.addr
  congr 1
  unfold cell atBit
  omega

structure Ready15Y (e : Env) (m : Model) : Prop where
  r0 : m.reg .x0=W 0
  r2 : m.reg .x2=W 68719474016
  r8 : m.reg .x8=W 68719476336
  r9 : m.reg .x9=W 70368744177663
  r18 : m.reg .x18=W 64
  r22 : m.reg .x22=W 4294971424
  r25 : m.reg .x25=W 10334769248
  r10 : m.reg .x10=W (2^24+e.index.val)
  r7 : m.reg .x7=W 36
  r20 : m.reg .x20=W (e.cursor+2051)
  r15 : m.reg .x15=basePtr e.index 15
  r31 : m.reg .x31=W 2051
  r30 : m.reg .x30=W 1073741823

structure Ready14Y (e : Env) (m : Model) : Prop where
  r0 : m.reg .x0=W 0
  r2 : m.reg .x2=W 68719474016
  r8 : m.reg .x8=W 68719476336
  r9 : m.reg .x9=W 70368744177663
  r18 : m.reg .x18=W 64
  r22 : m.reg .x22=W 4294971424
  r25 : m.reg .x25=W 10334769248
  r10 : m.reg .x10=W (2^24+e.index.val)
  r7 : m.reg .x7=W 36
  r20 : m.reg .x20=W (e.cursor+2051)
  r31 : m.reg .x31=W 2051
  r6 : m.reg .x6=W 536870911
  r30 : m.reg .x30=W 1073741823

end CommitGolfCandidate.Reconstruction.YOpeningRowReady
