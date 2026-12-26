import CommitGolfCandidate.ReconstructedYOpeningHeader327
import CommitGolfCandidate.ReconstructedYOpeningRowReady

/-! Y-bin header words 336..344 (digit bases 1491 at d14 and 1677 at d19). -/

namespace CommitGolfCandidate.Reconstruction.YOpeningHeader
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel LeafSteps OpeningOps
open TwoPermutationPrototype.RV64 OpeningCursor OpeningHeaderAddress OpeningLinear OpeningHeader
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute

def v336 (x : Context) : Word := basePtr x.index 19
def s337 (x : Context) := (s336 x).set .x28 (v336 x)
def v337 (x : Context) := top x 19
def s338 (x : Context) := (s337 x).set .x12 (v337 x)
def v338 (x : Context) : Word := (v333 x) >>> (53 : Nat)
def s339 (x : Context) := (s338 x).set .x11 (v338 x)
def v339 (x : Context) : Word := (v332 x) + (v338 x)
def s340 (x : Context) := (s339 x).set .x31 (v339 x)
def v340 (x : Context) : Word := (v339 x) * (v283 x)
def s341 (x : Context) := (s340 x).set .x11 (v340 x)
def v341 (x : Context) : Word := (v337 x) <<< (22 : Nat)
def s342 (x : Context) := (s341 x).set .x12 (v341 x)
def v342 (x : Context) : Word := (v341 x) >>> (53 : Nat)
def s343 (x : Context) := (s342 x).set .x18 (v342 x)
def v343 (x : Context) : Word := (v340 x) + (v342 x)
def s344 (x : Context) := (s343 x).set .x18 (v343 x)
def s345 (x : Context) := s344 x

def code336 : List Instr := [
  (Expr.instr .x28 (.add .x28 .x22)),
  .LD .x12 .x28 632,
  (Expr.instr .x11 (.srli .x11 53)),
  (Expr.instr .x31 (.add .x14 .x11)),
  (Expr.instr .x11 (.mul .x31 .x13)),
  (Expr.instr .x12 (.slli .x12 22)),
  (Expr.instr .x18 (.srli .x12 53)),
  (Expr.instr .x18 (.add .x11 .x18)),
  (Expr.instr .x0 (.addi .x0 0))]
theorem entries336 : OpeningStraight.Listed 336 code336 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
theorem span336 (o : Oracle) (x : Context) : Contract o code336 (s336 x) (s345 x) := by
  have h336 := OpeningLinear.register o (s336 x) .x28 (.add .x28 .x22) (v336 x) (OpeningHeaderAddress.sibling_ptr x.index 19 (by decide))
  have h337 := OpeningLinear.read o (s337 x) .x12 .x28 632 (wordAt x.index 19 3) (top x 19) (by have := word_room x.index 19 3 (by decide) (by decide) (by decide);omega) (OpeningHeaderAddress.offset x.index 19 3 632 rfl) (tree292 x 19 3 (by decide) (by decide) (by decide))
  have h338 := OpeningLinear.register o (s338 x) .x11 (.srli .x11 53) (v338 x) rfl
  have h339 := OpeningLinear.register o (s339 x) .x31 (.add .x14 .x11) (v339 x) rfl
  have h340 := OpeningLinear.register o (s340 x) .x11 (.mul .x31 .x13) (v340 x) rfl
  have h341 := OpeningLinear.register o (s341 x) .x12 (.slli .x12 22) (v341 x) rfl
  have h342 := OpeningLinear.register o (s342 x) .x18 (.srli .x12 53) (v342 x) rfl
  have h343 := OpeningLinear.register o (s343 x) .x18 (.add .x11 .x18) (v343 x) rfl
  have h344 : Contract o [(Expr.instr .x0 (.addi .x0 0))] (s344 x) (s345 x) := YOpeningRowReady.nop o (s344 x)
  exact LeafModel.combine h336 (LeafModel.combine h337 (LeafModel.combine h338 (LeafModel.combine h339 (LeafModel.combine h340 (LeafModel.combine h341 (LeafModel.combine h342 (LeafModel.combine h343 (LeafModel.combine h344 (LeafModel.empty _ _)))))))))

end CommitGolfCandidate.Reconstruction.YOpeningHeader
