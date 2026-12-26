import CommitGolfCandidate.ReconstructedYOpeningHeader318

/-! Y-bin header words 327..335 (digit bases 1491 at d14 and 1677 at d19). -/

namespace CommitGolfCandidate.Reconstruction.YOpeningHeader
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel LeafSteps OpeningOps
open TwoPermutationPrototype.RV64 OpeningCursor OpeningHeaderAddress OpeningLinear OpeningHeader
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute

def v327 (x : Context) : Word := (v326 x) ^^^ signExtend12 32
def s328 (x : Context) := (s327 x).set .x26 (v327 x)
def v328 (x : Context) : Word := basePtr x.index 18
def s329 (x : Context) := (s328 x).set .x26 (v328 x)
def v329 (x : Context) := top x 18
def s330 (x : Context) := (s329 x).set .x11 (v329 x)
def v330 (x : Context) : Word := (v324 x) >>> (53 : Nat)
def s331 (x : Context) := (s330 x).set .x12 (v330 x)
def v331 (x : Context) : Word := (v323 x) + (v330 x)
def s332 (x : Context) := (s331 x).set .x21 (v331 x)
def v332 (x : Context) : Word := (v331 x) * (v283 x)
def s333 (x : Context) := (s332 x).set .x14 (v332 x)
def v333 (x : Context) : Word := (v329 x) <<< (22 : Nat)
def s334 (x : Context) := (s333 x).set .x11 (v333 x)
def v334 (x : Context) : Word := (v238 x) &&& signExtend12 4064
def s335 (x : Context) := (s334 x).set .x12 (v334 x)
def v335 (x : Context) : Word := (v334 x) ^^^ signExtend12 32
def s336 (x : Context) := (s335 x).set .x28 (v335 x)

def code327 : List Instr := [
  (Expr.instr .x26 (.xori .x11 32)),
  (Expr.instr .x26 (.add .x26 .x22)),
  .LD .x11 .x26 600,
  (Expr.instr .x12 (.srli .x12 53)),
  (Expr.instr .x21 (.add .x16 .x12)),
  (Expr.instr .x14 (.mul .x21 .x13)),
  (Expr.instr .x11 (.slli .x11 22)),
  (Expr.instr .x12 (.andi .x10 4064)),
  (Expr.instr .x28 (.xori .x12 32))]
theorem entries327 : OpeningStraight.Listed 327 code327 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
theorem span327 (o : Oracle) (x : Context) : Contract o code327 (s327 x) (s336 x) := by
  have h327 := OpeningLinear.register o (s327 x) .x26 (.xori .x11 32) (v327 x) rfl
  have h328 := OpeningLinear.register o (s328 x) .x26 (.add .x26 .x22) (v328 x) (OpeningHeaderAddress.sibling_ptr x.index 18 (by decide))
  have h329 := OpeningLinear.read o (s329 x) .x11 .x26 600 (wordAt x.index 18 3) (top x 18) (by have := word_room x.index 18 3 (by decide) (by decide) (by decide);omega) (OpeningHeaderAddress.offset x.index 18 3 600 rfl) (tree292 x 18 3 (by decide) (by decide) (by decide))
  have h330 := OpeningLinear.register o (s330 x) .x12 (.srli .x12 53) (v330 x) rfl
  have h331 := OpeningLinear.register o (s331 x) .x21 (.add .x16 .x12) (v331 x) rfl
  have h332 := OpeningLinear.register o (s332 x) .x14 (.mul .x21 .x13) (v332 x) rfl
  have h333 := OpeningLinear.register o (s333 x) .x11 (.slli .x11 22) (v333 x) rfl
  have h334 := OpeningLinear.register o (s334 x) .x12 (.andi .x10 4064) (v334 x) rfl
  have h335 := OpeningLinear.register o (s335 x) .x28 (.xori .x12 32) (v335 x) rfl
  exact LeafModel.combine h327 (LeafModel.combine h328 (LeafModel.combine h329 (LeafModel.combine h330 (LeafModel.combine h331 (LeafModel.combine h332 (LeafModel.combine h333 (LeafModel.combine h334 (LeafModel.combine h335 (LeafModel.empty _ _)))))))))

end CommitGolfCandidate.Reconstruction.YOpeningHeader
