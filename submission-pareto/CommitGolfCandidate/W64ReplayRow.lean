import CommitGolfCandidate.W64OpeningCode
import CommitGolfCandidate.W64Hash

namespace CommitGolfCandidate.W64.ReplayRow
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
attribute [local irreducible] ArtifactEncoding.decode execute writeBits

def width (row : Fin 5) := 32 / 2^row.val
/-- The cell on the position's own path in stage `row` of path variant `v`: it is skipped. -/
def holeOf (v : Fin 32) (row : Fin 5) : Nat := match row.val with
  | 0 => v.val | 1 => v.val/2 | 2 => v.val/4 | 3 => v.val/8 | _ => v.val/16

def startCell (v : Fin 32) (row : Fin 5) : Nat := if holeOf v row = 0 then 1 else 0
def endCell (v : Fin 32) (row : Fin 5) : Nat := if holeOf v row = width row - 1 then width row - 2 else width row - 1

/-- How many cells the pointer pair advances after cell `j`: `0` on the hole or last active cell,
`2` right before an interior hole, and `1` otherwise. -/
def stepKind (v : Fin 32) (row : Fin 5) (j : Nat) : Nat :=
  if j = holeOf v row then 0
  else if j < endCell v row then
    if j + 1 = holeOf v row then 2 else 1
  else 0

/-- Offset of a stage's first cell inside `variantRest`. -/
def offset (row : Fin 5) : Nat := match row.val with
  | 0 => 5 | 1 => 99 | 2 => 159 | 3 => 188 | _ => 201
def base (v : Fin 32) (row : Fin 5) : Nat := OpeningCode.V+256*v.val+offset row
def groupStride (row : Fin 5) := if row.val=0 then 3 else 4

def ip (v : Fin 32) (row : Fin 5) (j : Nat) :=
  if j < holeOf v row then base v row + groupStride row * j
  else if j = holeOf v row then
    if holeOf v row = width row - 1 then base v row + groupStride row * j - 2
    else base v row + groupStride row * j
  else base v row + groupStride row * (j - 1)

def moveOp (first : Bool) (kind : Nat) : Instr :=
  if kind = 2 then (if first then Instr.ADD .x10 .x10 .x4 else .ADDI .x10 .x10 128)
  else (if first then Instr.ADD .x10 .x10 .x30 else .ADDI .x10 .x10 64)

def dstImm (kind : Nat) : BitVec 12 := if kind = 2 then 64 else 32

def instructions (first : Bool) (kind : Nat) (hole : Bool) : List Instr :=
  if hole then []
  else [.ECALL] ++ (if first then [] else [.SH .x12 .x0 30]) ++
    (if kind = 0 then [] else [moveOp first kind, .ADDI .x12 .x12 (dstImm kind)])

private def matchesAt (v : Fin 32) (row : Fin 5) (j : Nat) :=
  let ops := instructions (row.val=0) (stepKind v row j) (j=holeOf v row)
  let off := ip v row j-(OpeningCode.V+256*v.val)
  decide (off+ops.length≤204) && (List.range ops.length).all fun k =>
    (OpeningCode.variantRest v.val)[off+k]? == ops[k]?

private theorem table : ∀ v : Fin 32, ∀ row : Fin 5, ∀ j : Fin 32, j.val<width row → matchesAt v row j.val=true := by
  decide +kernel

private theorem ip_low : ∀ v : Fin 32, ∀ row : Fin 5, ∀ j : Fin 32, j.val<width row →
    OpeningCode.V+256*v.val≤ ip v row j.val := by
  decide +kernel

theorem site (v : Fin 32) (row : Fin 5) (j k : Nat) (h : j<width row)
    (s : MachineState) (pc : s.pc=wordPC (ip v row j+k))
    (fit : k<(instructions (row.val=0) (stepKind v row j) (j=holeOf v row)).length) :
    fetch (Artifact.submission.image .opening) s =
      some (.base ((instructions (row.val=0) (stepKind v row j) (j=holeOf v row))[k]?.getD .EBREAK)) := by
  have small : width row ≤ 32 := Nat.div_le_self ..
  have ok := table v row ⟨j,by omega⟩ h
  have low := ip_low v row ⟨j,by omega⟩ h
  simp only [matchesAt,Fin.val_mk,List.all_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok low
  have inside : ip v row j-(OpeningCode.V+256*v.val)+k<204 := by have := ok.1;omega
  have eq := ok.2 k (List.mem_range.mpr fit)
  have f := OpeningCode.fetchVariant v.val (ip v row j-(OpeningCode.V+256*v.val)+k) v.isLt inside s
    (by rw [pc];apply congrArg wordPC;omega)
  rwa [eq] at f

private abbrev im := Artifact.submission.image .opening

def postHash (first : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) :=
  if first then writeBits s (wordAddress dst) y else Hash.maskedState s dst y

def postMove (first : Bool) (kind : Nat) (t : MachineState) :=
  if kind = 0 then t
  else execInstrBr (execInstrBr t (moveOp first kind)) (.ADDI .x12 .x12 (dstImm kind))

theorem keep_mem (first : Bool) (kind : Nat) (t : MachineState) :
    (postMove first kind t).mem=t.mem := by
  unfold postMove; split
  · rfl
  · cases first <;> simp [moveOp,dstImm] <;> split <;> rfl

theorem effect (first : Bool) (kind : Nat) (s : MachineState) (dst : Nat) (y : BitVec 256)
    (target : s.getReg .x12=wordAddress dst) (fit : dst+4≤2^33) :
    (postMove first kind (postHash first s dst y)).mem =
      (writeBits s (wordAddress dst) (if first then y else projectReply y)).mem := by
  rw [keep_mem];cases first
  · exact Hash.masked_memory _ _ _ target fit
  · rfl

private theorem moveRun (image : Image) (first : Bool) (kind : Nat) (nz : kind ≠ 0) (t : MachineState) (fuel : Nat)
    (f : fetch image t=some (.base (moveOp first kind)))
    (g : fetch image (execInstrBr t (moveOp first kind))=some (.base (.ADDI .x12 .x12 (dstImm kind)))) :
    execute image (2+fuel) t true =
      (do let z ← execute image fuel (postMove first kind t) true;return z.charge 2 0) := by
  have one : ordinaryStep t (.base (moveOp first kind))=some (execInstrBr t (moveOp first kind)) := by
    cases first <;> simp [moveOp] <;> split <;> rfl
  have two : ordinaryStep (execInstrBr t (moveOp first kind)) (.base (.ADDI .x12 .x12 (dstImm kind))) =
      some (postMove first kind t) := by
    unfold postMove; rw [if_neg nz]; rfl
  rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step image _ _ _ _ true f one,
    execute_ordinary_step image _ _ _ _ true g two]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
  by_cases hk2 : kind = 2
  · cases first <;> cases z <;> simp [Execution.charge,instructionCycles,moveOp,hk2] <;> omega
  · cases first <;> cases z <;> simp [Execution.charge,instructionCycles,moveOp,hk2] <;> omega

private theorem hashPC (first : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) :
    (postHash first s dst y).pc=s.pc+(if first then 4 else 8) := by
  cases first
  · change (writeBits s _ y).pc+4=s.pc+8;rw [written_pc,BitVec.add_assoc];rfl
  · exact written_pc ..

private theorem runListed (image : Image) (first : Bool) (kind : Nat) (fuel : Nat) (s : MachineState)
    (src dst : Nat) (r : Hash.Inputs s src dst)
    (cells : ∀ k, k<(instructions first kind false).length → ∀ t : MachineState,
      t.pc=s.pc+BitVec.ofNat 64 (4*k) → fetch image t=some (.base ((instructions first kind false)[k]?.getD .EBREAK))) :
    execute image ((instructions first kind false).length+fuel) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute image fuel (postMove first kind (postHash first s dst y)) true
      return z.charge ((instructions first kind false).length+7) 1) := by
  by_cases kz : kind = 0
  · subst kz
    cases first
    · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
      have mask (y : BitVec 256) : fetch image (writeBits s (wordAddress dst) y)=some (.base (.SH .x12 .x0 30)) :=
        cells 1 (by decide) _ (written_pc s _ y)
      change execute image (2+fuel) s true=_
      rw [Nat.add_comm 2 fuel]
      exact Hash.short image s src dst fuel r call mask
    · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
      change execute image (1+fuel) s true=_
      rw [Nat.add_comm 1 fuel]
      exact Hash.plain image s src dst fuel r call
  · cases first
    · have len4 : (instructions false kind false).length = 4 := by simp [instructions,kz]
      have call : fetch image s=some (.base .ECALL) := cells 0 (by omega) s (by simp)
      have mask (y : BitVec 256) : fetch image (writeBits s (wordAddress dst) y)=some (.base (.SH .x12 .x0 30)) :=
        cells 1 (by omega) _ (written_pc s _ y)
      rw [len4, show 4+fuel=(2+fuel)+2 by omega, Hash.short image s src dst (2+fuel) r call mask]
      apply bind_congr; intro y
      change BitVec 256 at y
      let t := postHash false s dst y
      have pc : t.pc=s.pc+8 := hashPC false s dst y
      have fm : fetch image t=some (.base (moveOp false kind)) := by
        simpa [instructions,kz] using cells 2 (by omega) t pc
      have pc' : (execInstrBr t (moveOp false kind)).pc=s.pc+12 := by
        have step4 : (execInstrBr t (moveOp false kind)).pc = t.pc + 4 := by simp [moveOp]; split <;> rfl
        rw [step4, pc, BitVec.add_assoc]; rfl
      have fa : fetch image (execInstrBr t (moveOp false kind))=some (.base (.ADDI .x12 .x12 (dstImm kind))) := by
        simpa [instructions,kz] using cells 3 (by omega) _ pc'
      erw [moveRun image false kind kz t fuel fm fa]
      simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
      cases z; simp [Execution.charge] <;> omega
    · have len3 : (instructions true kind false).length = 3 := by simp [instructions,kz]
      have call : fetch image s=some (.base .ECALL) := cells 0 (by omega) s (by simp)
      rw [len3, show 3+fuel=(2+fuel)+1 by omega, Hash.plain image s src dst (2+fuel) r call]
      apply bind_congr; intro y
      change BitVec 256 at y
      let t := postHash true s dst y
      have pc : t.pc=s.pc+4 := hashPC true s dst y
      have fm : fetch image t=some (.base (moveOp true kind)) := by
        simpa [instructions,kz] using cells 1 (by omega) t pc
      have pc' : (execInstrBr t (moveOp true kind)).pc=s.pc+8 := by
        have step4 : (execInstrBr t (moveOp true kind)).pc = t.pc + 4 := by simp [moveOp]; split <;> rfl
        rw [step4, pc, BitVec.add_assoc]; rfl
      have fa : fetch image (execInstrBr t (moveOp true kind))=some (.base (.ADDI .x12 .x12 (dstImm kind))) := by
        simpa [instructions,kz] using cells 2 (by omega) _ pc'
      erw [moveRun image true kind kz t fuel fm fa]
      simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
      cases z; simp [Execution.charge] <;> omega

theorem executeRow (v : Fin 32) (row : Fin 5) (j fuel : Nat) (s : MachineState) (h : j<width row)
    (pc : s.pc=wordPC (ip v row j)) (src dst : Nat) (r : Hash.Inputs s src dst) (live : j≠holeOf v row) :
    let first := decide (row.val=0)
    let kind := stepKind v row j
    let steps := (instructions first kind false).length
    execute im (steps+fuel) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute im fuel (postMove first kind (postHash first s dst y)) true
      return z.charge (steps+7) 1) := by
  apply runListed im _ _ _ _ _ _ r
  intro k inside t atPC
  have f := site v row j k h t (by rw [atPC,pc,wordPC,wordPC,←BitVec.ofNat_add];congr 1 <;> omega)
    (by simpa only [decide_eq_false live] using inside)
  simpa only [decide_eq_false live] using f

theorem executeHole (v : Fin 32) (row : Fin 5) (j fuel : Nat) (s : MachineState) :
    execute im (0+fuel) s true = (do
      let z ← execute im fuel s true
      return z.charge 0 0) := by
  rw [Nat.zero_add]
  conv => lhs; rw [←bind_pure (execute im fuel s true)]
  apply bind_congr; intro z; cases z <;> simp [Execution.charge]

end CommitGolfCandidate.W64.ReplayRow
