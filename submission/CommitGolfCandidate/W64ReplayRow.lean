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
/-- Offset of a stage's first call inside the copy-independent body `bodyRest`. -/
def offset (row : Fin 5) : Nat := match row.val with
  | 0 => 5 | 1 => 102 | 2 => 166 | 3 => 199 | _ => 216
def base (row : Fin 5) : Nat := OpeningCode.A0+1+offset row
def groupStride (row : Fin 5) := if row.val=0 then 3 else 4
/-- The opener's rebuild loop is unrolled `K` times; copy `c` sits `223*c` words after copy 0. -/
def ip (c : Fin OpeningCode.K) (row : Fin 5) (j : Nat) := base row+223*c.val+groupStride row*j
def move (first : Bool) := if first then Instr.ADD .x10 .x10 .x30 else .ADDI .x10 .x10 64
def instructions (first advance : Bool) : List Instr :=
  [.ECALL] ++ (if first then [] else [.SH .x12 .x0 30]) ++
  (if advance then [move first,.ADDI .x12 .x12 32] else [])

private def matchesAt (row : Fin 5) (j : Nat) :=
  let ops := instructions (row.val=0) (j+1<width row)
  decide (offset row+groupStride row*j+ops.length≤222) && (List.range ops.length).all fun k =>
    OpeningCode.bodyRest[offset row+groupStride row*j+k]? == ops[k]?

private theorem table : ∀ row : Fin 5, ∀ j : Fin 32, j.val<width row → matchesAt row j.val=true := by
  decide +kernel

theorem site (c : Fin OpeningCode.K) (row : Fin 5) (j k : Nat) (h : j<width row)
    (s : MachineState) (pc : s.pc=wordPC (ip c row j+k))
    (fit : k<(instructions (row.val=0) (j+1<width row)).length) :
    fetch (Artifact.submission.image .opening) s =
      some (.base ((instructions (row.val=0) (j+1<width row))[k]?.getD .EBREAK)) := by
  have small : width row ≤ 32 := Nat.div_le_self .. 
  have size : (instructions (row.val=0) (j+1<width row)).length ≤ 4 := by
    unfold instructions;split <;> split <;> simp
  have ok := table row ⟨j,by omega⟩ h
  simp only [matchesAt,Fin.val_mk,List.all_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  have inside : offset row+groupStride row*j+k<222 := by have := ok.1;omega
  have eq := ok.2 k (List.mem_range.mpr fit)
  have f := OpeningCode.fetchRest c.val (offset row+groupStride row*j+k) c.isLt inside s
    (by rw [pc];apply congrArg wordPC;simp only [ip,base,OpeningCode.A0_eq];omega)
  rwa [eq] at f

private abbrev im := Artifact.submission.image .opening

def postHash (first : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) :=
  if first then writeBits s (wordAddress dst) y else Hash.maskedState s dst y

def postMove (first advance : Bool) (t : MachineState) :=
  if advance then execInstrBr (execInstrBr t (move first)) (.ADDI .x12 .x12 32) else t

theorem keep_mem (first advance : Bool) (t : MachineState) :
    (postMove first advance t).mem=t.mem := by cases first <;> cases advance <;> rfl

theorem effect (first advance : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256)
    (target : s.getReg .x12=wordAddress dst) (fit : dst+4≤2^33) :
    (postMove first advance (postHash first s dst y)).mem =
      (writeBits s (wordAddress dst) (if first then y else projectReply y)).mem := by
  rw [keep_mem];cases first
  · exact Hash.masked_memory _ _ _ target fit
  · rfl

private theorem moveRun (image : Image) (first : Bool) (t : MachineState) (fuel : Nat)
    (f : fetch image t=some (.base (move first)))
    (g : fetch image (execInstrBr t (move first))=some (.base (.ADDI .x12 .x12 32))) :
    execute image (2+fuel) t true =
      (do let z ← execute image fuel (postMove first true t) true;return z.charge 2 0) := by
  have one : ordinaryStep t (.base (move first))=some (execInstrBr t (move first)) := by cases first <;> rfl
  rw [show 2+fuel=(fuel+1)+1 by omega,execute_ordinary_step image _ _ _ _ true f one,
    execute_ordinary_step image _ _ _ _ true g (show ordinaryStep _ _=some (postMove first true t) from rfl)]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
  cases first <;> cases z <;> simp [Execution.charge,instructionCycles,move] <;> omega

private theorem hashPC (first : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) :
    (postHash first s dst y).pc=s.pc+(if first then 4 else 8) := by
  cases first
  · change (writeBits s _ y).pc+4=s.pc+8;rw [written_pc,BitVec.add_assoc];rfl
  · exact written_pc ..

private theorem runListed (image : Image) (first advance : Bool) (fuel : Nat) (s : MachineState)
    (src dst : Nat) (r : Hash.Inputs s src dst)
    (cells : ∀ k, k<(instructions first advance).length → ∀ t : MachineState,
      t.pc=s.pc+BitVec.ofNat 64 (4*k) → fetch image t=some (.base ((instructions first advance)[k]?.getD .EBREAK))) :
    execute image ((instructions first advance).length+fuel) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute image fuel (postMove first advance (postHash first s dst y)) true
      return z.charge ((instructions first advance).length+7) 1) := by
  cases first <;> cases advance
  · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
    have mask (y : BitVec 256) : fetch image (writeBits s (wordAddress dst) y)=some (.base (.SH .x12 .x0 30)) :=
      cells 1 (by decide) _ (written_pc s _ y)
    change execute image (2+fuel) s true=_
    rw [Nat.add_comm 2 fuel]
    exact Hash.short image s src dst fuel r call mask
  · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
    have mask (y : BitVec 256) : fetch image (writeBits s (wordAddress dst) y)=some (.base (.SH .x12 .x0 30)) :=
      cells 1 (by decide) _ (written_pc s _ y)
    change execute image (4+fuel) s true=_
    rw [show 4+fuel=(2+fuel)+2 by omega,Hash.short image s src dst (2+fuel) r call mask]
    apply bind_congr;intro y
    change BitVec 256 at y
    let t := postHash false s dst y
    have pc : t.pc=s.pc+8 := hashPC false s dst y
    have fm : fetch image t=some (.base (move false)) := cells 2 (by decide) t pc
    have pc' : (execInstrBr t (move false)).pc=s.pc+12 := by
      change t.pc+4=_; rw [pc,BitVec.add_assoc];rfl
    have fa : fetch image (execInstrBr t (move false))=some (.base (.ADDI .x12 .x12 32)) :=
      cells 3 (by decide) _ pc'
    erw [moveRun image false t fuel fm fa]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
    cases z
    simp [Execution.charge,instructions] <;> omega
  · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
    change execute image (1+fuel) s true=_
    rw [Nat.add_comm 1 fuel]
    exact Hash.plain image s src dst fuel r call
  · have call : fetch image s=some (.base .ECALL) := cells 0 (by decide) s (by simp)
    change execute image (3+fuel) s true=_
    rw [show 3+fuel=(2+fuel)+1 by omega,Hash.plain image s src dst (2+fuel) r call]
    apply bind_congr;intro y
    change BitVec 256 at y
    let t := postHash true s dst y
    have pc : t.pc=s.pc+4 := hashPC true s dst y
    have fm : fetch image t=some (.base (move true)) := cells 1 (by decide) t pc
    have pc' : (execInstrBr t (move true)).pc=s.pc+8 := by
      change t.pc+4=_; rw [pc,BitVec.add_assoc];rfl
    have fa : fetch image (execInstrBr t (move true))=some (.base (.ADDI .x12 .x12 32)) :=
      cells 2 (by decide) _ pc'
    erw [moveRun image true t fuel fm fa]
    simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
    cases z
    simp [Execution.charge,instructions] <;> omega

theorem executeRow (c : Fin OpeningCode.K) (row : Fin 5) (j fuel : Nat) (s : MachineState) (h : j<width row)
    (pc : s.pc=wordPC (ip c row j)) (src dst : Nat) (r : Hash.Inputs s src dst) :
    let first := decide (row.val=0)
    let advance := decide (j+1<width row)
    let steps := (instructions first advance).length
    execute im (steps+fuel) s true = (do
      let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
      let z ← execute im fuel (postMove first advance (postHash first s dst y)) true
      return z.charge (steps+7) 1) := by
  apply runListed im _ _ _ _ _ _ r
  intro k inside t atPC
  apply site c row j k h t _ inside
  rw [atPC,pc,wordPC,wordPC,←BitVec.ofNat_add];congr 1 <;> omega

end CommitGolfCandidate.W64.ReplayRow
