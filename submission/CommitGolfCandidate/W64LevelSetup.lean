import CommitGolfCandidate.W64UpperMeaning
import CommitGolfCandidate.W64BlockEntry
import CommitGolfCandidate.W64GroupProgram

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def command : Instr → Cmd
  | .LUI d k => .lui d k | .ADDI d a k => .addi d a k | .SLLI d a k => .slli d a k
  | .SRLI d a k => .srli d a k | .ADD d a b => .add d a b
  | _ => .add .x0 .x0 .x0
def cmds (d : Nat) := (setup d).map command
theorem setup_eq : ∀ d : Fin 16, ops (cmds d.val)=setup d.val := by decide +kernel
theorem setup_len (d : Fin 16) : (cmds d.val).length=(setup d.val).length := by simp [cmds]

def exitWord (d : Nat) := head d+6*width d+(if 1<groups d then 2 else 0)
def flag (d : Nat) := decide (1<groups d)
theorem geometry : ∀ d : Fin 16,
    0<count d.val ∧ 2*count d.val≤65536 ∧ 0<width d.val ∧ width d.val≤4096 ∧
    0<groups d.val ∧ groups d.val≤32 ∧ count d.val=groups d.val*width d.val ∧
    (1<groups d.val → 1024≤width d.val) ∧ exitWord d.val≤261252 ∧
    exitWord d.val=(if d.val=0 then 261252 else start (d.val-1)) := by decide +kernel

theorem word_site (i : Nat) (op : Instr) (h : i<261375) (dec : Manifest.decodeBase (raw i)=some op)
    (s : MachineState) (pc : s.pc=wordPC i) : fetch Group.img s=some (.base op) := by
  have same := W64.fetched Group.img Artifact.commitCode rfl s i h (by omega) pc
  apply same.trans
  unfold raw Manifest.decodeBase at dec
  simp only [dite_eq_left h] at dec
  cases e : decodeInstruction (Artifact.commitCode.get 32 ⟨i,h⟩) with
  | none => simp [e] at dec
  | some v => cases v <;> simp_all

theorem setup_listed (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) : Listed Group.img (wordPC (start d.val)) (ops (cmds d.val)) := by
  rw [setup_eq]
  intro j hj s pc
  have geom:=geometry d
  have top := geom.2.2.2.2.2.2.2.2.1
  have chk:=setup_sites d hu
  simp only [testedSetup,List.all_eq_true,beq_iff_eq] at chk
  have dec := chk j (List.mem_range.mpr hj)
  rw [List.getElem?_eq_getElem hj] at dec
  apply word_site _ _ (by dsimp [exitWord,head] at top;omega) dec s
  rw [pc,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega

theorem setup_readonly (d : Fin 16) (s : MachineState) : (seq s (cmds d.val)).mem=s.mem := by
  apply noStore
  intro r j
  simp only [cmds,List.mem_map]
  rintro ⟨ins,_,eq⟩
  cases ins <;> simp [command] at eq

theorem setup_post (d : Fin 16) (s : MachineState) (r : BaseRegs s) (cur : Cursor s (2*count d.val-1)) :
    RowRegs (seq s (cmds d.val)) (flag d.val) (2*count d.val-1) (count d.val-1) := by
  let t := seq s (cmds d.val)
  have st : t=(setup d.val).foldl execInstrBr s := by
    rw [← setup_eq d];simp [t,seq,ops,List.foldl_map,Straight.step,Function.comp_def];rfl
  have hc := (geometry d).1
  have cb := (geometry d).2.1
  have ar : 4294971424+64*(2*count d.val-1) = 8*treeWord (2*(2*count d.val-1)) := by unfold treeWord;omega
  have br : 4294971424+32*(2*count d.val-1) = 8*treeWord (2*count d.val-1) := by unfold treeWord;omega
  have cr : 4294971424+64*(count d.val-1) = 8*treeWord (2*(count d.val-1)) := by unfold treeWord;omega
  have cur' : s.getReg .x10 = BitVec.ofNat 64 (4294971424+64*(2*count d.val-1)) ∧
      s.getReg .x12 = BitVec.ofNat 64 (4294971424+32*(2*count d.val-1)) := by
    rw [ar,br];exact ⟨cur.source,cur.target⟩
  have h:=setup_regs s d cur'
  rw [←st] at h
  obtain ⟨a,b,c,mem⟩:=h
  let saved : List Reg := [.x5,.x11,.x13,.x9,.x8,.x1]
  have check : ∀ d : Fin 16, ∀ r∈saved, ∀ op∈cmds d.val, dest op≠some r := by decide +kernel
  have held (q : Reg) (hq : q∈saved) : t.getReg q=s.getReg q := keep s _ q (check d q hq)
  rw [ar] at a; rw [br] at b; rw [cr] at c
  exact {
    source := a
    target := b
    selector := (held .x5 (by decide)).trans r.h0
    size := (held .x11 (by decide)).trans r.width
    primitive := (held .x13 (by decide)).trans r.kind
    heap := (held .x9 (by decide)).trans r.heap
    h0 := (held .x5 (by decide)).trans r.h0
    width := (held .x11 (by decide)).trans r.width
    kind := (held .x13 (by decide)).trans r.kind
    out := (held .x8 (by decide)).trans r.out
    mask := (held .x1 (by decide)).trans r.mask
    counter := fun hf => c (by simpa [flag] using hf)
  }

def passEndState (d : Nat) (left : Nat) (s : MachineState) :=
  if 1<groups d then s.setPC (wordPC (if left=1 then exitWord d else head d)) else s

theorem edge_listed (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (big : 1<groups d.val) :
    Listed Group.img (wordPC (head d.val+6*width d.val)) (edge d.val) := by
  intro j hj s pc
  have h := (edge_sites d hu).resolve_left (by omega)
  have index := h ⟨j,by change j<2 at hj;omega⟩
  have top:exitWord d.val≤261252 := (geometry d).2.2.2.2.2.2.2.2.1
  simp only [Fin.val_mk,List.getElem?_eq_getElem hj] at index
  apply word_site _ _ (by unfold exitWord at top;change j<2 at hj;omega) index s
  rw [pc,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega

end CommitGolfCandidate.W64.Upper
