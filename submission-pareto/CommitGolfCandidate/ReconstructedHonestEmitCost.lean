import CommitGolfCandidate.ReconstructedHonestScanCost
import CommitGolfCandidate.ReconstructedHonestFrame

/-!
# Exact bit cursor during the first cap level

At the cap entry the bit cursor `x7` is exactly `128 · 3633 = 465,024`.
The first level processed (depth 9) emits its siblings at 224-bit stride
from there, so before sibling `j` the cursor is `465,024 + 224·j`: word
aligned for even `j` and at bit offset 32 for odd `j`.  An aligned sibling
takes the short store path (34 cycles with its guard), an unaligned one the
long path without the extra spill word (56), instead of the flat 60 the
level budget assumes.

This file provides the three facts needed: the cursor and `x28 = 65` at the
first level entry, their preservation over the scan and guard segments, and the
emission step's exact cost together with the next cursor value.
-/

namespace CommitGolfCandidate.Reconstruction.HonestEmitCost
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp HonestFlow HonestRegisters HonestCuts
open HonestScanCost (checkR soundR)
open HonestCapStages (stops file holds checked transfer_single)
open HonestCapPrices (Budget)
open CommitBlocks (addr)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode

abbrev W := BitVec.ofNat 64

def cursor9 (j : Nat) : Nat := 465024+224*j

def emitBudget (j : Nat) : Nat := if j%2=0 then 33 else 55

def emitPost (j : Nat) (pc : Word) (m : Known) (_ : Nat) : Bool :=
  pc == addr 1511 && m .x7 == some (W (cursor9 (j+1))) && m .x28 == some (W 65)

def emitKeep (_ : Word) (r : Reg) : Bool :=
  r == .x0 || r == .x7 || r == .x23 || r == .x26 || r == .x12 || r == .x28

def emitInput (j : Nat) : HonestCapStages.Facts := [(.x7,W (cursor9 j)),(.x23,W 32),(.x28,W 65)]

def emitChecked (j : Nat) : Bool :=
  checkR Artifact.openingCode stops (emitPost j) emitKeep 64 (addr 1512) (file (emitInput j)) (emitBudget j)

theorem emit_table : ∀ j : Fin 256, emitChecked j.val = true := by decide +kernel

private theorem agrees_input (s : MachineState) (j : Nat) (a : s.getReg .x7 = W (cursor9 j))
    (b : s.getReg .x23 = W 32) (c : s.getReg .x28 = W 65) : Agrees s (file (emitInput j)) := by
  intro r v eq
  by_cases h7 : Reg.x7 = r
  · subst r; simp only [file,emitInput,ite_true,Option.some.injEq] at eq; exact eq ▸ a
  · by_cases h23 : Reg.x23 = r
    · subst r; simp only [file,emitInput,h7,ite_true,ite_false,Option.some.injEq] at eq; exact eq ▸ b
    · by_cases h28 : Reg.x28 = r
      · subst r; simp only [file,emitInput,h7,h23,ite_true,ite_false,Option.some.injEq] at eq; exact eq ▸ c
      · simp [file,emitInput,h7,h23,h28] at eq

/-- One depth-9 emission step from word 1512 to the guard at 1511. -/
theorem emit_cost (j : Fin 256) (s : MachineState) (coins : Bool) (pc : s.pc=addr 1512)
    (x7 : s.getReg .x7 = W (cursor9 j.val)) (x23 : s.getReg .x23 = W 32) (x28 : s.getReg .x28 = W 65)
    (T : Nat) (next : ∀ t, Reaches (Artifact.submission.image .opening) coins stops s t →
      t.pc=addr 1511 → t.getReg .x7 = W (cursor9 (j.val+1)) → t.getReg .x28 = W 65 → Budget t coins T) :
    Budget s coins (emitBudget j.val+T) := by
  intro fuel r run
  exact soundR Artifact.openingCode (Artifact.submission.image .opening) (Eq.refl (ArtifactEncoding.decode 32 _))
    (by decide) stops (emitPost j.val) emitKeep coins T 64 (addr 1512) _ _ (emit_table j) s pc
    (agrees_input s j.val x7 x23 x28) (by
      intro t path m' rem accept agree f r run
      simp only [emitPost,Bool.and_eq_true,beq_iff_eq] at accept
      obtain ⟨⟨at1511,k7⟩,k28⟩ := accept
      have := next t path at1511 (agree _ _ k7) (agree _ _ k28) f r run
      omega) fuel r run

/-- The entry segment sets `x28 = 65` and leaves the cursor in place. -/
theorem enter_cursor (s t : MachineState) (coins : Bool) (pc0 : s.pc=addr 1429)
    (x7 : s.getReg .x7 = W (cursor9 0))
    (path : Reaches (Artifact.submission.image .opening) coins stops s t) :
    t.getReg .x7 = W (cursor9 0) ∧ t.getReg .x28 = W 65 := by
  have c : checked 1429 [(.x0,0),(.x7,W (cursor9 0))] [.x0,.x7,.x28]
      [(1451,[(.x7,W (cursor9 0)),(.x28,W 65)])] 19=true := by decide +kernel
  have out := transfer_single _ _ _ _ _ _ c s t coins pc0 (by
    intro r v h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact x7) path
  exact ⟨out.2 _ _ List.mem_cons_self,out.2 _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

def framed : List (Nat × Nat) := [(1451,14),(1469,1),(1470,17),(1483,26),(1511,1)]

/-- The level, scan, guard and collection segments never write `x7` or `x28`. -/
theorem keeps (idx fee : Nat) (mem : (idx,fee) ∈ framed) (s t : MachineState) (coins : Bool)
    (pc : s.pc = addr idx) (path : Reaches (Artifact.submission.image .opening) coins stops s t) :
    t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x28 = s.getReg .x28 := by
  have checked : ∀ pair ∈ framed, HonestFrame.check Artifact.openingCode stops [.x7,.x28] (pair.2+1) (addr pair.1) = true := by
    intro pair member
    simp only [framed,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h := HonestFrame.sound Artifact.openingCode _ (Eq.refl (ArtifactEncoding.decode 32 _)) (by decide) stops _ _ _
    (checked _ mem) coins s t pc path
  exact ⟨h _ List.mem_cons_self,h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

def skipPost (pc : Word) (_ : Known) (_ : Nat) : Bool := pc == addr 1449

def skipKeep (_ : Word) (r : Reg) : Bool := r == .x0 || r == .x20

theorem skip_table : checkR Artifact.openingCode stops skipPost skipKeep 8 (addr 1483)
    (file [(.x0,W 0),(.x20,W 0)]) 1 = true := by decide +kernel

/-- A level with no single-occupied pair leaves its collection test in one cycle. -/
theorem skip_cost (s : MachineState) (coins : Bool) (pc : s.pc=addr 1483) (x20 : s.getReg .x20 = W 0)
    (T : Nat) (next : ∀ t, Reaches (Artifact.submission.image .opening) coins stops s t →
      t.pc=addr 1449 → Budget t coins T) :
    Budget s coins (1+T) := by
  intro fuel r run
  exact soundR Artifact.openingCode (Artifact.submission.image .opening) (Eq.refl (ArtifactEncoding.decode 32 _))
    (by decide) stops skipPost skipKeep coins T 8 (addr 1483) _ _ skip_table s pc
    (by
      intro r v eq
      by_cases h0 : Reg.x0 = r
      · subst r; simp only [file,ite_true,Option.some.injEq] at eq; subst eq; rfl
      by_cases h : Reg.x20 = r
      · subst r; simp only [file,h0,ite_true,ite_false,Option.some.injEq] at eq; exact eq ▸ x20
      · simp [file,h,h0] at eq) (by
      intro t path m' rem accept agree f r run
      simp only [skipPost,beq_iff_eq] at accept
      have := next t path accept f r run
      omega) fuel r run

end CommitGolfCandidate.Reconstruction.HonestEmitCost
