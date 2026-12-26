import CommitGolfCandidate.ReconstructedCommitWrite
import CommitGolfCandidate.ReconstructedCommitTileEntry
import CommitGolfCandidate.ReconstructedSaltTable

namespace CommitGolfCandidate.Reconstruction.CommitKey
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype (window writeWindow writeWord)
open CommitSetup CommitBlocks

local instance discrete {α : Type} : MeasurableSpace α := ⊤

/-! The single RANDOM request of the lane Y commitment: 2^28 bytes at `8*SaltTable.base`. -/

def key (r : BitVec (128*LENGTH)) : SaltTable.Key := SaltTable.ofDraw r

/-- The 2^25 table words written by the request. -/
def tableWords (r : BitVec (128*LENGTH)) : TwoPermutationPrototype.Words (2^25) :=
  fun v => r.extractLsb' (64*v.val) 64

def afterDraw (s : MachineState) (r : BitVec (128*LENGTH)) := writeBits (seedState s 7) 5637148400 r
def tileStart (s : MachineState) (r : BitVec (128*LENGTH)) := CommitTile.before (afterDraw s r) 10

private theorem memory_view (s t : MachineState) (same : s.mem = t.mem) (w : Nat) :
    memoryView s w = memoryView t w := congrFun same _

private theorem slot_low (r : BitVec (128*LENGTH)) (i : Nat) :
    r.extractLsb' (64*(2*i)) 64 = (r.extractLsb' (128*i) 128).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, Nat.zero_add, show k < 128 by omega, decide_true, Bool.true_and,
    show 128*i+k = 64*(2*i)+k by omega]

private theorem slot_high (r : BitVec (128*LENGTH)) (i : Nat) :
    r.extractLsb' (64*(2*i+1)) 64 = (r.extractLsb' (128*i) 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, show 64+k < 128 by omega, decide_true, Bool.true_and,
    show 128*i+(64+k) = 64*(2*i+1)+k by omega]

attribute [local irreducible] execute writeBits

/-- Model: 9f1819fe `draw` (this file) = `actual_seed_prefix`; the bit width `8*268435456` of the
RANDOM sample is `128*LENGTH` by `decide`/`rfl`. -/
theorem draw (s : MachineState) (pc : s.pc = 4096) (fuel : Nat) :
    execute im (8+fuel) s true =
      (do let r ← liftM ($ᵗ BitVec (128*LENGTH) : ProbComp _)
          let e ← execute im fuel (afterDraw s r) true
          return e.charge 33554440 0) := by
  refine (actual_seed_prefix s pc fuel).trans ?_
  have h := seed_length s
  unfold afterDraw
  generalize seedState s 7 = t at h ⊢
  generalize t.getReg .x11 = v at h ⊢
  subst h
  rfl

theorem key_distribution {α : Type} (next : SaltTable.Key → ProbComp α) :
    𝒟[($ᵗ BitVec (128*LENGTH)) >>= fun r => next (key r)] = 𝒟[($ᵗ SaltTable.Key) >>= next] :=
  SaltTable.draw_uniform next

theorem base (s : MachineState) (r : BitVec (128*LENGTH)) :
    (afterDraw s r).getReg .x8 = 5637150448 :=
  (writeBits_register ..).trans (generator_register s)

/-- Model: 9f1819fe `setup` (this file) with `CommitTile.setup` (10 instructions, words 8419..8428). -/
theorem setup (o : Oracle) (s : MachineState) (pc : s.pc = 4096) (r : BitVec (128*LENGTH)) :
    CommitExact.Segment o im 10 (afterDraw s r) (tileStart s r) := by
  have loc : (afterDraw s r).pc = addr 8419 := by
    unfold afterDraw writeBits
    change (seedState s 7).pc + 4 = _
    rw [seed_syscall_pc s pc]; rfl
  exact CommitTile.setup o _ loc

/-- After the draw and the register setup, memory is the initial memory with the table written.
Model: 9f1819fe `start_memory` with `CommitWrite.words` (n = 2^25, dst = SaltTable.base). -/
theorem start_memory (s : MachineState) (r : BitVec (128*LENGTH)) (w : Nat) (room : w < 2^33) :
    memoryView (tileStart s r) w = writeWindow (memoryView s) SaltTable.base (tableWords r) w := by
  rw [tileStart,memory_view _ _ (CommitTile.memory (afterDraw s r))]
  have val := CommitWrite.words (seedState s 7) (2^25) SaltTable.base w r (by decide) room
  have original : memoryView (seedState s 7) = memoryView s :=
    funext (memory_view _ _ (seed_register_setup_memory s))
  rw [original] at val
  exact val

/-- The written words are the table slots: word `base+2i` is `word0`, `base+2i+1` is `word1`. -/
theorem table_region (s : MachineState) (r : BitVec (128*LENGTH)) :
    SaltTable.Region (writeWindow (memoryView s) SaltTable.base (tableWords r)) (key r) := by
  intro i
  have hi : i.val < 2^24 := i.isLt
  have lo : SaltTable.base ≤ SaltTable.base+2*i.val ∧ SaltTable.base+2*i.val < SaltTable.base+2^25 := by
    omega
  have hi' : SaltTable.base ≤ SaltTable.base+2*i.val+1 ∧ SaltTable.base+2*i.val+1 < SaltTable.base+2^25 := by
    omega
  constructor
  · simp only [writeWindow, dif_pos lo]
    show r.extractLsb' (64*(SaltTable.base+2*i.val-SaltTable.base)) 64 = _
    rw [Nat.add_sub_cancel_left, slot_low]; rfl
  · simp only [writeWindow, dif_pos hi']
    show r.extractLsb' (64*(SaltTable.base+2*i.val+1-SaltTable.base)) 64 = _
    rw [show SaltTable.base+2*i.val+1-SaltTable.base = 2*i.val+1 by omega, slot_high]; rfl

end CommitGolfCandidate.Reconstruction.CommitKey
