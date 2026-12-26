import CommitGolfCandidate.ReconstructedCommitSetup

namespace CommitGolfCandidate.Reconstruction.LeafCode
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitSetup CommitBlocks

/-! Lane Y tile (words 8429..53524, loop control 53525..53527, 8192 tiles of 2048 leaves).

* `headOps` (8429..8432): `srli x25,x24,8` (tag byte C = i>>16), `addi x11,x0,64`,
  `addi x13,x0,0` (compressions), `addi x10,x9,0`.
* phase A, slot `s` at `aStart s = 8433+6s` (`aOps`): `q = C(E[0:64))` to `E-16`, `r = C(E[192:256))` to `E+16`.
* `midOps` (20721..20723): `addi x11,x0,200`, `addi x13,x0,1` (permutations), `addi x10,x9,-200`.
* phase B, slot `s` at `bStart s` (`bOps s ++ bumps s`): window `W = [E-8,E+192)` gets the table salt
  (two words, `x8`), tag bytes A/B/C (`x23`,`x24`,`x25`); `P(W)` goes to heap slot `HEAP+32i` (`x19`),
  then `H[0:8) ^= q[0:8)` and `H[30:32) = 0xffff`. After slot 255 mod 256: `add x8,x8,x22; addi x24,x24,1`;
  after slot 127 mod 128: `add x19,x19,x22`.
* `tailOps` (53524): `add x9,x9,x21` (next tile's entry base, stride 2^19 bytes). -/

def headOps : List Instr := [.SRLI .x25 .x24 8, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0, .ADDI .x10 .x9 0]
def aOps : List Instr :=
  [.ADDI .x10 .x10 64, .ADDI .x12 .x10 4080, .ECALL, .ADDI .x10 .x10 192, .ADDI .x12 .x10 3920, .ECALL]
def midOps : List Instr := [.ADDI .x11 .x0 200, .ADDI .x13 .x0 1, .ADDI .x10 .x9 3896]
def tailOps : List Instr := [.ADD .x9 .x9 .x21]

def tableOffset (slot : Nat) : BitVec 12 := BitVec.ofNat 12 (2048+16*(slot%256))
def heapOffset (slot : Nat) : BitVec 12 := BitVec.ofNat 12 (2048+32*(slot%128))

def bOps (slot : Nat) : List Instr :=
  [.ADDI .x10 .x10 256, .ADDI .x12 .x19 (heapOffset slot),
   .LD .x6 .x8 (tableOffset slot), .LD .x7 .x8 (tableOffset slot+8), .SD .x10 .x6 56, .SD .x10 .x7 64,
   .SB .x10 .x23 23, .SB .x10 .x24 55, .SB .x10 .x25 71, .ADDI .x23 .x23 1, .ECALL,
   .LD .x6 .x10 4088, .LD .x7 .x12 0, .XOR .x7 .x7 .x6, .SD .x12 .x7 0, .SH .x12 .x17 30]

def bumps (slot : Nat) : List Instr :=
  (if slot%256 = 255 then [.ADD .x8 .x8 .x22, .ADDI .x24 .x24 1] else []) ++
  (if slot%128 = 127 then [.ADD .x19 .x19 .x22] else [])

def bBody (slot : Nat) : List Instr := bOps slot ++ bumps slot

def headStart : Nat := 8429
def aStart (slot : Nat) : Nat := 8433+6*slot
def midStart : Nat := 20721
def bStart (slot : Nat) : Nat := 20724+16*slot+2*(slot/256)+slot/128
def tailStart : Nat := 53524

def wordMatches (atWord : Nat) (op : Instr) : Bool :=
  if h : atWord < 150132 then
    match decodeInstruction (Artifact.commitCode.get 32 ⟨atWord,h⟩) with
    | some (.base decoded) => decide (decoded = op)
    | _ => false
  else false

def matchOps : Nat → List Instr → Bool
  | _, [] => true
  | pc, op :: rest => wordMatches pc op && matchOps (pc+1) rest

def goodA (s : Nat) := matchOps (aStart s) aOps &&
  decide (aStart s + aOps.length = (if s+1=2048 then midStart else aStart (s+1)))

def goodB (s : Nat) := matchOps (bStart s) (bBody s) &&
  decide (bStart s + (bBody s).length = (if s+1=2048 then tailStart else bStart (s+1)))

/-- The three fixed pieces of the tile and their adjacency to the two phases. -/
def goodFrame : Bool := matchOps headStart headOps && matchOps midStart midOps && matchOps tailStart tailOps &&
  decide (headStart + headOps.length = aStart 0) && decide (midStart + midOps.length = bStart 0) &&
  decide (tailStart + tailOps.length = 53525)

theorem frame_verified : goodFrame = true := by decide +kernel

theorem fetch_word (atWord : Nat) (op : Instr) (h : wordMatches atWord op = true)
    (s : MachineState) (pc : s.pc = addr atWord) : fetch im s = some (.base op) := by
  unfold wordMatches at h
  split at h <;> rename_i bound
  · cases dec : decodeInstruction (Artifact.commitCode.get 32 ⟨atWord,bound⟩) with
    | none => simp [dec] at h
    | some decoded =>
      cases decoded with
      | base inst =>
        have same : inst = op := by simpa [dec] using h
        subst inst
        exact fetch_at ⟨atWord,bound⟩ _ dec _ pc
      | word tag d a b => simp [dec] at h
      | sraiw d a b => simp [dec] at h
  · contradiction

theorem fetch_matchOps (ops : List Instr) (base j : Nat) (good : matchOps base ops = true)
    (inRange : j < ops.length) (s : MachineState) (pc : s.pc = addr (base+j)) :
    fetch im s = some (.base ops[j]) := by
  induction ops generalizing base j with
  | nil => simp at inRange
  | cons op rest ih =>
    simp only [matchOps,Bool.and_eq_true] at good
    cases j with
    | zero => exact fetch_word base op good.1 s pc
    | succ j =>
      exact ih (base+1) j good.2 (by simpa using inRange) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pc)

/-- A local chunk of static lane verifications for a per-slot check `good`. -/
def within (good : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => within good lo n && good (lo+n)

theorem joinChunks (good : Nat → Bool) (lo a b : Nat) (left : within good lo a = true)
    (right : within good (lo+a) b = true) : within good lo (a+b) = true := by
  induction b with
  | zero => exact left
  | succ b ih =>
    simp only [within,Bool.and_eq_true] at right
    rw [Nat.add_succ,within,Bool.and_eq_true]
    exact ⟨ih right.1,by simpa only [Nat.add_assoc] using right.2⟩

theorem insideChunk (good : Nat → Bool) (lo n j : Nat) (ok : within good lo n = true) (bound : j < n) :
    good (lo+j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [within,Bool.and_eq_true] at ok
    by_cases h : j = n
    · exact h ▸ ok.2
    · exact ih ok.1 (by omega)

end CommitGolfCandidate.Reconstruction.LeafCode
