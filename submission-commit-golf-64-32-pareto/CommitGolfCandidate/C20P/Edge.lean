import CommitGolfCandidate.C20P.Init

/-! # C20-P. One frontier edge block of the P93 check DFS (pc 7122..15301). -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Edge block for (parent, child, kind): kind 1 counts a 256-bit node (x6), kind 2 a 230-bit node (x27). -/
def edgeHead (p c : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1024+p)), .LBU .x2 .x0 (BitVec.ofNat 12 (1024+c)),
   .XOR .x1 .x1 .x2, .ADDI .x2 .x0 (BitVec.ofNat 12 c), .SH .x21 .x2 0, .ADD .x26 .x26 .x1]
def edgeMid (k : Nat) : List Instr :=
  if k = 1 then [.ADD .x6 .x6 .x1] else if k = 2 then [.ADD .x27 .x27 .x1] else []
def edgeTail : List Instr := [.SLLI .x1 .x1 1, .ADD .x21 .x21 .x1]
def edgeCode (e : Nat × Nat × Nat) : List Instr := edgeHead e.1 e.2.1 ++ (edgeMid e.2.2 ++ edgeTail)

/-- A mark byte (0 or 1). -/
def Bit (b : BitVec 8) : Prop := b = 0 ∨ b = 1
def flagOf (s : MachineState) (n : Nat) : BitVec 8 := s.getByte (bv (1024 + n))
/-- Whether the edge emits its child. -/
def emit (s : MachineState) (p c : Nat) : Nat := if flagOf s p = flagOf s c then 0 else 1


theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl
theorem mem_setPC (s : MachineState) (v : Word) : (s.setPC v).mem = s.mem := rfl
theorem mem_setHalfword_setReg (s : MachineState) (r : Reg) (v a : Word) (h : BitVec 16) :
    ((s.setReg r v).setHalfword a h).mem = (s.setHalfword a h).mem := by
  cases r <;> rfl
theorem trunc16 (c : Nat) : (bv c).truncate 16 = BitVec.ofNat 16 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, bv, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd c (by decide)

theorem zext_xor_bit {a b : BitVec 8} (ha : Bit a) (hb : Bit b) :
    a.zeroExtend 64 ^^^ b.zeroExtend 64 = bv (if a = b then 0 else 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem head_ok (s : MachineState) {p c : Nat} (hp : p < 1024) (hc : c < 1024) (f : Nat)
    (x21 : s.getReg .x21 = bv (8192 + 2 * f)) (hf : f ≤ 1000) :
    linearOK s (edgeHead p c) := by
  sym [edgeHead, se12 _ (show 1024 + p < 2048 by omega), se12 _ (show 1024 + c < 2048 by omega),
    se12 _ (show c < 2048 by omega), getReg_x0', BitVec.zero_add, x21]

theorem head_run (s : MachineState) {p c f g : Nat} (hp : p < 1024) (hc : c < 1024)
    (x21 : s.getReg .x21 = bv (8192 + 2 * f)) (x26 : s.getReg .x26 = bv f) (hf : f ≤ 1000)
    (bp : Bit (flagOf s p)) (bc : Bit (flagOf s c)) :
    let t := seq s (edgeHead p c)
    t.getReg .x1 = bv (emit s p c) ∧ t.getReg .x26 = bv (f + emit s p c) ∧
    (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x26 → t.getReg r = s.getReg r) ∧
    t.mem = (s.setHalfword (bv (8192 + 2 * f)) (BitVec.ofNat 16 c)).mem := by
  have xr := zext_xor_bit bp bc
  unfold flagOf at xr
  refine ⟨?_, ?_, ?_, ?_⟩
  · sym [edgeHead, se12 _ (show 1024 + p < 2048 by omega), se12 _ (show 1024 + c < 2048 by omega),
      se12 _ (show c < 2048 by omega), getReg_x0', BitVec.zero_add, x21, x26]
    exact xr
  · unfold emit flagOf
    sym [edgeHead, se12 _ (show 1024 + p < 2048 by omega), se12 _ (show 1024 + c < 2048 by omega),
      se12 _ (show c < 2048 by omega), getReg_x0', BitVec.zero_add, x21, x26]
    rw [xr, bv_add]
  · intro r h1 h2 h26
    have := Ne.symm h1; have := Ne.symm h2; have := Ne.symm h26
    sym [edgeHead, Ne.symm h1, Ne.symm h2, Ne.symm h26, h1, h2, h26]
  · sym [edgeHead, se12 _ (show 1024 + p < 2048 by omega), se12 _ (show 1024 + c < 2048 by omega),
      se12 _ (show c < 2048 by omega), getReg_x0', BitVec.zero_add, x21, x26]
    simp only [mem_setPC, mem_setReg, mem_setHalfword_setReg, trunc16]


theorem linear_app {s : MachineState} {l r : List Instr} (a : linearOK s l)
    (b : linearOK (seq s l) r) : linearOK s (l ++ r) := by
  induction l generalizing s with
  | nil => simpa [seq] using b
  | cons i l ih =>
    obtain ⟨n, st, pc, rest⟩ := a
    exact ⟨n, st, pc, ih rest (by simpa [seq] using b)⟩

/-- Number of listed 230-bit nodes (heights 15/16). -/
def lcnt (L : List Nat) : Nat := (L.filter (fun n => decide (256 ≤ n))).length

/-- The DFS invariant relative to the state `M` at the DFS entry. -/
structure DInv (M : MachineState) (f g : Nat) (L : List Nat) (s : MachineState) : Prop where
  x21 : s.getReg .x21 = bv (8192 + 2 * f)
  x26 : s.getReg .x26 = bv f
  x6 : s.getReg .x6 = bv g
  len : L.length = f
  ids : ∀ t, t < f → L[t]? = some (s.getHalfword (bv (8192 + 2 * t))).toNat
  frame : ∀ y, y < W64 → (y < 8192 ∨ 10240 ≤ y) → s.getByte (bv y) = M.getByte (bv y)
  keep : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x6 → r ≠ .x21 → r ≠ .x26 → r ≠ .x27 → s.getReg r = M.getReg r
  x27 : s.getReg .x27 = bv (lcnt L)

theorem emit_le (s : MachineState) (p c : Nat) : emit s p c ≤ 1 := by
  unfold emit; split <;> omega

theorem rest_run (t : MachineState) (k b f g : Nat) (hb : b ≤ 1)
    (x1 : t.getReg .x1 = bv b) (x6 : t.getReg .x6 = bv g) (x21 : t.getReg .x21 = bv (8192 + 2 * f)) :
    linearOK t (edgeMid k ++ edgeTail) ∧
    (seq t (edgeMid k ++ edgeTail)).mem = t.mem ∧
    (seq t (edgeMid k ++ edgeTail)).getReg .x21 = bv (8192 + 2 * (f + b)) ∧
    (seq t (edgeMid k ++ edgeTail)).getReg .x6 = bv (g + if k = 1 then b else 0) ∧
    (∀ r, r ≠ .x1 → r ≠ .x6 → r ≠ .x21 → r ≠ .x27 → (seq t (edgeMid k ++ edgeTail)).getReg r = t.getReg r) := by
  have sh : bv b <<< (1 : Nat) = bv (2 * b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, bv, BitVec.toNat_ofNat, two64]
    omega
  have e21 : bv (8192 + 2 * f) + bv (2 * b) = bv (8192 + 2 * (f + b)) := by
    rw [bv_add]; congr 1; omega
  by_cases k1 : k = 1
  · subst k1
    have em : edgeMid 1 = [.ADD .x6 .x6 .x1] := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · sym [em, edgeTail]
    · sym [em, edgeTail]; simp only [mem_setPC, mem_setReg]
    · sym [em, edgeTail, x1, x21, sh, e21]
    · sym [em, edgeTail, x1, x6]
    · intro r h1 h6 h21 h27
      have := Ne.symm h1; have := Ne.symm h6; have := Ne.symm h21
      sym [em, edgeTail]
  · by_cases k2 : k = 2
    · subst k2
      have em : edgeMid 2 = [.ADD .x27 .x27 .x1] := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · sym [em, edgeTail]
      · sym [em, edgeTail]; simp only [mem_setPC, mem_setReg]
      · sym [em, edgeTail, x1, x21, sh, e21]
      · sym [em, edgeTail, x6]; simp
      · intro r h1 h6 h21 h27
        have := Ne.symm h1; have := Ne.symm h27; have := Ne.symm h21
        sym [em, edgeTail]
    · have em : edgeMid k = [] := by simp [edgeMid, k1, k2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · sym [em, edgeTail]
      · sym [em, edgeTail]; simp only [mem_setPC, mem_setReg]
      · sym [em, edgeTail, x1, x21, sh, e21]
      · sym [em, edgeTail, k1, x6]; simp
      · intro r h1 h6 h21 h27
        have := Ne.symm h1; have := Ne.symm h21
        sym [em, edgeTail]

theorem rest_x27 (t : MachineState) (k b l : Nat) (x1 : t.getReg .x1 = bv b) (x27 : t.getReg .x27 = bv l) :
    (seq t (edgeMid k ++ edgeTail)).getReg .x27 = bv (l + if k = 2 then b else 0) := by
  by_cases k1 : k = 1
  · subst k1
    have em : edgeMid 1 = [.ADD .x6 .x6 .x1] := rfl
    sym [em, edgeTail, x27]; simp
  · by_cases k2 : k = 2
    · subst k2
      have em : edgeMid 2 = [.ADD .x27 .x27 .x1] := rfl
      sym [em, edgeTail, x1, x27]
    · have em : edgeMid k = [] := by simp [edgeMid, k1, k2]
      sym [em, edgeTail, x27]; simp [k2]

end C20P
