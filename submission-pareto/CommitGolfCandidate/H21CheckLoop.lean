import CommitGolfCandidate.H21Atoms
import CommitGolfCandidate.H21Squeeze
import CommitGolfCandidate.Layout2QuartetImage
import CommitGolfCandidate.Layout2Invariant

/-! # H21 checker prepass: the restore loop (words 1246..1281)

Copy `n` (unrolled by four, `q = n % 4`) moves hole `n`'s two bytes to the tail at `proofBase + n0 + 2n`, zeroes
the hole and advances `x6` by 2, `x31` by 1 and `x30` to hole `n+1`. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)
open CommitGolfCandidate.Layout2.Quartet (checkImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def holeHit (n a : Nat) : Bool :=
  match holeOf a with
  | some t => decide (t < 2*n)
  | none => false

/-- Proof bytes after `n` copies: holes `< n` zero, the first `2n` tail bytes copied from the holes. -/
def loopMem (base : Nat → Byte) (n0 n q : Nat) : Byte :=
  if proofBase ≤ q ∧ q < proofBase+n0 ∧ holeHit n (q-proofBase) = true then 0
  else if proofBase+n0 ≤ q ∧ q < proofBase+n0+2*n then
    base (proofBase+holeBase ((q-proofBase-n0)/2)+(q-proofBase-n0)%2)
  else base q

structure LoopAt (s7 : MachineState) (n0 m n : Nat) (t : MachineState) : Prop where
  pcAt : t.pc = if n = m then pc 1282 else pc (1246+9*(n%4))
  x6 : t.getReg .x6 = addr (proofBase+n0+2*n)
  x30 : t.getReg .x30 = addr (proofBase+holeBase n)
  x31 : t.getReg .x31 = addr n
  others : ∀ r, r ≠ .x6 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s7.getReg r
  bytes : ∀ q, q < 2^64 → byte t q = loopMem (byte s7) n0 n q

def incOf (q : Nat) : BitVec 12 := if q = 0 then 528 else 536
def brOf (q : Nat) : BitVec 13 := if q = 0 then 112 else if q = 1 then 76 else 40

theorem cw0 (q : Fin 4) : (checkImage.code[1246+9*q.val]?).bind decodeInstruction=some (.base (.LBU .x28 .x30 0)) := by
  fin_cases q <;> rfl
theorem cw1 (q : Fin 4) : (checkImage.code[1246+9*q.val+1]?).bind decodeInstruction=some (.base (.SB .x6 .x28 0)) := by
  fin_cases q <;> rfl
theorem cw2 (q : Fin 4) : (checkImage.code[1246+9*q.val+2]?).bind decodeInstruction=some (.base (.LBU .x28 .x30 1)) := by
  fin_cases q <;> rfl
theorem cw3 (q : Fin 4) : (checkImage.code[1246+9*q.val+3]?).bind decodeInstruction=some (.base (.SB .x6 .x28 1)) := by
  fin_cases q <;> rfl
theorem cw4 (q : Fin 4) : (checkImage.code[1246+9*q.val+4]?).bind decodeInstruction=some (.base (.SH .x30 .x0 0)) := by
  fin_cases q <;> rfl
theorem cw5 (q : Fin 4) : (checkImage.code[1246+9*q.val+5]?).bind decodeInstruction=some (.base (.ADDI .x6 .x6 2)) := by
  fin_cases q <;> rfl
theorem cw6 (q : Fin 4) : (checkImage.code[1246+9*q.val+6]?).bind decodeInstruction=some (.base (.ADDI .x31 .x31 1)) := by
  fin_cases q <;> rfl
theorem cw7 (q : Fin 4) :
    (checkImage.code[1246+9*q.val+7]?).bind decodeInstruction=some (.base (.ADDI .x30 .x30 (incOf q.val))) := by
  fin_cases q <;> rfl
theorem cw8 (q : Fin 4) (lt : q.val < 3) :
    (checkImage.code[1246+9*q.val+8]?).bind decodeInstruction=some (.base (.BEQ .x31 .x7 (brOf q.val))) := by
  fin_cases q <;> first | rfl | (simp at lt)
theorem cw8' : (checkImage.code[1281]?).bind decodeInstruction=some (.base (.BNE .x31 .x7 8052)) := rfl

theorem br_delta (q : Fin 4) (lt : q.val < 3) : pc (1246+9*q.val+8) + signExtend13 (brOf q.val) = pc 1282 := by
  fin_cases q <;> first | decide | (simp at lt)
theorem br_delta' : pc 1281 + signExtend13 8052 = pc 1246 := by decide

theorem se0 : (signExtend12 0 : Word) = addr 0 := by decide
theorem se1 : (signExtend12 1 : Word) = addr 1 := by decide
theorem se2 : (signExtend12 2 : Word) = addr 2 := by decide
theorem se_inc (q : Nat) : (signExtend12 (incOf q) : Word) = addr (if q = 0 then 528 else 536) := by
  unfold incOf; split <;> decide

theorem hole_step (n : Nat) : holeBase (n+1) = holeBase n + (if n%4 = 0 then 528 else 536) := by
  unfold holeBase; split <;> omega

theorem hole_even (n : Nat) : (proofBase+holeBase n) % 2 = 0 := by
  unfold holeBase proofBase; omega

theorem hole_hit_iff (n a : Nat) : holeHit n a = true ↔ ∃ t, holeOf a = some t ∧ t < 2*n := by
  unfold holeHit
  cases holeOf a <;> simp

/-- The bytes after one more copy. -/
theorem loop_mem_step (base : Nat → Byte) (n0 n q : Nat) (room : holeBase n+2 ≤ n0) :
    loopMem base n0 (n+1) q =
      if q = proofBase+holeBase n ∨ q = proofBase+holeBase n+1 then 0
      else if q = proofBase+n0+2*n+1 then base (proofBase+holeBase n+1)
      else if q = proofBase+n0+2*n then base (proofBase+holeBase n)
      else loopMem base n0 n q := by
  unfold loopMem
  by_cases h0 : q = proofBase+holeBase n ∨ q = proofBase+holeBase n+1
  · rw [if_pos h0]
    have hit : holeHit (n+1) (q-proofBase) = true := by
      rw [hole_hit_iff]
      have := hole_of_base n (q-proofBase-holeBase n) (by omega)
      rw [show holeBase n + (q-proofBase-holeBase n) = q-proofBase by omega] at this
      exact ⟨_, this, by omega⟩
    rw [if_pos ⟨by omega, by omega, hit⟩]
  · rw [if_neg h0]
    by_cases h1 : q = proofBase+n0+2*n+1
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
      congr 1
      rw [show (q-proofBase-n0)/2 = n by omega, show (q-proofBase-n0)%2 = 1 by omega]
      all_goals omega
    · rw [if_neg h1]
      by_cases h2 : q = proofBase+n0+2*n
      · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]
        congr 1
        rw [show (q-proofBase-n0)/2 = n by omega, show (q-proofBase-n0)%2 = 0 by omega]
        all_goals omega
      · rw [if_neg h2]
        have same : (proofBase ≤ q ∧ q < proofBase+n0 ∧ holeHit (n+1) (q-proofBase) = true) ↔
            (proofBase ≤ q ∧ q < proofBase+n0 ∧ holeHit n (q-proofBase) = true) := by
          constructor
          · rintro ⟨a, b, c⟩
            refine ⟨a, b, ?_⟩
            rw [hole_hit_iff] at c ⊢
            obtain ⟨t, ht, lt⟩ := c
            refine ⟨t, ht, ?_⟩
            have shape := hole_of_some ht
            by_contra big
            have : t/2 = n := by omega
            rw [this] at shape
            omega
          · rintro ⟨a, b, c⟩
            refine ⟨a, b, ?_⟩
            rw [hole_hit_iff] at c ⊢
            obtain ⟨t, ht, lt⟩ := c
            exact ⟨t, ht, by omega⟩
        by_cases hh : proofBase ≤ q ∧ q < proofBase+n0 ∧ holeHit n (q-proofBase) = true
        · rw [if_pos (same.mpr hh), if_pos hh]
        · rw [if_neg (fun x => hh (same.mp x)), if_neg hh]
          by_cases t1 : proofBase+n0 ≤ q ∧ q < proofBase+n0+2*n
          · rw [if_pos ⟨t1.1, by omega⟩, if_pos t1]
          · rw [if_neg (by omega), if_neg t1]

/-- The hole bytes read by copy `n` still hold their loaded values. -/
theorem loop_mem_hole (base : Nat → Byte) (n0 n b : Nat) (hb : b < 2) (room : holeBase n+2 ≤ n0) :
    loopMem base n0 n (proofBase+holeBase n+b) = base (proofBase+holeBase n+b) := by
  unfold loopMem
  have nohit : holeHit n (proofBase+holeBase n+b-proofBase) = false := by
    rw [show proofBase+holeBase n+b-proofBase = holeBase n+b by omega]
    unfold holeHit
    rw [hole_of_base n b hb]
    simp
  rw [nohit]
  simp only [Bool.false_eq_true, and_false, ite_false]
  rw [if_neg (by omega)]

theorem loop_mem_zero (base : Nat → Byte) (n0 q : Nat) : loopMem base n0 0 q = base q := by
  unfold loopMem
  have h1 : ¬ (proofBase ≤ q ∧ q < proofBase+n0 ∧ holeHit 0 (q-proofBase) = true) := by
    rintro ⟨-, -, h⟩; rw [hole_hit_iff] at h; obtain ⟨t, -, lt⟩ := h; omega
  have h2 : ¬ (proofBase+n0 ≤ q ∧ q < proofBase+n0+2*0) := by omega
  rw [if_neg h1, if_neg h2]

theorem byte_trunc (x : Byte) : ((x.zeroExtend 64 : Word).truncate 8) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- One copy of the restore loop. -/
theorem loop_step (s7 : MachineState) (n0 m n : Nat) (t : MachineState) (here : LoopAt s7 n0 m n t)
    (lt : n < m) (count : s7.getReg .x7 = addr m) (small : m ≤ 128)
    (room : 534*m ≤ n0+486) (fit : proofBase+n0+2*m+2 ≤ MEMORY_BYTES) :
    ∃ u, (∀ b, RunsB checkImage b t u 9 9) ∧ LoopAt s7 n0 m (n+1) u := by
  let q : Fin 4 := ⟨n%4, Nat.mod_lt _ (by decide)⟩
  let w := 1246+9*q.val
  have roomN : holeBase n+2 ≤ n0 := by unfold holeBase; omega
  have hw : t.pc = pc w := by rw [here.pcAt, if_neg (by omega)]
  have memFit : proofBase+n0+2*m+2 < 2^64 := by unfold MEMORY_BYTES at fit; omega
  -- lbu x28, 0(x30)
  obtain ⟨a, ra, pa, ma, rA⟩ := atom_lbu checkImage t w .x28 .x30 0 (proofBase+holeBase n) (by omega) hw (cw0 q)
    (by rw [here.x30, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- sb x28, 0(x6)
  obtain ⟨b, rb, pb, mb, rB⟩ := atom_sb checkImage a (w+1) .x6 .x28 0 (proofBase+n0+2*n) (by omega) pa (cw1 q)
    (by rw [rA, if_neg (by decide), here.x6, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- lbu x28, 1(x30)
  obtain ⟨c, rc, pc_, mc, rC⟩ := atom_lbu checkImage b (w+2) .x28 .x30 1 (proofBase+holeBase n+1) (by omega) pb (cw2 q)
    (by rw [rB, rA, if_neg (by decide), here.x30, se1, Layout2.addr_add]) (by omega)
  -- sb x28, 1(x6)
  obtain ⟨d, rd, pd, md, rD⟩ := atom_sb checkImage c (w+3) .x6 .x28 1 (proofBase+n0+2*n+1) (by omega) pc_ (cw3 q)
    (by rw [rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x6, se1, Layout2.addr_add]) (by omega)
  -- sh x0, 0(x30)
  obtain ⟨e, re, pe, me, rE⟩ := atom_sh0 checkImage d (w+4) .x30 0 (proofBase+holeBase n) (by omega) pd (cw4 q)
    (by rw [rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x30, se0, Layout2.addr_add, Nat.add_zero]) (hole_even n)
    (by omega)
  -- addi x6, x6, 2 ; addi x31, x31, 1 ; addi x30, x30, inc
  obtain ⟨f, rf, pf, mf, rF⟩ := atom_reg checkImage e (w+5) (.ADDI .x6 .x6 2) .x6 (e.getReg .x6 + signExtend12 2)
    (by omega) pe (cw5 q) rfl rfl rfl
  obtain ⟨g, rg, pg, mg, rG⟩ := atom_reg checkImage f (w+6) (.ADDI .x31 .x31 1) .x31 (f.getReg .x31 + signExtend12 1)
    (by omega) pf (cw6 q) rfl rfl rfl
  obtain ⟨h, rh, ph, mh, rH⟩ := atom_reg checkImage g (w+7) (.ADDI .x30 .x30 (incOf q.val)) .x30
    (g.getReg .x30 + signExtend12 (incOf q.val)) (by omega) pg (cw7 q) rfl rfl rfl
  -- register values
  have e6 : e.getReg .x6 = addr (proofBase+n0+2*n) := by
    rw [rE, rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x6]
  have f31 : f.getReg .x31 = addr n := by
    rw [rF, if_neg (by decide), rE, rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x31]
  have g30 : g.getReg .x30 = addr (proofBase+holeBase n) := by
    rw [rG, if_neg (by decide), rF, if_neg (by decide), rE, rD, rC, if_neg (by decide), rB, rA, if_neg (by decide),
      here.x30]
  have h6 : h.getReg .x6 = addr (proofBase+n0+2*(n+1)) := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_pos ⟨rfl, by decide⟩, e6, se2, Layout2.addr_add]
    all_goals (congr 1; try omega)
  have h31 : h.getReg .x31 = addr (n+1) := by
    rw [rH, if_neg (by decide), rG, if_pos ⟨rfl, by decide⟩, f31, se1, Layout2.addr_add]
  have h30 : h.getReg .x30 = addr (proofBase+holeBase (n+1)) := by
    rw [rH, if_pos ⟨rfl, by decide⟩, g30, se_inc, Layout2.addr_add, hole_step]
    congr 1
    have qv : q.val = n%4 := rfl
    split_ifs <;> omega
  have h7 : h.getReg .x7 = addr m := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_neg (by decide), rE, rD, rC, if_neg (by decide), rB,
      rA, if_neg (by decide), here.others _ (by decide) (by decide) (by decide) (by decide), count]
  have hOthers : ∀ r, r ≠ .x6 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → h.getReg r = s7.getReg r := by
    intro r a6 a28 a30 a31
    rw [rH, if_neg (by tauto), rG, if_neg (by tauto), rF, if_neg (by tauto), rE, rD, rC, if_neg (by tauto), rB, rA,
      if_neg (by tauto), here.others r a6 a28 a30 a31]
  -- bytes
  have hBytes : ∀ x, x < 2^64 → byte h x = loopMem (byte s7) n0 (n+1) x := by
    intro x hx
    have hm : h.mem = e.mem := by rw [mh, mg, mf]
    have he : byte h x = byte e x := by unfold byte MachineState.getByte MachineState.getMem; rw [hm]
    have byteA (y : Nat) : byte a y = byte t y := by unfold byte MachineState.getByte MachineState.getMem; rw [ma]
    have byteC (y : Nat) : byte c y = byte b y := by unfold byte MachineState.getByte MachineState.getMem; rw [mc]
    have v0 : (a.getReg .x28).truncate 8 = byte s7 (proofBase+holeBase n) := by
      rw [rA, if_pos ⟨rfl, by decide⟩, byte_trunc, here.bytes _ (by omega)]
      simpa using loop_mem_hole (byte s7) n0 n 0 (by decide) roomN
    have v1 : (c.getReg .x28).truncate 8 = byte s7 (proofBase+holeBase n+1) := by
      rw [rC, if_pos ⟨rfl, by decide⟩, byte_trunc, mb _ (by omega), if_neg (by omega), byteA,
        here.bytes _ (by omega)]
      exact loop_mem_hole (byte s7) n0 n 1 (by decide) roomN
    rw [he, me x hx, md x hx, v1, byteC, mb x hx, v0, byteA, here.bytes x hx, loop_mem_step _ _ _ _ roomN]
  -- the branch
  by_cases last : q.val = 3
  · have hw8 : h.pc = pc 1281 := by rw [ph]; show pc (1246+9*q.val+7+1) = _; rw [last]
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_bne checkImage h 1281 1246 .x31 .x7 8052 (by omega) hw8 cw8' br_delta'
    refine ⟨u, fun bb => (((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (re bb)).thenDo
      (rf bb)).thenDo (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : n%4 = 3 := last
      by_cases e1 : n+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h6
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a28 a30 a31; rw [rU]; exact hOthers r a6 a28 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx
  · have l3 : q.val < 3 := by have := q.isLt; omega
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_beq checkImage h (w+8) 1282 .x31 .x7 (brOf q.val) (by omega) ph (cw8 q l3)
      (br_delta q l3)
    refine ⟨u, fun bb => (((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (re bb)).thenDo
      (rf bb)).thenDo (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : q.val = n%4 := rfl
      by_cases e1 : n+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h6
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a28 a30 a31; rw [rU]; exact hOthers r a6 a28 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx

end CommitGolfCandidate.H21
