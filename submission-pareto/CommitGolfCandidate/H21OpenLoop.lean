import CommitGolfCandidate.H21CheckLoop
import CommitGolfCandidate.GroupOpenImage

/-! # H21 opener postpass: the squeeze loop (words 12353..12384)

Copy `j` (unrolled by four, `q = j % 4`) moves tail bytes `n + 2j`, `n + 2j + 1` into hole `j` and advances `x29`
by 2, `x31` by 1 and `x30` to hole `j+1`. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)
open TwoPermutationPrototype.GroupedOpening (openingImage)

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def holeIdx (a : Nat) : Nat := (holeOf a).getD 0

/-- Proof bytes after `j` copies: holes `< j` hold their tail bytes. -/
def omem (base : Nat → Byte) (n j q : Nat) : Byte :=
  if proofBase ≤ q ∧ q < proofBase+n ∧ holeHit j (q-proofBase) = true then base (proofBase+n+holeIdx (q-proofBase))
  else base q

structure OLoop (s0 : MachineState) (n m j : Nat) (t : MachineState) : Prop where
  pcAt : t.pc = if j = m then pc 12385 else pc (12353+8*(j%4))
  x29 : t.getReg .x29 = addr (proofBase+n+2*j)
  x30 : t.getReg .x30 = addr (proofBase+holeBase j)
  x31 : t.getReg .x31 = addr j
  others : ∀ r, r ≠ .x6 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s0.getReg r
  bytes : ∀ q, q < 2^64 → byte t q = omem (byte s0) n j q

def obrOf (q : Nat) : BitVec 13 := if q = 0 then 100 else if q = 1 then 68 else 36

theorem ow0 (q : Fin 4) : (openingImage.code[12353+8*q.val]?).bind decodeInstruction=some (.base (.LBU .x6 .x29 0)) := by
  fin_cases q <;> rfl
theorem ow1 (q : Fin 4) : (openingImage.code[12353+8*q.val+1]?).bind decodeInstruction=some (.base (.SB .x30 .x6 0)) := by
  fin_cases q <;> rfl
theorem ow2 (q : Fin 4) : (openingImage.code[12353+8*q.val+2]?).bind decodeInstruction=some (.base (.LBU .x6 .x29 1)) := by
  fin_cases q <;> rfl
theorem ow3 (q : Fin 4) : (openingImage.code[12353+8*q.val+3]?).bind decodeInstruction=some (.base (.SB .x30 .x6 1)) := by
  fin_cases q <;> rfl
theorem ow4 (q : Fin 4) : (openingImage.code[12353+8*q.val+4]?).bind decodeInstruction=some (.base (.ADDI .x29 .x29 2)) := by
  fin_cases q <;> rfl
theorem ow5 (q : Fin 4) : (openingImage.code[12353+8*q.val+5]?).bind decodeInstruction=some (.base (.ADDI .x31 .x31 1)) := by
  fin_cases q <;> rfl
theorem ow6 (q : Fin 4) :
    (openingImage.code[12353+8*q.val+6]?).bind decodeInstruction=some (.base (.ADDI .x30 .x30 (incOf q.val))) := by
  fin_cases q <;> rfl
theorem ow7 (q : Fin 4) (lt : q.val < 3) :
    (openingImage.code[12353+8*q.val+7]?).bind decodeInstruction=some (.base (.BEQ .x31 .x7 (obrOf q.val))) := by
  fin_cases q <;> first | rfl | (simp at lt)
theorem ow7' : (openingImage.code[12384]?).bind decodeInstruction=some (.base (.BNE .x31 .x7 0x1f84)) := rfl

theorem obr_delta (q : Fin 4) (lt : q.val < 3) : pc (12353+8*q.val+7) + signExtend13 (obrOf q.val) = pc 12385 := by
  fin_cases q <;> first | decide | (simp at lt)
theorem obr_delta' : pc 12384 + signExtend13 0x1f84 = pc 12353 := by decide

/-- The bytes after one more copy. -/
theorem omem_step (base : Nat → Byte) (n j q : Nat) (room : holeBase j+2 ≤ n) :
    omem base n (j+1) q =
      if q = proofBase+holeBase j then base (proofBase+n+2*j)
      else if q = proofBase+holeBase j+1 then base (proofBase+n+2*j+1)
      else omem base n j q := by
  unfold omem
  by_cases h0 : q = proofBase+holeBase j ∨ q = proofBase+holeBase j+1
  · have b : q-proofBase-holeBase j < 2 := by omega
    have ho := hole_of_base j (q-proofBase-holeBase j) b
    rw [show holeBase j + (q-proofBase-holeBase j) = q-proofBase by omega] at ho
    have hit : holeHit (j+1) (q-proofBase) = true := by
      rw [hole_hit_iff]; exact ⟨_, ho, by omega⟩
    have idx : holeIdx (q-proofBase) = 2*j+(q-proofBase-holeBase j) := by unfold holeIdx; rw [ho, Option.getD_some]
    rw [if_pos ⟨by omega, by omega, hit⟩, idx]
    rcases h0 with h|h
    · rw [if_pos h, show proofBase+n+(2*j+(q-proofBase-holeBase j)) = proofBase+n+2*j by omega]
    · rw [if_neg (by omega), if_pos h, show proofBase+n+(2*j+(q-proofBase-holeBase j)) = proofBase+n+2*j+1 by omega]
  · rw [if_neg (fun h => h0 (Or.inl h)), if_neg (fun h => h0 (Or.inr h))]
    have same : holeHit (j+1) (q-proofBase) = holeHit j (q-proofBase) := by
      by_cases hh : holeHit j (q-proofBase) = true
      · rw [hh]; rw [hole_hit_iff] at hh ⊢; obtain ⟨t, ht, lt⟩ := hh; exact ⟨t, ht, by omega⟩
      · rw [Bool.not_eq_true] at hh; rw [hh]
        by_contra c
        rw [Bool.not_eq_false, hole_hit_iff] at c
        obtain ⟨t, ht, lt⟩ := c
        have shape := hole_of_some ht
        have nt : ¬ t < 2*j := by
          intro l
          have hit := (hole_hit_iff j (q-proofBase)).mpr ⟨t, ht, l⟩
          rw [hh] at hit; exact Bool.false_ne_true hit
        have : t/2 = j := by omega
        rw [this] at shape
        apply h0
        by_cases tq : proofBase ≤ q
        · omega
        · exfalso
          have : q-proofBase = 0 := by omega
          rw [this] at shape
          unfold holeBase at shape; omega
    rw [same]

theorem omem_outside (base : Nat → Byte) (n j q : Nat) (h : ¬ (proofBase ≤ q ∧ q < proofBase+n)) :
    omem base n j q = base q := by
  unfold omem; rw [if_neg (fun x => h ⟨x.1, x.2.1⟩)]

theorem omem_zero (base : Nat → Byte) (n q : Nat) : omem base n 0 q = base q := by
  unfold omem
  have h1 : ¬ (proofBase ≤ q ∧ q < proofBase+n ∧ holeHit 0 (q-proofBase) = true) := by
    rintro ⟨-, -, h⟩; rw [hole_hit_iff] at h; obtain ⟨t, -, lt⟩ := h; omega
  rw [if_neg h1]

theorem oloop_step (s0 : MachineState) (n m j : Nat) (t : MachineState) (here : OLoop s0 n m j t)
    (lt : j < m) (count : s0.getReg .x7 = addr m) (small : m ≤ 128)
    (room' : 0 < m → holeBase m ≤ n) (fit : proofBase+n+2*m+2 ≤ MEMORY_BYTES) :
    ∃ u, (∀ b, RunsB openingImage b t u 8 8) ∧ OLoop s0 n m (j+1) u := by
  have room := room' (by omega)
  let q : Fin 4 := ⟨j%4, Nat.mod_lt _ (by decide)⟩
  let w := 12353+8*q.val
  have roomJ : holeBase j+2 ≤ n := by
    have : holeBase j + 528 ≤ holeBase m := by unfold holeBase; omega
    omega
  have hw : t.pc = pc w := by rw [here.pcAt, if_neg (by omega)]
  have memFit : proofBase+n+2*m+2 < 2^64 := by unfold MEMORY_BYTES at fit; omega
  -- lbu x6, 0(x29)
  obtain ⟨a, ra, pa, ma, rA⟩ := atom_lbu openingImage t w .x6 .x29 0 (proofBase+n+2*j) (by omega) hw (ow0 q)
    (by rw [here.x29, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- sb x6, 0(x30)
  obtain ⟨b, rb, pb, mb, rB⟩ := atom_sb openingImage a (w+1) .x30 .x6 0 (proofBase+holeBase j) (by omega) pa (ow1 q)
    (by rw [rA, if_neg (by decide), here.x30, se0, Layout2.addr_add, Nat.add_zero]) (by omega)
  -- lbu x6, 1(x29)
  obtain ⟨c, rc, pc_, mc, rC⟩ := atom_lbu openingImage b (w+2) .x6 .x29 1 (proofBase+n+2*j+1) (by omega) pb (ow2 q)
    (by rw [rB, rA, if_neg (by decide), here.x29, se1, Layout2.addr_add]) (by omega)
  -- sb x6, 1(x30)
  obtain ⟨d, rd, pd, md, rD⟩ := atom_sb openingImage c (w+3) .x30 .x6 1 (proofBase+holeBase j+1) (by omega) pc_ (ow3 q)
    (by rw [rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x30, se1, Layout2.addr_add]) (by omega)
  -- addi x29, x29, 2 ; addi x31, x31, 1 ; addi x30, x30, inc
  obtain ⟨f, rf, pf, mf, rF⟩ := atom_reg openingImage d (w+4) (.ADDI .x29 .x29 2) .x29 (d.getReg .x29 + signExtend12 2)
    (by omega) pd (ow4 q) rfl rfl rfl
  obtain ⟨g, rg, pg, mg, rG⟩ := atom_reg openingImage f (w+5) (.ADDI .x31 .x31 1) .x31 (f.getReg .x31 + signExtend12 1)
    (by omega) pf (ow5 q) rfl rfl rfl
  obtain ⟨h, rh, ph, mh, rH⟩ := atom_reg openingImage g (w+6) (.ADDI .x30 .x30 (incOf q.val)) .x30
    (g.getReg .x30 + signExtend12 (incOf q.val)) (by omega) pg (ow6 q) rfl rfl rfl
  have d29 : d.getReg .x29 = addr (proofBase+n+2*j) := by
    rw [rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x29]
  have f31 : f.getReg .x31 = addr j := by
    rw [rF, if_neg (by decide), rD, rC, if_neg (by decide), rB, rA, if_neg (by decide), here.x31]
  have g30 : g.getReg .x30 = addr (proofBase+holeBase j) := by
    rw [rG, if_neg (by decide), rF, if_neg (by decide), rD, rC, if_neg (by decide), rB, rA, if_neg (by decide),
      here.x30]
  have h29 : h.getReg .x29 = addr (proofBase+n+2*(j+1)) := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_pos ⟨rfl, by decide⟩, d29, se2, Layout2.addr_add]
    all_goals (congr 1; try omega)
  have h31 : h.getReg .x31 = addr (j+1) := by
    rw [rH, if_neg (by decide), rG, if_pos ⟨rfl, by decide⟩, f31, se1, Layout2.addr_add]
  have h30 : h.getReg .x30 = addr (proofBase+holeBase (j+1)) := by
    rw [rH, if_pos ⟨rfl, by decide⟩, g30, se_inc, Layout2.addr_add, hole_step]
    congr 1
    have qv : q.val = j%4 := rfl
    split_ifs <;> omega
  have h7 : h.getReg .x7 = addr m := by
    rw [rH, if_neg (by decide), rG, if_neg (by decide), rF, if_neg (by decide), rD, rC, if_neg (by decide), rB,
      rA, if_neg (by decide), here.others _ (by decide) (by decide) (by decide) (by decide), count]
  have hOthers : ∀ r, r ≠ .x6 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → h.getReg r = s0.getReg r := by
    intro r a6 a29 a30 a31
    rw [rH, if_neg (by tauto), rG, if_neg (by tauto), rF, if_neg (by tauto), rD, rC, if_neg (by tauto), rB, rA,
      if_neg (by tauto), here.others r a6 a29 a30 a31]
  have hBytes : ∀ x, x < 2^64 → byte h x = omem (byte s0) n (j+1) x := by
    intro x hx
    have hm : h.mem = d.mem := by rw [mh, mg, mf]
    have he : byte h x = byte d x := by unfold byte MachineState.getByte MachineState.getMem; rw [hm]
    have byteA (y : Nat) : byte a y = byte t y := by unfold byte MachineState.getByte MachineState.getMem; rw [ma]
    have byteC (y : Nat) : byte c y = byte b y := by unfold byte MachineState.getByte MachineState.getMem; rw [mc]
    have v0 : (a.getReg .x6).truncate 8 = byte s0 (proofBase+n+2*j) := by
      rw [rA, if_pos ⟨rfl, by decide⟩, byte_trunc, here.bytes _ (by omega), omem_outside _ _ _ _ (by omega)]
    have v1 : (c.getReg .x6).truncate 8 = byte s0 (proofBase+n+2*j+1) := by
      rw [rC, if_pos ⟨rfl, by decide⟩, byte_trunc, mb _ (by omega), if_neg (by omega), byteA,
        here.bytes _ (by omega), omem_outside _ _ _ _ (by omega)]
    rw [he, md x hx, v1, byteC, mb x hx, v0, byteA, here.bytes x hx, omem_step _ _ _ _ roomJ]
    by_cases e1 : x = proofBase+holeBase j+1
    · rw [if_pos e1, if_neg (by omega), if_pos e1]
    · rw [if_neg e1, if_neg e1]
  -- the branch
  by_cases last : q.val = 3
  · have hw8 : h.pc = pc 12384 := by rw [ph]; show pc (12353+8*q.val+6+1) = _; rw [last]
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_bne openingImage h 12384 12353 .x31 .x7 0x1f84 (by omega) hw8 ow7' obr_delta'
    refine ⟨u, fun bb => ((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (rf bb)).thenDo
      (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : j%4 = 3 := last
      by_cases e1 : j+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h29
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a29 a30 a31; rw [rU]; exact hOthers r a6 a29 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx
  · have l3 : q.val < 3 := by have := q.isLt; omega
    obtain ⟨u, ru, pu, mu, rU⟩ := atom_beq openingImage h (w+7) 12385 .x31 .x7 (obrOf q.val) (by omega) ph (ow7 q l3)
      (obr_delta q l3)
    refine ⟨u, fun bb => ((((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (rf bb)).thenDo
      (rg bb)).thenDo (rh bb)).thenDo (ru bb)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [pu, h31, h7]
      have qv : q.val = j%4 := rfl
      by_cases e1 : j+1 = m
      · rw [e1, if_pos rfl, if_pos rfl]
      · rw [if_neg ((Layout2.addr_ne (by omega) (by omega)).mpr e1), if_neg e1]
        congr 1; omega
    · rw [rU]; exact h29
    · rw [rU]; exact h30
    · rw [rU]; exact h31
    · intro r a6 a29 a30 a31; rw [rU]; exact hOthers r a6 a29 a30 a31
    · intro x hx; rw [show byte u x = byte h x by unfold byte MachineState.getByte MachineState.getMem; rw [mu]]
      exact hBytes x hx

theorem oloop_run (s0 : MachineState) (n m : Nat) (t0 : MachineState) (start : OLoop s0 n m 0 t0)
    (count : s0.getReg .x7 = addr m) (small : m ≤ 128) (room : 0 < m → holeBase m ≤ n)
    (fit : proofBase+n+2*m+2 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB openingImage b t0 t (8*m) (8*m)) ∧ OLoop s0 n m m t := by
  have go : ∀ j, j ≤ m → ∃ t, (∀ b, RunsB openingImage b t0 t (8*j) (8*j)) ∧ OLoop s0 n m j t := by
    intro j
    induction j with
    | zero => intro _; exact ⟨t0, fun b => by simpa using runsb_zero openingImage b t0, start⟩
    | succ j ih =>
      intro le
      obtain ⟨t, rt, ht⟩ := ih (by omega)
      obtain ⟨u, ru, hu⟩ := oloop_step s0 n m j t ht (by omega) count small room fit
      exact ⟨u, fun b => by simpa [Nat.mul_succ] using (rt b).thenDo (ru b), hu⟩
  exact go m le_rfl

end CommitGolfCandidate.H21
