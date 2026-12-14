import CommitGolfCandidate.H21CheckPrepass

/-! # H21 checker prepass: from word 0 to the one-byte guard at 1156 (or the reject path at 364)

The state reaching 1156 has exactly the registers and bytes of the initial state of `unsq i`. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase)
open CommitGolfCandidate.Layout2.Quartet (checkImage)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem ck0 : (checkImage.code[0]?).bind decodeInstruction = some (.base (.JAL .x0 4884)) := rfl
theorem ck1221 : (checkImage.code[1221]?).bind decodeInstruction = some (.base (.BEQ .x16 .x0 0x110)) := rfl
theorem ck1222 : (checkImage.code[1222]?).bind decodeInstruction = some (.base (.BEQ .x17 .x0 0x110)) := rfl
theorem ck1223 : (checkImage.code[1223]?).bind decodeInstruction = some (.base (.ADD .x6 .x15 .x17)) := rfl
theorem ck1224 : (checkImage.code[1224]?).bind decodeInstruction = some (.base (.LBU .x7 .x6 0xfff)) := rfl
theorem ck1225 : (checkImage.code[1225]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 0x080)) := rfl
theorem ck1226 : (checkImage.code[1226]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 0x100)) := rfl
theorem ck1227 : (checkImage.code[1227]?).bind decodeInstruction = some (.base (.BLTU .x16 .x7 0x0fc)) := rfl
theorem ck1228 : (checkImage.code[1228]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 0x216)) := rfl
theorem ck1229 : (checkImage.code[1229]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x7)) := rfl
theorem ck1230 : (checkImage.code[1230]?).bind decodeInstruction = some (.base (.ADDI .x29 .x17 0x1e5)) := rfl
theorem ck1231 : (checkImage.code[1231]?).bind decodeInstruction = some (.base (.BLTU .x29 .x28 0x0ec)) := rfl
theorem ck1232 : (checkImage.code[1232]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 1)) := rfl
theorem ck1233 : (checkImage.code[1233]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x17)) := rfl
theorem ck1234 : (checkImage.code[1234]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 0xfff)) := rfl
theorem ck1235 : (checkImage.code[1235]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 0x216)) := rfl
theorem ck1236 : (checkImage.code[1236]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 0x18)) := rfl
theorem ck1237 : (checkImage.code[1237]?).bind decodeInstruction = some (.base (.LUI .x30 2)) := rfl
theorem ck1238 : (checkImage.code[1238]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 0xe00)) := rfl
theorem ck1239 : (checkImage.code[1239]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x30)) := rfl
theorem ck1240 : (checkImage.code[1240]?).bind decodeInstruction = some (.base (.BLTU .x28 .x29 0x0c8)) := rfl
theorem ck1241 : (checkImage.code[1241]?).bind decodeInstruction = some (.base (.SB .x6 .x0 0xfff)) := rfl
theorem ck1242 : (checkImage.code[1242]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 0xfff)) := rfl
theorem ck1243 : (checkImage.code[1243]?).bind decodeInstruction = some (.base (.ADDI .x30 .x15 0x02e)) := rfl
theorem ck1244 : (checkImage.code[1244]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 0)) := rfl
theorem ck1245 : (checkImage.code[1245]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 0x094)) := rfl
theorem ck1282 : (checkImage.code[1282]?).bind decodeInstruction = some (.base (.ADDI .x17 .x29 0)) := rfl
theorem ck1283 : (checkImage.code[1283]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 0)) := rfl
theorem ck1284 : (checkImage.code[1284]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 0)) := rfl
theorem ck1285 : (checkImage.code[1285]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 0)) := rfl
theorem ck1286 : (checkImage.code[1286]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 0)) := rfl
theorem ck1287 : (checkImage.code[1287]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 0)) := rfl
theorem ck1288 : (checkImage.code[1288]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 0)) := rfl
theorem ck1289 : (checkImage.code[1289]?).bind decodeInstruction = some (.base (.JAL .x0 0x1ffdec)) := rfl
theorem ck1290 : (checkImage.code[1290]?).bind decodeInstruction = some (.base (.JAL .x0 0x1ff188)) := rfl

theorem d0 : pc 0 + signExtend21 4884 = pc 1221 := by decide +kernel
theorem d1221 : pc 1221 + signExtend13 0x110 = pc 1289 := by decide +kernel
theorem d1222 : pc 1222 + signExtend13 0x110 = pc 1290 := by decide +kernel
theorem d1226 : pc 1226 + signExtend13 0x100 = pc 1290 := by decide +kernel
theorem d1227 : pc 1227 + signExtend13 0x0fc = pc 1290 := by decide +kernel
theorem d1231 : pc 1231 + signExtend13 0x0ec = pc 1290 := by decide +kernel
theorem d1240 : pc 1240 + signExtend13 0x0c8 = pc 1290 := by decide +kernel
theorem d1245 : pc 1245 + signExtend13 0x094 = pc 1282 := by decide +kernel
theorem d1289 : pc 1289 + signExtend21 0x1ffdec = pc 1156 := by decide +kernel
theorem d1290 : pc 1290 + signExtend21 0x1ff188 = pc 364 := by decide +kernel

/-! ### Word arithmetic -/

theorem ze_byte (b : Byte) : (b.zeroExtend 64 : Word) = addr b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [addr, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  all_goals (repeat rw [Nat.mod_eq_of_lt (by omega)])

theorem addr_mul (a b : Nat) : addr a * addr b = addr (a*b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

theorem addr_shl (a : Nat) (k : Nat) : addr a <<< k = addr (a*2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem shl_one (a : Nat) : addr a <<< (1 : BitVec 6).toNat = addr (a*2) := by rw [addr_shl]; rfl

theorem addr_zero : (addr 0 : Word) = 0 := rfl

theorem addr_eq_zero (a : Nat) (h : a < 2^64) : addr a = 0 ↔ a = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    simpa using this
  · rintro rfl; rfl

theorem x0z (t : MachineState) : t.getReg .x0 = 0 := rfl
theorem se_128 : (0 + signExtend12 0x080 : Word) = addr 128 := by decide
theorem se_534 : (0 + signExtend12 0x216 : Word) = addr 534 := by decide
theorem se_485 : (signExtend12 0x1e5 : Word) = addr 485 := by decide
theorem se_46 : (signExtend12 0x02e : Word) = addr 46 := by decide
theorem se_00 : (0 + signExtend12 0 : Word) = addr 0 := by decide
theorem se_z : (0 + signExtend12 0 : Word) = 0 := by decide
theorem tr0 : ((0 : Word).truncate 8 : Byte) = 0 := by decide

theorem cap_const : ((0 + signExtend12 0x216) <<< (0x18 : BitVec 6).toNat +
    (((0x00002#20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64 + signExtend12 0xe00) : Word) = addr CAP := by
  decide +kernel

/-! ### Register frames -/

def scratch : List Reg := [.x6, .x7, .x28, .x29, .x30, .x31]

def Frame (s t : MachineState) : Prop := ∀ r, r ∉ scratch → t.getReg r = s.getReg r

theorem Frame.rfl' (s : MachineState) : Frame s s := fun _ _ => rfl
theorem Frame.trans' {s t u : MachineState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  fun r h => (b r h).trans (a r h)
theorem frame_set {s t : MachineState} (rd : Reg) (v : Word) (hrd : rd ∈ scratch)
    (h : ∀ r, t.getReg r = if r = rd ∧ rd ≠ .x0 then v else s.getReg r) : Frame s t := by
  intro r hr
  rw [h, if_neg]
  rintro ⟨rfl, -⟩
  exact hr hrd
theorem frame_same {s t : MachineState} (h : ∀ r, t.getReg r = s.getReg r) : Frame s t := fun r _ => h r

theorem byte_of_mem {s t : MachineState} (h : t.mem = s.mem) (q : Nat) : byte t q = byte s q := by
  unfold byte MachineState.getByte MachineState.getMem; rw [h]

/-! ### The prepass -/

theorem reject_jump (t : MachineState) (pt : t.pc = pc 1290) :
    ∃ g, (∀ b, RunsB checkImage b t g 1 1) ∧ g.pc = pc 364 := by
  obtain ⟨g, rg, pg, -, -⟩ := atom_jump checkImage t 1290 364 _ (by decide) pt ck1290 d1290
  exact ⟨g, rg, pg⟩

def Outcome (i : CheckInput) (g : MachineState) : Prop :=
  if i.positions.card ≠ 0 ∧ ¬ accepts i.positions.card i.proof then g.pc = pc 364
  else g.pc = pc 1156 ∧ (∀ r, g.getReg r = (Layout2.candidate.initialState .check (unsq i)).getReg r) ∧
    ∀ q, q < 2^64 → byte g q = byte (Layout2.candidate.initialState .check (unsq i)) q

theorem outcome_reject (i : CheckInput) (g : MachineState) (k0 : i.positions.card ≠ 0)
    (no : ¬ accepts i.positions.card i.proof) (pg : g.pc = pc 364) : Outcome i g := by
  unfold Outcome; rw [if_pos ⟨k0, no⟩]; exact pg

theorem prepass (i : CheckInput) (fits : i.proof.length ≤ CAP) :
    ∃ g n c, (∀ b, RunsB checkImage b (Layout2.candidate.initialState .check i) g n c) ∧ n ≤ 1300 ∧ Outcome i g := by
  let s := Layout2.candidate.initialState .check i
  have card : i.positions.card ≤ 16777216 := TwoPermutationPrototype.Checker.checker_positions_bound i
  have capV : CAP = 8959041024 := rfl
  have memB : proofBase+CAP+8 ≤ MEMORY_BYTES := by unfold proofBase CAP MEMORY_BYTES; omega
  have s15 : s.getReg .x15 = addr proofBase := by rw [init_reg]; rfl
  have s16 : s.getReg .x16 = addr i.positions.card := by rw [init_reg]; rfl
  have s17 : s.getReg .x17 = addr i.proof.length := by rw [init_reg]; rfl
  have s0 : s.pc = pc 0 := rfl
  obtain ⟨a, ra, pa, ma, rA⟩ := atom_jump checkImage s 0 1221 _ (by decide) s0 ck0 d0
  obtain ⟨b, rb, pb, mb, rB⟩ := atom_beq checkImage a 1221 1289 .x16 .x0 _ (by decide) pa ck1221 d1221
  by_cases k0 : i.positions.card = 0
  · -- k = 0: straight to the guard
    have pb' : b.pc = pc 1289 := by
      rw [pb, rA, rA, s16, k0]; rfl
    obtain ⟨g, rg, pg, mg, rG⟩ := atom_jump checkImage b 1289 1156 _ (by decide) pb' ck1289 d1289
    refine ⟨g, _, _, fun bb => ((ra bb).thenDo (rb bb)).thenDo (rg bb), by omega, ?_⟩
    have u : unsq i = i := by unfold unsq; rw [if_pos (Or.inl k0)]
    unfold Outcome
    rw [if_neg (fun h => h.1 k0), u]
    refine ⟨pg, fun r => by rw [rG, rB, rA], fun q _ => ?_⟩
    rw [byte_of_mem mg, byte_of_mem mb, byte_of_mem ma]
  have pb' : b.pc = pc 1222 := by
    rw [pb, rA, rA, s16, if_neg]
    intro h; apply k0; exact (addr_eq_zero _ (by omega)).mp h
  obtain ⟨c, rc, pc_, mc, rC⟩ := atom_beq checkImage b 1222 1290 .x17 .x0 _ (by decide) pb' ck1222 d1222
  have b17 : b.getReg .x17 = addr i.proof.length := by rw [rB, rA, s17]
  by_cases l0 : i.proof.length = 0
  · have pc' : c.pc = pc 1290 := by rw [pc_, b17, rB, rA, l0, x0z, if_pos (show addr 0 = (0 : Word) from rfl)]
    obtain ⟨g, rg, pg⟩ := reject_jump c pc'
    refine ⟨g, _, _, fun bb => (((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rg bb), by omega, ?_⟩
    exact outcome_reject i g k0 (fun h => h.1 l0) pg
  have pc' : c.pc = pc 1223 := by
    rw [pc_, b17, rB, rA, x0z, if_neg]
    intro h; apply l0; exact (addr_eq_zero _ (by omega)).mp h
  have cR : ∀ r, c.getReg r = s.getReg r := fun r => by rw [rC, rB, rA]
  have cBytes : ∀ q, byte c q = byte s q := fun q => by rw [byte_of_mem mc, byte_of_mem mb, byte_of_mem ma]
  have pBig : proofBase + CAP + 8 < 2^64 := by unfold proofBase CAP; omega
  -- 1223 add x6, x15, x17
  obtain ⟨d, rd, pd, md, rD⟩ := atom_reg checkImage c 1223 (.ADD .x6 .x15 .x17) .x6 (c.getReg .x15 + c.getReg .x17)
    (by decide) pc' ck1223 rfl rfl rfl
  have d6 : d.getReg .x6 = addr (proofBase + i.proof.length) := by
    rw [rD, if_pos ⟨rfl, by decide⟩, cR, cR, s15, s17, Layout2.addr_add]
  -- 1224 lbu x7, -1(x6)
  obtain ⟨e, re, pe, me, rE⟩ := atom_lbu checkImage d 1224 .x7 .x6 0xfff (proofBase + i.proof.length - 1) (by decide) pd
    ck1224 (by rw [d6]; exact addr_minus_one _ (by omega) (by omega)) (by omega)
  have byteLast : byte d (proofBase + i.proof.length - 1) = at' i.proof (i.proof.length-1) := by
    rw [byte_of_mem md, cBytes, initial_split _ _ (by omega), if_pos ⟨by omega, by omega⟩,
      show proofBase + i.proof.length - 1 - proofBase = i.proof.length - 1 by omega]
    rfl
  have mLt : marker i.proof < 256 := (at' i.proof (i.proof.length-1)).isLt
  have e7 : e.getReg .x7 = addr (marker i.proof) := by
    rw [rE, if_pos ⟨rfl, by decide⟩, byteLast, ze_byte]; rfl
  -- 1225 addi x28, x0, 128
  obtain ⟨f, rf, pf, mf, rF⟩ := atom_reg checkImage e 1225 (.ADDI .x28 .x0 0x080) .x28 (e.getReg .x0 + signExtend12 0x080)
    (by decide) pe ck1225 rfl rfl rfl
  have f28 : f.getReg .x28 = addr 128 := by rw [rF, if_pos ⟨rfl, by decide⟩, x0z, se_128]
  have f7 : f.getReg .x7 = addr (marker i.proof) := by rw [rF, if_neg (by decide), e7]
  -- 1226 bltu x28, x7 -> reject
  obtain ⟨g1, rg1, pg1, mg1, rG1⟩ := atom_bltu checkImage f 1226 1290 .x28 .x7 _ (by decide) pf ck1226 d1226
  rw [f28, f7, toNat_addr _ (by decide), toNat_addr _ (by omega)] at pg1
  obtain ⟨c1, R1⟩ : ∃ c, ∀ bb, RunsB checkImage bb s g1 7 c :=
    ⟨_, fun bb => ((((((ra bb).thenDo (rb bb)).thenDo (rc bb)).thenDo (rd bb)).thenDo (re bb)).thenDo (rf bb)).thenDo (rg1 bb)⟩
  by_cases m128 : 128 < marker i.proof
  · rw [if_pos m128] at pg1
    obtain ⟨g, rg, pg⟩ := reject_jump g1 pg1
    refine ⟨g, _, _, fun bb => (R1 bb).thenDo (rg bb), by omega, ?_⟩
    exact outcome_reject i g k0 (fun h => by have := h.2.1; omega) pg
  rw [if_neg m128] at pg1
  -- 1227 bltu x16, x7 -> reject
  obtain ⟨g2, rg2, pg2, mg2, rG2⟩ := atom_bltu checkImage g1 1227 1290 .x16 .x7 _ (by decide) pg1 ck1227 d1227
  have g1_16 : g1.getReg .x16 = addr i.positions.card := by rw [rG1, rF, if_neg (by decide), rE, if_neg (by decide), rD,
    if_neg (by decide), cR, s16]
  have g1_7 : g1.getReg .x7 = addr (marker i.proof) := by rw [rG1, f7]
  rw [g1_16, g1_7, toNat_addr _ (by omega), toNat_addr _ (by omega)] at pg2
  by_cases kM : i.positions.card < marker i.proof
  · rw [if_pos kM] at pg2
    obtain ⟨g, rg, pg⟩ := reject_jump g2 pg2
    refine ⟨g, _, _, fun bb => ((R1 bb).thenDo (rg2 bb)).thenDo (rg bb), by omega, ?_⟩
    exact outcome_reject i g k0 (fun h => by have := h.2.2.1; omega) pg
  rw [if_neg kM] at pg2
  -- 1228 addi x28, x0, 534 ; 1229 mul x28, x28, x7 ; 1230 addi x29, x17, 485
  obtain ⟨h1, rh1, ph1, mh1, rH1⟩ := atom_reg checkImage g2 1228 (.ADDI .x28 .x0 0x216) .x28
    (g2.getReg .x0 + signExtend12 0x216) (by decide) pg2 ck1228 rfl rfl rfl
  obtain ⟨h2, rh2, ph2, mh2, rH2⟩ := atom_reg checkImage h1 1229 (.MUL .x28 .x28 .x7) .x28
    (h1.getReg .x28 * h1.getReg .x7) (by decide) ph1 ck1229 rfl rfl rfl
  obtain ⟨h3, rh3, ph3, mh3, rH3⟩ := atom_reg checkImage h2 1230 (.ADDI .x29 .x17 0x1e5) .x29
    (h2.getReg .x17 + signExtend12 0x1e5) (by decide) ph2 ck1230 rfl rfl rfl
  have g2_7 : g2.getReg .x7 = addr (marker i.proof) := by rw [rG2, g1_7]
  have g2_17 : g2.getReg .x17 = addr i.proof.length := by
    rw [rG2, rG1, rF, if_neg (by decide), rE, if_neg (by decide), rD, if_neg (by decide), cR, s17]
  have h3_28 : h3.getReg .x28 = addr (534 * marker i.proof) := by
    rw [rH3, if_neg (by decide), rH2, if_pos ⟨rfl, by decide⟩, rH1, if_pos ⟨rfl, by decide⟩, rH1, if_neg (by decide),
      x0z, se_534, g2_7, addr_mul]
  have h3_29 : h3.getReg .x29 = addr (i.proof.length + 485) := by
    rw [rH3, if_pos ⟨rfl, by decide⟩, rH2, if_neg (by decide), rH1, if_neg (by decide), g2_17, se_485, Layout2.addr_add]
  -- 1231 bltu x29, x28 -> reject
  obtain ⟨g3, rg3, pg3, mg3, rG3⟩ := atom_bltu checkImage h3 1231 1290 .x29 .x28 _ (by decide) ph3 ck1231 d1231
  rw [h3_28, h3_29, toNat_addr _ (by omega), toNat_addr _ (by omega)] at pg3
  obtain ⟨c2, R2⟩ : ∃ c, ∀ bb, RunsB checkImage bb s g3 12 c :=
    ⟨_, fun bb => (((((R1 bb).thenDo (rg2 bb)).thenDo (rh1 bb)).thenDo (rh2 bb)).thenDo (rh3 bb)).thenDo (rg3 bb)⟩
  by_cases big : i.proof.length + 485 < 534 * marker i.proof
  · rw [if_pos big] at pg3
    obtain ⟨g, rg, pg⟩ := reject_jump g3 pg3
    refine ⟨g, _, _, fun bb => (R2 bb).thenDo (rg bb), by omega, ?_⟩
    exact outcome_reject i g k0 (fun h => by have := h.2.2.2.1; omega) pg
  rw [if_neg big] at pg3
  -- 1232 slli x29, x7, 1 ; 1233 add x29, x29, x17 ; 1234 addi x29, x29, -1
  obtain ⟨j1, rj1, pj1, mj1, rJ1⟩ := atom_reg checkImage g3 1232 (.SLLI .x29 .x7 1) .x29
    (g3.getReg .x7 <<< (1 : BitVec 6).toNat) (by decide) pg3 ck1232 rfl rfl rfl
  obtain ⟨j2, rj2, pj2, mj2, rJ2⟩ := atom_reg checkImage j1 1233 (.ADD .x29 .x29 .x17) .x29
    (j1.getReg .x29 + j1.getReg .x17) (by decide) pj1 ck1233 rfl rfl rfl
  obtain ⟨j3, rj3, pj3, mj3, rJ3⟩ := atom_reg checkImage j2 1234 (.ADDI .x29 .x29 0xfff) .x29
    (j2.getReg .x29 + signExtend12 0xfff) (by decide) pj2 ck1234 rfl rfl rfl
  have g3_7 : g3.getReg .x7 = addr (marker i.proof) := by
    rw [rG3, rH3, if_neg (by decide), rH2, if_neg (by decide), rH1, if_neg (by decide), g2_7]
  have g3_17 : g3.getReg .x17 = addr i.proof.length := by
    rw [rG3, rH3, if_neg (by decide), rH2, if_neg (by decide), rH1, if_neg (by decide), g2_17]
  have j3_29 : j3.getReg .x29 = addr (marker i.proof * 2 + i.proof.length - 1) := by
    rw [rJ3, if_pos ⟨rfl, by decide⟩, rJ2, if_pos ⟨rfl, by decide⟩, rJ1, if_pos ⟨rfl, by decide⟩, rJ1, if_neg (by decide),
      g3_7, g3_17, shl_one, Layout2.addr_add, addr_minus_one _ (by omega) (by omega)]
  -- 1235 addi x28, x0, 534 ; 1236 slli x28, x28, 24 ; 1237 lui x30, 2 ; 1238 addi x30, x30, -512 ; 1239 add x28, x28, x30
  obtain ⟨k1, rk1, pk1, mk1, rK1⟩ := atom_reg checkImage j3 1235 (.ADDI .x28 .x0 0x216) .x28
    (j3.getReg .x0 + signExtend12 0x216) (by decide) pj3 ck1235 rfl rfl rfl
  obtain ⟨k2, rk2, pk2, mk2, rK2⟩ := atom_reg checkImage k1 1236 (.SLLI .x28 .x28 0x18) .x28
    (k1.getReg .x28 <<< (0x18 : BitVec 6).toNat) (by decide) pk1 ck1236 rfl rfl rfl
  obtain ⟨k3, rk3, pk3, mk3, rK3⟩ := atom_reg checkImage k2 1237 (.LUI .x30 2) .x30
    (((2 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) (by decide) pk2 ck1237 rfl rfl rfl
  obtain ⟨k4, rk4, pk4, mk4, rK4⟩ := atom_reg checkImage k3 1238 (.ADDI .x30 .x30 0xe00) .x30
    (k3.getReg .x30 + signExtend12 0xe00) (by decide) pk3 ck1238 rfl rfl rfl
  obtain ⟨k5, rk5, pk5, mk5, rK5⟩ := atom_reg checkImage k4 1239 (.ADD .x28 .x28 .x30) .x28
    (k4.getReg .x28 + k4.getReg .x30) (by decide) pk4 ck1239 rfl rfl rfl
  have k5_28 : k5.getReg .x28 = addr CAP := by
    rw [rK5, if_pos ⟨rfl, by decide⟩, rK4, if_neg (by decide), rK4, if_pos ⟨rfl, by decide⟩, rK3, if_neg (by decide),
      rK3, if_pos ⟨rfl, by decide⟩, rK2, if_pos ⟨rfl, by decide⟩, rK1, if_pos ⟨rfl, by decide⟩, x0z]
    exact cap_const
  have k5_29 : k5.getReg .x29 = addr (marker i.proof * 2 + i.proof.length - 1) := by
    rw [rK5, if_neg (by decide), rK4, if_neg (by decide), rK3, if_neg (by decide), rK2, if_neg (by decide), rK1,
      if_neg (by decide), j3_29]
  -- 1240 bltu x28, x29 -> reject
  obtain ⟨g4, rg4, pg4, mg4, rG4⟩ := atom_bltu checkImage k5 1240 1290 .x28 .x29 _ (by decide) pk5 ck1240 d1240
  rw [k5_28, k5_29, toNat_addr _ (by decide), toNat_addr _ (by omega)] at pg4
  obtain ⟨c3, R3⟩ : ∃ c, ∀ bb, RunsB checkImage bb s g4 21 c :=
    ⟨_, fun bb => ((((((((((R2 bb).thenDo (rj1 bb)).thenDo (rj2 bb)).thenDo (rj3 bb)).thenDo (rk1 bb)).thenDo (rk2 bb)).thenDo
      (rk3 bb)).thenDo (rk4 bb)).thenDo (rk5 bb)).thenDo (rg4 bb))⟩
  by_cases over : CAP < marker i.proof * 2 + i.proof.length - 1
  · rw [if_pos over] at pg4
    obtain ⟨g, rg, pg⟩ := reject_jump g4 pg4
    refine ⟨g, _, _, fun bb => (R3 bb).thenDo (rg bb), by omega, ?_⟩
    exact outcome_reject i g k0 (fun h => by have := h.2.2.2.2; omega) pg
  rw [if_neg over] at pg4
  have acc : accepts i.positions.card i.proof := ⟨l0, by omega, by omega, by omega, by omega⟩
  have L1 : 1 ≤ i.proof.length := by omega
  have g4_6 : g4.getReg .x6 = addr (proofBase + i.proof.length) := by
    simp (config := {decide := true}) only [rG4, rK5, rK4, rK3, rK2, rK1, rJ3, rJ2, rJ1, rG3, rH3, rH2, rH1, rG2, rG1, rF, rE, ite_true, ite_false]
    exact d6
  have g4_7 : g4.getReg .x7 = addr (marker i.proof) := by
    simp (config := {decide := true}) only [rG4, rK5, rK4, rK3, rK2, rK1, rJ3, rJ2, rJ1, ite_true, ite_false]
    exact g3_7
  have g4_29 : g4.getReg .x29 = addr (marker i.proof * 2 + i.proof.length - 1) := by rw [rG4]; exact k5_29
  have g4_15 : g4.getReg .x15 = addr proofBase := by
    simp (config := {decide := true}) only [rG4, rK5, rK4, rK3, rK2, rK1, rJ3, rJ2, rJ1, rG3, rH3, rH2, rH1, rG2, rG1, rF, rE, rD, cR, ite_true, ite_false]
    exact s15
  have g4B : ∀ q, byte g4 q = byte s q := fun q => by rw [byte_of_mem mg4, byte_of_mem mk5, byte_of_mem mk4, byte_of_mem mk3, byte_of_mem mk2, byte_of_mem mk1, byte_of_mem mj3, byte_of_mem mj2, byte_of_mem mj1, byte_of_mem mg3, byte_of_mem mh3, byte_of_mem mh2, byte_of_mem mh1, byte_of_mem mg2, byte_of_mem mg1, byte_of_mem mf, byte_of_mem me, byte_of_mem md, cBytes]
  have frame4 : Frame s g4 := by
    intro r hr
    have n6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have n7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    have n28 : r ≠ .x28 := fun h => hr (by subst h; decide)
    have n29 : r ≠ .x29 := fun h => hr (by subst h; decide)
    have n30 : r ≠ .x30 := fun h => hr (by subst h; decide)
    simp only [rG4, rK5, rK4, rK3, rK2, rK1, rJ3, rJ2, rJ1, rG3, rH3, rH2, rH1, rG2, rG1, rF, rE, rD, cR, n6, n7, n28, n29, n30, false_and, ite_false]
  -- 1241 sb x0, -1(x6) ; 1242 addi x6, x6, -1 ; 1243 addi x30, x15, 46 ; 1244 addi x31, x0, 0 ; 1245 beq x7, x0
  obtain ⟨l1, rl1, pl1, ml1, rL1⟩ := atom_sb checkImage g4 1241 .x6 .x0 0xfff (proofBase + i.proof.length - 1) (by decide)
    pg4 ck1241 (by rw [g4_6]; exact addr_minus_one _ (by omega) (by omega)) (by omega)
  obtain ⟨l2, rl2, pl2, ml2, rL2⟩ := atom_reg checkImage l1 1242 (.ADDI .x6 .x6 0xfff) .x6 (l1.getReg .x6 + signExtend12 0xfff)
    (by decide) pl1 ck1242 rfl rfl rfl
  obtain ⟨l3, rl3, pl3, ml3, rL3⟩ := atom_reg checkImage l2 1243 (.ADDI .x30 .x15 0x02e) .x30
    (l2.getReg .x15 + signExtend12 0x02e) (by decide) pl2 ck1243 rfl rfl rfl
  obtain ⟨l4, rl4, pl4, ml4, rL4⟩ := atom_reg checkImage l3 1244 (.ADDI .x31 .x0 0) .x31
    (l3.getReg .x0 + signExtend12 0) (by decide) pl3 ck1244 rfl rfl rfl
  obtain ⟨u, ru, pu, mu, rU⟩ := atom_beq checkImage l4 1245 1282 .x7 .x0 _ (by decide) pl4 ck1245 d1245
  obtain ⟨c4, R4⟩ : ∃ c, ∀ bb, RunsB checkImage bb s u 26 c :=
    ⟨_, fun bb => (((((R3 bb).thenDo (rl1 bb)).thenDo (rl2 bb)).thenDo (rl3 bb)).thenDo (rl4 bb)).thenDo (ru bb)⟩
  have n0e : proofBase + i.proof.length - 1 = proofBase + (i.proof.length - 1) := by omega
  have u6 : u.getReg .x6 = addr (proofBase + (i.proof.length - 1) + 2*0) := by
    simp (config := {decide := true}) only [rU, rL4, rL3, rL2, rL1, ite_true, ite_false]
    rw [g4_6, addr_minus_one _ (by omega) (by omega), n0e]
    rfl
  have u7 : u.getReg .x7 = addr (marker i.proof) := by
    simp (config := {decide := true}) only [rU, rL4, rL3, rL2, rL1, ite_true, ite_false]
    exact g4_7
  have u29 : u.getReg .x29 = addr (marker i.proof * 2 + i.proof.length - 1) := by
    simp (config := {decide := true}) only [rU, rL4, rL3, rL2, rL1, ite_true, ite_false]
    exact g4_29
  have u30 : u.getReg .x30 = addr (proofBase + holeBase 0) := by
    simp (config := {decide := true}) only [rU, rL4, rL3, rL2, rL1, ite_true, ite_false]
    rw [g4_15, se_46, Layout2.addr_add]
    rfl
  have u31 : u.getReg .x31 = addr 0 := by
    simp (config := {decide := true}) only [rU, rL4, ite_true, ite_false]
    rw [x0z, se_00]
  have frameU : Frame s u := by
    refine frame4.trans' ?_
    intro r hr
    have n6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have n30 : r ≠ .x30 := fun h => hr (by subst h; decide)
    have n31 : r ≠ .x31 := fun h => hr (by subst h; decide)
    simp only [rU, rL4, rL3, rL2, rL1, n6, n30, n31, false_and, ite_false]
  have marked : ∀ q, q < 2^64 → byte u q =
      if q = proofBase+(i.proof.length-1) then 0 else byte (Layout2.candidate.initialState .check i) q := by
    intro q hq
    rw [byte_of_mem mu, byte_of_mem ml4, byte_of_mem ml3, byte_of_mem ml2, ml1 q hq, ← n0e, x0z, tr0, g4B]
  have mz : (u.pc = if 0 = marker i.proof then pc 1282 else pc (1246 + 9*(0%4))) := by
    rw [pu, show l4.getReg .x7 = addr (marker i.proof) by
      simp (config := {decide := true}) only [rL4, rL3, rL2, rL1, ite_true, ite_false]; exact g4_7, x0z]
    by_cases m0 : marker i.proof = 0
    · rw [m0, if_pos (show addr 0 = (0 : Word) from rfl), if_pos rfl]
    · rw [if_neg (fun h => m0 ((addr_eq_zero _ (by omega)).mp h)), if_neg (Ne.symm m0)]
  have start : LoopAt u (i.proof.length - 1) (marker i.proof) 0 u :=
    ⟨mz, u6, u30, u31, fun _ _ _ _ _ => rfl, fun q _ => (loop_mem_zero _ _ _).symm⟩
  obtain ⟨v, rv, hv⟩ := loop_run u (i.proof.length - 1) (marker i.proof) u start u7 (by omega) (by omega) (by omega)
  -- 1282 addi x17, x29, 0 ; 1283..1288 zero the scratch registers ; 1289 jal 1156
  have pv : v.pc = pc 1282 := by rw [hv.pcAt, if_pos rfl]
  obtain ⟨w1, rw1, pw1, mw1, rW1⟩ := atom_reg checkImage v 1282 (.ADDI .x17 .x29 0) .x17 (v.getReg .x29 + signExtend12 0)
    (by decide) pv ck1282 rfl rfl rfl
  obtain ⟨w2, rw2, pw2, mw2, rW2⟩ := atom_reg checkImage w1 1283 (.ADDI .x6 .x0 0) .x6 (w1.getReg .x0 + signExtend12 0)
    (by decide) pw1 ck1283 rfl rfl rfl
  obtain ⟨w3, rw3, pw3, mw3, rW3⟩ := atom_reg checkImage w2 1284 (.ADDI .x7 .x0 0) .x7 (w2.getReg .x0 + signExtend12 0)
    (by decide) pw2 ck1284 rfl rfl rfl
  obtain ⟨w4, rw4, pw4, mw4, rW4⟩ := atom_reg checkImage w3 1285 (.ADDI .x28 .x0 0) .x28 (w3.getReg .x0 + signExtend12 0)
    (by decide) pw3 ck1285 rfl rfl rfl
  obtain ⟨w5, rw5, pw5, mw5, rW5⟩ := atom_reg checkImage w4 1286 (.ADDI .x29 .x0 0) .x29 (w4.getReg .x0 + signExtend12 0)
    (by decide) pw4 ck1286 rfl rfl rfl
  obtain ⟨w6, rw6, pw6, mw6, rW6⟩ := atom_reg checkImage w5 1287 (.ADDI .x30 .x0 0) .x30 (w5.getReg .x0 + signExtend12 0)
    (by decide) pw5 ck1287 rfl rfl rfl
  obtain ⟨w7, rw7, pw7, mw7, rW7⟩ := atom_reg checkImage w6 1288 (.ADDI .x31 .x0 0) .x31 (w6.getReg .x0 + signExtend12 0)
    (by decide) pw6 ck1288 rfl rfl rfl
  obtain ⟨g, rg, pg, mg, rG⟩ := atom_jump checkImage w7 1289 1156 _ (by decide) pw7 ck1289 d1289
  refine ⟨g, _, _, fun bb => ((R4 bb).thenDo (rv bb) |>.thenDo (rw1 bb) |>.thenDo (rw2 bb) |>.thenDo (rw3 bb) |>.thenDo
    (rw4 bb) |>.thenDo (rw5 bb) |>.thenDo (rw6 bb) |>.thenDo (rw7 bb) |>.thenDo (rg bb)), by omega, ?_⟩
  have uq : unsq i = { i with proof := restore i.proof } := by
    unfold unsq; rw [if_neg (by omega), if_pos acc]
  unfold Outcome
  rw [if_neg (fun h => h.2 acc), uq]
  refine ⟨pg, fun r => ?_, fun q hq => ?_⟩
  · by_cases hs : r ∈ scratch
    · rw [init_zero _ _ (by simp [scratch] at hs; tauto)]
      simp [scratch] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp (config := {decide := true}) only [rG, rW7, rW6, rW5, rW4, rW3, rW2, ite_true, ite_false, x0z, se_z]
    · by_cases h17 : r = .x17
      · subst h17
        rw [init_reg]
        simp (config := {decide := true}) only [rG, rW7, rW6, rW5, rW4, rW3, rW2, rW1, ite_true, ite_false]
        rw [hv.others _ (by decide) (by decide) (by decide) (by decide), u29, se0, Layout2.addr_add]
        show addr _ = addr (restore i.proof).length
        rw [show (restore i.proof).length = i.proof.length - 1 + 2 * marker i.proof by simp [restore]]
        congr 1; omega
      · rw [init_reg_other _ _ _ h17]
        have n6 : r ≠ .x6 := fun h => hs (by subst h; decide)
        have n7 : r ≠ .x7 := fun h => hs (by subst h; decide)
        have n28 : r ≠ .x28 := fun h => hs (by subst h; decide)
        have n29 : r ≠ .x29 := fun h => hs (by subst h; decide)
        have n30 : r ≠ .x30 := fun h => hs (by subst h; decide)
        have n31 : r ≠ .x31 := fun h => hs (by subst h; decide)
        simp only [rG, rW7, rW6, rW5, rW4, rW3, rW2, rW1, n6, n7, n28, n29, n30, n31, h17, false_and, ite_false]
        rw [hv.others r n6 n28 n30 n31, frameU r hs]
  · rw [byte_of_mem mg, byte_of_mem mw7, byte_of_mem mw6, byte_of_mem mw5, byte_of_mem mw4, byte_of_mem mw3,
      byte_of_mem mw2, byte_of_mem mw1, hv.bytes q hq]
    exact restore_bytes i acc u marked q hq

end CommitGolfCandidate.H21
