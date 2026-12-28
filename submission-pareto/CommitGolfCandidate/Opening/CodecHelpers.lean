import CommitGolfCandidate.Opening.Pack

/-! Reusable CPS loop specifications for the Beta-Clean 3-radix top-digit codec:
- `open_horner_loop` (arbitrary radix `M`: `298`, `343`, `354`, `404`)
- `open_emit_le_loop` (1-limb LE byte emit: 5B at `308`, 7B at `414`)
- `open_d1_emit11_loop` (2-limb 11B LE emit at `369`)
- `open_tail_cps` (unpacked leftover digits: `316`, `382`, `422`)
- `open_chunk_simple_cps` (unified chunk loop for `o21` at `292` and `o47` at `398`)
- `open_o67_chunk_cps` (base-67 15-digit chunk loop at `337..381`) -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Generic Base-M Encoding & Slice Helpers -/

def encodeBaseM (M : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => d + M * encodeBaseM M rest

theorem encodeBaseM_snoc (M : Nat) (ds : List Nat) (d : Nat) :
    encodeBaseM M (ds ++ [d]) = encodeBaseM M ds + d * M ^ ds.length := by
  induction ds with
  | nil => simp [encodeBaseM]
  | cons x rest ih =>
    simp only [List.cons_append, encodeBaseM, ih, List.length_cons, pow_succ]
    ring

theorem encodeBaseM_append (M : Nat) (xs ys : List Nat) :
    encodeBaseM M (xs ++ ys) = encodeBaseM M xs + M ^ xs.length * encodeBaseM M ys := by
  induction xs with
  | nil => simp [encodeBaseM]
  | cons x rest ih =>
    simp only [List.cons_append, encodeBaseM, ih, List.length_cons, pow_succ]
    ring

theorem encodeBaseM_21 (ds : List Nat) : encodeBaseM 21 ds = encodeBase21 ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp only [encodeBaseM, encodeBase21, ih]

theorem encodeBaseM_67 (ds : List Nat) : encodeBaseM 67 ds = encodeBase67 ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp only [encodeBaseM, encodeBase67, ih]

theorem encodeBaseM_47 (ds : List Nat) : encodeBaseM 47 ds = encodeBase47 ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp only [encodeBaseM, encodeBase47, ih]

theorem encodeBaseM_geom (M : Nat) (hM : 2 ≤ M) (ds : List Nat) (hds : ∀ d ∈ ds, d < 128) :
    (M - 1) * encodeBaseM M ds + 127 ≤ 127 * M ^ ds.length := by
  induction ds with
  | nil => simp [encodeBaseM]
  | cons a r ih =>
    have ha : a ≤ 127 := Nat.le_of_lt_succ (hds a (by simp))
    have hr := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBaseM, List.length_cons, pow_succ]
    have h1 : M * ((M - 1) * encodeBaseM M r + 127) ≤ M * (127 * M ^ r.length) :=
      Nat.mul_le_mul_left M hr
    have h2 : (M - 1) * a ≤ (M - 1) * 127 := Nat.mul_le_mul_left (M - 1) ha
    have h3 : (M - 1) * (a + M * encodeBaseM M r) + 127 + (M - 1) * (127 - a) =
        M * ((M - 1) * encodeBaseM M r + 127) := by
      zify [show 1 ≤ M by omega, ha]; ring
    have h4 : M * (127 * M ^ r.length) = 127 * (M ^ r.length * M) := by ring
    omega

theorem encodeBaseM_lt_pow64_of_bound (M n : Nat) (hM : 2 ≤ M) (hbd : 127 * M ^ n < (M - 1) * 2 ^ 64)
    (ds : List Nat) (hds : ∀ d ∈ ds, d < 128) (hlen : ds.length ≤ n) :
    encodeBaseM M ds < 2 ^ 64 := by
  have hg := encodeBaseM_geom M hM ds hds
  have hp : M ^ ds.length ≤ M ^ n := Nat.pow_le_pow_right (by omega) hlen
  have h1 : 127 * M ^ ds.length ≤ 127 * M ^ n := Nat.mul_le_mul_left 127 hp
  have h2 : (M - 1) * encodeBaseM M ds < (M - 1) * 2 ^ 64 := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

theorem encodeBase67_le128_15 (ds : List Nat) (hds : ∀ d ∈ ds, d < 128) (hlen : ds.length ≤ 15) :
    encodeBase67 ds < 2 ^ 128 := by
  rw [← encodeBaseM_67]
  have hg := encodeBaseM_geom 67 (by decide) ds hds
  have hp : 67 ^ ds.length ≤ 67 ^ 15 := Nat.pow_le_pow_right (by decide) hlen
  have h1 : 127 * 67 ^ ds.length ≤ 127 * 67 ^ 15 := Nat.mul_le_mul_left 127 hp
  have h2 : 127 * 67 ^ 15 < 66 * 2 ^ 128 := by decide
  omega

theorem d1_take_add {α : Type} (l : List α) (m n : Nat) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (List.cons x) (ih xs)

theorem o_slice_drop_take {α : Type} (xs : List α) (lo len sz ch : Nat) (hch : sz * (ch + 1) ≤ len) :
    (((xs.drop lo).take len).drop (sz * ch)).take sz = (xs.drop (lo + sz * ch)).take sz := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.mul_succ] at hch; omega), List.drop_drop]

theorem o_chunksOf_drop {α : Type} (sz : Nat) (hsz : 0 < sz) (xs : List α) (ch : Nat) :
    (chunksOf sz hsz xs).drop ch = chunksOf sz hsz (xs.drop (sz * ch)) := by
  induction ch generalizing xs with
  | zero => simp
  | succ ch ih =>
    cases xs with
    | nil => simp [chunksOf]
    | cons x rest =>
      rw [chunksOf.eq_def]
      simp only [List.drop_succ_cons, ih, List.drop_drop]
      congr 2; rw [Nat.mul_succ]; omega

theorem o_fullChunksOf_drop_cons (sz : Nat) (hsz : 0 < sz) (xs : List Nat) (ch : Nat)
    (hch : ch < xs.length / sz) :
    (fullChunksOf sz hsz xs).drop ch =
      ((xs.drop (sz * ch)).take sz) :: (fullChunksOf sz hsz xs).drop (ch + 1) := by
  unfold fullChunksOf
  rw [o_chunksOf_drop, o_chunksOf_drop]
  set p := xs.take (sz * (xs.length / sz))
  have hp_len : p.length = sz * (xs.length / sz) := by
    rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le _ _)]
  have hlen_ne : (p.drop (sz * ch)).length ≠ 0 := by
    rw [List.length_drop, hp_len]
    have hle : sz * (ch + 1) ≤ sz * (xs.length / sz) := Nat.mul_le_mul_left sz hch
    rw [Nat.mul_succ] at hle; omega
  have h1 : (p.drop (sz * ch)).take sz = (xs.drop (sz * ch)).take sz := by
    simp only [p, List.drop_take, List.take_take]
    have hle : sz * (ch + 1) ≤ sz * (xs.length / sz) := Nat.mul_le_mul_left sz hch
    rw [Nat.mul_succ] at hle; rw [Nat.min_eq_left (by omega)]
  have h2 : (p.drop (sz * ch)).drop sz = p.drop (sz * (ch + 1)) := by
    rw [List.drop_drop, Nat.mul_succ]
  cases hdp : p.drop (sz * ch) with
  | nil => exact absurd (congrArg List.length hdp) hlen_ne
  | cons x rest =>
    conv_lhs => rw [chunksOf]
    rw [← hdp, h1, h2]

theorem o_fullChunksOf_get (sz : Nat) (hsz : 0 < sz) (xs : List Nat) (ch : Nat)
    (hch : ch < xs.length / sz) :
    (fullChunksOf sz hsz xs)[ch]'(by rw [fullChunksOf_length]; exact hch) =
      (xs.drop (sz * ch)).take sz := by
  have hdrop := o_fullChunksOf_drop_cons sz hsz xs ch hch
  have hlt : ch < (fullChunksOf sz hsz xs).length := by rw [fullChunksOf_length]; exact hch
  have h2 := List.drop_eq_getElem_cons hlt
  rw [hdrop] at h2
  exact (List.cons.inj h2).1.symm

theorem o_sub_rem_off (a b M : Nat) (hM : 0 < M) (hM64 : M < 2 ^ 64) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 (a + b) - rv64_remu (BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 a) (BitVec.ofNat 64 M) =
      BitVec.ofNat 64 (a + M * (b / M)) := by
  rw [o_ofNat_sub (by omega) hab, show a + b - a = b by omega]
  have hM0 : (BitVec.ofNat 64 M == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64] at this
    omega
  simp only [rv64_remu, hM0, Bool.false_eq_true, ↓reduceIte]
  have hr : BitVec.ofNat 64 b % BitVec.ofNat 64 M = BitVec.ofNat 64 (b % M) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt hM64]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt b hM) (Nat.le_of_lt hM64))).symm
  rw [hr, o_ofNat_sub (by have := Nat.mod_le b M; omega) hab]
  congr 1
  have := Nat.div_add_mod b M
  omega

/-! ### 1. Generic Horner Digit Loop (`openD1HornerBody` + `BNE`, `298`, `343`, `354`, `404`) -/

theorem open_horner_loop {base b : Nat}
    (hbm : BlockMatches CommitGolf.Artifact.openingCode base openD1HornerBody)
    (hbne_lt : base + 7 < 474)
    (hbne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 7, hbne_lt⟩) =
      some (.base (.BNE .x12 .x0 0x1fe4#13)))
    (M : Nat) (lowSibs : List Digest) (hlow_len : lowSibs.length < LENGTH)
    (lo rem : Nat) (hrem : 1 ≤ rem) (hhi : lo + rem ≤ lowSibs.length)
    (acc : Nat)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 acc)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 rem)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 M)
    (hlow : ∀ t (ht : t < lowSibs.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * t) 32 = lowSibs[t])
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 8)) →
      s'.getReg .x10 = BitVec.ofNat 64
        (acc * M ^ rem + encodeBaseM M (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem)) →
      s'.getReg .x12 = BitVec.ofNat 64 0 →
      s'.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lo) →
      (∀ r, r ∉ [.x6, .x10, .x12, .x14] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      OpenReachLe b s' (fun e => P (e.charge (11 * rem) 0))) :
    OpenReachLe (8 * rem + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  induction rem generalizing acc state P with
  | zero => omega
  | succ rem' ih =>
    have hidx_lt : lo + rem' < lowSibs.length := by omega
    let dVal := ((lowSibs[lo + rem']'hidx_lt).toNat / 2 ^ 227) % 128
    have hx14a : state.getReg .x14 = BitVec.ofNat 64 ((OPEN_SCRATCH_LOW + 32 * (lo + rem') + 24) + 8) := by
      rw [hx14]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hx14b : state.getReg .x14 = BitVec.ofNat 64 ((OPEN_SCRATCH_LOW + 32 * (lo + rem')) + 32) := by
      rw [hx14]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hx12a : state.getReg .x12 = BitVec.ofNat 64 (rem' + 1) := hx12
    have hword3 : state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem') + 24)) =
        (lowSibs[lo + rem']'hidx_lt).extractLsb' 192 64 := by
      have hrb := read_digest_word state (OPEN_SCRATCH_LOW + 32 * (lo + rem')) 3
        (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hlow (lo + rem') hidx_lt] at hrb
      exact hrb.symm
    let sBody := openD1HornerBody.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BNE .x12 .x0 0x1fe4#13)
    have hval : ∀ (i : Nat) (hi : i < openD1HornerBody.length),
        memoryArgumentsValid ((openD1HornerBody.take i).foldl execInstrBr state) openD1HornerBody[i] = true := by
      intro i hi
      simp only [openD1HornerBody, List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [List.take_zero, List.foldl_nil, openD1HornerBody, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx14a, o_se12_m8]
        rw [o_add_neg _ 8 (by norm_num)]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) := by
      rw [pc_foldl_linear openD1HornerBody state (by decide), hpc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * base + 4 * 7 = _; omega)
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x14] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1HornerBody state r
        (reg_not_in_block openD1HornerBody [.x6, .x10, .x12, .x14] (by decide) r hr)
    have hBody_mem : ∀ a, sBody.getMem a = state.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] openD1HornerBody state a (by decide) (by simp)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (acc * M + dVal) := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx14a, hx10, hx22, o_sh35, o_se12_127, o_se12_m8]
      rw [o_add_neg _ 8 (by norm_num), hword3, o_word3_bits_227_w7, o_ofNat_mul, o_ofNat_add]
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 rem' := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx12a, o_se12_m1]
      rw [o_add_neg _ 1 (by norm_num)]
    have hBody_x14 : sBody.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem')) := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx14b, o_se12_m32]
      rw [o_add_neg _ 32 (by norm_num)]
    have hEnd_reg : ∀ r, sEnd.getReg r = sBody.getReg r := fun r =>
      getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBody _ a rfl).trans (hBody_mem a)
    have hdig : acc * M ^ (rem' + 1) + encodeBaseM M (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take (rem' + 1)) =
        (acc * M + dVal) * M ^ rem' + encodeBaseM M (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem') := by
      have hlen_drop : rem' < ((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).length := by
        simp only [List.length_drop, List.length_map]; omega
      have hget : ((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo)[rem']'hlen_drop = dVal := by
        simp [dVal]
      have hlen_take : (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem').length = rem' := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      rw [List.take_succ_eq_append_getElem hlen_drop, hget, encodeBaseM_snoc, hlen_take, pow_succ]
      ring
    rw [show 8 * (rem' + 1) + b = openD1HornerBody.length + (1 + (8 * rem' + b)) by
      change 8 * (rem' + 1) + b = 7 + (1 + (8 * rem' + b)); omega]
    apply openReachLe_linear openD1HornerBody hbm (by decide) (by change 0x1000 + 4 * (base + 7) < 2 ^ 64; omega) state hpc hval
    apply openReachLe_single (.BNE .x12 .x0 0x1fe4#13) hbne_lt hbne (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 8)) := by
        have hz : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        simp only [sEnd, execInstrBr, hBody_x12, getReg_x0, hBody_pc, hz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [hEnd_reg, hBody_x10, hdig]; exact congrArg (BitVec.ofNat 64) (by simp [encodeBaseM]))
        ((hEnd_reg .x12).trans hBody_x12)
        (by rw [hEnd_reg, hBody_x14]; exact congrArg (BitVec.ofNat 64) (by omega))
        (fun r hr => (hEnd_reg r).trans (hBody_reg r hr))
        hEnd_mem) le_rfl ?_
      intro e hp
      have hcy : blockCycles openD1HornerBody = 10 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hnz : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          exact o_bv64_ne (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, getReg_x0, hBody_pc, hnz, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 28 (by decide) (by decide),
            show (0x1000 + 4 * (base + 7) : Nat) = (0x1000 + 4 * base) + 28 by omega,
            o_add_neg _ 28 (by decide)]
      exact ih (by omega) (by omega) (acc * M + dVal) sEnd hEnd_pc
        ((hEnd_reg .x10).trans hBody_x10)
        ((hEnd_reg .x12).trans hBody_x12)
        ((hEnd_reg .x14).trans hBody_x14)
        ((hEnd_reg .x22).trans ((hBody_reg .x22 (by decide)).trans hx22))
        (fun t ht => (read_digest_congr sEnd state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hEnd_mem _)).trans (hlow t ht))
        (fun s' hpc' hx10' hx12' hx14' hreg' hmem' =>
          openReachLe_mono (hcont s' hpc' (by rw [hx10', hdig]) hx12' hx14'
            (fun r hr => (hreg' r hr).trans ((hEnd_reg r).trans (hBody_reg r hr)))
            (fun a => (hmem' a).trans (hEnd_mem a)))
            le_rfl (fun e hp => by
              have hcy : blockCycles openD1HornerBody = 10 := rfl
              simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
              simpa only [show 11 * (rem'' + 1) + 1 + 10 = 11 * (rem'' + 1 + 1) by omega] using hp))

/-! ### 2. Single-Limb LE Byte Emitter (`openPhase4Emit5BodyBlock` + `BLTU`, `308` 5B & `414` 7B) -/

theorem open_emit_le_loop {base b : Nat}
    (hbm : BlockMatches CommitGolf.Artifact.openingCode base openPhase4Emit5BodyBlock)
    (hbltu_lt : base + 5 < 474)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 5, hbltu_lt⟩) =
      some (.base (.BLTU .x12 .x13 0x1fec#13)))
    (dstBase n X : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (hX : X < 2 ^ 64)
    (hdst_mem : dstBase + n ≤ MEMORY_BYTES)
    (j rem : Nat) (hrem : 1 ≤ rem) (hsum : j + rem = n)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * j)))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 j)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 n)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (dstBase + j))
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + n) →
      (∀ r, r ∉ [.x6, .x10, .x12, .x25] → s'.getReg r = state.getReg r) →
      (∀ k < rem, s'.getByte (BitVec.ofNat 64 (dstBase + j + k)) =
        BitVec.ofNat 8 (X / 2 ^ (8 * (j + k)))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase + j ∨ dstBase + n ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase + j → dstBase + n ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (6 * rem) 0))) :
    OpenReachLe (6 * rem + b) state P := by
  have hM := o_mem_eq
  induction rem generalizing j state P with
  | zero => omega
  | succ rem' ih =>
    let bVal : Byte := BitVec.ofNat 8 (X / 2 ^ (8 * j))
    let sBody := openPhase4Emit5BodyBlock.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x12 .x13 0x1fec#13)
    have hvlt : X / 2 ^ (8 * j) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
    have hv' : X / 2 ^ (8 * (j + 1)) = X / 2 ^ (8 * j) / 2 ^ 8 := by
      rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hval : ∀ (k : Nat) (hk : k < openPhase4Emit5BodyBlock.length),
        memoryArgumentsValid ((openPhase4Emit5BodyBlock.take k).foldl execInstrBr state) openPhase4Emit5BodyBlock[k] = true := by
      intro k hk
      simp only [openPhase4Emit5BodyBlock, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · simp only [openPhase4Emit5BodyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 5)) := by
      rw [pc_foldl_linear openPhase4Emit5BodyBlock state (by decide), hpc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * base + 4 * 5 = _; omega)
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x25] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase4Emit5BodyBlock state r
        (reg_not_in_block openPhase4Emit5BodyBlock [.x6, .x10, .x12, .x25] (by decide) r hr)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * (j + 1))) := by
      simp only [sBody, openPhase4Emit5BodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, o_sh8, o_ofNat_shr _ 8 hvlt, hv']
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
      simp only [sBody, openPhase4Emit5BodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, o_se12_1, o_ofNat_add]
    have hBody_x13 : sBody.getReg .x13 = BitVec.ofNat 64 n := (hBody_reg .x13 (by decide)).trans hx13
    have hBody_x25 : sBody.getReg .x25 = BitVec.ofNat 64 (dstBase + (j + 1)) := by
      simp only [sBody, openPhase4Emit5BodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx25, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getMem a := fun a => by
      have h1 : sEnd.getMem a = sBody.getMem a := getMem_execInstrBr_of_no_write sBody _ a rfl
      rw [h1]
      have hlb : (BitVec.ofNat 64 (X / 2 ^ (8 * j)) &&& BitVec.ofNat 64 255).truncate 8 = bVal := by
        have hm := o_low_byte (X / 2 ^ (8 * j))
        rwa [Nat.mod_eq_of_lt hvlt] at hm
      simp only [sBody, openPhase4Emit5BodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx25, o_se12_0, o_se12_ff, o_bv64_add_zero, hlb]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hEnd_byte : ∀ a, sEnd.getByte a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getByte a := fun a => by
      simp only [MachineState.getByte, hEnd_mem]
    have hEnd_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x25] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    rw [show 6 * (rem' + 1) + b = openPhase4Emit5BodyBlock.length + (1 + (6 * rem' + b)) by
      change 6 * (rem' + 1) + b = 5 + (1 + (6 * rem' + b)); omega]
    apply openReachLe_linear openPhase4Emit5BodyBlock hbm (by decide)
      (by change 0x1000 + 4 * (base + 5) < 2 ^ 64; omega) state hpc hval
    apply openReachLe_single (.BLTU .x12 .x13 0x1fec#13) hbltu_lt hbltu (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hj : j + 1 = n := by omega
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 n) = false :=
          o_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [getReg_execInstrBr_of_ne sBody _ .x25 (by decide), hBody_x25, hj])
        hEnd_reg
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.add_zero, hEnd_byte, o_setByte_getByte_eq, bVal])
        (fun a ha hout => by
          rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)])
        (fun a rLo rHi ha hrlo hlo hhi hreg => by
          rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg]))
        le_rfl ?_
      intro e hp
      have hcy : blockCycles openPhase4Emit5BodyBlock = 5 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 n) = true :=
          o_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 20 (by decide) (by decide),
            show (0x1000 + 4 * (base + 5) : Nat) = (0x1000 + 4 * base) + 20 by omega,
            o_add_neg _ 20 (by decide)]
      exact ih (j + 1) (by omega) (by omega) sEnd hEnd_pc
        ((getReg_execInstrBr_of_ne sBody _ .x10 (by decide)).trans hBody_x10)
        ((getReg_execInstrBr_of_ne sBody _ .x12 (by decide)).trans hBody_x12)
        ((getReg_execInstrBr_of_ne sBody _ .x13 (by decide)).trans hBody_x13)
        ((getReg_execInstrBr_of_ne sBody _ .x25 (by decide)).trans hBody_x25)
        (fun s' hpc' hx25' hreg' hbytes' hout' hmem' =>
          openReachLe_mono (hcont s' hpc' hx25'
            (fun r hr => (hreg' r hr).trans (hEnd_reg r hr))
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.add_zero]
                rw [hout' (dstBase + j) (by omega) (Or.inl (by omega)), hEnd_byte, o_setByte_getByte_eq]
              | succ k' =>
                have h1 := hbytes' k' (by omega)
                rw [show dstBase + (j + 1) + k' = dstBase + j + (k' + 1) by omega,
                    show j + 1 + k' = j + (k' + 1) by omega] at h1
                exact h1)
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
              (by rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)]))
            (fun a rLo rHi ha hrlo hlo hhi hreg =>
              (hmem' a rLo rHi ha hrlo (by omega) hhi hreg).trans
                (by rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg])))
            le_rfl (fun e hp => by
              have hcy : blockCycles openPhase4Emit5BodyBlock = 5 := rfl
              simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
              simpa only [show 6 * (rem'' + 1) + 1 + 5 = 6 * (rem'' + 1 + 1) by omega] using hp))

/-! ### 3. Two-Limb 11-Byte LE Emitter (`369..377`, exiting at `378`) -/

theorem open_d1_emit11_loop {b : Nat} (dstBase X : Nat) (hX : X < 2 ^ 128)
    (hdst_mem : dstBase + 11 ≤ MEMORY_BYTES)
    (j rem : Nat) (hrem : 1 ≤ rem) (hsum : j + rem = 11)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 369))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * j) % 2 ^ 64))
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 (X / 2 ^ (8 * j) / 2 ^ 64))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 j)
    (hx13 : state.getReg .x13 = 11#64)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (dstBase + j))
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 378) →
      s'.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * 11) % 2 ^ 64) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + 11) →
      (∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → s'.getReg r = state.getReg r) →
      (∀ k < rem, s'.getByte (BitVec.ofNat 64 (dstBase + j + k)) =
        BitVec.ofNat 8 (X / 2 ^ (8 * (j + k)))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase + j ∨ dstBase + 11 ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase + j → dstBase + 11 ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (9 * rem) 0))) :
    OpenReachLe (9 * rem + b) state P := by
  have hM := o_mem_eq
  induction rem generalizing j state P with
  | zero => omega
  | succ rem' ih =>
    let bVal : Byte := BitVec.ofNat 8 (X / 2 ^ (8 * j))
    let sBody := openD1Emit11Body.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x12 .x13 0x1fe0#13)
    have hv' : X / 2 ^ (8 * (j + 1)) = X / 2 ^ (8 * j) / 2 ^ 8 := by
      rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hvlt : X / 2 ^ (8 * j) < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
    have hval : ∀ (k : Nat) (hk : k < openD1Emit11Body.length),
        memoryArgumentsValid ((openD1Emit11Body.take k).foldl execInstrBr state) openD1Emit11Body[k] = true := by
      intro k hk
      simp only [openD1Emit11Body, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · simp only [openD1Emit11Body, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * 377) := by
      rw [pc_foldl_linear openD1Emit11Body state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1Emit11Body state r
        (reg_not_in_block openD1Emit11Body [.x6, .x10, .x11, .x12, .x25] (by decide) r hr)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * (j + 1)) % 2 ^ 64) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx11, o_sh8, o_sh56, o_limb_shift8, hv']
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 (X / 2 ^ (8 * (j + 1)) / 2 ^ 64) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx11, o_sh8, o_ofNat_shr _ 8 (by omega : X / 2 ^ (8 * j) / 2 ^ 64 < 2 ^ 64)]
      rw [hv']
      exact congrArg (BitVec.ofNat 64) (by
        rw [Nat.div_div_eq_div_mul (X / 2 ^ (8 * j)), Nat.div_div_eq_div_mul (X / 2 ^ (8 * j)), Nat.mul_comm (2 ^ 64) (2 ^ 8)])
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, o_se12_1, o_ofNat_add]
    have hBody_x13 : sBody.getReg .x13 = 11#64 := (hBody_reg .x13 (by decide)).trans hx13
    have hBody_x25 : sBody.getReg .x25 = BitVec.ofNat 64 (dstBase + (j + 1)) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx25, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getMem a := fun a => by
      have h1 : sEnd.getMem a = sBody.getMem a := getMem_execInstrBr_of_no_write sBody _ a rfl
      rw [h1]
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx25, o_se12_0, o_se12_ff, o_bv64_add_zero, o_low_byte]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hEnd_byte : ∀ a, sEnd.getByte a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getByte a := fun a => by
      simp only [MachineState.getByte, hEnd_mem]
    have hEnd_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    rw [show 9 * (rem' + 1) + b = openD1Emit11Body.length + (1 + (9 * rem' + b)) by
      change 9 * (rem' + 1) + b = 8 + (1 + (9 * rem' + b)); omega]
    apply openReachLe_linear openD1Emit11Body ob_o67_emit (by decide) (by decide) state hpc hval
    apply openReachLe_single (.BLTU .x12 .x13 0x1fe0#13) (by decide) od_377 (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hj : j + 1 = 11 := by omega
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 378) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) 11#64 = false := o_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [getReg_execInstrBr_of_ne sBody _ .x10 (by decide), hBody_x10, hj])
        (by rw [getReg_execInstrBr_of_ne sBody _ .x25 (by decide), hBody_x25, hj])
        hEnd_reg
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.add_zero, hEnd_byte, o_setByte_getByte_eq, bVal])
        (fun a ha hout => by
          rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)])
        (fun a rLo rHi ha hrlo hlo hhi hreg => by
          rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg]))
        le_rfl ?_
      intro e hp
      have hcy : blockCycles openD1Emit11Body = 8 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 369) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) 11#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 32 (by decide) (by decide),
            show (0x1000 + 4 * 377 : Nat) = (0x1000 + 4 * 369) + 32 by decide,
            o_add_neg _ 32 (by decide)]
      exact ih (j + 1) (by omega) (by omega) sEnd hEnd_pc
        ((getReg_execInstrBr_of_ne sBody _ .x10 (by decide)).trans hBody_x10)
        ((getReg_execInstrBr_of_ne sBody _ .x11 (by decide)).trans hBody_x11)
        ((getReg_execInstrBr_of_ne sBody _ .x12 (by decide)).trans hBody_x12)
        ((getReg_execInstrBr_of_ne sBody _ .x13 (by decide)).trans hBody_x13)
        ((getReg_execInstrBr_of_ne sBody _ .x25 (by decide)).trans hBody_x25)
        (fun s' hpc' hx10' hx25' hreg' hbytes' hout' hmem' =>
          openReachLe_mono (hcont s' hpc' hx10' hx25'
            (fun r hr => (hreg' r hr).trans (hEnd_reg r hr))
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.add_zero]
                rw [hout' (dstBase + j) (by omega) (Or.inl (by omega)), hEnd_byte, o_setByte_getByte_eq]
              | succ k' =>
                have h1 := hbytes' k' (by omega)
                rw [show dstBase + (j + 1) + k' = dstBase + j + (k' + 1) by omega,
                    show j + 1 + k' = j + (k' + 1) by omega] at h1
                exact h1)
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
              (by rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)]))
            (fun a rLo rHi ha hrlo hlo hhi hreg =>
              (hmem' a rLo rHi ha hrlo (by omega) hhi hreg).trans
                (by rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg])))
            le_rfl (fun e hp => by
              have hcy : blockCycles openD1Emit11Body = 8 := rfl
              simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
              simpa only [show 9 * (rem'' + 1) + 1 + 8 = 9 * (rem'' + 1 + 1) by omega] using hp))

/-! ### 4. Generic CPS Tail-Digit Loop (`316` `o21_tail`, `382` `o67_tail`, `422` `o47_tail`) -/

theorem open_tail_cps {base b : Nat} (endReg : Reg)
    (hend : endReg = .x8 ∨ endReg = .x17 ∨ endReg = .x29)
    (hb_lt : base + 9 < 474)
    (hbgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base, by omega⟩) =
      some (.base (.BGEU .x20 endReg 0x28#13)))
    (hbm : BlockMatches CommitGolf.Artifact.openingCode (base + 1) openD1TailBodyBlock)
    (hjal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 9, hb_lt⟩) =
      some (.base (.JAL .x0 0x1fffdc#21)))
    (lowSibs : List Digest) (hlow_len : lowSibs.length < LENGTH)
    (dstBase : Nat) (lo rem : Nat) (hhi : lo + rem ≤ lowSibs.length)
    (hdst_mem : dstBase + rem ≤ MEMORY_BYTES)
    (hdisj_low : dstBase + rem ≤ OPEN_SCRATCH_LOW)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 lo)
    (hend_val : state.getReg endReg = BitVec.ofNat 64 (lo + rem))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 dstBase)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 10)) →
      s'.getReg .x20 = BitVec.ofNat 64 (lo + rem) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + rem) →
      (∀ r, r ∉ [.x6, .x20, .x25] → s'.getReg r = state.getReg r) →
      (∀ k (hk : k < rem), s'.getByte (BitVec.ofNat 64 (dstBase + k)) =
        BitVec.ofNat 8 (((lowSibs[lo + k]'(by omega)).toNat / 2 ^ 227) % 128)) →
      (∀ a, a < 2 ^ 64 → (a < dstBase ∨ dstBase + rem ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase → dstBase + rem ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (10 * rem + 1) 0))) :
    OpenReachLe (10 * rem + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hend_pres : endReg ∉ ([.x6, .x20, .x25] : List Reg) := by
    rcases hend with rfl | rfl | rfl <;> decide
  induction rem generalizing lo dstBase state P with
  | zero =>
    let sBr := execInstrBr state (.BGEU .x20 endReg 0x28#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 10)) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + 0)) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hend_val, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x28#13 = BitVec.ofNat 64 40 by decide, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    rw [show 10 * 0 + 1 + b = 1 + b by omega]
    apply openReachLe_single (.BGEU .x20 endReg 0x28#13) (by omega) hbgeu (by simp) state hpc rfl
    refine openReachLe_mono (hcont sBr hBr_pc ((hBr_reg .x20).trans hx20) ((hBr_reg .x25).trans hx25)
      (fun r _ => hBr_reg r) (fun k hk => by omega)
      (fun a _ _ => o_getByte_of_getMem_eq sBr state _ (hBr_mem _))
      (fun a _ _ _ _ _ _ _ => hBr_mem _)) le_rfl ?_
    intro e hp
    simpa only [Nat.mul_zero, Nat.zero_add, instructionCycles] using hp
  | succ rem' ih =>
    have hlo_lt : lo < lowSibs.length := by omega
    let dVal := ((lowSibs[lo]'hlo_lt).toNat / 2 ^ 227) % 128
    let sBr := execInstrBr state (.BGEU .x20 endReg 0x28#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 1)) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + (rem' + 1))) = true :=
        o_ult_of_lt (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hend_val, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_x20 : sBr.getReg .x20 = BitVec.ofNat 64 lo := (hBr_reg .x20).trans hx20
    have hBr_x25 : sBr.getReg .x25 = BitVec.ofNat 64 dstBase := (hBr_reg .x25).trans hx25
    have hBr_x28 : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hBr_reg .x28).trans hx28
    have hword3 : sBr.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lo + 24)) =
        (lowSibs[lo]'hlo_lt).extractLsb' 192 64 := by
      rw [hBr_mem]
      have hrb := read_digest_word state (OPEN_SCRATCH_LOW + 32 * lo) 3
        (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hlow lo hlo_lt] at hrb
      exact hrb.symm
    let sBody := openD1TailBodyBlock.foldl execInstrBr sBr
    let sJ := execInstrBr sBody (.JAL .x0 0x1fffdc#21)
    have hval : ∀ (i : Nat) (hi : i < openD1TailBodyBlock.length),
        memoryArgumentsValid ((openD1TailBodyBlock.take i).foldl execInstrBr sBr) openD1TailBodyBlock[i] = true := by
      intro i hi
      simp only [openD1TailBodyBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [openD1TailBodyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_x20, hBr_x28, o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_24]
        rw [show OPEN_SCRATCH_LOW + lo * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * lo + 24 by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · simp only [openD1TailBodyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr_x25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 9)) := by
      rw [pc_foldl_linear openD1TailBodyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * (base + 1) + 4 * 8 = _; omega)
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
      simp only [sJ, execInstrBr, setPC_pc, hBody_pc]
      rw [o_se21_neg 36 (by decide) (by decide),
          show (0x1000 + 4 * (base + 9) : Nat) = (0x1000 + 4 * base) + 36 by omega,
          o_add_neg _ 36 (by decide)]
    have hBody_reg : ∀ r, r ∉ [.x6, .x20, .x25] → sBody.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openD1TailBodyBlock sBr r
        (reg_not_in_block openD1TailBodyBlock [.x6, .x20, .x25] (by decide) r hr)).trans (hBr_reg r)
    have hJ_reg : ∀ r, r ∉ [.x6, .x20, .x25] → sJ.getReg r = state.getReg r := fun r hr =>
      (o_getReg_jal_x0 sBody _ r).trans (hBody_reg r hr)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (lo + 1) := by
      rw [o_getReg_jal_x0]
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x20, o_se12_1, o_ofNat_add]
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (dstBase + 1) := by
      rw [o_getReg_jal_x0]
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x25, o_se12_1, o_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 dstBase) (BitVec.ofNat 8 dVal)).getMem a := fun a => by
      have h1 : sJ.getMem a = sBody.getMem a := getMem_execInstrBr_of_no_write sBody _ a rfl
      rw [h1]
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x20, hBr_x28, hBr_x25, o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_24, o_sh35, o_se12_127,
        o_se12_0, o_bv64_add_zero]
      rw [show OPEN_SCRATCH_LOW + lo * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * lo + 24 by omega,
          hword3, o_word3_bits_227_w7, o_truncate8_ofNat]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hBr_mem]) _ _ a
    have hJ_byte : ∀ a, sJ.getByte a = (state.setByte (BitVec.ofNat 64 dstBase) (BitVec.ofNat 8 dVal)).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_low : ∀ s (hs : s < lowSibs.length), readBuffer sJ (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
      rw [read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => by
        rw [hJ_mem]
        exact o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_LOW + 32 * s + 8 * j) dstBase
          0 OPEN_SCRATCH_LOW _ (by unfold OPEN_SCRATCH_LOW; omega) (by omega) (by decide) (by omega)
          (Or.inr (by unfold OPEN_SCRATCH_LOW; omega)))]
      exact hlow s hs
    rw [show 10 * (rem' + 1) + 1 + b = 1 + (openD1TailBodyBlock.length + (1 + (10 * rem' + 1 + b))) by
      change 10 * (rem' + 1) + 1 + b = 1 + (8 + (1 + (10 * rem' + 1 + b))); omega]
    apply openReachLe_single (.BGEU .x20 endReg 0x28#13) (by omega) hbgeu (by simp) state hpc rfl
    apply openReachLe_linear openD1TailBodyBlock hbm (by decide)
      (by change 0x1000 + 4 * (base + 1 + 8) < 2 ^ 64; omega) sBr hBr_pc hval
    apply openReachLe_single (.JAL .x0 0x1fffdc#21) hb_lt hjal (by simp) sBody hBody_pc rfl
    exact ih (dstBase + 1) (lo + 1) (by omega) (by omega) (by omega) sJ hJ_pc hJ_x20
      (by rw [hJ_reg endReg hend_pres, hend_val]; congr 1; omega)
      hJ_x25 ((hJ_reg .x28 (by decide)).trans hx28) hJ_low
      (fun s' hpc' hx20' hx25' hreg' hbytes' hout' hmem' =>
        openReachLe_mono (hcont s' hpc'
          (by rw [hx20']; congr 1; omega)
          (by rw [hx25']; congr 1; omega)
          (fun r hr => (hreg' r hr).trans (hJ_reg r hr))
          (fun k hk => by
            cases k with
            | zero =>
              simp only [Nat.add_zero]
              rw [hout' dstBase (by omega) (Or.inl (by omega)), hJ_byte, o_setByte_getByte_eq]
            | succ k' =>
              have h1 := hbytes' k' (by omega)
              simpa only [show dstBase + 1 + k' = dstBase + (k' + 1) by omega,
                  show lo + 1 + k' = lo + (k' + 1) by omega] using h1)
          (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
            (by rw [hJ_byte, o_setByte_getByte_of_ne _ a dstBase _ ha (by omega) (by omega)]))
          (fun a rLo rHi ha hrlo hlo' hhi' hreg =>
            (hmem' a rLo rHi ha hrlo (by omega) (by omega) hreg).trans
              (by rw [hJ_mem, o_setByte_getMem_of_region_disj _ a dstBase rLo rHi _ ha (by omega) hrlo (by omega) hreg])))
          le_rfl (fun e hp => by
            have hcy : blockCycles openD1TailBodyBlock = 8 := rfl
            simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
            simpa only [show 10 * rem' + 1 + 1 + 8 + 1 = 10 * (rem' + 1) + 1 by omega] using hp))

/-! ### 5. Unified Simple Chunk Loop (`o21` at `292..315` and `o47` at `398..421`) -/

theorem open_chunk_simple_cps {base b : Nat}
    (M sz nBytes : Nat) (hM2 : 2 ≤ M) (hsz : 1 ≤ sz) (hnB : 1 ≤ nBytes ∧ nBytes ≤ 8)
    (hbd64 : 127 * M ^ sz < (M - 1) * 2 ^ 64)
    (immOff immSz immNB : BitVec 12)
    (hOff : signExtend12 immOff = BitVec.ofNat 64 (32 * sz))
    (hSz : signExtend12 immSz = BitVec.ofNat 64 sz)
    (hNB : signExtend12 immNB = BitVec.ofNat 64 nBytes)
    (hb_lt : base + 23 < 474)
    (hbgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base, by omega⟩) =
      some (.base (.BGEU .x20 .x21 0x60#13)))
    (hbm_pre : BlockMatches CommitGolf.Artifact.openingCode (base + 1)
      [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 immOff, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 immSz])
    (hbm_horner : BlockMatches CommitGolf.Artifact.openingCode (base + 6) openD1HornerBody)
    (hbne_h : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 13, by omega⟩) =
      some (.base (.BNE .x12 .x0 0x1fe4#13)))
    (hbm_einit : BlockMatches CommitGolf.Artifact.openingCode (base + 14)
      [.ADDI .x12 .x0 0#12, .ADDI .x13 .x0 immNB])
    (hbm_emit : BlockMatches CommitGolf.Artifact.openingCode (base + 16) openPhase4Emit5BodyBlock)
    (hbltu_e : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 21, by omega⟩) =
      some (.base (.BLTU .x12 .x13 0x1fec#13)))
    (hinc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 22, by omega⟩) =
      some (.base (.ADDI .x20 .x20 immSz)))
    (hjal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 23, hb_lt⟩) =
      some (.base (.JAL .x0 0x1fffa4#21)))
    (lowSibs : List Digest) (hlow_len : lowSibs.length < LENGTH)
    (dstBase lo remChunks : Nat)
    (hhi : lo + sz * remChunks ≤ lowSibs.length)
    (hdst_mem : dstBase + nBytes * remChunks ≤ MEMORY_BYTES)
    (hdisj_low : dstBase + nBytes * remChunks ≤ OPEN_SCRATCH_LOW)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 lo)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (lo + sz * remChunks))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 M)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 dstBase)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 24)) →
      s'.getReg .x20 = BitVec.ofNat 64 (lo + sz * remChunks) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + nBytes * remChunks) →
      (∀ r, r ∉ [.x6, .x10, .x12, .x13, .x14, .x20, .x25] → s'.getReg r = state.getReg r) →
      (∀ ch (hch : ch < remChunks), ∀ k < nBytes,
        s'.getByte (BitVec.ofNat 64 (dstBase + nBytes * ch + k)) =
          BitVec.ofNat 8 (encodeBaseM M (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (lo + sz * ch)).take sz) / 2 ^ (8 * k))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase ∨ dstBase + nBytes * remChunks ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase → dstBase + nBytes * remChunks ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge ((10 + 11 * sz + 6 * nBytes) * remChunks + 1) 0))) :
    OpenReachLe ((10 + 8 * sz + 6 * nBytes) * remChunks + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  let preBlk : List Instr :=
    [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 immOff, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 immSz]
  let einitBlk : List Instr := [.ADDI .x12 .x0 0#12, .ADDI .x13 .x0 immNB]
  induction remChunks generalizing dstBase lo state P with
  | zero =>
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x60#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 24)) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + sz * 0)) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x60#13 = BitVec.ofNat 64 96 by decide, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    rw [show (10 + 8 * sz + 6 * nBytes) * 0 + 1 + b = 1 + b by omega]
    apply openReachLe_single (.BGEU .x20 .x21 0x60#13) (by omega) hbgeu (by simp) state hpc rfl
    refine openReachLe_mono (hcont sBr hBr_pc
      (by rw [hBr_reg, hx20]; simp)
      (by rw [hBr_reg, hx25]; simp)
      (fun r _ => hBr_reg r) (fun _ hc => by omega)
      (fun a _ _ => o_getByte_of_getMem_eq sBr state _ (hBr_mem _))
      (fun a _ _ _ _ _ _ _ => hBr_mem _)) le_rfl ?_
    intro e hp
    simpa only [Nat.mul_zero, Nat.zero_add, instructionCycles] using hp
  | succ rem' ih =>
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x60#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 1)) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + sz * (rem' + 1))) = true :=
        o_ult_of_lt (by omega) (by omega) (by nlinarith)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    let sPre := preBlk.foldl execInstrBr sBr
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
      rw [pc_foldl_linear preBlk sBr (by simp [preBlk, isLinearInstr]), hBr_pc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * (base + 1) + 4 * 5 = _; omega)
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] preBlk sBr a (by simp [preBlk, writesOnlySD, instrDestReg, instrIsMemWrite]) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x14] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved preBlk sBr r
        (reg_not_in_block preBlk [.x6, .x10, .x12, .x14] (by simp [preBlk, instrDestReg]) r hr)).trans (hBr_reg r)
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sPre, preBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 sz := by
      simp only [sPre, preBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hSz, BitVec.zero_add]
    have hPre_x14 : sPre.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + sz)) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 lo := (hBr_reg .x20).trans hx20
      have hx28' : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hBr_reg .x28).trans hx28
      simp only [sPre, preBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20', hx28', o_sh5, o_ofNat_shl, o_ofNat_add, hOff]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_val : ∀ (i : Nat) (hi : i < preBlk.length),
        memoryArgumentsValid ((preBlk.take i).foldl execInstrBr sBr) preBlk[i] = true := by
      intro i hi
      simp only [preBlk, List.length_cons, List.length_nil] at hi
      interval_cases i <;> rfl
    have hStepEq : (10 + 8 * sz + 6 * nBytes) * (rem' + 1) + 1 + b =
        1 + (preBlk.length + (8 * sz + (einitBlk.length + (6 * nBytes + (1 + (1 + ((10 + 8 * sz + 6 * nBytes) * rem' + 1 + b))))))) := by
      change _ = 1 + (5 + (8 * sz + (2 + (6 * nBytes + (1 + (1 + _))))))
      rw [Nat.mul_succ]; omega
    rw [hStepEq]
    apply openReachLe_single (.BGEU .x20 .x21 0x60#13) (by omega) hbgeu (by simp) state hpc rfl
    apply openReachLe_linear preBlk hbm_pre (by simp [preBlk, isLinearInstr])
      (by change 0x1000 + 4 * (base + 1 + 5) < 2 ^ 64; omega) sBr hBr_pc hPre_val
    have hhi1 : lo + sz ≤ lowSibs.length := by nlinarith
    apply open_horner_loop hbm_horner (by omega) hbne_h M lowSibs hlow_len lo sz hsz hhi1 0
      sPre hPre_pc hPre_x10 hPre_x12 hPre_x14 ((hPre_reg .x22 (by decide)).trans hx22)
      (fun t ht => (read_digest_congr sPre state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hPre_mem _)).trans (hlow t ht))
    intro sH hH_pc hH_x10 _hH_x12 _hH_x14 hH_reg hH_mem
    have hH_pc' : sH.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 14)) := hH_pc
    let dsCur := ((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take sz
    let Xcur := encodeBaseM M dsCur
    have hXcur_lt : Xcur < 2 ^ 64 := by
      apply encodeBaseM_lt_pow64_of_bound M sz hM2 hbd64 dsCur
      · intro d hd
        have hd1 := List.mem_of_mem_take hd
        have hd2 := List.mem_of_mem_drop hd1
        simp only [List.mem_map] at hd2
        rcases hd2 with ⟨_, _, rfl⟩
        exact Nat.mod_lt _ (by decide)
      · exact List.length_take_le _ _
    have hH_x10' : sH.getReg .x10 = BitVec.ofNat 64 Xcur := by
      simpa only [Nat.zero_mul, Nat.zero_add, Xcur, dsCur] using hH_x10
    let sEI := einitBlk.foldl execInstrBr sH
    have hEI_pc : sEI.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 16)) := by
      rw [pc_foldl_linear einitBlk sH (by simp [einitBlk, isLinearInstr]), hH_pc', ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * (base + 14) + 4 * 2 = _; omega)
    have hEI_mem : ∀ a, sEI.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] einitBlk sH a (by simp [einitBlk, writesOnlySD, instrDestReg, instrIsMemWrite]) (by simp)).trans
        ((hH_mem a).trans (hPre_mem a))
    have hEI_reg : ∀ r, r ∉ [.x12, .x13] → sEI.getReg r = sH.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved einitBlk sH r
        (reg_not_in_block einitBlk [.x12, .x13] (by simp [einitBlk, instrDestReg]) r hr)
    have hEI_val : ∀ (i : Nat) (hi : i < einitBlk.length),
        memoryArgumentsValid ((einitBlk.take i).foldl execInstrBr sH) einitBlk[i] = true := by
      intro i hi
      simp only [einitBlk, List.length_cons, List.length_nil] at hi
      interval_cases i <;> rfl
    have hEI_x12 : sEI.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [sEI, einitBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hEI_x13 : sEI.getReg .x13 = BitVec.ofNat 64 nBytes := by
      simp only [sEI, einitBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hNB, BitVec.zero_add]
    apply openReachLe_linear einitBlk hbm_einit (by simp [einitBlk, isLinearInstr])
      (by change 0x1000 + 4 * (base + 14 + 2) < 2 ^ 64; omega) sH hH_pc' hEI_val
    have hdst1 : dstBase + nBytes ≤ MEMORY_BYTES := by nlinarith
    apply open_emit_le_loop hbm_emit (by omega) hbltu_e dstBase nBytes Xcur hnB hXcur_lt hdst1
      0 nBytes hnB.1 (by omega) sEI hEI_pc
      (by rw [hEI_reg .x10 (by decide), hH_x10']; simp)
      hEI_x12 hEI_x13
      (by rw [hEI_reg .x25 (by decide), hH_reg .x25 (by decide), hPre_reg .x25 (by decide), hx25]; simp)
    intro sE hE_pc hE_x25 hE_reg hE_bytes hE_out hE_mem
    have hE_pc' : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 22)) := hE_pc
    let sInc := execInstrBr sE (.ADDI .x20 .x20 immSz)
    let sJ := execInstrBr sInc (.JAL .x0 0x1fffa4#21)
    have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 23)) := by
      simp only [sInc, execInstrBr, setPC_pc, hE_pc', pc_add_4]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
      simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
      rw [o_se21_neg 92 (by decide) (by decide),
          show (0x1000 + 4 * (base + 23) : Nat) = (0x1000 + 4 * base) + 92 by omega,
          o_add_neg _ 92 (by decide)]
    have hJ_mem : ∀ a, sJ.getMem a = sE.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sInc _ a rfl).trans (getMem_execInstrBr_of_no_write sE _ a rfl)
    have hJ_byte : ∀ a, sJ.getByte a = sE.getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x13, .x14, .x20, .x25] → sJ.getReg r = state.getReg r := fun r hr => by
      have hne20 : r ≠ .x20 := by intro h; subst h; simp at hr
      rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne sE (.ADDI .x20 .x20 immSz) r (by simp [instrDestReg, hne20.symm])]
      rw [hE_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)]
      rw [hEI_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)]
      rw [hH_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)]
      exact hPre_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (lo + sz) := by
      rw [o_getReg_jal_x0]
      simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_reg .x20 (by decide), hEI_reg .x20 (by decide), hH_reg .x20 (by decide), hPre_reg .x20 (by decide),
        hx20, hSz, o_ofNat_add]
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (dstBase + nBytes) := by
      rw [o_getReg_jal_x0, getReg_execInstrBr_of_ne sE _ .x25 (by simp [instrDestReg]), hE_x25]
    have hJ_low : ∀ s (hs : s < lowSibs.length), readBuffer sJ (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
      rw [read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => by
        rw [hJ_mem]
        exact (hE_mem (OPEN_SCRATCH_LOW + 32 * s + 8 * j) 0 OPEN_SCRATCH_LOW
          (by unfold OPEN_SCRATCH_LOW; omega) (by decide) (by omega) (by nlinarith)
          (Or.inr (by unfold OPEN_SCRATCH_LOW; omega))).trans (hEI_mem _))]
      exact hlow s hs
    apply openReachLe_single (.ADDI .x20 .x20 immSz) (by omega) hinc (by simp) sE hE_pc' rfl
    apply openReachLe_single (.JAL .x0 0x1fffa4#21) hb_lt hjal (by simp) sInc hInc_pc rfl
    exact ih (dstBase + nBytes) (lo + sz) (by rw [Nat.mul_succ] at hhi; omega)
      (by rw [Nat.mul_succ] at hdst_mem; omega) (by rw [Nat.mul_succ] at hdisj_low; omega)
      sJ hJ_pc hJ_x20
      (by rw [hJ_reg .x21 (by decide), hx21]; congr 1; rw [Nat.mul_succ]; omega)
      ((hJ_reg .x22 (by decide)).trans hx22)
      hJ_x25 ((hJ_reg .x28 (by decide)).trans hx28) hJ_low
      (fun s' hpc' hx20' hx25' hreg' hbytes' hout' hmem' =>
        openReachLe_mono (hcont s' hpc'
          (by rw [hx20']; congr 1; rw [Nat.mul_succ]; omega)
          (by rw [hx25']; congr 1; rw [Nat.mul_succ]; omega)
          (fun r hr => (hreg' r hr).trans (hJ_reg r hr))
          (fun ch hch k hk => by
            cases ch with
            | zero =>
              simp only [Nat.mul_zero, Nat.add_zero]
              rw [hout' (dstBase + k) (by omega) (Or.inl (by omega)), hJ_byte]
              simpa only [Nat.add_zero, Nat.zero_add, Xcur, dsCur] using hE_bytes k hk
            | succ ch' =>
              have h1 := hbytes' ch' (by omega) k hk
              rw [show dstBase + nBytes + nBytes * ch' + k = dstBase + nBytes * (ch' + 1) + k by rw [Nat.mul_succ]; omega,
                  show lo + sz + sz * ch' = lo + sz * (ch' + 1) by rw [Nat.mul_succ]; omega] at h1
              exact h1)
          (fun a ha hout =>
            (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by rw [Nat.mul_succ] at h; omega)])).trans
              (by rw [hJ_byte, hE_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by nlinarith)])]
                  exact o_getByte_of_getMem_eq sEI state _ (hEI_mem _)))
          (fun a rLo rHi ha hrlo hlo' hhi' hreg =>
            (hmem' a rLo rHi ha hrlo (by omega) (by rw [Nat.mul_succ] at hhi'; omega) hreg).trans
              (by rw [hJ_mem]
                  exact (hE_mem a rLo rHi ha hrlo (by omega) (by nlinarith) hreg).trans (hEI_mem _))))
          le_rfl (fun e hp => by
            have hcy1 : blockCycles preBlk = 5 := by simp [preBlk, blockCycles, instructionCycles]
            have hcy2 : blockCycles einitBlk = 2 := by simp [einitBlk, blockCycles, instructionCycles]
            simp only [charge_charge, hcy1, hcy2, instructionCycles, Nat.zero_add]
            simpa only [show (10 + 11 * sz + 6 * nBytes) * rem' + 1 + 1 + 1 + 6 * nBytes + 2 + 11 * sz + 5 + 1 =
              (10 + 11 * sz + 6 * nBytes) * (rem' + 1) + 1 by rw [Nat.mul_succ]; omega] using hp))

/-! ### 6. Base-67 15-Digit Chunk Loop (`337..381`, exiting at `382`) -/

theorem open_o67_chunk_cps {b : Nat}
    (lowSibs : List Digest) (hlow_len : lowSibs.length < LENGTH)
    (dstBase topBase lo remChunks : Nat)
    (hhi : lo + 15 * remChunks ≤ lowSibs.length)
    (hdst_mem : dstBase + 11 * remChunks ≤ MEMORY_BYTES)
    (htop_mem : topBase + remChunks ≤ MEMORY_BYTES)
    (hdisj_dt : dstBase + 11 * remChunks ≤ OPEN_SCRATCH_LOW)
    (hdisj_top_lo : OPEN_SCRATCH_5BIT ≤ topBase)
    (hdisj_top_hi : topBase + remChunks ≤ OPEN_SCRATCH_CAP)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 337))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 1350125107)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 lo)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (lo + 15 * remChunks))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 67)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 topBase)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 dstBase)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hlow : ∀ s (hs : s < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 382) →
      s'.getReg .x20 = BitVec.ofNat 64 (lo + 15 * remChunks) →
      s'.getReg .x24 = BitVec.ofNat 64 (topBase + remChunks) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + 11 * remChunks) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x24, .x25] → s'.getReg r = state.getReg r) →
      (∀ ch (hch : ch < remChunks), ∀ k < 11,
        s'.getByte (BitVec.ofNat 64 (dstBase + 11 * ch + k)) =
          BitVec.ofNat 8 (encodeBase67 (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (lo + 15 * ch)).take 15) % 2 ^ 88 / 2 ^ (8 * k))) →
      (∀ ch (hch : ch < remChunks),
        s'.getByte (BitVec.ofNat 64 (topBase + ch)) =
          BitVec.ofNat 8 (chunkHigh (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (lo + 15 * ch)).take 15))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase ∨ dstBase + 11 * remChunks ≤ a) →
        (a < topBase ∨ topBase + remChunks ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a, a < 2 ^ 64 → (OPEN_SCRATCH_LOW ≤ a ∧ a < OPEN_SCRATCH_5BIT ∨ OPEN_SCRATCH_CAP ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (290 * remChunks + 1) 0))) :
    OpenReachLe (239 * remChunks + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  induction remChunks generalizing dstBase topBase lo state P with
  | zero =>
    let sBr := execInstrBr state (.BGEU .x20 .x21 0xb4#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 382) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + 15 * 0)) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0xb4#13 = BitVec.ofNat 64 180 by decide, o_ofNat_add]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    rw [show 239 * 0 + 1 + b = 1 + b by omega]
    apply openReachLe_single (.BGEU .x20 .x21 0xb4#13) (by decide) od_337 (by simp) state hpc rfl
    refine openReachLe_mono (hcont sBr hBr_pc
      (by rw [hBr_reg, hx20]; simp) (by rw [hBr_reg, hx24]; simp) (by rw [hBr_reg, hx25]; simp)
      (fun r _ => hBr_reg r) (fun _ hc => by omega) (fun _ hc => by omega)
      (fun a _ _ _ => o_getByte_of_getMem_eq sBr state _ (hBr_mem _))
      (fun a _ _ => hBr_mem _)) le_rfl ?_
    intro e hp
    simpa only [Nat.mul_zero, Nat.zero_add, instructionCycles] using hp
  | succ rem' ih =>
    let topAll := lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)
    let dsCur := (topAll.drop lo).take 15
    let dsLo5 := (topAll.drop lo).take 5
    let dsHi10 := (topAll.drop (lo + 5)).take 10
    have hdig_lt : ∀ d ∈ topAll, d < 128 := by
      intro d hd; simp only [topAll, List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by decide)
    have hdsCur_split : dsCur = dsLo5 ++ dsHi10 := by
      simp only [dsCur, dsLo5, dsHi10]
      rw [show (15 : Nat) = 5 + 10 by rfl, d1_take_add, List.drop_drop]
    have hdsLo5_len : dsLo5.length = 5 := by
      rw [List.length_take, List.length_drop, List.length_map]; omega
    have hg0_lt : encodeBase67 dsLo5 < 2 ^ 64 := by
      rw [← encodeBaseM_67]
      exact encodeBaseM_lt_pow64_of_bound 67 5 (by decide) (by decide) dsLo5
        (fun d hd => hdig_lt d (List.mem_of_mem_drop (List.mem_of_mem_take hd))) (by omega)
    have hy_lt : encodeBase67 dsHi10 < 2 ^ 64 := by
      rw [← encodeBaseM_67]
      exact encodeBaseM_lt_pow64_of_bound 67 10 (by decide) (by decide) dsHi10
        (fun d hd => hdig_lt d (List.mem_of_mem_drop (List.mem_of_mem_take hd))) (List.length_take_le _ _)
    have hX_eq : encodeBase67 dsCur = encodeBase67 dsLo5 + 1350125107 * encodeBase67 dsHi10 := by
      rw [hdsCur_split, ← encodeBaseM_67, ← encodeBaseM_67, ← encodeBaseM_67, encodeBaseM_append, hdsLo5_len]
      rfl
    have hX_lt128 : encodeBase67 dsCur < 2 ^ 128 :=
      encodeBase67_le128_15 dsCur (fun d hd => hdig_lt d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
        (List.length_take_le _ _)
    let sBr := execInstrBr state (.BGEU .x20 .x21 0xb4#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 338) := by
      have hult : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (lo + 15 * (rem' + 1))) = true :=
        o_ult_of_lt (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      getMem_execInstrBr_of_no_write state _ a rfl
    let sPre := openD1ChunkPreBlock.foldl execInstrBr sBr
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 343) := by
      rw [pc_foldl_linear openD1ChunkPreBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1ChunkPreBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x14] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openD1ChunkPreBlock sBr r
        (reg_not_in_block openD1ChunkPreBlock [.x6, .x10, .x12, .x14] (by decide) r hr)).trans (hBr_reg r)
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sPre, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 10 := by
      simp only [sPre, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_10, BitVec.zero_add]
    have hPre_x14 : sPre.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + 5 + 10)) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 lo := (hBr_reg .x20).trans hx20
      have hx28' : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hBr_reg .x28).trans hx28
      simp only [sPre, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20', hx28', o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_480]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show 239 * (rem' + 1) + 1 + b =
        1 + (openD1ChunkPreBlock.length + (8 * 10 + (openD1ChunkMidBlock.length +
          (8 * 5 + (openD1CombineBlock.length + (9 * 11 + (openD1ChunkEndBlock.length + (1 + (239 * rem' + 1 + b))))))))) by
      change _ = 1 + (5 + (80 + (3 + (40 + (7 + (99 + (3 + (1 + _)))))))); omega]
    apply openReachLe_single (.BGEU .x20 .x21 0xb4#13) (by decide) od_337 (by simp) state hpc rfl
    apply openReachLe_linear openD1ChunkPreBlock ob_o67_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openD1ChunkPreBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_horner_loop ob_o67_h10 (by decide) od_350 67 lowSibs hlow_len (lo + 5) 10 (by decide) (by omega) 0
      sPre hPre_pc hPre_x10 hPre_x12 hPre_x14 ((hPre_reg .x22 (by decide)).trans hx22)
      (fun t ht => (read_digest_congr sPre state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hPre_mem _)).trans (hlow t ht))
    intro sH1 hH1_pc hH1_x10 _hH1_x12 hH1_x14 hH1_reg hH1_mem
    have hH1_x10' : sH1.getReg .x10 = BitVec.ofNat 64 (encodeBase67 dsHi10) := by
      simpa only [Nat.zero_mul, Nat.zero_add, encodeBaseM_67, dsHi10, topAll] using hH1_x10
    let sMid := openD1ChunkMidBlock.foldl execInstrBr sH1
    have hMid_pc : sMid.pc = BitVec.ofNat 64 (0x1000 + 4 * 354) := by
      rw [pc_foldl_linear openD1ChunkMidBlock sH1 (by decide), hH1_pc, ← BitVec.ofNat_add]; rfl
    have hMid_mem : ∀ a, sMid.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1ChunkMidBlock sH1 a (by decide) (by simp)).trans
        ((hH1_mem a).trans (hPre_mem a))
    have hMid_reg : ∀ r, r ∉ [.x10, .x12, .x15] → sMid.getReg r = sH1.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1ChunkMidBlock sH1 r
        (reg_not_in_block openD1ChunkMidBlock [.x10, .x12, .x15] (by decide) r hr)
    have hMid_x10 : sMid.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sMid, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hMid_x12 : sMid.getReg .x12 = BitVec.ofNat 64 5 := by
      simp only [sMid, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_5, BitVec.zero_add]
    have hMid_x15 : sMid.getReg .x15 = BitVec.ofNat 64 (encodeBase67 dsHi10) := by
      simp only [sMid, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hH1_x10', o_se12_0, o_bv64_add_zero]
    apply openReachLe_linear openD1ChunkMidBlock ob_o67_mid (by decide) (by decide) sH1 hH1_pc
      (fun i hi => by simp only [openD1ChunkMidBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_horner_loop ob_o67_h5 (by decide) od_361 67 lowSibs hlow_len lo 5 (by decide) (by omega) 0
      sMid hMid_pc hMid_x10 hMid_x12 ((hMid_reg .x14 (by decide)).trans hH1_x14)
      ((hMid_reg .x22 (by decide)).trans ((hH1_reg .x22 (by decide)).trans ((hPre_reg .x22 (by decide)).trans hx22)))
      (fun t ht => (read_digest_congr sMid state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hMid_mem _)).trans (hlow t ht))
    intro sH2 hH2_pc hH2_x10 _hH2_x12 _hH2_x14 hH2_reg hH2_mem
    have hH2_x10' : sH2.getReg .x10 = BitVec.ofNat 64 (encodeBase67 dsLo5) := by
      simpa only [Nat.zero_mul, Nat.zero_add, encodeBaseM_67, dsLo5, topAll] using hH2_x10
    have hH2_x15 : sH2.getReg .x15 = BitVec.ofNat 64 (encodeBase67 dsHi10) := (hH2_reg .x15 (by decide)).trans hMid_x15
    have hH2_x16 : sH2.getReg .x16 = BitVec.ofNat 64 1350125107 :=
      (hH2_reg .x16 (by decide)).trans ((hMid_reg .x16 (by decide)).trans ((hH1_reg .x16 (by decide)).trans ((hPre_reg .x16 (by decide)).trans hx16)))
    let sC := openD1CombineBlock.foldl execInstrBr sH2
    have hC_pc : sC.pc = BitVec.ofNat 64 (0x1000 + 4 * 369) := by
      rw [pc_foldl_linear openD1CombineBlock sH2 (by decide), hH2_pc, ← BitVec.ofNat_add]; rfl
    have hC_mem : ∀ a, sC.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1CombineBlock sH2 a (by decide) (by simp)).trans
        ((hH2_mem a).trans (hMid_mem a))
    have hC_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13] → sC.getReg r = sH2.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1CombineBlock sH2 r
        (reg_not_in_block openD1CombineBlock [.x6, .x7, .x10, .x11, .x12, .x13] (by decide) r hr)
    have hC_x10 : sC.getReg .x10 = BitVec.ofNat 64 (encodeBase67 dsCur / 2 ^ (8 * 0) % 2 ^ 64) := by
      simp only [sC, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hH2_x16, hH2_x15, hH2_x10',
        o_ofNat_mul, o_ofNat_add]
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, o_ofNat_mod, hX_eq, Nat.add_comm]
    have hC_x11 : sC.getReg .x11 = BitVec.ofNat 64 (encodeBase67 dsCur / 2 ^ (8 * 0) / 2 ^ 64) := by
      simp only [sC, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hH2_x16, hH2_x15, hH2_x10',
        o_ofNat_mul, o_mulhu_ofNat 1350125107 (encodeBase67 dsHi10) (by decide) hy_lt]
      rw [o_d1_carry (1350125107 * encodeBase67 dsHi10) (encodeBase67 dsLo5) hg0_lt]
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, hX_eq]
    have hC_x12 : sC.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [sC, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hC_x13 : sC.getReg .x13 = 11#64 := by
      simp only [sC, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_11, BitVec.zero_add]
    have hC_base_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → sC.getReg r = state.getReg r := fun r hr => by
      rw [hC_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
      rw [hH2_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)]
      rw [hMid_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl <;> simp at hr)]
      rw [hH1_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)]
      exact hPre_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl <;> simp at hr)
    apply openReachLe_linear openD1CombineBlock ob_o67_comb (by decide) (by decide) sH2 hH2_pc
      (fun i hi => by simp only [openD1CombineBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_d1_emit11_loop dstBase (encodeBase67 dsCur) hX_lt128 (by omega) 0 11 (by decide) (by decide)
      sC hC_pc hC_x10 hC_x11 hC_x12 hC_x13 (by rw [hC_base_reg .x25 (by decide), hx25]; simp)
    intro sE hE_pc hE_x10 hE_x25 hE_reg hE_bytes hE_out hE_mem
    have hE_x24 : sE.getReg .x24 = BitVec.ofNat 64 topBase :=
      (hE_reg .x24 (by decide)).trans ((hC_base_reg .x24 (by decide)).trans hx24)
    have hE_x20 : sE.getReg .x20 = BitVec.ofNat 64 lo :=
      (hE_reg .x20 (by decide)).trans ((hC_base_reg .x20 (by decide)).trans hx20)
    let sEnd := openD1ChunkEndBlock.foldl execInstrBr sE
    let sJ := execInstrBr sEnd (.JAL .x0 0x1fff50#21)
    have hEnd_val : ∀ (i : Nat) (hi : i < openD1ChunkEndBlock.length),
        memoryArgumentsValid ((openD1ChunkEndBlock.take i).foldl execInstrBr sE) openD1ChunkEndBlock[i] = true := by
      intro i hi
      simp only [openD1ChunkEndBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [openD1ChunkEndBlock, List.take_zero, List.foldl_nil, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hE_x24, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
    have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 381) := by
      rw [pc_foldl_linear openD1ChunkEndBlock sE (by decide), hE_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 337) := by
      simp only [sJ, execInstrBr, setPC_pc, hEnd_pc]
      rw [o_se21_neg 176 (by decide) (by decide),
          show (0x1000 + 4 * 381 : Nat) = (0x1000 + 4 * 337) + 176 by decide,
          o_add_neg _ 176 (by decide)]
    have hEnd_reg : ∀ r, r ∉ [.x20, .x24] → sEnd.getReg r = sE.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1ChunkEndBlock sE r
        (reg_not_in_block openD1ChunkEndBlock [.x20, .x24] (by decide) r hr)
    have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x24, .x25] → sJ.getReg r = state.getReg r := fun r hr => by
      rw [o_getReg_jal_x0]
      rw [hEnd_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl <;> simp at hr)]
      rw [hE_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp at hr)]
      exact hC_base_reg r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hr)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (lo + 15) := by
      rw [o_getReg_jal_x0]
      simp only [sEnd, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_x20, o_se12_15, o_ofNat_add]
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (topBase + 1) := by
      rw [o_getReg_jal_x0]
      simp only [sEnd, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_x24, o_se12_1, o_ofNat_add]
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (dstBase + 11) := by
      rw [o_getReg_jal_x0, hEnd_reg .x25 (by decide), hE_x25]
    have htopByte : (BitVec.ofNat 64 (encodeBase67 dsCur / 2 ^ (8 * 11) % 2 ^ 64)).truncate 8 =
        BitVec.ofNat 8 (chunkHigh dsCur) := by
      rw [o_truncate8_ofNat]
      unfold chunkHigh
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.reduceMul]
      omega
    have hJ_mem : ∀ a, sJ.getMem a = (sE.setByte (BitVec.ofNat 64 topBase) (BitVec.ofNat 8 (chunkHigh dsCur))).getMem a := fun a => by
      have h1 : sJ.getMem a = sEnd.getMem a := getMem_execInstrBr_of_no_write sEnd _ a rfl
      rw [h1]
      simp only [sEnd, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_x24, hE_x10, o_se12_0, o_bv64_add_zero, htopByte]
    have hJ_byte : ∀ a, sJ.getByte a = (sE.setByte (BitVec.ofNat 64 topBase) (BitVec.ofNat 8 (chunkHigh dsCur))).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_mem_safe : ∀ a, a < 2 ^ 64 → (OPEN_SCRATCH_LOW ≤ a ∧ a < OPEN_SCRATCH_5BIT ∨ OPEN_SCRATCH_CAP ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hrg => by
      rw [hJ_mem]
      have h1 : (sE.setByte (BitVec.ofNat 64 topBase) (BitVec.ofNat 8 (chunkHigh dsCur))).getMem (BitVec.ofNat 64 a) =
          sE.getMem (BitVec.ofNat 64 a) := by
        exact o_setByte_getMem_of_region_disj sE a topBase OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _ ha
          (by omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
          (by rcases hrg with ⟨_, hlt⟩ | hge; exact Or.inl hlt; exact Or.inr hge)
      rw [h1]
      have h2 : sE.getMem (BitVec.ofNat 64 a) = sC.getMem (BitVec.ofNat 64 a) :=
        hE_mem a 0 OPEN_SCRATCH_LOW ha (by decide) (by omega) (by omega)
          (Or.inr (by rcases hrg with ⟨hlo', _⟩ | hge; exact hlo'; unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP at *; omega))
      rw [h2, hC_mem]
    have hJ_low : ∀ s (hs : s < lowSibs.length), readBuffer sJ (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs => by
      rw [read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj =>
        hJ_mem_safe _ (by unfold OPEN_SCRATCH_LOW; omega) (Or.inl ⟨by unfold OPEN_SCRATCH_LOW; omega, by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega⟩))]
      exact hlow s hs
    apply openReachLe_linear openD1ChunkEndBlock ob_o67_end (by decide) (by decide) sE hE_pc hEnd_val
    apply openReachLe_single (.JAL .x0 0x1fff50#21) (by decide) od_381 (by simp) sEnd hEnd_pc rfl
    exact ih (dstBase + 11) (topBase + 1) (lo + 15) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) sJ hJ_pc
      ((hJ_reg .x16 (by decide)).trans hx16) hJ_x20
      (by rw [hJ_reg .x21 (by decide), hx21]; congr 1; omega)
      ((hJ_reg .x22 (by decide)).trans hx22) hJ_x24 hJ_x25
      ((hJ_reg .x28 (by decide)).trans hx28) hJ_low
      (fun s' hpc' hx20' hx24' hx25' hreg' hbytes' htops' hout' hmem' =>
        openReachLe_mono (hcont s' hpc'
          (by rw [hx20']; congr 1; omega)
          (by rw [hx24']; congr 1; omega)
          (by rw [hx25']; congr 1; omega)
          (fun r hr => (hreg' r hr).trans (hJ_reg r hr))
          (fun ch hch k hk => by
            cases ch with
            | zero =>
              simp only [Nat.mul_zero, Nat.add_zero]
              rw [hout' (dstBase + k) (by omega) (Or.inl (by omega))
                (Or.inl (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT at *; omega))]
              rw [hJ_byte, o_setByte_getByte_of_ne _ (dstBase + k) topBase _ (by omega) (by omega)
                (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT at *; omega)]
              have hb := hE_bytes k hk
              simp only [Nat.add_zero, Nat.zero_add] at hb
              rw [hb]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofNat]
              have hd : encodeBase67 dsCur % 2 ^ 88 / 2 ^ (8 * k) % 256 =
                  encodeBase67 dsCur / 2 ^ (8 * k) % 256 := by
                have hpow : 2 ^ 88 = 2 ^ (8 * k) * 2 ^ (88 - 8 * k) := by rw [← Nat.pow_add]; congr 1; omega
                have hrem : 2 ^ (88 - 8 * k) = 256 * 2 ^ (80 - 8 * k) := by
                  rw [show 88 - 8 * k = 8 + (80 - 8 * k) by omega, Nat.pow_add]
                rw [hpow, Nat.mod_mul_right_div_self, hrem, Nat.mod_mul_right_mod]
              exact hd.symm
            | succ ch' =>
              have h1 := hbytes' ch' (by omega) k hk
              rw [show dstBase + 11 + 11 * ch' + k = dstBase + 11 * (ch' + 1) + k by omega,
                  show lo + 15 + 15 * ch' = lo + 15 * (ch' + 1) by omega] at h1
              exact h1)
          (fun ch hch => by
            cases ch with
            | zero =>
              simp only [Nat.mul_zero, Nat.add_zero]
              rw [hout' topBase (by omega)
                (Or.inr (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT at *; omega))
                (Or.inl (by omega))]
              rw [hJ_byte, o_setByte_getByte_eq]
            | succ ch' =>
              have h1 := htops' ch' (by omega)
              rw [show topBase + 1 + ch' = topBase + (ch' + 1) by omega,
                  show lo + 15 + 15 * ch' = lo + 15 * (ch' + 1) by omega] at h1
              exact h1)
          (fun a ha houtD houtT =>
            (hout' a ha
              (by rcases houtD with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
              (by rcases houtT with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
              (by rw [hJ_byte, o_setByte_getByte_of_ne _ a topBase _ ha (by omega)
                    (by rcases houtT with h | h <;> omega)]
                  rw [hE_out a ha (by rcases houtD with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
                  exact o_getByte_of_getMem_eq sC state _ (hC_mem _)))
          (fun a ha hrg => (hmem' a ha hrg).trans (hJ_mem_safe a ha hrg)))
          le_rfl (fun e hp => by
            have hcy1 : blockCycles openD1ChunkPreBlock = 5 := rfl
            have hcy2 : blockCycles openD1ChunkMidBlock = 3 := rfl
            have hcy3 : blockCycles openD1CombineBlock = 13 := rfl
            have hcy4 : blockCycles openD1ChunkEndBlock = 3 := rfl
            simp only [charge_charge, hcy1, hcy2, hcy3, hcy4, instructionCycles, Nat.zero_add]
            simpa only [show 290 * rem' + 1 + 1 + 3 + 9 * 11 + 13 + 11 * 5 + 3 + 11 * 10 + 5 + 1 =
              290 * (rem' + 1) + 1 by omega] using hp))

end CommitGolfCandidate
