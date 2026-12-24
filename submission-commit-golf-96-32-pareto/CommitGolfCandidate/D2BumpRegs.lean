import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem foldl_addSelf_notin (rs : List Reg) (step : Reg) (st : KnownRegs) (q : Reg)
    (hnot : q ∉ rs) :
    (rs.map fun r => Instr.ADD r r step).foldl knownStep st q = st q := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    have hne : r ≠ q := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hnot' : q ∉ rs := fun h => hnot (List.mem_cons_of_mem r h)
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ hnot']
    change recordReg st r _ q = st q
    simp only [recordReg, if_neg hne]

private theorem foldl_addSelf_mem (rs : List Reg) (step : Reg) (st : KnownRegs) (q : Reg)
    (hnodup : rs.Nodup) (hsnot : step ∉ rs) (hmem : q ∈ rs) (v dv : Word)
    (hq : st q = some v) (hs : st step = some dv) :
    (rs.map fun r => Instr.ADD r r step).foldl knownStep st q = some (v + dv) := by
  induction rs generalizing st with
  | nil => cases hmem
  | cons r rs ih =>
    simp only [List.nodup_cons] at hnodup
    have hsne : r ≠ step := fun h => hsnot (by subst h; exact List.mem_cons_self)
    have hsnot' : step ∉ rs := fun h => hsnot (List.mem_cons_of_mem r h)
    simp only [List.map_cons, List.foldl_cons]
    by_cases heq : r = q
    · subst heq
      rw [foldl_addSelf_notin rs step _ r hnodup.1]
      simp only [knownStep, recordReg, if_pos rfl, hq, hs]
      rfl
    · have hmem' : q ∈ rs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl heq
        · exact h
      apply ih _ hnodup.2 hsnot' hmem'
      · simp only [knownStep, recordReg, if_neg heq, hq]
      · simp only [knownStep, recordReg, if_neg hsne, hs]

private theorem rowRegsProps : ∀ j : Fin 125,
    (rowRegs j.val).Nodup ∧ .x16 ∉ rowRegs j.val ∧
    (∀ r ∈ rowRegs j.val, r = .x24 ∨ r = .x25 ∨ r = .x27 ∨ r = .x2) ∧
    (∀ idx : Fin 4,
      (rowRegOf idx.val ∈ rowRegs j.val → rowSlotIdx (j.val + 1) idx.val = rowSlotIdx j.val idx.val + 4) ∧
      (rowRegOf idx.val ∉ rowRegs j.val → rowSlotIdx (j.val + 1) idx.val = rowSlotIdx j.val idx.val)) := by
  decide +kernel

private theorem msgBump_apply (t : Nat) (q : Reg) :
    msgBump.foldl knownStep (regValues t) q =
      match q with
      | .x21 | .x23 | .x1 | .x3 | .x4 | .x14 => regValues (t + 1) q
      | _ => regValues t q := by
  have moved (base stride off : Nat) : some (Z (base + stride * t + off) + Z stride) = some (Z (base + stride * (t + 1) + off)) := by
    congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  cases q
  case x21 => exact moved 4096 24576 2048
  case x23 => exact moved 4096 24576 6144
  case x1  => exact moved 4096 24576 10240
  case x3  => exact moved 4096 24576 14336
  case x4  => exact moved 4096 24576 18432
  case x14 => exact moved 4096 24576 22528
  all_goals rfl

private theorem wrap42_apply (t : Nat) (st : KnownRegs) (q : Reg)
    (h22 : st .x22 = some (Z (5351936320 + 2016 * (t / 42))))
    (h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 2016)))
    (h30 : st .x30 = some 4032) :
    (wrap42Ops (t % 126)).foldl knownStep st q =
      match q with
      | .x22 => some (Z (5351936320 + 2016 * ((t + 1) / 42)))
      | .x29 => some (Z (5335159072 + 4032 * ((t + 1) / 42) + 2016))
      | _ => st q := by
  have m42 : (t % 126) % 42 = t % 42 := by omega
  by_cases w : t % 42 = 41
  · have hwrap : wrap42Ops (t % 126) = [.ADDI .x22 .x22 2016, .ADD .x29 .x29 .x30] := by
      unfold wrap42Ops; rw [m42, if_pos w]
    rw [hwrap]
    cases q
    case x22 =>
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, show Reg.x29 ≠ .x22 by decide, ↓reduceIte, h22, Option.map_some, show signExtend12 2016 = Z 2016 by decide]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    case x29 =>
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, show Reg.x22 ≠ .x29 by decide, show Reg.x22 ≠ .x30 by decide, ↓reduceIte, h29, h30]
      change some (Z (5335159072 + 4032 * (t / 42) + 2016) + Z 4032) = some (Z (5335159072 + 4032 * ((t + 1) / 42) + 2016))
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    all_goals
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, reduceCtorEq, ↓reduceIte]
  · have hwrap : wrap42Ops (t % 126) = [] := by
      unfold wrap42Ops; rw [m42, if_neg w]
    rw [hwrap, List.foldl_nil]
    cases q
    case x22 =>
      rw [h22]; congr 2; omega
    case x29 =>
      rw [h29]; congr 2; omega
    all_goals rfl

private theorem some_Z_add_eq {a b c : Nat} (h : a + b = c) :
    some (Z a + Z b) = some (Z c) :=
  congrArg some ((BitVec.ofNat_add a b).symm.trans (congrArg Z h))

private theorem rowBump_rowReg (t : Nat) (idx : Fin 4) :
    let st1 := msgBump.foldl knownStep (regValues t)
    (rowBumps (t % 126)).foldl knownStep st1 (rowRegOf idx.val) = some (Z (rowRegAddr (t + 1) idx.val)) := by
  intro st1
  have hst1_row : st1 (rowRegOf idx.val) = some (Z (rowRegAddr t idx.val)) := by
    fin_cases idx <;> (dsimp only [st1, rowRegOf]; rw [msgBump_apply]; rfl)
  by_cases edge : t % 126 = 125
  · have hr125 : rowBumps (t % 126) = ([.x24, .x25, .x27, .x2] : List Reg).map fun r => Instr.ADD r r .x19 := by
      simp [rowBumps, rowRegs, rowStepReg, edge]
    rw [hr125]
    have hmem : rowRegOf idx.val ∈ ([.x24, .x25, .x27, .x2] : List Reg) := by fin_cases idx <;> decide
    have h19 : st1 .x19 = some (Z 15104) := by dsimp only [st1]; rw [msgBump_apply]; rfl
    rw [foldl_addSelf_mem _ .x19 st1 _ (by decide) (by decide) hmem _ _ hst1_row h19]
    have hdiv : (t + 1) / 126 = t / 126 + 1 := by omega
    have hmod : (t + 1) % 126 = 0 := by omega
    have hslot125 : rowSlotIdx 125 idx.val = 268 + idx.val := by fin_cases idx <;> decide
    have hslot0 : rowSlotIdx 0 idx.val = idx.val := by fin_cases idx <;> decide
    unfold rowRegAddr
    rw [edge, hdiv, hmod, hslot125, hslot0]
    exact some_Z_add_eq (by omega)
  · have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
    obtain ⟨hnodup, h16not, _, hslots⟩ := rowRegsProps ⟨t % 126, hj⟩
    have hstep : rowStepReg (t % 126) = .x16 := by simp [rowStepReg, edge]
    unfold rowBumps; rw [hstep]
    have hdiv : (t + 1) / 126 = t / 126 := by omega
    have hmod : (t + 1) % 126 = t % 126 + 1 := by omega
    by_cases hmem : rowRegOf idx.val ∈ rowRegs (t % 126)
    · have h16 : st1 .x16 = some (Z 16384) := by dsimp only [st1]; rw [msgBump_apply]; rfl
      rw [foldl_addSelf_mem _ .x16 st1 _ hnodup h16not hmem _ _ hst1_row h16]
      have hs : rowSlotIdx (t % 126 + 1) idx.val = rowSlotIdx (t % 126) idx.val + 4 := (hslots idx).1 hmem
      unfold rowRegAddr
      rw [hdiv, hmod, hs]
      exact some_Z_add_eq (by omega)
    · rw [foldl_addSelf_notin _ .x16 st1 _ hmem, hst1_row]
      have hs : rowSlotIdx (t % 126 + 1) idx.val = rowSlotIdx (t % 126) idx.val := (hslots idx).2 hmem
      unfold rowRegAddr
      rw [hdiv, hmod, hs]

private theorem rowBump_other (t : Nat) (q : Reg)
    (h24 : q ≠ .x24) (h25 : q ≠ .x25) (h27 : q ≠ .x27) (h2 : q ≠ .x2) :
    let st1 := msgBump.foldl knownStep (regValues t)
    (rowBumps (t % 126)).foldl knownStep st1 q = st1 q := by
  intro st1
  apply foldl_addSelf_notin
  intro hmem
  by_cases edge : t % 126 = 125
  · simp [rowRegs, edge] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> contradiction
  · have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
    have hall := (rowRegsProps ⟨t % 126, hj⟩).2.2.1 q hmem
    rcases hall with rfl | rfl | rfl | rfl <;> contradiction

theorem bumpValues (t : Nat) (q : Reg) :
    (rotate (t % 126)).foldl knownStep (regValues t) q = regValues (t + 1) q := by
  unfold rotate
  rw [List.foldl_append, List.foldl_append]
  let st1 := msgBump.foldl knownStep (regValues t)
  let st2 := (rowBumps (t % 126)).foldl knownStep st1
  have h22 : st2 .x22 = some (Z (5351936320 + 2016 * (t / 42))) := by
    dsimp only [st2]; rw [rowBump_other t .x22 (by decide) (by decide) (by decide) (by decide), msgBump_apply]
    simp [regValues, origin, Addr.atTile]
  have h29 : st2 .x29 = some (Z (5335159072 + 4032 * (t / 42) + 2016)) := by
    dsimp only [st2]; rw [rowBump_other t .x29 (by decide) (by decide) (by decide) (by decide), msgBump_apply]
    rfl
  have h30 : st2 .x30 = some 4032 := by
    dsimp only [st2]; rw [rowBump_other t .x30 (by decide) (by decide) (by decide) (by decide), msgBump_apply]
    rfl
  rw [wrap42_apply t st2 q h22 h29 h30]
  cases q
  case x22 => simp [regValues, origin, Addr.atTile]
  case x29 => rfl
  case x24 => exact rowBump_rowReg t ⟨0, by decide⟩
  case x25 => exact rowBump_rowReg t ⟨1, by decide⟩
  case x27 => exact rowBump_rowReg t ⟨2, by decide⟩
  case x2  => exact rowBump_rowReg t ⟨3, by decide⟩
  all_goals
    dsimp only [st2]
    rw [rowBump_other t _ (by decide) (by decide) (by decide) (by decide), msgBump_apply]
    try rfl
end CommitGolfCandidate.RungD.Tile
