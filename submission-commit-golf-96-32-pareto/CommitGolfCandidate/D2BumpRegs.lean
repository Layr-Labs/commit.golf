import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem advance_apply (t : Nat) (q : Reg) :
    advance.foldl knownStep (regValues t) q =
      match q with
      | .x21 | .x23 | .x24 => regValues (t + 1) q
      | _ => regValues t q := by
  have moved (base stride off : Nat) : some (Z (base + stride * t + off) + Z stride) = some (Z (base + stride * (t + 1) + off)) := by
    congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  cases q
  case x21 => exact moved 4096 24576 6128
  case x23 => exact moved 4096 24576 18416
  case x24 => exact moved 5905584160 8832 4552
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

theorem bumpValues (t : Nat) (q : Reg) :
    (rotate (t % 126)).foldl knownStep (regValues t) q = regValues (t + 1) q := by
  unfold rotate
  rw [List.foldl_append]
  let st := advance.foldl knownStep (regValues t)
  have h22 : st .x22 = some (Z (5351936320 + 2016 * (t / 42))) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 2016)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h30 : st .x30 = some 4032 := by
    dsimp only [st]; rw [advance_apply]; rfl
  rw [wrap42_apply t st q h22 h29 h30]
  cases q
  case x22 => simp [regValues, origin, Addr.atTile]
  case x29 => rfl
  all_goals dsimp only [st]; rw [advance_apply] <;> rfl
end CommitGolfCandidate.RungD.Tile
