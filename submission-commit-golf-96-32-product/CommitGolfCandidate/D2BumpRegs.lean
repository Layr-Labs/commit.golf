import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The root ECALL leaves the source of the just-finished tile in x10.
    At the wrap it is exactly 2032 bytes short of the next L5 center. -/
def latchRegs (t : Nat) (q : Reg) : Option Word :=
  if q = .x10 then some (Z (5335159072+96*t)) else regValues t q

private theorem advance_apply (t : Nat) (q : Reg) :
    (advance (t % 126)).foldl knownStep (latchRegs t) q =
      match q with
      | .x21 | .x23 | .x24 => regValues (t + 1) q
      | _ => latchRegs t q := by
  have moved (base stride off : Nat) : some (Z (base + stride * t + off) + Z stride) = some (Z (base + stride * (t + 1) + off)) := by
    congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  unfold advance
  split
  · cases q
    case x21 => exact moved 4096 24576 6128
    case x23 => exact moved 4096 24576 18416
    case x24 =>
      change some (Z (5905584160+26496*(t/3)+13292) + Z 26496) = some (Z (5905584160+26496*((t+1)/3)+13292))
      exact congrArg some ((BitVec.ofNat_add (n:=64) (5905584160+26496*(t/3)+13292) 26496).symm.trans (congrArg Z (by omega)))
    all_goals rfl
  · cases q
    case x21 => exact moved 4096 24576 6128
    case x23 => exact moved 4096 24576 18416
    case x24 =>
      change some (Z (5905584160+26496*(t/3)+13292)) = some (Z (5905584160+26496*((t+1)/3)+13292))
      rw [show (t+1)/3 = t/3 by omega]
    all_goals rfl

private theorem wrap42_apply (t : Nat) (st : KnownRegs) (q : Reg)
    (h22 : st .x22 = some (Z (5351936320 + 2016 * (t / 42))))
    (h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 1936)))
    (h10 : st .x10 = some (Z (5335159072+96*t))) :
    (wrap42Ops (t % 126)).foldl knownStep st q =
      match q with
      | .x22 => some (Z (5351936320 + 2016 * ((t + 1) / 42)))
      | .x29 => some (Z (5335159072 + 4032 * ((t + 1) / 42) + 1936))
      | _ => st q := by
  have m42 : (t % 126) % 42 = t % 42 := by omega
  by_cases w : t % 42 = 41
  · have hwrap : wrap42Ops (t % 126) = [.ADDI .x22 .x22 2016, .ADDI .x29 .x10 2032] := by
      unfold wrap42Ops; rw [m42, if_pos w]
    rw [hwrap]
    cases q
    case x22 =>
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, show Reg.x29 ≠ .x22 by decide, ↓reduceIte, h22, Option.map_some, show signExtend12 2016 = Z 2016 by decide]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    case x29 =>
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, show Reg.x22 ≠ .x10 by decide, ↓reduceIte, h10, Option.map_some, show signExtend12 2032 = Z 2032 by decide]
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

theorem bumpValues (t : Nat) (q : Reg) (v : Word) (hv : regValues (t+1) q = some v) :
    (rotate (t % 126)).foldl knownStep (latchRegs t) q = some v := by
  rw [← hv]
  unfold rotate
  rw [List.foldl_append]
  let st := (advance (t % 126)).foldl knownStep (latchRegs t)
  have h22 : st .x22 = some (Z (5351936320 + 2016 * (t / 42))) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 1936)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h10 : st .x10 = some (Z (5335159072+96*t)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  rw [wrap42_apply t st q h22 h29 h10]
  cases q
  case x22 => simp [regValues, origin, Addr.atTile]
  case x29 => rfl
  case x10 => contradiction
  all_goals dsimp only [st]; rw [advance_apply] <;> rfl
end CommitGolfCandidate.RungD.Tile
