import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The root hash preserves both ports. At the 84th tile, the next
    centers are exactly 2032 bytes beyond the respective ports. -/
def latchRegs (t : Nat) (q : Reg) : Option Word :=
  if q = .x10 then some (Z (5335159072+96*t))
  else if q = .x12 then some (Z (5351936320+(96*(t/2)+32*(t%2)))) else regValues t q

private theorem advance_apply (t : Nat) (q : Reg) :
    (advance (t % 126)).foldl knownStep (latchRegs t) q =
      match q with
      | .x23 | .x24 => regValues (t + 1) q
      | _ => latchRegs t q := by
  have moved (base stride off : Nat) : some (Z (base + stride * t + off) + Z stride) = some (Z (base + stride * (t + 1) + off)) := by
    congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  unfold advance
  split
  · cases q
    case x23 => exact moved 4096 24576 12352
    case x24 =>
      change some (Z (5905584160+26496*(t/3)+13200) + Z 26496) = some (Z (5905584160+26496*((t+1)/3)+13200))
      exact congrArg some ((BitVec.ofNat_add (n:=64) (5905584160+26496*(t/3)+13200) 26496).symm.trans (congrArg Z (by omega)))
    all_goals rfl
  · cases q
    case x23 => exact moved 4096 24576 12352
    case x24 =>
      change some (Z (5905584160+26496*(t/3)+13200)) = some (Z (5905584160+26496*((t+1)/3)+13200))
      rw [show (t+1)/3 = t/3 by omega]
    all_goals rfl

private theorem wrap42_apply (t : Nat) (st : KnownRegs) (q : Reg)
    (h22 : st .x22 = some (Z (5351936320+6048*(t/126)+4032*(t%126/84)+1968)))
    (h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 1936)))
    (h10 : st .x10 = some (Z (5335159072+96*t)))
    (h12 : st .x12 = some (Z (5351936320+(96*(t/2)+32*(t%2))))) :
    (wrap42Ops (t % 126)).foldl knownStep st q =
      match q with
      | .x22 => some (Z (5351936320+6048*((t+1)/126)+4032*((t+1)%126/84)+1968))
      | .x29 => some (Z (5335159072 + 4032 * ((t + 1) / 42) + 1936))
      | _ => st q := by
  have m42 : (t % 126) % 42 = t % 42 := by omega
  have i16 : signExtend12 2016 = Z 2016 := by decide
  have i32 : signExtend12 2032 = Z 2032 := by decide
  cases q
  case x22 =>
    by_cases a : t % 126 = 83
    · have w : wrap42Ops (t % 126) = [.ADDI .x22 .x12 2032, .ADDI .x29 .x10 2032] := by rw [a]; rfl
      rw [w]
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, reduceCtorEq, ↓reduceIte, h12, Option.map_some, i32]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    by_cases b : t % 126 = 125
    · have w : wrap42Ops (t % 126) = [.ADDI .x22 .x22 2016, .ADDI .x29 .x10 2032] := by rw [b]; rfl
      rw [w]
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, reduceCtorEq, ↓reduceIte, h22, Option.map_some, i16]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    have w : (wrap42Ops (t%126)).foldl knownStep st .x22 = st .x22 := by
      unfold wrap42Ops; rw [if_neg a, if_neg b]; split <;> rfl
    rw [w, h22]; congr 2; omega
  case x29 =>
    by_cases a : t % 42 = 41
    · have w : (wrap42Ops (t%126)).foldl knownStep st .x29 =
          (st .x10).map (· + signExtend12 2032) := by
        unfold wrap42Ops; rw [m42, if_pos a]; split_ifs <;> rfl
      rw [w, h10, Option.map_some, i32]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    · have w : (wrap42Ops (t%126)).foldl knownStep st .x29 = st .x29 := by
        unfold wrap42Ops; rw [m42, if_neg a]; split_ifs <;> rfl
      rw [w, h29]; congr 2; omega
  all_goals unfold wrap42Ops; split_ifs <;> rfl

theorem bumpValues (t : Nat) (q : Reg) (v : Word) (hv : regValues (t+1) q = some v) :
    (rotate (t % 126)).foldl knownStep (latchRegs t) q = some v := by
  rw [← hv]
  unfold rotate
  rw [List.foldl_append]
  let st := (advance (t % 126)).foldl knownStep (latchRegs t)
  have h22 : st .x22 = some (Z (5351936320+6048*(t/126)+4032*(t%126/84)+1968)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h29 : st .x29 = some (Z (5335159072 + 4032 * (t / 42) + 1936)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h10 : st .x10 = some (Z (5335159072+96*t)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h12 : st .x12 = some (Z (5351936320+(96*(t/2)+32*(t%2)))) := by
    dsimp only [st]; rw [advance_apply]; rfl
  rw [wrap42_apply t st q h22 h29 h10 h12]
  cases q
  case x22 => simp [regValues, origin, Addr.atTile]
  case x29 => rfl
  case x10 => contradiction
  case x12 => contradiction
  all_goals dsimp only [st]; rw [advance_apply] <;> rfl
end CommitGolfCandidate.RungD.Tile
