import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The root mask consumes x10 only after its last use. Both row and
    level-five centers already point to the next tile at the latch. -/
def latchRegs (t : Nat) (q : Reg) : Option Word :=
  if q = .x12 then some (Z (5351936320+(96*(t/2)+32*(t%2)))) else regStage t 3 q

private theorem advance_apply (t : Nat) (q : Reg) :
    (advance (t % 126)).foldl knownStep (latchRegs t) q =
      match q with
      | .x23 => regValues (t + 1) q
      | _ => latchRegs t q := by
  have moved (base stride off : Nat) : some (Z (base + stride * t + off) + Z stride) = some (Z (base + stride * (t + 1) + off)) := by
    congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  cases q
  case x23 => exact moved 4096 24576 12352
  all_goals rfl

private theorem wrap42_apply (t : Nat) (st : KnownRegs) (q : Reg)
    (h22 : st .x22 = some (Z (5351936320+6048*(t/126)+4032*(t%126/84)+1968)))
    (h12 : st .x12 = some (Z (5351936320+(96*(t/2)+32*(t%2))))) :
    (wrap42Ops (t % 126)).foldl knownStep st q =
      match q with
      | .x22 => some (Z (5351936320+6048*((t+1)/126)+4032*((t+1)%126/84)+1968))
      | _ => st q := by
  have i16 : signExtend12 2016 = Z 2016 := by decide
  have i32 : signExtend12 2032 = Z 2032 := by decide
  cases q
  case x22 =>
    by_cases a : t % 126 = 83
    · have w : wrap42Ops (t % 126) = [.ADDI .x22 .x12 2032] := by rw [a]; rfl
      rw [w]
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, reduceCtorEq, ↓reduceIte, h12, Option.map_some, i32]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    by_cases b : t % 126 = 125
    · have w : wrap42Ops (t % 126) = [.ADDI .x22 .x22 2016] := by rw [b]; rfl
      rw [w]
      simp only [List.foldl_cons, List.foldl_nil, knownStep, recordReg, reduceCtorEq, ↓reduceIte, h22, Option.map_some, i16]
      congr 1; exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    have w : (wrap42Ops (t%126)).foldl knownStep st .x22 = st .x22 := by
      unfold wrap42Ops; rw [if_neg a, if_neg b] <;> rfl
    rw [w, h22]; congr 2; omega
  all_goals unfold wrap42Ops; split_ifs <;> rfl

theorem bumpValues (t : Nat) (q : Reg) (v : Word) (hv : regValues (t+1) q = some v) :
    (rotate (t % 126)).foldl knownStep (latchRegs t) q = some v := by
  rw [← hv]
  unfold rotate
  rw [List.foldl_append]
  let st := (advance (t % 126)).foldl knownStep (latchRegs t)
  have h22 : st .x22 = some (Z (5351936320+6048*(t/126)+4032*(t%126/84)+1968)) := by
    dsimp only [st]; rw [advance_apply]; rfl
  have h12 : st .x12 = some (Z (5351936320+(96*(t/2)+32*(t%2)))) := by
    dsimp only [st]; rw [advance_apply]; rfl
  rw [wrap42_apply t st q h22 h12]
  cases q
  case x22 => simp [regValues, regStage, origin, Addr.atTile]
  case x10 => contradiction
  case x12 => contradiction
  all_goals dsimp only [st]; rw [advance_apply] <;> rfl
end CommitGolfCandidate.RungD.Tile
