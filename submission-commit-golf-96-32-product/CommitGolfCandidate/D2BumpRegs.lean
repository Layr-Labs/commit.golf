import CommitGolfCandidate.D2BumpSites
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
theorem bumpValues (t : Nat) (q : Reg) :
    (rotate (wrap t)).foldl knownStep (regValues t) q=regValues (t+1) q := by
  have moved (base stride off : Nat) : some (Z (base+stride*t+off)+Z stride) = some (Z (base+stride*(t+1)+off)) := by
    congr 1;exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by ring))
  by_cases w:t%42=41
  · rw [show wrap t=true from decide_eq_true w]
    cases q
    case x21=>exact moved 4096 24576 2048
    case x23=>exact moved 4096 24576 6144
    case x1=>exact moved 4096 24576 10240
    case x3=>exact moved 4096 24576 14336
    case x4=>exact moved 4096 24576 18432
    case x14=>exact moved 4096 24576 22528
    case x24=>exact moved 5905584160 8832 1472
    case x25=>exact moved 5905584160 8832 4416
    case x27=>exact moved 5905584160 8832 7360
    case x22=>
      change some (Z (5351936320+2016*(t/42)+0)+Z 2016)=some (Z (5351936320+2016*((t+1)/42)+0))
      congr 1;exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    case x29=>
      change some (Z (5335159072+4032*(t/42)+2016)+Z 4032)=some (Z (5335159072+4032*((t+1)/42)+2016))
      congr 1;exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    all_goals rfl
  · rw [show wrap t=false from decide_eq_false w]
    cases q
    case x21=>exact moved 4096 24576 2048
    case x23=>exact moved 4096 24576 6144
    case x1=>exact moved 4096 24576 10240
    case x3=>exact moved 4096 24576 14336
    case x4=>exact moved 4096 24576 18432
    case x14=>exact moved 4096 24576 22528
    case x24=>exact moved 5905584160 8832 1472
    case x25=>exact moved 5905584160 8832 4416
    case x27=>exact moved 5905584160 8832 7360
    case x22=>
      change some (Z (5351936320+2016*(t/42)+0))=some (Z (5351936320+2016*((t+1)/42)+0))
      rw [show (t+1)/42=t/42 by omega]
    case x29=>
      change some (Z (5335159072+4032*(t/42)+2016))=some (Z (5335159072+4032*((t+1)/42)+2016))
      rw [show (t+1)/42=t/42 by omega]
    all_goals rfl
end CommitGolfCandidate.RungD.Tile
