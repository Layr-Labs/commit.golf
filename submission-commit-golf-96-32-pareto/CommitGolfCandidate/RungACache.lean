import CommitGolfCandidate.R4Header
import CommitGolfCandidate.LateCachedTree
import CommitGolfCandidate.RungAInterface
namespace CommitGolfCandidate.RungA.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
set_option Elab.async false
set_option maxHeartbeats 1200000
def Levels (H : Compression) (base : Nat→Digest) (d : Nat) (s : MachineState) :=
  ∀ h,6≤h → h≤d → ∀ i<levelCount h, readBuffer s (nodeAddress h i) 32=treeNode H base h i
theorem bounds (h i : Nat) (lo : 4≤h) (hi : h≤24) (valid : i<levelCount h) :
    5301604576≤nodeAddress h i ∧ nodeAddress h i+32≤5368714368 := by
  have start:=levelOffset_mono (a:=4) (b:=h) lo
  change 1006633152≤levelOffset h at start
  constructor
  · unfold nodeAddress;omega
  · by_cases last : h=24
    · subst h;change i<1 at valid;have e : i=0:=by omega
      subst i;decide
    · have next:=nodeEnd h i (by omega) valid
      have end_:=levelOffset_mono (a:=h+1) (b:=24) (by omega)
      change levelOffset (h+1)≤1073742912 at end_;omega
end CommitGolfCandidate.RungA.Upper
