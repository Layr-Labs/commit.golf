import CommitGolfCandidate.D2Words
import CommitGolfCandidate.S5NodeFrame
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Chained (Height Output parentQueries parentDigest storeReply calls)
open S5Machine (nodeAddress rowAddress count srcAddr dstAddr tagStore tagWord TreeState NodeEffect physicalChild)
open S4.Machine (W)
def floorAt (d p : Nat) := 4294971424+S5Machine.levelOffset (d+1)+96*(p/2)+32*(p%2)
def Ceiling := 5905584160
def Fresh (f : Words) (a : Nat) := ∀ i,a≤8*i → 8*i<Ceiling → f i=0
def pending (f : Words) (d p : Nat) (last : Word) :=
  if p=0 then f else put f (floorAt d (p-1)+64) last
theorem dst_floor (d : Height) (p : Nat) : dstAddr d p=floorAt d.val p := by
  unfold dstAddr floorAt;rw [S5Machine.binaryAddress];unfold Late.gapOffset;omega
theorem floor_succ (d p : Nat) : floorAt d (p+1)=floorAt d p+(if p%2=0 then 32 else 64) := by
  unfold floorAt;split <;> omega
theorem end_floor (d : Height) (cut:S5Machine.chained d) :
    floorAt d (count d)≤floorAt (d.val+1) 0 := by
  have bound:S5Machine.levelOffset (d.val+2)=S5Machine.levelOffset (d.val+1)+96*S5Machine.levelCount (d.val+2):=
    S5Machine.level_adjacent _ (by change d.val+1<24;unfold S5Machine.chained at cut;omega)
  have next: S5Machine.levelCount (d.val+2)=(count d+1)/2 := by
    have valid:∀ h : Height,S5Machine.chained h → S5Machine.levelCount (h.val+2)=(count h+1)/2:=by decide +kernel
    exact valid _ cut
  unfold floorAt;rw [show d.val+1+1=d.val+2 by omega,bound,next];omega
theorem range (d : Height) (p : Nat) (cut:S5Machine.chained d) (inside:p<count d) :
    srcAddr d p+96≤floorAt d p ∧ floorAt d p+96≤Ceiling ∧ floorAt d p%8=0 := by
  have ordering:=S5Machine.row_disjoint d.val p p d.isLt inside
  have aligned:=S5Machine.aligned_node (d.val+1) p
  have lim:S5Machine.nodeAddress (d.val+1) p+96≤Ceiling:=by
    have ld:S5Machine.levelOffset (d.val+1)≤1073742912:=
      S5Machine.levelOffset_mono (a:=d.val+1) (b:=24) (by have:=d.isLt;omega)
    have low:8≤d.val:=cut.1
    have pp : count d≤21846:=(show ∀ h:Height,S5Machine.chained h → count h≤21846 by decide) d cut
    rw [S5Machine.binaryAddress];unfold Late.gapOffset Ceiling;omega
  rw [←dst_floor]
  exact ⟨ordering,lim,aligned⟩
def reply (o : Oracle) (d : Height) (p : Nat) (ghost : MachineState) (j : Nat) : Output :=
  o.compression ((parentQueries o.compression d (physicalChild ghost d.val p 0) (physicalChild ghost d.val p 1) j).getLastD 0)
def nextGhost (o : Oracle) (d : Height) (p : Nat) (ghost : MachineState) :=
  S5Machine.store (tagStore ghost (srcAddr d p) (tagWord d 0)) (dstAddr d p) (storeReply d (reply o d p ghost (calls d-1)))
def tagged (d : Height) (p : Nat) (ghost : MachineState) :=
  put (words ghost) (srcAddr d p+64) (tagWord d 0)
theorem tagFresh {d p ghost} (cut:S5Machine.chained d) (hp:p<count d) (fresh:Fresh (words ghost) (floorAt d p)) :
    Fresh (tagged d p ghost) (floorAt d p) := by
  intro i lo hi;unfold tagged put
  have range:=(range d p cut hp).1
  rw [if_neg (by omega)];exact fresh i lo hi
theorem ghostModel (o : Oracle) (d : Height) (p : Nat) (ghost : MachineState) (cut:S5Machine.chained d) (hp:p<count d) :
    Models (nextGhost o d p ghost) (digest (tagged d p ghost) (dstAddr d p) (storeReply d (reply o d p ghost (calls d-1)))) := by
  obtain ⟨src,_,dst,al⟩:=S5Machine.buffers hp
  exact (((Models.start ghost).word (srcAddr d p+64) _ (by change srcAddr d p+96≤2^36 at src;omega)).reply _ _ al dst)
theorem ghostEffect (o : Oracle) (d : Height) (p : Nat) (s : MachineState) (cut:S5Machine.chained d) (hp:p<count d) :
    NodeEffect o.compression d p s (nextGhost o d p s) := by
  have src:=S5Machine.buffers hp
  constructor
  · unfold nextGhost;refine (S5Machine.store_read _ (dstAddr d p) _).trans ?_
    unfold S5Machine.nodeHash;refine Eq.trans ?_ (if_neg (show d.val≠0 by have:=cut.1;omega)).symm
    have height:S5.height d.val=d:=Fin.ext (Nat.mod_eq_of_lt d.isLt)
    rw [height];rfl
  · intro a n fit away tag
    exact ((S5Machine.store_outside _ _ _ src.2.2.1) _ _ fit away).trans
      ((S5Machine.tag_outside _ _ _ src.2.1 src.1) _ _ fit (tag cut).1)
theorem ghostFresh (o : Oracle) (d : Height) (p : Nat) (s : MachineState) (cut:S5Machine.chained d) (hp:p<count d)
    (orig:Fresh (words s) (floorAt d p)) : Fresh (words (nextGhost o d p s)) (floorAt d (p+1)) := by
  intro i bound hi
  have step:=floor_succ d.val p
  have lo:floorAt d p+32≤8*i:=by split at step <;> omega
  have ok:i<2^33:=by unfold Ceiling at hi;omega
  rw [ghostModel o d p s cut hp i ok,digest,dst_floor,if_neg (by omega)]
  exact tagFresh cut hp orig i (by omega) hi
structure State (o : Oracle) (base : Nat→Output) (salt : MachineState) (d : Height) (p : Nat) (s : MachineState) : Prop where
  witness : ∃ (ghost : MachineState) (last : Word),
    TreeState o.compression base salt d.val ghost ∧ S5Machine.doneRows o.compression base d.val p ghost ∧
    Fresh (words ghost) (floorAt d p) ∧ Models s (pending (words ghost) d.val p last)
end CommitGolfCandidate.RungD.Stream
