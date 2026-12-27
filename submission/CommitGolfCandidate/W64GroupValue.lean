import CommitGolfCandidate.W64GroupWalk

namespace CommitGolfCandidate.W64.Group
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg Node Cells
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] readBuffer writeBits execute

def arena (g : Nat) := 8*treeWord g
def unitAddr (g n : Nat) := 8*(replyStart g+256*(n-32))

structure View (s : MachineState) (g : Nat) (pairs : Nat → BitVec 512) (bank : Nat → BitVec 256) : Prop where
  cells : CellView s (arena g) bank
  pairsAt : ∀ n, 32≤n → n<64 → readBuffer s (unitAddr g n) 64 = pairs n

private theorem outAddr (g : Nat) (op : Op) :
    8*treeWord (g+dst op)=cellAddr (arena g) (dst op) := by unfold arena cellAddr treeWord;omega

theorem width_eq (o : Oracle) (g n r d : Nat) (left right : BitVec 256)
    (lo : 65536≤g) (hi : g<131072) (pos : 0<n) (top : n<32) :
    project (.parent n r d) (o.compression (right ++ left))=Replay.parent o (indexAt g n) left right := by
  unfold Replay.parent
  by_cases root : n=1
  · subst n
    exact (node_keep_238 (node:=indexAt g 1) (by simpa [indexAt] using hi) _).symm
  · have low : 2^17 ≤ indexAt g n := by unfold indexAt;split_ifs <;> dsimp only <;> omega
    have high : indexAt g n<2^21 := by unfold indexAt;split_ifs <;> dsimp only <;> omega
    apply Eq.trans _ (node_keep_240 low high _).symm
    cases n with
    | zero => omega
    | succ n => cases n with | zero => contradiction | succ => rfl

theorem one_view (o : Oracle) (g l : Nat) (prev : Option Op) (op : Op) (s : MachineState)
    (pairs : Nat → BitVec 512) (bank : Nat → BitVec 256) (lo : 65536≤g) (hi : g<131072)
    (r : Entry s g l prev) (ok : valid l prev op=true) (shape : inRange op) (zone : Space l (dst op)) (v : View s g pairs bank) :
    View (applyRow o s g l prev op) g pairs (step (fun n => o.compression (pairs n))
      (fun n => Replay.parent o (indexAt g n)) bank op) := by
  let y := o.compression (ask s g op)
  let t := respond s g l prev op y
  have write := response_mem s g l prev op y hi shape r ok
  have frame := row_effect s g l prev op y hi shape r ok zone
  have mem : t.mem = (writeBits s (BitVec.ofNat 64 (cellAddr (arena g) (dst op))) (project op y)).mem := by
    simpa only [parentWritten,wordAddress,outAddr] using write
  constructor
  · apply record_step v.cells op (dst_lt _ shape)
    apply mem.trans
    cases op with
    | pair n d =>
      obtain ⟨low,high,_⟩ := shape
      have eq : ask s g (.pair n d)=pairs n := v.pairsAt n low high
      dsimp only [y,project]
      rw [eq]
    | parent n rr d =>
      obtain ⟨pos,top,small,_⟩ := shape
      have eq := v.cells.pair (j:=rr) small
      have a : ask s g (.parent n rr d)=bank (rr+1) ++ bank rr := by
        change readBuffer s (8*treeWord (g+rr)) 64=_
        rw [show 8*treeWord (g+rr)=cellAddr (arena g) rr by unfold arena cellAddr treeWord;omega]
        exact eq
      dsimp only [y];rw [a,width_eq o g n rr d _ _ lo hi pos top]
  · intro n low high
    have eq := frame.outside (unitAddr g n) 64 (by
      unfold unitAddr replyStart unitBase unitStride unitFirst cellFirst;omega) (above hi (by
      unfold unitAddr replyStart unitBase unitStride unitFirst cellFirst;omega))
    exact eq.trans (v.pairsAt _ low high)

theorem walk_view (o : Oracle) (g l : Nat) (prev : Option Op) (ops : List Op) (s : MachineState)
    (pairs : Nat → BitVec 512) (bank : Nat → BitVec 256) (lo : 65536≤g) (hi : g<131072)
    (r : Entry s g l prev) (ok : block l prev ops=true) (shape : ∀ op∈ops,inRange op) (zones : ∀ op∈ops, Space l (dst op)) (v : View s g pairs bank) :
    View (fixed o g l prev ops s) g pairs (ops.foldl (step (fun n => o.compression (pairs n))
      (fun n => Replay.parent o (indexAt g n))) bank) := by
  induction ops generalizing s prev bank with
  | nil => exact v
  | cons op more ih =>
    simp only [block,Bool.and_eq_true] at ok
    obtain ⟨one,tail⟩ := ok
    exact ih (some op) _ _ (response_entry _ _ _ _ _ _ r one) tail (fun a h => shape a (by simp [h])) (fun a h => zones a (by simp [h]))
      (one_view o g l prev op s _ _ lo hi r one (shape op (by simp)) (zones op (by simp)) v)

end CommitGolfCandidate.W64.Group
