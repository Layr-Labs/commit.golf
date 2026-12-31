import CommitGolfCandidate.RDState
import CommitGolfCandidate.R4CommitLeaf
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
theorem prehash (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (a:RungA.AfterDraw m r s) :
    ∃ u,MRun o s 50333695 u 167774207 16777216 ∧ u.pc=Late.pcAt 81955 ∧ u.getReg .x8=4096 ∧ u.getReg .x18=5905584160 ∧ PreEnv u ∧ State o m r 0 u := by
  have message (i : Index) (j : Nat) (b:j<256) : s.getByte (Z (C_MSG+256*i.val+j))=(m i).extractLsb' (8*j) 8 := by
    have ix:i.val<16777216:=i.isLt
    rw [a.frame _ (by unfold C_MSG;omega) (fun _ _=>Or.inl (by unfold C_MSG Late.rowBase;omega))]
    exact commit_initial_msg_byte m i j b
  obtain ⟨u,go,ip,reg,blocks,frame⟩:=commit_phase1A rfl o m s a.pc a.db a.mode a.msg a.td a.cursor a.width a.kind a.row a.stop a.root message
  have zero (x n : Nat) (b:x+n≤68719476736) (sep:x+n≤4096 ∨ 4096+2^32≤x)
      (away:∀ j<LENGTH/2,x+n≤Late.rowBase+184*j+72 ∨ Late.rowBase+184*j+112≤x) : readBuffer u x n=0 := by
    rw [frame.readBuffer_eq (by omega) sep]
    apply readBuffer_zero_of_bytes;intro j bj
    rw [a.frame _ (by omega) (fun i hi=>by have:=away i hi;omega)]
    apply commit_initial_zero_byte;omega
  have saltread (i : Index) : readBuffer u (Late.sharedSaltAddr i.val) 24=pairSalts r i := by
    have b:i.val<16777216:=i.isLt
    have bounds:Late.rowBase≤Late.sharedSaltAddr i.val ∧ Late.sharedSaltAddr i.val+24≤7650410528:=by unfold Late.sharedSaltAddr Late.rowBase;omega
    rw [frame.readBuffer_eq (by omega) (Or.inr ((by decide : C_MSG+2^32≤Late.rowBase).trans bounds.1))]
    let j:Fin (LENGTH/2):=⟨i.val/2,by change _<8388608;omega⟩
    by_cases even:i.val%2=0
    · have addr:Late.sharedSaltAddr i.val=Late.rowBase+184*j.val+72:=by unfold Late.sharedSaltAddr;dsimp [j];omega
      rw [addr];exact (a.even j).trans (by simp [pairSalts,even,j])
    · have addr:Late.sharedSaltAddr i.val=Late.rowBase+184*j.val+88:=by unfold Late.sharedSaltAddr;dsimp [j];omega
      rw [addr];exact (a.odd j).trans (by simp [pairSalts,even,j])
  have fresh (x n : Nat) (lo:4294971424≤x) (hi:x+n≤5905584160):readBuffer u x n=0 :=
    zero x n (by omega) (Or.inr (by omega)) (fun _ _=>Or.inl (by unfold Late.rowBase;omega))
  refine ⟨u,go,ip,(reg _ (by decide) (by decide)).trans a.msg,(reg _ (by decide) (by decide)).trans a.row,⟨⟨(reg _ (by decide) (by decide)).trans a.mode,(reg _ (by decide) (by decide)).trans a.kind,
      (reg _ (by decide) (by decide)).trans a.width⟩,(reg _ (by decide) (by decide)).trans a.root⟩,
      blocks,saltread,?_,?_,?_,(fun _ _ h=>by omega),(fun _ h=>by omega),(fun _ h=>by omega),?_,?_,?_,?_⟩
  · intro i _;have b:i.val<16777216:=i.isLt
    refine zero _ _ ?_ ?_ ?_ <;> unfold padAddr Late.rowBase
    · omega
    · right;omega
    · intro j _;by_cases e:j=i.val/2 <;> omega
  · intro j _ bj a ha
    unfold stripe Late.rowBase
    refine zero _ _ (by omega) (Or.inr (by omega)) ?_
    intro i _; unfold Late.rowBase; omega
  · intro h lo hi;apply zero <;> first | omega | (intro j _;left;unfold Late.rowBase;omega)
  · intro h lh i bi
    have z:=Late.nodeEnd h i (by omega) bi
    have lim:=Late.levelOffset_mono (a:=h+1) (b:=6) (by omega)
    change Late.levelOffset (h+1)≤1056964896 at lim
    exact fresh _ _ (by unfold Late.nodeAddress;omega) (by omega)
  · intro h p k pad;exact fresh _ _ (by unfold Late.unusedSlotAddr Late.rowAddress;omega) (Late.padValid _ _ _ pad)
  · intro a n lo hi;exact fresh _ _ (by omega) hi
  · intro a n lo hi
    exact zero a n (by omega) (Or.inr (by omega)) (fun j hj=>Or.inr (by
      change j<8388608 at hj
      unfold Late.rowBase
      omega))
end CommitGolfCandidate.RungD.Tile
