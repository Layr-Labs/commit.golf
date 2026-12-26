import CommitGolfCandidate.W64Contract
import CommitGolfCandidate.W64Writer
import CommitGolfCandidate.W64Pairs

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolfCandidate TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def replayHeap (o : Oracle) (td : TD) (xs : List Index) : Nat → BitVec 256 :=
  xs.foldl (fun mem i => Replay.holedGroup (fun n => TwoPermutationPrototype.RV64.projectReply (o.compression (serializedPair td (n-2097152))))
    (Replay.parent o) (Replay.groupOf i) (Replay.pathOf i) mem) (Opening.trapdoorHeap (s:=GroupedOpening.actual) td)

def packBits {w : Nat} (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

private theorem pack_at {w : Nat} (f : Fin w → Bool) (i : Nat) (hi : i<w) :
    (packBits f).getLsbD i=f ⟨i,hi⟩ := by
  simp only [packBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using hi : i<(List.ofFn f).length)]
  simp only [List.getElem_ofFn]

/-- Replay has no access to the original message or key. Untouched high cells are
copied directly, including all full quartet replies and the salt generator key. -/
def virtual (o : Oracle) (td : TD) (p : Positions) : TD :=
  packBits fun b => if b.val/256<4194304 then
    (replayHeap o td (p.sort (· ≤ ·)) (b.val/256)).getLsbD (b.val%256)
    else td.getLsbD b.val

theorem virtual_node (o : Oracle) (td : TD) (p : Positions) (n : Nat) (small : n<4194304) :
    (virtual o td p).extractLsb' (256*n) 256 = replayHeap o td (p.sort (· ≤ ·)) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have bound : 256*n+bit<8*W64.actual.sizes.trapdoor := by change _<40802189312;omega
  simp only [Opening.trapdoorHeap,BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,
    virtual,pack_at _ _ bound,Fin.val_mk,show (256*n+bit)/256=n by omega,small,ite_true,
    show (256*n+bit)%256=bit by omega]

private theorem virtual_high (o : Oracle) (td : TD) (p : Positions) (start len : Nat)
    (lo : 256*4194304 ≤ start) (room : start+len ≤ 40802189312) :
    (virtual o td p).extractLsb' start len=td.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq;intro bit hb
  have b : start+bit<8*W64.actual.sizes.trapdoor := by change _<40802189312;omega
  simp only [BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,virtual,
    pack_at _ _ b,Fin.val_mk,ite_eq_right (show ¬(start+bit)/256<4194304 by omega)]

theorem virtual_high_eq (o : Oracle) (td : TD) (p : Positions) (start len : Nat)
    (lo : 256*4194304 ≤ start) (room : start+len≤40802189312) :
    (virtual o td p).extractLsb' start len=td.extractLsb' start len :=
  virtual_high o td p start len lo room

theorem virtual_reply (o : Oracle) (td : TD) (p : Positions) (g : Nat) (h : g<4194304) :
    Grouped.trapdoorGroupReply (virtual o td p) g=Grouped.trapdoorGroupReply td g := by
  apply virtual_high
  all_goals unfold Grouped.groupReplyOffset Grouped.groupReplyWord Grouped.unitBase Grouped.unitFirst Grouped.cellFirst Grouped.unitStride Grouped.trapdoorBase <;> split <;> omega

theorem virtual_key (o : Oracle) (td : TD) (p : Positions) :
    keyOf (virtual o td p)=keyOf td := virtual_high _ _ _ _ _ (by decide) (by decide)

theorem tagRows (o : Oracle) (m : Message) (k : BitVec 192) (td : TD)
    (v : Retained o m k td) (xs : List Index) (n : Nat) :
    replayHeap o td xs n =
      if xs.any (fun i => decide (Replay.Kept (Replay.groupOf i) (Replay.pathOf i) n)) then
        QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n else Opening.trapdoorHeap (s:=GroupedOpening.actual) td n := by
  let h := QuartetCommit.physicalHeap o m (Grouped.chainSalts o k)
  let rep := fun q => TwoPermutationPrototype.RV64.projectReply (o.compression (serializedPair td (q-2097152)))
  have one (mem : Nat → BitVec 256) (i : Index) :
      Replay.holedGroup rep (Replay.parent o) (Replay.groupOf i) (Replay.pathOf i) mem =
        fun q => if Replay.Kept (Replay.groupOf i) (Replay.pathOf i) q then h q else mem q := by
    apply Replay.physical_group
    intro q inside
    have hi : i.val<16777216 := i.isLt
    unfold Replay.InRow Replay.groupOf at inside
    have pair := pairHeap td o m (Grouped.chainSalts o k)
      (fun g hg => v.replies g hg) (q-2097152) (by omega)
    rwa [show 2097152+(q-2097152)=q by omega] at pair
  have applyGroup : (fun (mem : Nat → BitVec 256) (i : Index) =>
      Replay.holedGroup rep (Replay.parent o) (Replay.groupOf i) (Replay.pathOf i) mem) =
      fun mem i q => if Replay.Kept (Replay.groupOf i) (Replay.pathOf i) q then h q else mem q := by
    funext mem i;exact one mem i
  unfold replayHeap
  change xs.foldl (fun mem i => Replay.holedGroup rep (Replay.parent o) (Replay.groupOf i) (Replay.pathOf i) mem) _ n=_
  exact (congrArg (fun f => xs.foldl f (Opening.trapdoorHeap (s:=GroupedOpening.actual) td) n) applyGroup).trans (Replay.selected_rows _ _ _ _)

end CommitGolfCandidate.W64
