import CommitGolfCandidate.S16Replay
namespace CommitGolfCandidate.S16.Replay
open CommitGolf OracleComp Chained.Replay
open Late (Digest)
open S5.Replay (Code rows widen done foreach foreach_mem map_inputs)
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
def allRecords (v : Auth.View) (data : Nat→Nat→Nat→Digest) (n : Nat) : Code (n*25) Unit :=
  widen (foreach (fun r=>S5.Replay.map (fun _=>()) (recordCode (v.idx r) (Auth.path v r (data r)) top)) (List.range n))
    (by rw [List.length_range];exact le_rfl)
def replay (x : CheckInput) : Code (2^31) Unit :=
  let v:=readView x
  if x.positions.card=BATCH then widen (S5.Replay.join (recover v) (fun data=>allRecords v data 128)) (by decide)
  else widen (allRecords v v.siblings x.positions.card) (by
    have mx:x.positions.card≤LENGTH:=by simpa using Finset.card_le_univ x.positions
    change x.positions.card≤16777216 at mx;omega)
theorem recorded {H : Compression} {v : Auth.View} {data : Nat→Nat→Nat→Digest} {k r : Nat} (real : r<k) {q : Late.Block}
    (read : q∈pathInputs H (v.idx r) (Auth.path v r (data r)) top) : q∈(allRecords v data k).inputs H := by
  apply foreach_mem (fun r=>S5.Replay.map (fun _=>()) (recordCode (v.idx r) (Auth.path v r (data r)) top)) (List.range k) H (List.mem_range.mpr real)
  rw [map_inputs,(recordSpec ..).2];exact read
attribute [local irreducible] allRecords recover recordCode
theorem replayValid (o : Oracle) (x : CheckInput) (valid : wireValid o.compression x) (i : Index) (present : i∈x.positions) :
    Nonempty (PathEvidence o.compression x i present (rows o.compression ((replay x).inputs o.compression))) := by
  let H:=o.compression
  let v:=readView x
  obtain ⟨r,inside,index,entry⟩:=S4.selected x i present
  change v.idx r=i at index
  change v.entry r=x.values ⟨i,present⟩ at entry
  have witness (d : Nat→Nat→Nat→Digest) (root : Auth.recordAt H v r top (d r)=x.commitment)
      (read : ∀ q∈pathInputs H (v.idx r) (Auth.path v r (d r)) top,q∈(replay x).inputs H) :
      Nonempty (PathEvidence H x i present (rows H ((replay x).inputs H))) := by
    refine ⟨⟨Auth.path v r (d r),entry,index ▸ root,?_⟩⟩
    intro a ha;rw [←index] at ha;exact List.mem_map.mpr ⟨a,read a ha,rfl⟩
  by_cases batch:x.positions.card=BATCH
  · have row:r<128:=by rw [batch] at inside;exact inside
    let data:=(recover v).value H
    have peq (n : Nat) (lo : n<top) : data r n=Auth.batchPeers H v r n:=funext fun k=>recover_value H v r n k lo
    have accept:=((if_pos batch).mp valid).2
    apply witness data ((Auth.record_congr H v r top _ _ peq).trans (Auth.batchImpliesRoot H v x.commitment accept r row))
    intro q member;unfold replay;rw [if_pos batch];exact List.mem_append_right _ (recorded row member)
  · have ordinary:=((if_neg batch).mp valid).2
    apply witness v.siblings (ordinary r inside)
    intro q member;unfold replay;rw [if_neg batch];exact recorded inside member

theorem binding_of_checker {machine : Scheme}
    (law : ∀ (o : Oracle) (x : CheckInput),(o.eval (machine.check x.commitment x.positions x.values x.proof)).1=true → wireValid o.compression x) : machine.Binding := by
  apply S16.binding
  refine ⟨fun x=>(replay x).program,fun x=>(replay x).cost,?_⟩
  intro o x ok r reach i present
  rw [(replay x).correct o,support_pure,Set.mem_singleton_iff] at reach
  subst r;exact replayValid o x (law o x ok) i present
end CommitGolfCandidate.S16.Replay
