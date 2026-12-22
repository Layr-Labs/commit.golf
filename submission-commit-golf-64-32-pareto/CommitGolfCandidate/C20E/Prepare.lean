import CommitGolfCandidate.C20E.Prefix
import CommitGolfCandidate.C20E.Length
import CommitGolfCandidate.C20E.Advance
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C18Machine
set_option maxHeartbeats 2700000

/-- All preconditions of the record loop follow from the trusted input,
the two checker prefix loops and the exact layout computation. -/
theorem prepare (o : Oracle) (m : Message) (p : Positions) (z : CompleteSaltTape120)
    (pos : 0 < p.card) :
    ∃ t, Reach o (checkStart (honestCheckInput o m p z)) t [] ∧
      Loop o m p z (ordered p) [] t 0 proofBase (8*slowBase (payload (tree o m z) p z)) := by
  let x := honestCheckInput o m p z
  let f := tree o m z
  have wire : x.commitment = f 1 ∧ x.proof = encodeFields (payload f p z) := honest_wire o m z p pos
  obtain ⟨u,r,a,scan,mem⟩ := mark_scan o x pos
  have sc : ScanState p.card (encodeFields (payload f p z)).length (sortedGroups p) (frontier p) u := by
    rw [← wire.2];exact scan
  obtain ⟨t,rt,at',tm,c,x14,x18,x16,x20,x21⟩ := lengths o a sc
  have high : C19B.Op.high (checkStart x) t :=
    fun b hb => (congrFun tm b).trans (mem b hb)
  have len : (ordered p).length = p.card := by simp [ordered]
  have empty : EmptyFlags t := by
    intro n hn
    have e : t.getByte (bv (512+n)) = u.getByte (bv (512+n)) := by
      unfold MachineState.getByte MachineState.getMem;rw [tm]
    exact e.trans (sc.empty n hn)
  have marks : C19B.Op.Marks t (sortedGroups p) := by
    intro d n hd b
    have eq : C19B.Op.flag t n = C19B.Op.flag (shadow u) n := by
      unfold C19B.Op.flag C19B.mb MachineState.getByte MachineState.getMem;rw [tm];rfl
    exact eq.trans (sc.core.regs.flags d n hd b)
  have root : nw t 4294971392 4 = (f 1).toNat := by
    exact (nw_congr (s := checkStart x) (fun k hk =>
      upper_words high _ (by omega) (by omega))).trans
      ((commitment_word x).trans (congrArg BitVec.toNat wire.1))
  have init : Decoder t proofBase (8*slowBase (payload f p z)) (payload f p z) :=
    (honest_decoder o m z p pos).2.move fun n _ hi lo =>
      upper_words high _ (by unfold proofBase at lo;omega) (by omega)
  refine ⟨t,r.trans rt,?_,c,x14,x18,?_,x20,x21,sc.core.values.congr tm,init,⟨marks,root⟩,
    incoming_init o m p z high,by omega,⟨?_,?_⟩,?_ ,fun h => absurd h (Nat.not_lt_zero _)⟩
  · rw [len,ite_eq_right pos.ne'];exact at'
  · rw [len];exact x16
  · intro n hn hi
    have zero := empty (n-512) (by omega)
    rw [show 512+(n-512)=n by omega] at zero
    simp [flagAt,zero]
  · simp
  · intro n;simp only [sortedGroups,ordered,List.mem_map,Function.comp_apply,List.not_mem_nil,false_or]

theorem through_records (o : Oracle) (m : Message) (p : Positions) (z : CompleteSaltTape120)
    (pos : 0 < p.card) :
    ∃ t L A Q, Reach o (checkStart (honestCheckInput o m p z)) t L ∧
      Bordered t (tree o m z) p A Q 8192 (frontier p) := by
  obtain ⟨u,r,loop⟩ := prepare o m p z pos
  obtain ⟨t,L,A,Q,rt,end'⟩ := records_run (advance_run o) pos loop
  exact ⟨t,_,A,Q,r.trans rt,end'⟩

end C20E
