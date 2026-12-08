import CommitGolfCandidate.R1bOpenTail
import CommitGolfCandidate.R1bWire

namespace CommitGolfCandidate.R1b.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Machine TwoPermutationPrototype
open R1bPC (pcAt)

def tailSteps (n len : Nat) : Nat := if n≠128 then 8 else if len≤67744 then 11 else if len=67840 then 1954 else 1958

structure Finished (ps : Positions) (xs : Proof) (s t : MachineState) : Prop where
  run : ∀ fuel coins, execute (Code.image .opening) (tailSteps ps.card xs.length+fuel) s coins =
    pure ⟨.success,t,3+extra ps.card xs.length,0⟩
  len : t.getReg .x11=W (Hybrid.wireProof ps xs).length
  bytes : ∀ i, i<(Hybrid.wireProof ps xs).length →
    byte t (proofBase+i)=Carry.read (Hybrid.wireProof ps xs) i

theorem finish (ps : Positions) (xs : Proof) (s : MachineState) (pc : s.pc=pcAt 664)
    (nr : s.getReg .x16=W ps.card) (nb : ps.card<2^64) (lr : s.getReg .x11=W xs.length)
    (lb : xs.length<2^64) (base : s.getReg .x20=W proofBase)
    (contents : ∀ i, i<xs.length ∨ i<67840 → byte s (proofBase+i)=Carry.read xs i)
    (max : ps.card=128 → xs.length≤67840)
    (layout : ps.card=128 → ∃ count : Nat, xs.length=64000+30*count) : ∃ t,Finished ps xs s t := by
  obtain ⟨u,rt⟩:=route ps.card xs.length s pc nr nb lr lb base
  by_cases packing : packNow ps.card xs.length
  · have cond : ps.card=128 ∧ 67744<xs.length := of_decide_eq_true packing
    have batch : ps.card=BATCH:=cond.1
    have after:=rt.packet packing
    have addr:=rt.pc
    rw [if_pos packing] at addr
    have origLen : u.getReg .x11=W xs.length := rt.length.trans lr
    obtain ⟨q,prep⟩:=prepare u xs.length addr after origLen lb
    obtain ⟨v,m,ip,run⟩:=Codec.realCodec false q prep.pc prep.packet
    have lv : v.getReg .x11=W xs.length := (m.keep .x11 (by decide)).trans (prep.length.trans origLen)
    obtain ⟨w,tagged,wpc,wlen,wrote⟩:=tagRun v xs.length (max cond.1) cond.2 (layout cond.1) ip lv
      ((m.keep .x18 (by decide)).trans prep.tag) ((m.keep .x19 (by decide)).trans prep.low)
    let t:=packedHaltState w
    let tag:=BitVec.ofNat 8 ((xs.length-64000)/30)
    have eqf (j : Nat) (hj : j<67840) : Codec.original u j=Carry.read xs j := by
      change byte u _=_
      rw [show byte u (proofBase+j)=byte s (proofBase+j) by simp only [byte,MachineState.getByte,MachineState.getMem,rt.memory]]
      exact contents j (Or.inr hj)
    have observed (i : Nat) (hi : i<67744) :
        byte v (proofBase+i) = Carry.packedAt (if xs.length=67840 then Carry.read xs else Carry.partialSource (Carry.read xs)) i := by
      have actual:=m.memory.atByte i (by omega)
      rw [Carry.encoded] at actual
      apply actual.trans
      refine Codec.packed_agrees _ _ ?_ i hi
      intro j hj
      rw [prep.bytes j hj]
      by_cases full : xs.length=67840
      · simp only [if_pos full];exact eqf j hj
      · simp only [if_neg full,Carry.partialSource]
        by_cases first : j=67836
        · simpa only [if_pos first] using eqf 67742 (by decide)
        by_cases second : j=67837
        · simpa only [if_neg first,if_pos second] using eqf 67743 (by decide)
        simpa only [if_neg first,if_neg second] using eqf j hj
    refine ⟨t,⟨?_,?_,?_⟩⟩
    · intro fuel coins
      have chain:=(((rt.run.trans prep.run).trans run).trans tagged) (3+fuel) coins
      simp only [if_pos packing] at chain
      by_cases full : xs.length=67840
      all_goals
        simp only [if_neg (not_not_intro cond.1),if_pos packing,prepareCost,full,ite_true,ite_false,
          Codec.bodySteps,Bool.false_eq_true] at chain
        rw [tailSteps,if_neg (not_not_intro cond.1),if_neg (Nat.not_le.mpr cond.2)]
      · rw [if_pos full,show 1954+fuel=3+fuel+(6+5+1935+5) by omega,chain,packedHalt w wpc]
        simp [extra,cond.1,Nat.not_le.mpr cond.2,full,Execution.charge,t]
      · rw [if_neg full,show 1958+fuel=3+fuel+(6+9+1935+5) by omega,chain,packedHalt w wpc]
        simp [extra,cond.1,Nat.not_le.mpr cond.2,full,Execution.charge,t]
    · change w.getReg .x11=_
      rw [wlen]
      by_cases full : xs.length=67840 <;>
        simp [Hybrid.wireProof,batch,Carry.batchEncode,Nat.not_le.mpr cond.2,full,Carry.packed_length]
    · intro i hi
      have bound:=Hybrid.wireBound ps xs batch
      change byte w (proofBase+i)=_
      rw [wrote _ (by unfold proofBase; omega)]
      by_cases full : xs.length=67840
      · have wire : Hybrid.wireProof ps xs = Carry.packed xs := by
          simp only [Hybrid.wireProof,if_pos batch,Carry.batchEncode,if_neg (Nat.not_le.mpr cond.2),if_pos full]
        rw [wire,Carry.packed_length] at hi
        rw [wire,tagOffset,if_pos full,if_neg (by omega),Carry.packed_byte _ _ hi]
        simpa only [if_pos full] using observed i hi
      · have wire : Hybrid.wireProof ps xs = Carry.partialPacked xs ++ [tag] := by
          simp only [Hybrid.wireProof,if_pos batch,Carry.batchEncode,if_neg (Nat.not_le.mpr cond.2),if_neg full,tag]
        rw [wire] at hi ⊢
        simp only [List.length_append,Carry.partialPacked_length,List.length_singleton] at hi
        by_cases before : i<67742
        · rw [tagOffset,if_neg full,if_neg (by omega)]
          have eq := observed i (by omega)
          rw [if_neg full] at eq
          apply eq.trans
          change _=((Carry.partialPacked xs++[tag])[i]?).getD 0
          rw [List.getElem?_append_left (show i<(Carry.partialPacked xs).length by simpa)]
          exact (Carry.read_range (Carry.packedAt (Carry.partialSource (Carry.read xs))) i 67742 before).symm
        · have last : i=67742 := by omega
          subst i
          simp [tagOffset,full,Carry.read,List.getElem?_append,tag]
  · have bypass : Hybrid.wireProof ps xs=xs := by
      unfold Hybrid.wireProof
      split
      · rename_i same
        have b : ps.card=128 := same
        have h : xs.length≤67744 := by by_contra! e;exact packing (decide_eq_true ⟨b,e⟩)
        simp [Carry.batchEncode,h]
      · rfl
    have returnAt:=rt.pc
    rw [if_neg packing] at returnAt
    refine ⟨haltState u,⟨?_,?_,?_⟩⟩
    · intro fuel coins
      have chain:=rt.run (4+fuel) coins
      simp only [if_neg packing] at chain
      by_cases batch : ps.card=128
      · have short : xs.length≤67744 := by by_contra! e;exact packing (decide_eq_true ⟨batch,e⟩)
        simp only [batch,ne_self_iff_false,ite_false,if_pos short] at chain
        rw [tailSteps,if_neg (not_not_intro batch),if_pos short,show 11+fuel=4+fuel+7 by omega,chain,halt u returnAt]
        simp [extra,batch,short,Execution.charge]
      · simp only [if_pos batch] at chain
        rw [tailSteps,if_pos batch,show 8+fuel=4+fuel+4 by omega,chain,halt u returnAt]
        simp [extra,batch,Execution.charge]
    · rw [bypass];exact rt.length.trans lr
    · rw [bypass];intro i hi
      change byte u (proofBase+i)=_
      have eq : byte u (proofBase+i)=byte s (proofBase+i) := by simp only [byte,MachineState.getByte,MachineState.getMem,rt.memory]
      exact eq.trans (contents i (Or.inl hi))
end CommitGolfCandidate.R1b.Opening
