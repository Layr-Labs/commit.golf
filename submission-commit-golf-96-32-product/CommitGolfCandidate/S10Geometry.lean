import CommitGolfCandidate.S10Schedule
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)

theorem binaryWord (g lo j : Nat) (bg : g<2) (bl : lo<128) (bj : j<7) :
    slotWord (1024*g+8*lo+j)= rowAddress (7*g+j+1) (lo/2^(j+1))+32*(1-(lo/2^j)%2) := by
  unfold slotWord
  rw [if_pos (by omega),show (1024*g+8*lo+j)/1024=g by omega,
    show (1024*g+8*lo+j)%8=j by omega,if_neg (by omega),show (1024*g+8*lo+j)%1024/8=lo by omega]

theorem holeValue (i c : Nat) (hc : c<3) :
    slotWord (holeSlot i c)=holeWord (i%6+6*c) := by
  have k : holeSlot i c<2048:=by unfold holeSlot;omega
  unfold slotWord;rw [if_pos k];dsimp only
  rw [if_pos (by unfold holeSlot;omega),show holeSlot i c/8=i%6+6*c by unfold holeSlot;omega]

private theorem bigWord (i h : Nat) (bh : h<14) :
    slotWord (virtualSlot i (h+3))=
    rowAddress (h+1) ((blockIndex i (group h)%128)/2^(part h+1))+
      32*(1-((blockIndex i (group h)%128)/2^(part h))%2) := by
  simp only [virtualSlot,show ¬h+3=1 by omega,show ¬h+3=2 by omega,show ¬h+3=17 by omega,ite_false,Nat.add_sub_cancel,Nat.mod_eq_of_lt bh]
  unfold tableRow
  rw [binaryWord (group h) (blockIndex i (group h)%128) (part h) (by unfold group;omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  rw [show 7*group h+part h=h by unfold group part;omega]

theorem sourceEq (i : Index) (q : Nat) (bq : q<17) : logicalSource i.val q=targetAddr i q := by
  by_cases z:q=0
  · subst q
    rw [logicalSource,if_pos rfl,show virtualSlot i.val 1=holeSlot i.val 0 from rfl,holeValue _ _ (by decide)]
    simp only [targetAddr,if_pos,sharedSaltAddr,holeWord,rowBase];split <;> omega
  by_cases bottom:q<3
  · have eqv : q=1 ∨ q=2:=by omega
    rw [logicalSource,if_neg z,if_pos bottom]
    rcases eqv with rfl|rfl
    · rw [show virtualSlot i.val (if 1=1 then 2 else 17)=holeSlot i.val 1 from rfl,holeValue _ _ (by decide)]
      simp only [targetAddr,peerIndex,peerLane,leafAddr,holeWord,childPos,nodeIndex,span,radix,if_neg (show ¬1=0 by decide),if_pos (show 1<3 by decide),
        show ¬(1:Nat)=2 by decide,ite_true,ite_false,show (1:Nat)-2=0 by rfl,pow_zero]
      have hi:=i.isLt
      have e1 : (i.val%6+6*1)%6=i.val%6:=by omega
      have sp : ∀ x,rowBase-440+92*i.val+(x+512-92*(i.val%6))=rowBase+72+552*(i.val/6)+x:=by intro x;unfold rowBase;omega
      simp only [e1]
      split_ifs <;> (try rw [sp]) <;> omega
    · rw [show virtualSlot i.val (if 2=1 then 2 else 17)=holeSlot i.val 2 from rfl,holeValue _ _ (by decide)]
      simp only [targetAddr,peerIndex,peerLane,leafAddr,holeWord,childPos,nodeIndex,span,radix,if_neg (show ¬2=0 by decide),if_pos (show 2<3 by decide),
        ite_true,ite_false,show (2:Nat)-2=0 by rfl,pow_zero]
      have hi:=i.isLt
      have e1 : (i.val%6+6*2)%6=i.val%6:=by omega
      have sp : ∀ x,rowBase-440+92*i.val+(x+512-92*(i.val%6))=rowBase+72+552*(i.val/6)+x:=by intro x;unfold rowBase;omega
      simp only [e1]
      split_ifs <;> (try rw [sp]) <;> omega
  let h:=q-3
  have b:h<14:=by dsimp [h];omega
  have e:q=h+3:=by dsimp [h];omega
  rw [logicalSource,if_neg z,if_neg bottom,show virtualSlot i.val q=virtualSlot i.val (h+3) by rw [←e],bigWord _ _ b,e]
  let u : Fin 14:=⟨h,b⟩
  change rowAddress (u.val+1) ((blockIndex i.val (group u.val)%128)/2^(part u.val+1))+
    32*(1-((blockIndex i.val (group u.val)%128)/2^(part u.val))%2)+high i.val ((u.val+3)-3)=targetAddr i (u.val+3)
  clear_value u
  fin_cases u <;> simp [rowAddress,targetAddr,peerLane,nodeIndex,childPos,span,radix,high,part,group,blockIndex] <;> omega

end CommitGolfCandidate.S10
