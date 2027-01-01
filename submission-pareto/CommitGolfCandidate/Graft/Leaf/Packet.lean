import CommitGolfCandidate.Graft.Leaf.Kernel
import CommitGolfCandidate.Graft.Leaf.CommitImage
import CommitGolfCandidate.TwoPermutationProductionLeaf
import CommitGolfCandidate.TwoPermutationPackedLeafOps

namespace CommitGolfCandidate.Graft.Leaf
open TwoPermutationPrototype
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def msgWord (i : Nat) := 512+32*i
def groupBuffer (i : Nat) := msgWord (i-rank i)-15
/-- Key block K = T, the first 200 bytes of the (otherwise unused) salt tape region: the counter word, then the
24-byte key, zeros after (as in the quartet layout of 2a19be00). -/
def keyWord : Nat := gLeafSalt 0
def cursor (i : Nat) := gLeafDest (128*(i/128))+256
def sourceWord (i : Nat) := groupBuffer i+2*(rank i-1)

def plan (i : Nat) : List Action :=
  let m := msgWord i
  let n := i%4096
  [.offset .x12 .x10 (-32) (m-4),.perm m (m-4)] ++
  (if rank n=0 then
    [.store .x24 .x10 0 (keyWord),.offset .x12 .x10 (-120) (m-15),
     .offset .x10 .x24 0 (keyWord),.perm (keyWord) (m-15)] ++
    (if n%4096=4092 then [] else
      [.load .x14 .x12 128 (m-15+16),.load .x15 .x12 136 (m-15+17),
       .load .x16 .x12 144 (m-15+18),.load .x17 .x12 152 (m-15+19)]) ++
    [.offset .x10 .x12 176 (m+7),.store .x10 .x10 0 (m+7)]
  else [.offset .x10 .x10 56 (m+7),.store .x10 .x10 0 (m+7)] ++
     (if rank n≤8 then [.load .x31 .x12 (sourceImm n) (sourceWord i),.store .x10 .x31 8 (m+8),
                        .load .x31 .x12 (sourceImm n+8) (sourceWord i+1),.store .x10 .x31 16 (m+9)]
      else if rank n=9 then [.store .x10 .x14 8 (m+8),.store .x10 .x15 16 (m+9)]
      else [.store .x10 .x16 8 (m+8),.store .x10 .x17 16 (m+9)])) ++
  [.offset .x12 .x20 (heapImm n) (gLeafDest i),.perm (m+7) (gLeafDest i),
   .offset .x10 .x10 200 (msgWord (i+1))] ++
  (if rebase n then [.add .x20 .x20 .x7 (cursor (i+1))] else [])

theorem plan_words (i : Nat) : (plan i).map Action.op=packet (i%4096) := by
  unfold plan packet;dsimp only
  split_ifs <;> rfl

theorem plan_fetch (i : Nat) : fetchOps (leafWord i) (plan i) := by
  intro j s pc
  have len := congrArg List.length (plan_words i)
  simp only [List.length_map] at len
  have inside : j.val<(packet (i%4096)).length := len ▸ j.isLt
  have got := fetch_packet ⟨i/4096%2,by omega⟩ ⟨i%4096,by omega⟩ j.val inside s (by rw [pc];rfl)
  rw [←plan_words,List.getElem?_eq_getElem (by simpa using j.isLt)] at got
  change fetch image s=some (.base (plan i)[j.val].op)
  simpa only [List.getElem_map,Option.getD_some] using got

structure PacketRegs (s : MachineState) (i : Nat) : Prop where
  msg : s.getReg .x10=wordAddress (msgWord i)
  heap : s.getReg .x20=wordAddress (cursor i)
  stride : s.getReg .x7=4096
  counter : s.getReg .x24=wordAddress (keyWord)
  reserved : True
  selector : s.getReg .x5=0
  size : s.getReg .x11=200
  primitive : s.getReg .x13=1

theorem within_rank (i : Nat) : rank (i%4096)=rank i := by
  unfold rank;rw [show i%4096%4096=i%4096 by omega]

theorem within_period (i : Nat) : i%4096%4096=i%4096 := by omega

theorem centered_imm : ∀ x : Fin 4096, signExtend12 (BitVec.ofNat 12 (2048+x.val))=-(2048:Word)+BitVec.ofNat 64 x.val := by
  decide +kernel

theorem heap_address (i : Nat) : wordAddress (cursor i)+signExtend12 (heapImm (i%4096))=wordAddress (gLeafDest i) := by
  have off : ∀ k : Fin 128, signExtend12 (BitVec.ofNat 12 (2048+32*k.val))=
      -(2048:Word)+BitVec.ofNat 64 (32*k.val) := by decide
  have atSlot := off ⟨i%128,by omega⟩
  simp only [Fin.val_mk] at atSlot
  unfold heapImm
  rw [show 2048+slotOff (i%4096)-4096*rb (i%4096)=2048+32*(i%128) by unfold rb slotOff;omega,atSlot]
  unfold cursor
  rw [wordAddress_add]
  change (wordAddress _+2048)+(-2048+BitVec.ofNat 64 _)=_
  refine (PackedLeaves.centered_add (wordAddress (gLeafDest (128*(i/128)))) (32*(i%128))).trans ?_
  unfold wordAddress gLeafDest
  rw [←BitVec.ofNat_add]
  congr 1 <;> omega

theorem src_address (i : Nat) (d : Fin 2) (lo : 0<rank i) (hi : rank i≤8) :
    wordAddress (msgWord i-4)+signExtend12 (sourceImm (i%4096)+BitVec.ofNat 12 (8*d.val))=
      wordAddress (sourceWord i+d.val) := by
  have tab : ∀ r : Fin 9, ∀ j : Fin 2,
    signExtend12 (BitVec.ofNat 12 (3992-240*r.val)+BitVec.ofNat 12 (8*j.val))=
      -(BitVec.ofNat 64 (104+240*r.val-8*j.val)) := by decide +kernel
  have h:=tab ⟨rank i,by omega⟩ d
  simp only [Fin.val_mk] at h
  unfold sourceImm;rw [within_rank,h]
  have bd : rank i ≤ i := by unfold rank;have:=Nat.mod_le (i%4096) 11;have:=Nat.mod_le i 4096;omega
  have m : 8*(msgWord i-4) = 8*(sourceWord i+d.val)+(104+240*rank i-8*d.val) := by
    have dj:=d.isLt;unfold sourceWord groupBuffer msgWord;omega
  unfold wordAddress;rw [m,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_neg_eq_sub,BitVec.sub_self,BitVec.add_zero]

private theorem word_disp (i : Nat) (d : Nat) : wordAddress i+BitVec.ofNat 64 (8*d)=wordAddress (i+d) :=
  (wordAddress_add i d).symm

theorem packet_addrs (i : Nat) :
    wordAddress (msgWord i)+signExtend12 (-32)=wordAddress (msgWord i-4) ∧
    wordAddress (msgWord i)+signExtend12 (-120)=wordAddress (msgWord i-15) ∧
    wordAddress (msgWord i)+signExtend12 56=wordAddress (msgWord i+7) ∧
    wordAddress (msgWord i-15)+signExtend12 176=wordAddress (msgWord i+7) ∧
    wordAddress (msgWord i+7)+signExtend12 8=wordAddress (msgWord i+8) ∧
    wordAddress (msgWord i+7)+signExtend12 16=wordAddress (msgWord i+9) ∧
    wordAddress (msgWord i+7)+signExtend12 200=wordAddress (msgWord (i+1)) := by
  have m4 : msgWord i=(msgWord i-4)+4 := by unfold msgWord;omega
  have m15 : msgWord i=(msgWord i-15)+15 := by unfold msgWord;omega
  refine ⟨?_,?_,word_disp (msgWord i) 7,?_,?_,?_,?_⟩
  · conv_lhs => rw [m4,wordAddress_add]
    rw [BitVec.add_assoc];exact BitVec.add_zero _
  · conv_lhs => rw [m15,wordAddress_add]
    rw [BitVec.add_assoc];exact BitVec.add_zero _
  · exact (word_disp (msgWord i-15) 22).trans (congrArg wordAddress (by unfold msgWord;omega))
  · exact word_disp (msgWord i+7) 1
  · exact word_disp (msgWord i+7) 2
  · exact (word_disp (msgWord i+7) 25).trans (congrArg wordAddress (by unfold msgWord;omega))

end CommitGolfCandidate.Graft.Leaf
