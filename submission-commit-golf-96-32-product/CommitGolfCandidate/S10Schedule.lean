import CommitGolfCandidate.S10AddressVM
import CommitGolfCandidate.S10Writer
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)
open Machine (W Safe indexBase proofBase byte)

def group (h : Nat) := h/7
def part (h : Nat) := h%7
def blockIndex (i g : Nat) := i/3/(128^g)
def tableRow (i h : Nat) := 1024*group h+8*(blockIndex i (group h)%128)+part h
def holeTag (i : Nat) := i%6+i%6/3
def holeIdx (i c : Nat) := 2*holeTag i+16*c
def holeSlot (i c : Nat) := 8*(i%6+i%6/3+8*c)+7
def virtualSlot (i key : Nat) := if key=1 then holeSlot i 0 else if key=2 then holeSlot i 1 else
  if key=17 then holeSlot i 2 else tableRow i ((key-3)%14)
def topSlot (i key : Nat) := 8*(i/1536)+(key-12)
def reads (r i : Nat) : Reads where
  address k :=
    if k=0 then indexBase+8*r
    else if k=1 then holeBase+8*holeIdx i 0
    else if k=2 then holeBase+8*holeIdx i 1
    else if k=17 then holeBase+8*holeIdx i 2
    else if 12≤k ∧ k≤16 then topBase+8*topSlot i k
    else tableBase+8*virtualSlot i k
  value k :=
    if k=0 then i
    else if 12≤k ∧ k≤16 then topWord (topSlot i k)
    else slotWord (virtualSlot i k)
theorem slotsFit (i k : Nat) : virtualSlot i k<2054 := by
  simp only [virtualSlot,holeSlot,tableRow,group,part];split_ifs <;> omega
private theorem holeTableEq (i c : Nat) (hc : c<3) :
    holeTableWord (holeIdx i c) = slotWord (holeSlot i c) := by
  have hk : holeSlot i c < 2048 := by unfold holeSlot; omega
  unfold slotWord
  rw [if_pos hk]
  dsimp only
  rw [if_pos (by unfold holeSlot; omega)]
  unfold holeTableWord holeIdx holeTag holeSlot decodeHole
  congr 2; omega
theorem memoryReads {s : MachineState} {td : Trapdoor} {ps : Positions} (r : Nat) (br : r<ps.card)
    (batch : ps.card=128) (sources : Sources td ps s) (table : TableMem s) :
    let x:=reads r (recordIndex ps r).val
    ∀ k,Safe (x.address k) 8 ∧ s.getMem (W (x.address k))=W (x.value k) := by
  intro x k; let i := (recordIndex ps r).val
  have hi : i < 16777216 := (recordIndex ps r).isLt
  by_cases z:k=0
  · subst k;refine ⟨?_,sources.index r br⟩
    change indexBase+8*r+8≤68719476736 ∧ (indexBase+8*r)%8=0;unfold indexBase;omega
  by_cases k1:k=1
  · subst k; simp only [x,reads,if_neg z,ite_true,virtualSlot,show ¬(12≤(1:Nat) ∧ (1:Nat)≤16) by decide,ite_false]
    have hh : holeIdx i 0 < 48 := by unfold holeIdx holeTag; omega
    refine ⟨⟨by change holeBase+8*holeIdx i 0+8≤68719476736; unfold holeBase tableBase; omega,
             by unfold holeBase tableBase; omega⟩, ?_⟩
    exact (table.hole _ hh).trans (congrArg W (holeTableEq i 0 (by decide)))
  by_cases k2:k=2
  · subst k; simp only [x,reads,if_neg z,if_neg k1,ite_true,virtualSlot,show ¬(12≤(2:Nat) ∧ (2:Nat)≤16) by decide,ite_false]
    have hh : holeIdx i 1 < 48 := by unfold holeIdx holeTag; omega
    refine ⟨⟨by change holeBase+8*holeIdx i 1+8≤68719476736; unfold holeBase tableBase; omega,
             by unfold holeBase tableBase; omega⟩, ?_⟩
    exact (table.hole _ hh).trans (congrArg W (holeTableEq i 1 (by decide)))
  by_cases k17:k=17
  · subst k; simp only [x,reads,if_neg z,if_neg k1,if_neg k2,ite_true,virtualSlot,show ¬(12≤(17:Nat) ∧ (17:Nat)≤16) by decide,ite_false]
    have hh : holeIdx i 2 < 48 := by unfold holeIdx holeTag; omega
    refine ⟨⟨by change holeBase+8*holeIdx i 2+8≤68719476736; unfold holeBase tableBase; omega,
             by unfold holeBase tableBase; omega⟩, ?_⟩
    exact (table.hole _ hh).trans (congrArg W (holeTableEq i 2 (by decide)))
  by_cases ktop : 12≤k ∧ k≤16
  · simp only [x,reads,if_neg z,if_neg k1,if_neg k2,if_neg k17,if_pos ktop]
    have ht : topSlot i k < 87384 := by unfold topSlot; omega
    exact ⟨⟨by change topBase+8*topSlot i k+8≤68719476736; unfold topBase; omega,
             by unfold topBase; omega⟩, table.top (topSlot i k) ht⟩
  · simp only [x,reads,if_neg z,if_neg k1,if_neg k2,if_neg k17,if_neg ktop];let key:=virtualSlot i k
    have h : key<2054:=slotsFit _ _
    exact ⟨⟨by change tableBase+8*key+8≤68719476736;unfold tableBase;omega,by unfold tableBase;omega⟩,table.binary key h⟩

def fixed (tile : Nat) : NRegs
  | .x1=>some tableBase | .x11=>some (tableBase+8192)
  | .x3=>some 8128
  | .x4=>some 44739243
  | .x5=>some clear13Mask
  | .x10=>some 92 | .x2=>some topBase | .x13=>some (indexBase+512*tile)
  | .x16=>some holeBase | _=>none
def high (i h : Nat) := (i/3/128)*6144/2^h
def pointer (i h : Nat) := tableBase+8192*group h+64*(blockIndex i (group h)%128)
def rowQuotient (i q : Nat) := if q≤3 then i*44739243/2097152 else if q≤10 then 8192*(i/3/128) else i/3/128/128
def locals (i q : Nat) : NRegs
  | .x8=>if q=1 then some i else none
  | .x28=>if 1≤q then some (rowQuotient i q) else none
  | .x21=>if q=1 ∨ q=2 then some (92*i) else
      if 4≤q ∧ q<12 then some (high i (q-3)) else none
  | .x22=>if q=1 ∨ q=2 then some (holeBase+16*holeTag i) else none
  | .x14=>if 3≤q ∧ q<12 ∧ part (q-3)≠0 then some (pointer i (q-3)) else none
  | .x18=>if 11≤q ∧ q<17 then some (topBase+64*(i/1536)) else none
  | _=>none
def env (tile i q : Nat) : NRegs := fun r => (locals i q r).or (fixed tile r)

def addressOps (lane q : Nat) : List Op :=
  if q=0 then [.ld .x8 .x13 (8*lane) 0,.mul .x7 .x8 .x4,.mul .x21 .x8 .x10,
               .shr .x28 .x7 21,.lane .x7 .x28,
               .add .x22 .x16 .x7,.ld .x14 .x22 0 1,.add .x12 .x21 .x14]
  else if q=1 then [.ld .x14 .x22 128 2,.add .x12 .x21 .x14]
  else if q=2 then [.ld .x14 .x22 256 17,.add .x12 .x21 .x14]
  else if q<10 then
    let h:=q-3;let j:=part h
    (if j=0 then [Op.slot0 .x6 .x28,.add .x14 .x1 .x6,.clear13 .x28 .x28,.shr .x21 .x28 2,.sub .x21 .x28 .x21] else [])++
    [.ld .x12 .x14 (8*j) q,.add .x12 .x12 .x21,.shr .x21 .x21 1]
  else if q=10 then
    [.shr .x28 .x28 7,Op.slot0 .x6 .x28,.add .x14 .x11 .x6,
     .shr .x18 .x28 2,.align64 .x18 .x18,.add .x18 .x2 .x18,.shr .x28 .x28 13,
     .ld .x12 .x14 0 10,.add .x12 .x12 .x21,.shr .x21 .x21 1]
  else if q=11 then
    [.ld .x12 .x14 8 11,.add .x12 .x12 .x21]
  else
    [.ld .x12 .x18 (8*(q-12)) q]

def logicalSource (i q : Nat) :=
  if q=0 then 92*i+slotWord (virtualSlot i 1)
  else if q<3 then 92*i+slotWord (virtualSlot i (if q=1 then 2 else 17))
  else if q<12 then slotWord (virtualSlot i q)+high i (q-3)
  else topWord (topSlot i q)

def fieldFacts (tile l i q : Nat) : Prop :=
  let x:=reads (64*tile+l) i
  let pre:=env tile i q
  let ops:=addressOps l q
  let out:=finalRegs x pre ops
  okList x pre ops ∧ out .x12=some (logicalSource i q) ∧
    ∀ r n,locals i (q+1) r=some n → out r=some n

def peerLevel (q : Nat) := q-2
def peerLane (i : Index) (q : Nat) :=
  (childPos i.val (q-2)+(if q=2 then 1 else 0)+1)%radix (q-2)
def peerIndex (i : Index) (q : Nat) := radix (q-2)*nodeIndex i.val ((q-2)+1)+peerLane i q
def targetAddr (i : Index) (q : Nat) := if q=0 then sharedSaltAddr i else if q<3 then leafAddr (peerIndex i q) else
  rowAddress (q-2) (nodeIndex i.val ((q-2)+1))+32*peerLane i q
def widthAt (q : Nat) := if q=0 then 192 else S5.bits (q-2)
def offsetAt : Nat→Nat | 0=>0 | n+1=>offsetAt n+widthAt n
def chunkCount (q : Nat) := (widthAt q+63)/64
def emitChunk (bits pos j : Nat) := let k:=pos+64*j
  chunkOps (k%64) (min 64 (bits-64*j)) (8*j) (8*(k/64))
def emitCode (bits pos : Nat) := (List.range ((bits+63)/64)).flatMap (emitChunk bits pos)
def lead (l : Nat) := 4*(l/4)
def rowOff (l : Nat) := 4026*l-64*((4026*lead l)/64)
def fieldCode (l q : Nat) := (addressOps l q).map Op.code ++ emitCode (widthAt q) (rowOff l+offsetAt q)
def rowBytes (l : Nat) := 8*((4026*(lead l+4))/64-(4026*lead l)/64)
def markCode (l : Nat) : List Instr :=
  [.SB .x28 .x25 (imm12 512)]++(if l%4=3 then [.ADDI .x19 .x19 (imm12 (rowBytes l))] else [])
def rowCode (l : Nat) := (List.range 17).flatMap (fieldCode l)++markCode l
def tileCode := (List.range 64).flatMap rowCode
end CommitGolfCandidate.S10
