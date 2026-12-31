import CommitGolfCandidate.S10Top0
import CommitGolfCandidate.S10Top1
import CommitGolfCandidate.S10Top2
import CommitGolfCandidate.S10Top3
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)
open Machine (W byte proofBase indexBase)

def holeWord (m : Nat) : Nat :=
  if m<6 then 184*(m/2)+16*(m%2)+512-92*(m%6) else if m<18 then 48+216*((m%6)/3)+32*(((m%6)%3+m/6)%3)+512-92*(m%6) else 0
def decodeHole (m : Nat) := m%8 - m%8/4 + 6*(m/8)
def shiftBias (g lo j : Nat) := if g=0 then 0 else 48*lo/2^j
def slotWord (k : Nat) : Nat :=
  if k<2048 then
    let g:=k/1024
    let j:=k%8
    if j=7 then rowBase-440 + holeWord (decodeHole (k/8)) else
      rowAddress (7*g+j+1) ((k%1024/8)/2^(j+1))+32*(1-((k%1024/8)/2^j)%2) -
        shiftBias g (k%1024/8) j
  else ([32,64,0,64,0,32] : List Nat)[k-2048]?.getD 0

def capAddr (p tag : Nat) := if tag=0 then S4.nodeAddr 16 p else rowAddress 15 p+(if tag=1 then 32 else 0)
def capWord (k : Nat) := if k%6<2 ∧ k/6<171 then capAddr (k/6) (k%6) else if 4≤k%6 ∧ 256≤k then capAddr ((k-256)/6) (k%6-2) else 0
def holeTableWord (h : Nat) : Nat := rowBase-440 + holeWord (decodeHole ((h/2)%8 + 8*(h/16)))
def dataWord (k : Nat) := if k<1278 then capWord k else if k<1326 then holeTableWord (k-1278) else slotWord (k-1326)
private theorem basePacked {n m : Nat} (code : ArtifactEncoding.Packed n) (bytes : ArtifactEncoding.Packed m) :
    dataBase ⟨ArtifactEncoding.decode 32 code,ArtifactEncoding.decode 8 bytes⟩=16*((MEMORY_BYTES-m)/16) := by simp only [dataBase,ArtifactEncoding.length_decode]
attribute [local irreducible] dataBase ArtifactEncoding.decode in
theorem openingDataBase : dataBase (Artifact.submission.image .opening)=68718747648 := basePacked Artifact.openingCode Artifact.openingData
private def packedWord (k : Nat) : Word := packedTopWord (87756 + k)
private theorem byteLookup {m : Nat} (a : ArtifactEncoding.Packed m) (k : Nat) (h : k<m) :
    (ArtifactEncoding.decode 8 a)[k]?=some (a.get 8 ⟨k,h⟩) := by
  simp only [ArtifactEncoding.decode,List.getElem?_ofFn,dif_pos h]
attribute [local irreducible] ArtifactEncoding.decode
private theorem fullDataByte (td : Trapdoor) (ps : Positions) (k : Nat) (hk : k<729088) :
    byte (initial td ps) (topBase+k)=packedTopByte k := by
  rw [show byte (initial td ps) (topBase+k)=inputByte Artifact.submission .opening (td,ps) (topBase+k) from
    initial_input_byte _ _ _ _ (by unfold topBase;omega)]
  let a:=topBase+k
  let f:=fixedBuffer tdBase td
  let p:=positionsBuffer indexBase ps
  have hlen : ps.card≤16777216 := by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have noF : ¬(f.address≤a ∧ a<f.address+f.length):=by change ¬(4294971424≤a ∧ a<4294971424+3355443200);dsimp [a,topBase];omega
  have noP : ¬(p.address≤a ∧ a<p.address+p.length):=by
    change ¬(7650414624≤a ∧ a<7650414624+8*(ps.sort (·≤·)).length)
    rw [Finset.length_sort];dsimp [a,topBase];omega
  have absent : [f,p].find? (fun b=>decide (b.address≤a ∧ a<b.address+b.length))=none:=by
    simp [List.find?_cons,noF,noP]
  unfold inputByte
  change (match [f,p].find? (fun b=>decide (b.address≤a ∧ a<b.address+b.length)) with
    | some buf=>buf.byteAt (a-buf.address)
    | none=>if dataBase (Artifact.submission.image .opening)≤a then
        (Artifact.submission.image .opening).data[a-dataBase (Artifact.submission.image .opening)]?.getD 0 else 0)=_
  rw [absent,openingDataBase,if_pos (by dsimp [a,topBase];omega)]
  change ((ArtifactEncoding.decode 8 Artifact.openingData)[topBase+k-topBase]?).getD 0=_
  rw [Nat.add_sub_cancel_left]
  rw [byteLookup _ _ hk];simp only [packedTopByte,dif_pos hk,Option.getD_some]

def TableMem (s : MachineState) :=
  (∀ k,k<3380 → s.getMem (W (capBase+8*k))=W (dataWord k)) ∧
  (∀ k,k<87384 → s.getMem (W (topBase+8*k))=W (topWord k))

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
private theorem block0 : ∀ i : Fin 128,packedWord (0+i.val)=W (dataWord (0+i.val)) := by decide +kernel
private theorem block1 : ∀ i : Fin 128,packedWord (128+i.val)=W (dataWord (128+i.val)) := by decide +kernel
private theorem block2 : ∀ i : Fin 128,packedWord (256+i.val)=W (dataWord (256+i.val)) := by decide +kernel
private theorem block3 : ∀ i : Fin 128,packedWord (384+i.val)=W (dataWord (384+i.val)) := by decide +kernel
private theorem block4 : ∀ i : Fin 128,packedWord (512+i.val)=W (dataWord (512+i.val)) := by decide +kernel
private theorem block5 : ∀ i : Fin 128,packedWord (640+i.val)=W (dataWord (640+i.val)) := by decide +kernel
private theorem block6 : ∀ i : Fin 128,packedWord (768+i.val)=W (dataWord (768+i.val)) := by decide +kernel
private theorem block7 : ∀ i : Fin 128,packedWord (896+i.val)=W (dataWord (896+i.val)) := by decide +kernel
private theorem block8 : ∀ i : Fin 128,packedWord (1024+i.val)=W (dataWord (1024+i.val)) := by decide +kernel
private theorem block9 : ∀ i : Fin 128,packedWord (1152+i.val)=W (dataWord (1152+i.val)) := by decide +kernel
private theorem block10 : ∀ i : Fin 128,packedWord (1280+i.val)=W (dataWord (1280+i.val)) := by decide +kernel
private theorem block11 : ∀ i : Fin 128,packedWord (1408+i.val)=W (dataWord (1408+i.val)) := by decide +kernel
private theorem block12 : ∀ i : Fin 128,packedWord (1536+i.val)=W (dataWord (1536+i.val)) := by decide +kernel
private theorem block13 : ∀ i : Fin 128,packedWord (1664+i.val)=W (dataWord (1664+i.val)) := by decide +kernel
private theorem block14 : ∀ i : Fin 128,packedWord (1792+i.val)=W (dataWord (1792+i.val)) := by decide +kernel
private theorem block15 : ∀ i : Fin 128,packedWord (1920+i.val)=W (dataWord (1920+i.val)) := by decide +kernel
private theorem block16 : ∀ i : Fin 128,packedWord (2048+i.val)=W (dataWord (2048+i.val)) := by decide +kernel
private theorem block17 : ∀ i : Fin 128,packedWord (2176+i.val)=W (dataWord (2176+i.val)) := by decide +kernel
private theorem block18 : ∀ i : Fin 128,packedWord (2304+i.val)=W (dataWord (2304+i.val)) := by decide +kernel
private theorem block19 : ∀ i : Fin 128,packedWord (2432+i.val)=W (dataWord (2432+i.val)) := by decide +kernel
private theorem block20 : ∀ i : Fin 128,packedWord (2560+i.val)=W (dataWord (2560+i.val)) := by decide +kernel
private theorem block21 : ∀ i : Fin 128,packedWord (2688+i.val)=W (dataWord (2688+i.val)) := by decide +kernel
private theorem block22 : ∀ i : Fin 128,packedWord (2816+i.val)=W (dataWord (2816+i.val)) := by decide +kernel
private theorem block23 : ∀ i : Fin 128,packedWord (2944+i.val)=W (dataWord (2944+i.val)) := by decide +kernel
private theorem block24 : ∀ i : Fin 128,packedWord (3072+i.val)=W (dataWord (3072+i.val)) := by decide +kernel
private theorem block25 : ∀ i : Fin 128,packedWord (3200+i.val)=W (dataWord (3200+i.val)) := by decide +kernel
private theorem block26 : ∀ i : Fin 52,packedWord (3328+i.val)=W (dataWord (3328+i.val)) := by decide +kernel
private theorem wordValue (k : Nat) (h : k<3380) : packedWord k=W (dataWord k) := by
  by_cases b0 : k<128
  · simpa only [show 0+(k-0)=k by omega] using block0 ⟨k-0,by omega⟩
  by_cases b1 : k<256
  · simpa only [show 128+(k-128)=k by omega] using block1 ⟨k-128,by omega⟩
  by_cases b2 : k<384
  · simpa only [show 256+(k-256)=k by omega] using block2 ⟨k-256,by omega⟩
  by_cases b3 : k<512
  · simpa only [show 384+(k-384)=k by omega] using block3 ⟨k-384,by omega⟩
  by_cases b4 : k<640
  · simpa only [show 512+(k-512)=k by omega] using block4 ⟨k-512,by omega⟩
  by_cases b5 : k<768
  · simpa only [show 640+(k-640)=k by omega] using block5 ⟨k-640,by omega⟩
  by_cases b6 : k<896
  · simpa only [show 768+(k-768)=k by omega] using block6 ⟨k-768,by omega⟩
  by_cases b7 : k<1024
  · simpa only [show 896+(k-896)=k by omega] using block7 ⟨k-896,by omega⟩
  by_cases b8 : k<1152
  · simpa only [show 1024+(k-1024)=k by omega] using block8 ⟨k-1024,by omega⟩
  by_cases b9 : k<1280
  · simpa only [show 1152+(k-1152)=k by omega] using block9 ⟨k-1152,by omega⟩
  by_cases b10 : k<1408
  · simpa only [show 1280+(k-1280)=k by omega] using block10 ⟨k-1280,by omega⟩
  by_cases b11 : k<1536
  · simpa only [show 1408+(k-1408)=k by omega] using block11 ⟨k-1408,by omega⟩
  by_cases b12 : k<1664
  · simpa only [show 1536+(k-1536)=k by omega] using block12 ⟨k-1536,by omega⟩
  by_cases b13 : k<1792
  · simpa only [show 1664+(k-1664)=k by omega] using block13 ⟨k-1664,by omega⟩
  by_cases b14 : k<1920
  · simpa only [show 1792+(k-1792)=k by omega] using block14 ⟨k-1792,by omega⟩
  by_cases b15 : k<2048
  · simpa only [show 1920+(k-1920)=k by omega] using block15 ⟨k-1920,by omega⟩
  by_cases b16 : k<2176
  · simpa only [show 2048+(k-2048)=k by omega] using block16 ⟨k-2048,by omega⟩
  by_cases b17 : k<2304
  · simpa only [show 2176+(k-2176)=k by omega] using block17 ⟨k-2176,by omega⟩
  by_cases b18 : k<2432
  · simpa only [show 2304+(k-2304)=k by omega] using block18 ⟨k-2304,by omega⟩
  by_cases b19 : k<2560
  · simpa only [show 2432+(k-2432)=k by omega] using block19 ⟨k-2432,by omega⟩
  by_cases b20 : k<2688
  · simpa only [show 2560+(k-2560)=k by omega] using block20 ⟨k-2560,by omega⟩
  by_cases b21 : k<2816
  · simpa only [show 2688+(k-2688)=k by omega] using block21 ⟨k-2688,by omega⟩
  by_cases b22 : k<2944
  · simpa only [show 2816+(k-2816)=k by omega] using block22 ⟨k-2816,by omega⟩
  by_cases b23 : k<3072
  · simpa only [show 2944+(k-2944)=k by omega] using block23 ⟨k-2944,by omega⟩
  by_cases b24 : k<3200
  · simpa only [show 3072+(k-3072)=k by omega] using block24 ⟨k-3072,by omega⟩
  by_cases b25 : k<3328
  · simpa only [show 3200+(k-3200)=k by omega] using block25 ⟨k-3200,by omega⟩
  simpa only [show 3328+(k-3328)=k by omega] using block26 ⟨k-3328,by omega⟩
private theorem topWordValue (k : Nat) (h : k<87384) : packedTopWord k=W (topWord k) := by
  by_cases p0 : k < 22016
  · exact topPart0 k (by omega) p0
  by_cases p1 : k < 44032
  · exact topPart1 k (by omega) p1
  by_cases p2 : k < 66048
  · exact topPart2 k (by omega) p2
  exact topPart3 k (by omega) (by omega)

theorem initialTable (td : Trapdoor) (ps : Positions) : TableMem (initial td ps) := by
  constructor
  · intro k h
    change (initial td ps).getMem (W (capBase+8*k))= _
    rw [←wordValue k h,wordExact _ _ (by unfold capBase tableBase;omega)]
    unfold readBuffer packedWord packedTopWord
    apply congrArg (BitVec.ofNat 64);apply Finset.sum_congr rfl;intro j hj
    have bound:=Finset.mem_range.mp hj
    have addrEq : capBase + (8*k+j) = topBase + (8*(87756+k)+j) := by unfold capBase tableBase topBase; omega
    have eqv:=fullDataByte td ps (8*(87756+k)+j) (by omega)
    rw [←addrEq,←Nat.add_assoc] at eqv
    exact congrArg (fun x : Byte=>x.toNat*2^(8*j)) eqv
  · intro k h
    change (initial td ps).getMem (W (topBase+8*k))= _
    rw [←topWordValue k h,wordExact _ _ (by unfold topBase;omega)]
    unfold readBuffer packedTopWord
    apply congrArg (BitVec.ofNat 64);apply Finset.sum_congr rfl;intro j hj
    have bound:=Finset.mem_range.mp hj
    have eqv:=fullDataByte td ps (8*k+j) (by omega)
    rw [←Nat.add_assoc] at eqv
    exact congrArg (fun x : Byte=>x.toNat*2^(8*j)) eqv

theorem tableOfBytes {s t : MachineState} (h : TableMem s)
    (eqv : ∀ a,topBase≤a → a<capBase+27040 → byte t a=byte s a) : TableMem t := by
  constructor
  · intro k hk
    have al : (capBase+8*k)%8=0:=by unfold capBase tableBase;omega
    change t.getMem (W (capBase+8*k))= _
    have e : s.getMem (W (capBase+8*k))= _:=h.1 k hk
    rw [wordExact _ _ al,←e,wordExact _ _ al]
    unfold readBuffer;apply congrArg (BitVec.ofNat 64);apply Finset.sum_congr rfl;intro j hj
    have:=Finset.mem_range.mp hj
    exact congrArg (fun x : Byte=>x.toNat*2^(8*j)) (eqv _ (by unfold topBase capBase tableBase;omega) (by omega))
  · intro k hk
    have al : (topBase+8*k)%8=0:=by unfold topBase;omega
    change t.getMem (W (topBase+8*k))= _
    have e : s.getMem (W (topBase+8*k))= _:=h.2 k hk
    rw [wordExact _ _ al,←e,wordExact _ _ al]
    unfold readBuffer;apply congrArg (BitVec.ofNat 64);apply Finset.sum_congr rfl;intro j hj
    have:=Finset.mem_range.mp hj
    exact congrArg (fun x : Byte=>x.toNat*2^(8*j)) (eqv _ (by omega) (by unfold topBase capBase tableBase;omega))

theorem TableMem.hole {s : MachineState} (m : TableMem s) (h : Nat) (hh : h<48) :
    s.getMem (W (holeBase+8*h))=W (holeTableWord h) := by
  have a:=m.1 (1278+h) (by omega)
  rw [dataWord,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left] at a
  exact (show capBase+8*(1278+h)=holeBase+8*h by unfold capBase holeBase tableBase;omega) ▸ a

theorem TableMem.binary {s : MachineState} (m : TableMem s) (k : Nat) (hk : k<2054) :
    s.getMem (W (tableBase+8*k))=W (slotWord k) := by
  have a:=m.1 (1326+k) (by omega)
  rw [dataWord,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left] at a
  exact (show capBase+8*(1326+k)=tableBase+8*k by unfold capBase tableBase;omega) ▸ a

theorem TableMem.top {s : MachineState} (m : TableMem s) (k : Nat) (hk : k<87384) :
    s.getMem (W (topBase+8*k))=W (topWord k) := m.2 k hk
end CommitGolfCandidate.S10
