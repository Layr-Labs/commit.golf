import CommitGolfCandidate.RDOpenCover
import CommitGolfCandidate.R5Nodes
import CommitGolfCandidate.RungAStore
import CommitGolfCandidate.RungARaw
set_option Elab.async false
set_option maxHeartbeats 700000
namespace CommitGolfCandidate.RungD.Opener
open RungA (rawInstruction DetRun image hashSite hashLength hashCycles masked Stored written rebuildDigest)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open S4.Machine (W Code Runs Safe)
open Late (pcAt nodeAddress rowAddress levelCount Digest)
private theorem writePC (s : MachineState) (a : Word) (w : Digest) : (writeBits s a w).pc=s.pc+4:=rfl
attribute [local irreducible] DetRun execute readBuffer writeBits rebuildDigest Code.image
private theorem rawCall (o : Oracle) (s : MachineState) (p a b : Nat) (w : Digest)
    (pc:s.pc=pcAt p) (small:p<Code.opening.count) (word:S4.Machine.stands .opening p .ECALL)
    (mode:s.getReg .x5=0) (width:s.getReg .x11=96) (kind:s.getReg .x13=0)
    (inp:s.getReg .x10=W b) (dst:s.getReg .x12=W a) (ba:b%8=0) (aa:a%8=0)
    (br:b+96≤MEMORY_BYTES) (ar:a+32≤MEMORY_BYTES) (ans:o.compression (readBuffer s b 96)=w) :
    DetRun o image s 1 (writeBits s (W a) w) 8 1 := by
  have f:=(S4.Machine.fetched .opening p small s pc).trans (S4.Machine.stood word)
  exact rawInstruction o image s b a f mode width kind inp dst ba aa br ar w ans

/-- Rebuild the same 238-bit projection as the fused cache. Only x29 is scratch. -/
private theorem maskCall (o : Oracle) (s : MachineState) (n a : Nat) (w : Digest)
    (pc : (writeBits s (W a) w).pc=pcAt n) (ptr : s.getReg .x12=W a)
    (mask : s.getReg .x27=16383) (al : a%8=0) (bound : a+32≤MEMORY_BYTES)
    (fitsCode:n+3≤Code.opening.count)
    (load : S4.Machine.stands .opening n (.LHU .x29 .x12 28))
    (cut : S4.Machine.stands .opening (n+1) (.AND .x29 .x29 .x27))
    (store : S4.Machine.stands .opening (n+2) (.SW .x12 .x29 28)) :
    ∃ t, DetRun o image (writeBits s (W a) w) 3 t 3 0 ∧ t.pc=pcAt (n+3) ∧
      (∀ r,r≠.x29 → t.getReg r=s.getReg r) ∧ t.mem=(writeBits s (W a) (Trunc.pad238 w)).mem := by
  let raw:=writeBits s (W a) w
  let u:=execInstrBr raw (.LHU .x29 .x12 28)
  let v:=execInstrBr u (.AND .x29 .x29 .x27)
  let t:=execInstrBr v (.SW .x12 .x29 28)
  have rptr : raw.getReg .x12=W a:=(writeBits_register ..).trans ptr
  have rmask : raw.getReg .x27=16383:=(writeBits_register ..).trans mask
  have pa : raw.getReg .x12+signExtend12 28=W (a+28):=by rw [rptr];exact (BitVec.ofNat_add ..).symm
  have vptr : v.getReg .x12=raw.getReg .x12:=rfl
  have fits : a+32≤2^64:=bound.trans (by decide)
  have acc (k : Nat) (hk : k=2 ∨ k=4) : accessValid (W (a+28)) k=true:=by
    rcases hk with rfl|rfl <;> simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a+28<2^64 by omega)] <;> simp [show a+28+2≤MEMORY_BYTES by omega,show a+28+4≤MEMORY_BYTES by omega,show (a+28)%2=0 by omega,show (a+28)%4=0 by omega]
  have lrun : DetRun o image raw 1 u 1 0:=by
    have safe : memoryArgumentsValid raw (.LHU .x29 .x12 28)=true:=by change accessValid _ 2=true;rw [pa,acc _ (Or.inl rfl)]
    exact DetRun.step1 ((S4.Machine.fetched .opening n (by omega) raw pc).trans (S4.Machine.stood load)) (by simp only [ordinaryStep,safe,ite_true];rfl)
  have pc1 : u.pc=pcAt (n+1):=(congrArg (·+4) pc).trans (Late.pc_succ n).symm
  have pc2 : v.pc=pcAt (n+2):=(congrArg (·+4) pc1).trans (Late.pc_succ _).symm
  have crun : DetRun o image u 1 v 1 0:=DetRun.step1 ((S4.Machine.fetched .opening (n+1) (by omega) u pc1).trans (S4.Machine.stood cut)) rfl
  have srun : DetRun o image v 1 t 1 0:=by
    have safe : memoryArgumentsValid v (.SW .x12 .x29 28)=true:=by change accessValid _ 4=true;rw [vptr,pa,acc _ (Or.inr rfl)]
    exact DetRun.step1 ((S4.Machine.fetched .opening (n+2) (by omega) v pc2).trans (S4.Machine.stood store)) (by simp only [ordinaryStep,safe,ite_true];rfl)
  have value : v.getReg .x29=Trunc.maskValue w:=by
    change (raw.getHalfword (raw.getReg .x12+signExtend12 28)).zeroExtend 64 &&& raw.getReg .x27=_
    rw [pa,show raw.getHalfword (W (a+28))=_ from Trunc.loaded238 s a w al fits,rmask];rfl
  refine ⟨t,(lrun.trans crun).trans srun,(congrArg (·+4) pc2).trans (Late.pc_succ _).symm,?_,?_⟩
  · intro r hr
    have keep:t.getReg r=raw.getReg r:=by cases r <;> first | rfl | contradiction
    exact keep.trans (writeBits_register ..)
  · change (v.setWord32 (v.getReg .x12+signExtend12 28) ((v.getReg .x29).truncate 32)).mem=_
    rw [vptr,pa,value]
    have reduced:=congrArg MachineState.mem (Trunc.cleared238 s a w al fits)
    exact reduced

private theorem hashStore (o : Oracle) (s : MachineState) (p a h : Nat) (w : Digest)
    (pc:s.pc=pcAt p) (dst:s.getReg .x12=W a) (aligned:a%8=0) (room:a+32≤MEMORY_BYTES)
    (mask:s.getReg .x27=16383) (enc:hashSite p h) (raw:DetRun o image s 1 (writeBits s (W a) w) 8 1) :
    ∃ t,DetRun o image s (hashLength h) t (hashCycles h) 1 ∧ t.pc=pcAt (p+hashLength h) ∧
       (∀ r,r≠.x29 → t.getReg r=s.getReg r) ∧ Stored s t a (if masked h then Trunc.pad238 w else w) := by
  let u:=writeBits s (W a) w
  have inc:u.pc=pcAt (p+1):=(writePC s (W a) w).trans ((congrArg (·+4) pc).trans (Late.pc_succ p).symm)
  have regs (r:Reg) : u.getReg r=s.getReg r:=writeBits_register s (W a) w r
  by_cases m:masked h=true
  · have next:p+1+3≤Code.opening.count:=by have size:=enc.1;rw [hashLength,if_pos m] at size;exact size
    obtain ⟨ld,cut,sw⟩:=enc.2.2 m
    obtain ⟨t,one,ip,keep,mem⟩:=maskCall o s (p+1) a w inc dst mask aligned room next ld cut sw
    simp only [hashLength,hashCycles,if_pos m]
    exact ⟨t,raw.trans one,ip,keep,(written s a (Trunc.pad238 w) room).mem mem⟩
  · simp only [hashLength,hashCycles,if_neg m]
    exact ⟨u,raw,inc,fun r _=>regs r,written s a w room⟩


private theorem atLow (o : Oracle) (m : Message) (r : Tape) (h j : Nat) (bh:h<6) :
    Late.node (tree o m r) h j=Late.treeNode o.compression (fun k=>Chained.pad30 (RungA.leafAt o m r k)) h j :=
  (RungC.refNode _ _ _ _ _ (by omega)).trans (R5.low_node _ _ _ _ (by omega)).symm
def source (h j : Nat) := if h=1 then triple j else rowAddress (h-1) j
private theorem parentBlock {o td ps C s m r} (f:Cached 5 o m r td) (g d n : Nat) (height:d<4)
    (hn:n<halfSize (d+1)) (real:halfBase g (d+1)+n<levelCount (d+1))
    (view:View o td ps (bank C g (d+1) n) s) :
    let j:=halfBase g (d+1)+n
    let child:=fun k=>Late.node (tree o m r) d (S4.radix d*j+k)
    readBuffer s (source (d+1) j) 96=S4.row d (child 0) (child 1) (child 2) := by
  intro j child
  by_cases z:d=0
  · subst d
    have bound:j<5592406:=real
    have cell (k : Nat) (b:k<3) : readBuffer s (triple j+32*k) 32=child k := by
      rw [←slot j k b]
      have ok:3*j+k<LENGTH+2:=by change 3*j+k<16777218;omega
      have fit:=cache_fit _ ok
      exact (view.afterLow _ _ ((by decide : 5335159072≤Late.rowBase).trans fit.1) (fit.2.trans (by decide))).trans (f.leaves _ ok)
    exact Tile.joined3 s (triple j) _ _ _ (by simpa using cell 0 (by decide)) (cell 1 (by decide)) (cell 2 (by decide))
  · have loc:source (d+1) j=rowAddress d j:=by simp [source,z]
    rw [loc,Late.readTriple]
    let lane:=fun k=>if k<S4.radix d then child k else 0
    have word (k : Nat) (b:k<3):readBuffer s (Late.unusedSlotAddr d j k) 32=lane k := by
      by_cases good:k<S4.radix d ∧ S4.radix d*j+k<levelCount d
      · rw [show Late.unusedSlotAddr d j k=nodeAddress d (S4.radix d*j+k) from (Late.row_slot _ _ _ good.1).symm]
        have grp:(S4.radix d*j+k)/halfSize d=g:=by
          dsimp [j];interval_cases d <;> simp [halfSize,halfBase,S4.radix] at hn good ⊢ <;> omega
        have hit:bank C g (d+1) n d (S4.radix d*j+k):=Or.inr ⟨by omega,Or.inr ⟨⟨by omega,good.2,grp⟩,Or.inl (by omega)⟩⟩
        exact (view.nodes _ _ hit m r f).trans (if_pos good.1).symm
      · have gap:Late.Padding d j k:=⟨by omega,real,b,by omega⟩
        rw [view.gap _ _ _ (by omega) gap,f.gaps _ _ _ gap (by omega)]
        unfold lane;split
        next legal=>
          have out:levelCount d≤S4.radix d*j+k:=by omega
          exact ((atLow _ _ _ _ _ (by omega)).trans (Late.missing_node _ _ _ _ out)).symm
        next=>rfl
    have two:S4.radix d=2:=if_neg z
    have w0:=word 0 (by decide);have w1:=word 1 (by decide);have w2:=word 2 (by decide)
    simp only [lane,two,show 0<2 by decide,show 1<2 by decide,lt_irrefl,ite_true,ite_false] at w0 w1 w2
    unfold Late.unusedSlotAddr at w0 w1 w2
    simp only [Nat.mul_zero,Nat.add_zero] at w0
    rw [w0,w1,w2];simp [S4.row,z]
private theorem encoding (h : Nat) (bh:h≤4) (v : Digest) :
    (if masked (h+1) then Trunc.pad238 v else v)=S4.retained S4.active (h+1) v := by interval_cases h <;> rfl
attribute [local irreducible] RungC.tree Late.node Late.treeNode RungA.leafAt
theorem hash {o td ps C s} (g h n p : Nat) (positive:0<h) (bh:h<5) (bn:n<halfSize h)
    (real:halfBase g h+n<levelCount h) (view:View o td ps (bank C g h n) s)
    (pc:s.pc=pcAt p) (site:hashSite p h) (mode:s.getReg .x5=0) (width:s.getReg .x11=96) (kind:s.getReg .x13=0)
    (src:s.getReg .x10=W (source h (halfBase g h+n))) (dst:s.getReg .x12=W (nodeAddress h (halfBase g h+n)))
    (mask:s.getReg .x27=16383) :
    ∃ t,DetRun o image s (hashLength h) t (hashCycles h) 1 ∧ t.pc=pcAt (p+hashLength h) ∧
      (∀ r,r≠.x29 → t.getReg r=s.getReg r) ∧ View o td ps (bank C g h (n+1)) t := by
  let j:=halfBase g h+n
  let a:=nodeAddress h j
  let b:=source h j
  let w:=o.compression (readBuffer s b 96)
  have room:a+32≤MEMORY_BYTES:=(Late.parent_below_salts h j real).trans (by decide)
  have aligned:a%8=0:=Late.nodeAligned h j
  have space:b%8=0 ∧ b+96≤MEMORY_BYTES:=by
    by_cases one:h=1
    · subst h;have bj:j<5592406:=real
      change (triple j)%8=0 ∧ triple j+96≤68719476736
      unfold triple Late.rowBase;omega
    · obtain ⟨d,e⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
      subst h;have eq:b=rowAddress d j:=by dsimp only [b,source];rw [if_neg one];rfl
      rw [eq];have lim:=Late.row_after d j (by change d<24;omega) real
      have up:=Late.levelOffset_mono (a:=d+1) (b:=6) (by omega)
      change Late.levelOffset (d+1)≤1056964896 at up
      exact ⟨Late.rowAligned _ _,by change rowAddress d j+96≤68719476736;omega⟩
  have small:p<Code.opening.count:=by have top:=site.1;unfold hashLength at top;split at top <;> omega
  have raw:=rawCall o s p a b w pc small site.2.1 mode width kind src dst space.1 aligned space.2 room rfl
  obtain ⟨t,go,ip,regs,store⟩:=hashStore o s p a h w pc dst aligned room mask site raw
  refine ⟨t,go,ip,regs,(view.add bh (by rw [limit,if_neg (by omega : h≠0)];exact real) store ?_).equiv (entered positive bh bn real)⟩
  intro m r f
  obtain ⟨d,e⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  subst h;have row:=parentBlock f g d n (by omega) bn real view
  have val (z : Nat):Late.node (tree o m r) d z=Late.treeNode o.compression (fun k=>Chained.pad30 (RungA.leafAt o m r k)) d z:=atLow o m r d z (by omega)
  let k:=S4.radix d*j
  change readBuffer s b 96=S4.row d (Late.node (tree o m r) d (k+0)) (Late.node (tree o m r) d (k+1)) (Late.node (tree o m r) d (k+2)) at row
  rw [Nat.add_zero,val k,val (k+1),val (k+2)] at row
  rw [atLow _ _ _ _ _ (by omega),RungA.tn,if_pos real]
  exact (encoding d (by omega) w).trans (congrArg (fun block : Late.Block=>S4.retained S4.active (d+1) (o.compression block)) row)
end CommitGolfCandidate.RungD.Opener
