import CommitGolfCandidate.D2Pass
import CommitGolfCandidate.D2Init
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output calls storeReply)
open S5Machine (pcAt srcAddr dstAddr tagStore tagWord count TreeState NodeEffect scratchBase KnownRegs)
open S4.Machine (W)
/-! Layer 0 (height 8, two calls per node) runs every lane through the 96-byte scratch window at
`scratchBase`. The first call of a lane writes its output to `scratchBase`; the window's words 32..63
and 72..95 are zero and its word 64 holds the layer's second tag, so the second call reads exactly the
continuation block and writes the node. No lane leaves a tag in the destination row, so the layer
needs neither the odd lanes' clearing store nor a closing store. -/
def lane0Ops (j : Nat) : List Instr :=
  [.SD .x21 .x29 (srcIm0 j),.ADDI .x10 .x21 (srcIm1 j),.ADDI .x12 .x24 0,.ECALL,.ADDI .x10 .x12 0,
   .ADDI .x12 .x22 (im (gap j))]++replyOps true
def lane0PC (tail : Bool) (j : Nat) := origin 0 tail+10*j
def Sites0 : Prop :=
  R4.hasOp (entry 0+(header 0).length) (.SD .x24 .x1 64)=true ∧ lane0PC false 42=latch 0-(closeOps 0).length ∧
  lane0PC true (validLanes 0 true)=ending 0 ∧
  ∀ tail : Bool,∀ j:Fin 42,j.val<validLanes 0 tail → R4.listed (lane0PC tail j) (lane0Ops j)=true
instance : Decidable Sites0:=inferInstanceAs (Decidable (_∧_∧_∧_))
theorem sites0 : Sites0 := by decide +kernel
-- The memory facts a layer-0 lane needs: the tree so far, the finished parents, the empty parent row,
-- and the scratch window's constant words.
structure Inv0 (o : Oracle) (base : Nat→Output) (salt : MachineState) (d : Height) (p : Nat) (s : MachineState) : Prop where
  tree : TreeState o.compression base salt d.val s
  done : S5Machine.doneRows o.compression base d.val p s
  fresh : Fresh (words s) (floorAt d p)
  low : readBuffer s (scratchBase+32) 32=0
  tag : readBuffer s (scratchBase+64) 8=tagWord d ⟨1,by omega⟩
  high : readBuffer s (scratchBase+72) 24=0
theorem Inv0.same {o base salt d p s t} (z:Inv0 o base salt d p s) (eqm:t.mem=s.mem) : Inv0 o base salt d p t := by
  have rd (a n : Nat) : readBuffer t a n=readBuffer s a n:=S5Machine.read_congr_mem t s a n eqm
  refine ⟨lowFrame z.tree (fun a n _=>rd a n),fun j hj=>(rd _ _).trans (z.done j hj),?_,(rd _ _).trans z.low,
    (rd _ _).trans z.tag,(rd _ _).trans z.high⟩
  intro i lo hi;exact ((Models.start s).mem eqm i (by unfold Ceiling at hi;omega)).trans (z.fresh i lo hi)
private theorem wAdd (x y : Nat) : W (x + y) = W x + W y := BitVec.ofNat_add x y
private theorem offset (base n : Nat) (small:n<2048) : W base+signExtend12 (im n)=W (base+n) :=
  R4.add_signExtend12_ofNat_small base n small
private theorem srcDisp0 : ∀ j:Fin 42, W 2048+signExtend12 (srcIm0 j.val)=W (96*j.val+64) := by decide +kernel
private theorem srcDisp1 : ∀ j:Fin 42, W 2048+signExtend12 (srcIm1 j.val)=W (96*j.val) := by decide +kernel
theorem lane0 (o : Oracle) (d : Height) (cut:S5Machine.chained d) (two:calls d=2) (b j P : Nat) (n:j<42)
    (hp:42*b+j<count d) (s salt : MachineState) (base : Nat→Output) (reg:LaneRegs d b s)
    (scr:s.getReg .x24=W scratchBase) (ip:s.pc=pcAt P) (inv:Inv0 o base salt d (42*b+j) s)
    (enc:R4.listed P (lane0Ops j)) :
    ∃ u,Run o s u 10 24 2 ∧ u.pc=pcAt (P+10) ∧ LaneRegs d b u ∧ u.getReg .x24=W scratchBase ∧
      Inv0 o base salt d (42*b+j+1) u := by
  set p:=42*b+j with hpdef
  let src:=srcAddr d p;let dst:=dstAddr d p
  obtain ⟨sf,sa,df,da⟩:=S5Machine.buffers hp
  change src+96≤MEMORY_BYTES at sf
  change src%8=0 at sa
  change dst+32≤MEMORY_BYTES at df
  change dst%8=0 at da
  have rng:=range d p cut hp
  have dfl:dst=floorAt d p:=dst_floor d p
  have r1:src+96≤floorAt d p:=rng.1
  have r2:floorAt d p+96≤5905584160:=rng.2.1
  have mb:MEMORY_BYTES=68719476736:=rfl
  have sb:scratchBase=7650410528:=rfl
  have ce:Ceiling=5905584160:=rfl
  -- the ten code words
  have tagCode:R4.Site P (.SD .x21 .x29 (srcIm0 j)):=by
    have z:=R4.listHere enc 0 (by simp [lane0Ops,replyOps]);simpa [lane0Ops,replyOps,R4.Site,R4.Here] using z
  have ptr1:R4.Site (P+1) (.ADDI .x10 .x21 (srcIm1 j)):=by
    have z:=R4.listHere enc 1 (by simp [lane0Ops,replyOps]);simpa [lane0Ops,replyOps,R4.Site,R4.Here] using z
  have ptr2:R4.Site (P+2) (.ADDI .x12 .x24 0):=by
    have z:=R4.listHere enc 2 (by simp [lane0Ops,replyOps]);simpa [lane0Ops,replyOps,R4.Site,R4.Here] using z
  have call1:R4.listed (P+3) (replyOps false):=by
    have h:=List.all_eq_true.mp enc ⟨3,by simp [lane0Ops,replyOps]⟩ (List.mem_finRange ..)
    change R4.hasOp (P+3) .ECALL=true at h;simpa [replyOps,R4.listed,List.finRange_succ] using h
  have mv:R4.Site (P+4) (.ADDI .x10 .x12 0):=by
    have z:=R4.listHere enc 4 (by simp [lane0Ops,replyOps]);simpa [lane0Ops,replyOps,R4.Site,R4.Here] using z
  have ptr3:R4.Site (P+5) (.ADDI .x12 .x22 (im (gap j))):=by
    have z:=R4.listHere enc 5 (by simp [lane0Ops,replyOps]);simpa [lane0Ops,replyOps,R4.Site,R4.Here] using z
  have call2:R4.listed (P+6) (replyOps true):=by
    have z:=(RungA.Kernel.listed_take (a:=[.SD .x21 .x29 (srcIm0 j),.ADDI .x10 .x21 (srcIm1 j),.ADDI .x12 .x24 0,.ECALL,
      .ADDI .x10 .x12 0,.ADDI .x12 .x22 (im (gap j))]) (b:=replyOps true) enc).2
    simpa using z
  -- tag the source window
  have t0:s.getReg .x29=tagWord d 0:=reg.tag 0 (by rw [two];decide)
  have xa:s.getReg .x21+signExtend12 (srcIm0 j)=W (src+64):=by
    rw [reg.src,wAdd,BitVec.add_assoc,srcDisp0 ⟨j,n⟩,←wAdd];dsimp [src,p];rw [srcCalc,Nat.add_assoc]
  let a:=(tagStore s src (tagWord d 0)).setPC (s.pc+4)
  obtain ⟨save,pa,ra,ma⟩:=singleStore o s P (src+64) .x21 .x29 _ _ ip tagCode xa t0 (by omega) (by omega)
  -- x10 := source, x12 := scratch
  have a1:a.getReg .x21+signExtend12 (srcIm1 j)=W src:=by
    rw [show a.getReg .x21=s.getReg .x21 from rfl,reg.src,wAdd,BitVec.add_assoc,srcDisp1 ⟨j,n⟩,←wAdd];dsimp [src,p];rw [srcCalc]
  let v:=(a.setReg .x10 (W src)).setPC (a.pc+4)
  obtain ⟨in_,pv,mv',v10,rv⟩:=pointer o a (P+1) src .x10 .x21 _ (by decide) pa ptr1 a1
  have a2:v.getReg .x24+signExtend12 0=W scratchBase:=by
    rw [show v.getReg .x24=s.getReg .x24 from rfl,scr];exact BitVec.add_zero _
  let w:=(v.setReg .x12 (W scratchBase)).setPC (v.pc+4)
  obtain ⟨out,pw,mw,w12,rw'⟩:=pointer o v (P+2) scratchBase .x12 .x24 _ (by decide) pv ptr2 a2
  have w10:w.getReg .x10=W src:=(rw' _ (by decide)).trans v10
  have stable1:Stable s w:=by
    intro q nx ny nz;exact (rw' q ny).trans ((rv q nx).trans (ra _))
  have fw:=reg.stable stable1
  have mEq:w.mem=(tagStore s src (tagWord d 0)).mem:=mw.trans (mv'.trans ma)
  -- first call: the tagged source window, written to the scratch window
  have pend:Models s (pending (words s) d.val p 0):=by
    intro i _;unfold pending
    by_cases z:p=0
    · rw [if_pos z]
    · rw [if_neg z];unfold put
      by_cases e:8*i=floorAt d.val (p-1)+64
      · rw [if_pos e];have c:=pending_cell (d:=d.val) (by omega : 0<p)
        exact inv.fresh i (by split at c <;> omega) (by split at c <;> omega)
      · rw [if_neg e]
  have raw1:o.compression (readBuffer w src 96)=reply o d p s 0:=
    (congrArg o.compression (S5Machine.read_congr_mem w _ _ _ mEq)).trans (sourceBlock cut hp inv.tree pend)
  obtain ⟨z,query1,pz,rz,rmem⟩:=issue o w (P+3) src scratchBase d cut false _ fw.toMode pw call1 w10 w12 fw.mask sf sa
    (by decide) (by decide) raw1
  -- x10 := scratch, x12 := destination
  have z12:z.getReg .x12=W scratchBase:=(rz _ (by decide)).trans w12
  have add:z.getReg .x12+signExtend12 0=W scratchBase:=by rw [z12];exact BitVec.add_zero _
  let y:=(z.setReg .x10 (W scratchBase)).setPC (z.pc+4)
  obtain ⟨set1,py,ym,y10,ry⟩:=pointer o z (P+4) scratchBase .x10 .x12 0 (by decide) pz mv add
  have y22:y.getReg .x22=s.getReg .x22:=
    (ry _ (by decide)).trans ((rz _ (by decide)).trans (stable1 _ (by decide) (by decide) (by decide)))
  have a3:y.getReg .x22+signExtend12 (im (gap j))=W dst:=by
    rw [y22,reg.dst,offset _ _ (by unfold gap;omega),←dstCalc]
  let x:=(y.setReg .x12 (W dst)).setPC (y.pc+4)
  obtain ⟨set2,px,xm,x12,rx⟩:=pointer o y (P+5) dst .x12 .x22 _ (by decide) py ptr3 a3
  have x10:x.getReg .x10=W scratchBase:=(rx _ (by decide)).trans y10
  have stable2:Stable s x:=by
    intro q nx ny nz;exact (rx q ny).trans ((ry q nx).trans ((rz q nz).trans (stable1 q nx ny nz)))
  have fx:=reg.stable stable2
  have xmem:x.mem=(S5Machine.store w scratchBase (reply o d p s 0)).mem:=xm.trans (ym.trans rmem)
  -- second call: the scratch window holds the continuation block
  have back (a n : Nat) (lo:scratchBase+32≤a) (hi:a+n≤scratchBase+96) : readBuffer x a n=readBuffer s a n:=by
    have e1:readBuffer x a n=readBuffer w a n:=(S5Machine.read_congr_mem _ _ _ _ xmem).trans
      (S5Machine.store_away w scratchBase (reply o d p s 0) a n (by omega) (by omega) (Or.inr lo))
    have e2:readBuffer w a n=readBuffer s a n:=(S5Machine.read_congr_mem w (tagStore s src (tagWord d 0)) _ _ mEq).trans
      (S5Machine.read_after_store_outside s (src+64) _ a n (by omega) (by omega) (by omega) (Or.inr (by omega)))
    exact e1.trans e2
  have win:readBuffer x scratchBase 96=S5Machine.parentBlock (reply o d p s 0) 0 (tagWord d ⟨1,by omega⟩):=by
    apply S5Machine.read_parent_block
    · rw [S5Machine.read_congr_mem _ _ _ _ xmem];exact S5Machine.store_read _ _ _
    · exact (back (scratchBase+32) 32 le_rfl (by omega)).trans inv.low
    · exact (back (scratchBase+64) 8 (by omega) (by omega)).trans inv.tag
    · exact (back (scratchBase+72) 24 (by omega) le_rfl).trans inv.high
  have raw2:o.compression (readBuffer x scratchBase 96)=reply o d p s 1:=by
    have e:=S5Machine.parentBlock_next d ⟨0,by decide⟩ (reply o d p s 0)
    exact (congrArg o.compression (win.trans e)).trans (reply_next o d cut p 0 s).symm
  obtain ⟨u,query2,pu,ru,umem⟩:=issue o x (P+6) scratchBase dst d cut true _ fx.toMode px call2 x10 x12 fx.mask
    (by decide) (by decide) df da raw2
  -- the memory after the lane
  have chain (a n : Nat) (fit:a+n≤2^36) (d1:a+n≤dst ∨ dst+32≤a) (d2:a+n≤scratchBase ∨ scratchBase+32≤a)
      (d3:a+n≤src+64 ∨ src+72≤a) : readBuffer u a n=readBuffer s a n:=by
    have e1:readBuffer u a n=readBuffer x a n:=(S5Machine.read_congr_mem _ _ _ _ umem).trans
      (S5Machine.store_away x dst (projected d true (reply o d p s 1)) a n (by omega) (by omega) d1)
    have e2:readBuffer x a n=readBuffer w a n:=(S5Machine.read_congr_mem _ _ _ _ xmem).trans
      (S5Machine.store_away w scratchBase (reply o d p s 0) a n (by omega) (by omega) d2)
    have e3:readBuffer w a n=readBuffer s a n:=(S5Machine.read_congr_mem w (tagStore s src (tagWord d 0)) _ _ mEq).trans
      (S5Machine.read_after_store_outside s (src+64) _ a n (by omega) (by omega) (by omega) d3)
    exact e1.trans (e2.trans e3)
  have node:readBuffer u dst 32=readBuffer (nextGhost o d p s) dst 32:=by
    rw [S5Machine.read_congr_mem _ _ _ _ umem,S5Machine.store_read];unfold nextGhost;rw [S5Machine.store_read,two];rfl
  have eff:NodeEffect o.compression d p s u:=by
    have ghost:=ghostEffect o d p s cut hp
    constructor
    · exact node.trans ghost.value
    · intro a n fit away tag
      obtain ⟨t1,t2⟩:=tag cut
      change a+n≤dst ∨ dst+32≤a at away
      change a+n≤src+64 ∨ src+64+8≤a at t1
      exact chain a n fit away (by rcases t2 with h|h;exact Or.inl h;exact Or.inr (by omega)) (by omega)
  refine ⟨u,?_,pu.trans (congrArg pcAt (by simp [replyOps] <;> omega)),fx.stable (fun q _ _ ne=>ru q ne),
    (ru _ (by decide)).trans ((stable2 _ (by decide) (by decide) (by decide)).trans scr),
    ⟨S5Machine.node_frame inv.tree eff hp,S5Machine.grow_row inv.tree inv.done eff hp,?_,?_,?_,?_⟩⟩
  · have total:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp
      (S5Machine.runs_comp (S5Machine.runs_comp save in_) out) query1) set1) set2) query2
    convert total using 1 <;> simp [replyOps]
  · intro i lo hi
    have step:=floor_succ d.val p
    have lo':floorAt d p+32≤8*i:=by split at step <;> omega
    have ri:=chain (8*i) 8 (by omega) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    rw [S5Machine.read_word u (8*i) (by omega),S5Machine.read_word s (8*i) (by omega)] at ri
    exact ri.trans (inv.fresh i (by omega) hi)
  · exact (chain (scratchBase+32) 32 (by decide) (Or.inr (by omega)) (Or.inr le_rfl) (Or.inr (by omega))).trans inv.low
  · exact (chain (scratchBase+64) 8 (by decide) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))).trans inv.tag
  · exact (chain (scratchBase+72) 24 (by decide) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))).trans inv.high
theorem rows0 (o : Oracle) (tail : Bool) (b k : Nat) (len:k≤validLanes 0 tail) (room:42*b+k≤count (height 0))
    (s salt : MachineState) (base : Nat→Output) (ip:s.pc=pcAt (origin 0 tail)) (regs:LaneRegs (height 0) b s)
    (scr:s.getReg .x24=W scratchBase) (st:Inv0 o base salt (height 0) (42*b) s) :
    ∃ t,Run o s t (10*k) (24*k) (2*k) ∧ t.pc=pcAt (lane0PC tail k) ∧ LaneRegs (height 0) b t ∧
      t.getReg .x24=W scratchBase ∧ Inv0 o base salt (height 0) (42*b+k) t := by
  induction k with
  | zero=>
    refine ⟨s,by simpa only [Nat.mul_zero] using S5Machine.runs_id .commit true o s,?_,regs,scr,st⟩
    rw [show lane0PC tail 0=origin 0 tail from by simp [lane0PC]];exact ip
  | succ k ih=>
    obtain ⟨a,head,pa,ra,xa,sa⟩:=ih (by omega) (by omega)
    have n42:k<42:=by unfold validLanes at len;split at len <;> omega
    obtain ⟨t,run,pt,rt,xt,st'⟩:=lane0 o (height 0) (chained 0) (by decide) b k (lane0PC tail k) n42 (by omega) a salt base
      ra xa pa sa (sites0.2.2.2 tail ⟨k,n42⟩ (by change k<validLanes 0 tail;omega))
    refine ⟨t,?_,pt.trans (congrArg pcAt (by unfold lane0PC;ring)),rt,xt,st'⟩
    have total:=S5Machine.runs_comp head run
    convert total using 1 <;> ring
theorem bulk0 (o : Oracle) (k : Nat) (bk:k≤count (height 0)/42)
    (s salt : MachineState) (base : Nat→Output) (pc:s.pc=pcAt (loop 0)) (r:LaneRegs (height 0) 0 s)
    (scr:s.getReg .x24=W scratchBase) (init:Inv0 o base salt (height 0) 0 s) :
    ∃ t,Run o s t (423*k) (423*k+7*(84*k)) (84*k) ∧ t.pc=pcAt (if k<count (height 0)/42 then loop 0 else origin 0 true) ∧
      LaneRegs (height 0) k t ∧ t.getReg .x24=W scratchBase ∧ Inv0 o base salt (height 0) (42*k) t := by
  induction k with
  | zero=>
    refine ⟨s,by simpa only [Nat.mul_zero,Nat.add_zero] using S5Machine.runs_id .commit true o s,?_,r,scr,init⟩
    rw [if_pos (show 0<count (height 0)/42 by decide)];exact pc
  | succ k ih=>
    have more:k<count (height 0)/42:=by omega
    obtain ⟨a,pre,pa,ra,xa,sa⟩:=ih more.le
    rw [if_pos more] at pa
    obtain ⟨b,bank,pb,rb,xb,sb⟩:=rows0 o false k 42 le_rfl (by omega) a salt base pa ra xa sa
    rw [sites0.2.1] at pb
    obtain ⟨c,inc,pc',mc,rc,kc⟩:=bump o 0 k b more pb rb
    obtain ⟨t,edge,pt,mt,rt,kt⟩:=branch o 0 (k+1) c bk pc' rc
    have total:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp pre bank) inc) edge
    refine ⟨t,?_,by simpa only [decide_eq_true_eq] using pt,rt,(kt _).trans ((kc _ (by decide) (by decide)).trans xb),
      (sb.same (mt.trans mc))⟩
    convert total using 1 <;> simp [closeOps] <;> omega
def scratchKnown : KnownRegs := fun r=>if r=.x24 then some (W scratchBase) else none
theorem scratch_kept : ((header 0).foldl S5Machine.knownStep scratchKnown) .x24=some (W scratchBase) := by decide +kernel
def stage0Steps := (header 0).length+1+423*(count (height 0)/42)+10*(count (height 0)%42)
theorem stage0 (o : Oracle) (s salt : MachineState) (base : Nat→Output) (ip:s.pc=pcAt (entry 0)) (mode:Mode s)
    (scr:s.getReg .x24=W scratchBase) (known:TreeState o.compression base salt 8 s) (blank:Fresh (words s) (floorAt 8 0))
    (low:readBuffer s (scratchBase+32) 32=0) (high:readBuffer s (scratchBase+72) 24=0) :
    ∃ t,Run o s t stage0Steps (stage0Steps+7*(count (height 0)*calls (height 0))) (count (height 0)*calls (height 0)) ∧
      t.pc=pcAt (ending 0) ∧ Mode t ∧ t.getReg .x27=4032 ∧ t.getReg .x24=W 7650410528 ∧ TreeState o.compression base salt 9 t ∧ Fresh (words t) (floorAt 9 0) := by
  have sb:scratchBase=7650410528:=rfl
  obtain ⟨a,head,p0,m0,r0,agree⟩:=enter o 0 s ip mode (fun z=>absurd rfl z) scr
  -- the header leaves the scratch pointer alone
  have start:S5Machine.Agrees scratchKnown s:=by
    intro r v e
    by_cases h:r=.x24
    · subst h
      have ev:some (W scratchBase)=some v:=e
      rw [←Option.some.inj ev];exact scr
    · have ev:(none : Option Word)=some v:=by change (if r=.x24 then _ else none)=_ at e;rw [if_neg h] at e;exact e
      exact absurd ev (by simp)
  have xa:a.getReg .x24=W scratchBase:=agree scratchKnown start .x24 _ scratch_kept
  -- the prelude stores the layer's second tag into the scratch window
  have t1:a.getReg .x1=tagWord (height 0) ⟨1,by omega⟩:=r0.tag ⟨1,by omega⟩ (by decide)
  obtain ⟨store,pb,regs,mem⟩:=singleStore o a (entry 0+(header 0).length) (scratchBase+64) .x24 .x1 64 _ p0
    (R4.hasOp_sound sites0.1) (by rw [xa];exact (BitVec.ofNat_add ..).symm) t1 (by decide) (by decide)
  let b:=(a.setMem (W (scratchBase+64)) (tagWord (height 0) ⟨1,by omega⟩)).setPC (a.pc+4)
  have lp:entry 0+(header 0).length+1=loop 0:=by decide
  rw [lp] at pb
  have rb:LaneRegs (height 0) 0 b:=r0.stable (fun q _ _ _=>regs q)
  have xb:b.getReg .x24=W scratchBase:=(regs _).trans xa
  have rd (x n : Nat) (fit:x+n≤2^36) (apart:x+n≤scratchBase+64 ∨ scratchBase+72≤x) : readBuffer b x n=readBuffer s x n:=by
    exact (S5Machine.read_congr_mem _ _ _ _ mem).trans ((S5Machine.read_after_store_outside a (scratchBase+64) _ x n
      (by decide) (by decide) (by omega) apart).trans (S5Machine.read_congr_mem _ _ _ _ m0))
  have inv:Inv0 o base salt (height 0) 0 b:=by
    have ce:Ceiling=5905584160:=rfl
    refine ⟨lowFrame known (fun x n fit=>rd x n (by omega) (Or.inl (by omega))),fun _ bad=>absurd bad (by omega),
      ?_,(rd (scratchBase+32) 32 (by decide) (Or.inl le_rfl)).trans low,?_,(rd (scratchBase+72) 24 (by decide) (Or.inr le_rfl)).trans high⟩
    · intro i lo hi
      have ri:=rd (8*i) 8 (by omega) (Or.inl (by omega))
      rw [S5Machine.read_word b (8*i) (by omega),S5Machine.read_word s (8*i) (by omega)] at ri
      exact ri.trans (blank i lo hi)
    · rw [S5Machine.read_congr_mem _ _ _ _ mem,
        S5Machine.read_word (a.setMem (W (scratchBase+64)) (tagWord (height 0) ⟨1,by omega⟩)) (scratchBase+64) (by decide)]
      exact MachineState.getMem_setMem_eq
  -- the loop, the tail, and the closed level
  have cnt:count (height 0)=21846:=by decide
  obtain ⟨c,blocks,pc1,rc,xc,sc⟩:=bulk0 o (count (height 0)/42) le_rfl b salt base pb rb xb inv
  rw [if_neg (show ¬count (height 0)/42<count (height 0)/42 by omega)] at pc1
  obtain ⟨t,body,pt,rt,_,st⟩:=rows0 o true (count (height 0)/42) (count (height 0)%42) (by simp [validLanes])
    (by omega) c salt base pc1 rc xc sc
  rw [show 42*(count (height 0)/42)+count (height 0)%42=count (height 0) by omega] at st
  have ends:lane0PC true (count (height 0)%42)=ending 0:=sites0.2.2.1
  refine ⟨t,?_,pt.trans (congrArg pcAt ends),rt.toMode,rt.stride,rt.scratch,S5Machine.close_level st.tree st.done,?_⟩
  · have run:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp head store) blocks) body
    convert run using 1 <;> decide
  · intro i lo hi;exact st.fresh i ((end_floor (height 0) (chained 0)).trans lo) hi
end CommitGolfCandidate.RungD.Stream
