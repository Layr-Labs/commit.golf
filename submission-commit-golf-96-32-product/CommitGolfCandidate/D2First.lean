import CommitGolfCandidate.D2Carry
import CommitGolfCandidate.D2StreamROM
import CommitGolfCandidate.RungAPointers
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W)
open S5Machine (pcAt srcAddr dstAddr tagStore tagWord count chained)
open Chained (Height calls Output)
private theorem wAdd (x y : Nat) : W (x + y) = W x + W y := BitVec.ofNat_add x y
theorem srcCalc (d : Height) (b j : Nat) : srcAddr d (42*b+j)=srcAddr d (42*b)+96*j := by unfold srcAddr S5Machine.rowAddress;omega
theorem dstCalc (d : Height) (b j : Nat) : dstAddr d (42*b+j)=dstAddr d (42*b)+gap j := by
  rw [dst_floor,dst_floor];unfold floorAt gap;omega
private theorem offset (base n : Nat) (small:n<2048) : W base+signExtend12 (im n)=W (base+n) :=
  R4.add_signExtend12_ofNat_small base n small
private theorem srcDisp0 : ∀ j:Fin 42, W 2048+signExtend12 (srcIm0 j.val)=W (96*j.val+64) := by decide +kernel
private theorem srcDisp1 : ∀ j:Fin 42, W 2048+signExtend12 (srcIm1 j.val)=W (96*j.val) := by decide +kernel
private theorem addStable {s t : MachineState} {reg : Reg} (one:reg=.x10 ∨ reg=.x12)
    (outside:∀ q,q≠reg → t.getReg q=s.getReg q) : Stable s t := by intro q x y z;apply outside;rcases one with rfl|rfl;exact x;exact y
theorem first (o : Oracle) (d : Height) (b j P : Nat) (cut:S5Machine.chained d) (n:j<42) (hp:42*b+j<count d)
    (s ghost salt : MachineState) (base : Nat→Output) (tag : Word) (reg:LaneRegs d b s) (ip:s.pc=pcAt P)
    (old:S5Machine.TreeState o.compression base salt d.val ghost) (mem:Models s (pending (words ghost) d.val (42*b+j) tag))
    (empty:Fresh (words ghost) (floorAt d.val (42*b+j))) (enc:R4.listed P (headOps d (ahead d b) j)) :
    let p:=42*b+j;let size:=5+(if j%2=1 then 1 else 0);let dst:=dstAddr d p
    ∃ u,Run o s u size (size+7) 1 ∧ u.pc=pcAt (P+size) ∧ LaneRegs d b u ∧ u.getReg .x10=W dst ∧ u.getReg .x12=W dst ∧
      Models u (rawWords (tagged d p ghost) dst (reply o d p ghost 0) none) := by
  intro p size dst
  let src:=srcAddr d p
  obtain ⟨sf,sa,df,da⟩:=S5Machine.buffers hp
  change src+96≤MEMORY_BYTES at sf
  change src%8=0 at sa
  change dst+32≤MEMORY_BYTES at df
  change dst%8=0 at da
  have t0:s.getReg .x29=tagWord d 0:=reg.tag 0 (Chained.calls_positive d)
  have xa:s.getReg .x21+signExtend12 (srcIm0 j)=W (src+64):=by
    rw [reg.src,wAdd,BitVec.add_assoc,srcDisp0 ⟨j,n⟩,←wAdd];dsimp [src,p];rw [srcCalc,Nat.add_assoc]
  have tagCode:R4.Site P (.SD .x21 .x29 (srcIm0 j)):=by have z:=R4.listHere enc 0 (by simp [headOps]);simpa [headOps,R4.Site,R4.Here] using z
  have ptr1:R4.Site (P+1) (.ADDI .x10 .x21 (srcIm1 j)):=by have z:=R4.listHere enc 1 (by simp [headOps]);simpa [headOps,R4.Site,R4.Here] using z
  have ptr2:R4.Site (P+2) (.ADDI .x12 .x22 (dstIm (ahead d b) j)):=by have z:=R4.listHere enc 2 (by simp [headOps]);simpa [headOps,R4.Site,R4.Here] using z
  have call:R4.listed (P+3) (replyOps false):=by
    have h:=List.all_eq_true.mp enc ⟨3,by simp [headOps]⟩ (List.mem_finRange ..)
    change R4.hasOp (P+3) .ECALL=true at h;simpa [replyOps,R4.listed,List.finRange_succ] using h
  have mv:R4.Site (P+4) (.ADDI .x10 .x12 0):=by have z:=R4.listHere enc 4 (by simp [headOps]);simpa [headOps,R4.Site,R4.Here] using z
  let a:=(tagStore s src (tagWord d 0)).setPC (s.pc+4)
  obtain ⟨save,pa,ra,ma⟩:=singleStore o s P (src+64) .x21 .x29 _ _ ip tagCode xa t0 (by omega) (by omega)
  have a1:a.getReg .x21+signExtend12 (srcIm1 j)=W src:=by
    rw [show a.getReg .x21=s.getReg .x21 from rfl,reg.src,wAdd,BitVec.add_assoc,srcDisp1 ⟨j,n⟩,←wAdd];dsimp [src,p];rw [srcCalc]
  let v:=(a.setReg .x10 (W src)).setPC (a.pc+4)
  obtain ⟨in_,pv,mv',v10,rv⟩:=pointer o a (P+1) src .x10 .x21 _ (by decide) pa ptr1 a1
  have a2:v.getReg .x22+signExtend12 (dstIm (ahead d b) j)=W dst:=by
    rw [show v.getReg .x22=s.getReg .x22 from rfl,reg.dst,wAdd,BitVec.add_assoc,dstIm_ok (ahead d b) ⟨j,n⟩,←wAdd,←dstCalc]
  let w:=(v.setReg .x12 (W dst)).setPC (v.pc+4)
  obtain ⟨out,pw,mw,w12,rw'⟩:=pointer o v (P+2) dst .x12 .x22 _ (by decide) pv ptr2 a2
  have w10:w.getReg .x10=W src:=(rw' _ (by decide)).trans v10
  have stable:Stable s w:=by
    intro q nx ny nz;exact (rw' q ny).trans ((rv q nx).trans (ra _))
  have fw:=reg.stable stable
  have mEq:w.mem=(tagStore s src (tagWord d 0)).mem:=mw.trans (mv'.trans ma)
  have raw:o.compression (readBuffer w src 96)=reply o d p ghost 0:=
    (congrArg o.compression (S5Machine.read_congr_mem w _ _ _ mEq)).trans (sourceBlock cut hp old mem)
  let f:=put (pending (words ghost) d.val p tag) (src+64) (tagWord d 0)
  have modeled:Models w f:=(mem.word _ _ (by change srcAddr d p+96≤2^36 at sf;dsimp [src];omega)).mem mEq
  obtain ⟨z,query,pz,rz,rmem⟩:=issue o w (P+3) src dst d cut false _ fw.toMode pw call w10 w12 fw.mask sf sa df da raw
  let u:=(z.setReg .x10 (W dst)).setPC (z.pc+4)
  have z12:z.getReg .x12=W dst:=(rz _ (by decide)).trans w12
  have add:z.getReg .x12+signExtend12 0=W dst:=by rw [z12];exact BitVec.add_zero _
  obtain ⟨set_,pu,um,u10,ru⟩:=pointer o z (P+4) dst .x10 .x12 0 (by decide) pz mv add
  have uf:LaneRegs d b u:=(fw.stable (fun q _ _ z=>rz _ z)).stable (addStable (Or.inl rfl) ru)
  have u12:u.getReg .x12=W dst:=(ru _ (by decide)).trans z12
  have go:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp save in_) out) query) set_
  have wmem:Models u (digest f dst (reply o d p ghost 0)):=(modeled.reply _ _ da df).mem (um.trans rmem)
  have A:=firstWords d p ghost tag (reply o d p ghost 0) cut hp empty
  rw [←dst_floor] at A
  have parity:p%2=j%2:=by dsimp [p];omega
  dsimp only at A
  rw [parity] at A
  by_cases odd:j%2=1
  · have zero:R4.Site (P+5) (.SD .x10 .x0 32):=by have z:=R4.listHere enc 5 (by simp [headOps,odd]);simpa [headOps,odd,R4.Site,R4.Here] using z
    have dstfit:dst+96≤Ceiling:=by rw [show dst= floorAt d p from dst_floor ..];exact (range d p cut hp).2.1
    obtain ⟨clear,ep,regs,wm⟩:=singleStore o u (P+5) (dst+32) .x10 .x0 32 0 pu zero (by rw [u10];exact (BitVec.ofNat_add ..).symm) rfl (by omega) (by change _≤2^36;unfold Ceiling at dstfit;omega)
    rw [if_pos odd] at A
    have post:Models ((u.setMem (W (dst+32)) 0).setPC (u.pc+4)) (put (digest f dst (reply o d p ghost 0)) (dst+32) 0):=
      (wmem.word _ _ (by unfold Ceiling at dstfit;omega)).mem wm
    rw [show size=6 from by simp [size,odd]]
    exact ⟨_,S5Machine.runs_comp go clear,ep,uf.stable (fun q _ _ _=>regs q),(regs _).trans u10,(regs _).trans u12,A ▸ post⟩
  · rw [if_neg odd] at A
    rw [show size=5 from by simp [size,odd]]
    exact ⟨u,go,pu,uf,u10,u12,A ▸ wmem⟩
end CommitGolfCandidate.RungD.Stream
