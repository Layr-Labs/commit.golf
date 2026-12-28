import CommitGolfCandidate.D2Node
import CommitGolfCandidate.D2StageRegs
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output calls)
open S5Machine (pcAt srcAddr dstAddr count TreeState)
open S4.Machine (W)
theorem rows (o : Oracle) (l : Layer) (nz:l.val≠0) (tail : Bool) (b k : Nat) (lastBank:tail=true → b=count (height l)/42) (len:k≤validLanes l tail) (room:42*b+k≤count (height l))
    (s salt : MachineState) (base : Nat→Output) (ip:s.pc=pcAt (origin l tail b)) (regs:LaneRegs (height l) b s)
    (st:State o base salt (height l) (42*b) s) :
    let d:=height l;let n:=span d k
    ∃ t, Run o s t n (n+7*(k*calls d)) (k*calls d) ∧ t.pc=pcAt (lanePC l tail b k) ∧ LaneRegs d b t ∧
      State o base salt d (42*b+k) t ∧ (0<k → t.getReg .x12=W (dstAddr d (42*b+(k-1)))) := by
  induction k with
  | zero=>
    refine ⟨s,?_,ip,regs,st,fun bad=>by omega⟩
    simpa only [span,Nat.mul_zero,Nat.zero_div,Nat.add_zero,Nat.zero_mul] using S5Machine.runs_id .commit true o s
  | succ k ih=>
    obtain ⟨a,head,pa,ra,sa,_⟩:=ih (by omega) (by omega)
    obtain ⟨t,run,pt,rt,ss,ptr⟩:=node o l nz tail b k lastBank (by omega) a salt base (by omega) ra pa sa
    let d:=height l
    have total:=S5Machine.runs_comp head run
    have amt:span d (k+1)=span d k+(6+2*calls d+k%2):=by unfold span;rw [Nat.mul_succ];omega
    refine ⟨t,?_,pt,rt,ss,fun _=>ptr⟩
    change Run o s t (span d (k+1)) _ _
    rw [amt];convert total using 1 <;> dsimp only [d] at * <;> simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at * <;> omega
/-- Each bank advances its two address registers as indicated by the encoded
    rotation. A conditional branch and its jump run only at the group's end. -/
def loopSteps (l : Layer) : Nat → Nat
  | 0 => 0
  | b+1 => loopSteps l b + bankWords l + (rotateBank (height l) b).length + edgeCost l (b+1)
theorem bulk (o : Oracle) (l : Layer) (nz:l.val≠0) (k : Nat) (bk:k≤count (height l)/42)
    (s salt : MachineState) (base : Nat→Output) (pc:s.pc=pcAt (loop l)) (r:LaneRegs (height l) 0 s)
    (init:State o base salt (height l) 0 s) :
    let d:=height l;let n:=loopSteps l k
    ∃ t,Run o s t n (n+7*((42*k)*calls (height l))) ((42*k)*calls (height l)) ∧ t.pc=pcAt (nextBank l k) ∧
      LaneRegs d k t ∧ State o base salt d (42*k) t := by
  have enough:1<count (height l)/42:=(shape l).1
  induction k with
  | zero=>
    refine ⟨s,?_,?_,r,init⟩
    · simp only [loopSteps,Nat.mul_zero,Nat.zero_mul,Nat.add_zero];exact S5Machine.runs_id .commit true o s
    · have at0 : boundary l 0 := bankIndex_zero _
      rw [nextBank,if_pos (by omega : 0<count (height l)/42),atBoundary at0];exact pc
  | succ k ih=>
    have more:k<count (height l)/42:=by omega
    obtain ⟨a,pre,pa,ra,sa⟩:=ih more.le
    rw [nextBank,if_pos more] at pa
    obtain ⟨b,bank,pb,rb,sb,_⟩:=rows o l nz false k 42 (by simp) le_rfl (by omega) a salt base pa ra sa
    have bankPC : b.pc=pcAt (bankStart l k+bankWords l) := by
      rw [bankWords,if_neg nz];exact pb
    obtain ⟨c,inc,pc',mc,rc⟩:=bump o l k b more bankPC rb
    obtain ⟨t,last,pt,mt,rt⟩:=edge o l (k+1) c bk pc' rc
    have total:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp pre bank) inc) last
    have q:42*(k+1)*calls (height l)=42*k*calls (height l)+42*calls (height l):=by ring
    refine ⟨t,?_,pt,rt,?_⟩
    · change Run o s t (loopSteps l (k+1)) (loopSteps l (k+1)+7*((42*(k+1))*calls (height l))) ((42*(k+1))*calls (height l))
      rw [loopSteps,bankWords,if_neg nz,q];convert total using 1 <;> omega
    · rw [Nat.mul_succ];exact sb.same (mt.trans mc)
private theorem moveTree {o : Oracle} {base salt d g u} (old:TreeState o.compression base salt d g) (dBound:d≤24)
    (eq:Models u (words g)) : TreeState o.compression base salt d u := by
  have same (a n : Nat) (b:a+n≤2^36) := eq.all (Models.start g) a n b
  constructor
  · intro h b i bi;exact (same _ _ ((S5Machine.parent_below_salts h i bi).trans (by decide))).trans (old.nodes h b i bi)
  · intro a n lo hi;exact (same _ _ (hi.trans (by decide))).trans (old.salts a n lo hi)
  · exact old.deep
  · intro h p k pad
    have lim:=S5Machine.padValid h p k pad
    obtain ⟨hi,lo⟩:=old.pads h p k pad
    refine ⟨(same _ _ (by change _+32≤5905584160 at lim;omega)).trans hi,fun b=>(same _ _ (by change _+32≤5905584160 at lim;omega)).trans (lo b)⟩
def stageSteps (l : Layer) := let d:=height l;(header l).length+1+loopSteps l (count d/42)+span d (count d%42)+1
theorem stage (o : Oracle) (l : Layer) (nz:l.val≠0) (s salt : MachineState) (base : Nat→Output) (ip:s.pc=pcAt (entry l)) (mode:Mode s)
    (x27:s.getReg .x27=4032) (x24:s.getReg .x24=W 7650410528) (known:TreeState o.compression base salt (height l).val s) (blank:Fresh (words s) (floorAt (height l) 0))
    (carry:CarryOut (prevHeight l) s) :
    let d:=height l;let steps:=stageSteps l;let q:=count d*calls d
    ∃ t,Run o s t steps (steps+7*q) q ∧ t.pc=pcAt (ending l) ∧ Mode t ∧ t.getReg .x27=4032 ∧ t.getReg .x24=W 7650410528 ∧ TreeState o.compression base salt (d.val+1) t ∧
      Fresh (words t) (floorAt (d.val+1) 0) ∧ CarryOut d t := by
  intro d steps q
  let full:=count d/42;let tail:=count d%42
  have sum:42*full+tail=count d:=Nat.div_add_mod (count d) 42
  have non:0<tail:=(shape l).2.1
  obtain ⟨jb,jd,jt⟩:=hops l nz
  have found:=S5Machine.decoded_site jb jd s ip
  let s1:=s.setPC (pcAt (headerStart l))
  have jmp:Run o s s1 1 1 0:=S5Machine.runs_step found (by change some (s.setPC (s.pc+signExtend21 _))=_;rw [ip,jt])
  obtain ⟨a,head0,p00,m0,r00,_⟩:=enter o l s1 rfl ⟨mode.compress,mode.length,mode.kind⟩ (fun _=>x27) x24 (fun _=>⟨carry.tag0,carry.mask,carry.src,carry.dst⟩)
  have e:=(headers l).2.2.1;rw [show prelude l=0 from if_neg nz] at e
  have p0:a.pc=pcAt (loop l):=p00.trans (congrArg pcAt (by omega))
  have head:Run o s a ((header l).length+1) ((header l).length+1) 0:=by
    have h:=S5Machine.runs_comp jmp head0
    convert h using 1 <;> omega
  have m0':a.mem=s.mem:=m0
  have r0:LaneRegs (height l) 0 a:=r00
  have init:State o base salt d 0 s:=⟨⟨s,0,known,fun _ bad=>by omega,blank,Models.start s⟩⟩
  obtain ⟨b,blocks,p1,r1,s1⟩:=bulk o l nz full le_rfl a salt base p0 r0 (init.same m0')
  rw [nextBank,if_neg (by dsimp [full,d];omega : ¬full<count (height l)/42)] at p1
  obtain ⟨c,body,cp,rc,sc,pointer⟩:=rows o l nz true full tail (fun _=>rfl) le_rfl sum.le b salt base p1 r1 s1
  change c.pc=pcAt (lanePC l true (count (height l)/42) (validLanes l true)) at cp
  rw [(allSites l nz).2] at cp
  change State o base salt d (42*full+tail) c at sc
  rw [sum] at sc
  obtain ⟨g,tag,prev,out,fresh,view⟩:=sc.witness
  have hcount:0<count d:=by omega
  let j:=count d-1
  let addr:=floorAt d j+64
  have lim:=range d j (chained l) (by dsimp [j];omega)
  have dst:c.getReg .x12=W (floorAt d j):=by have val:=pointer non;rw [dst_floor] at val;exact val.trans (congrArg (fun i=>W (floorAt d i)) (by dsimp [j];omega))
  obtain ⟨done_,pc',regs,mem⟩:=singleStore o c (ending l-1) addr .x12 .x0 64 0 cp (R4.hasOp_sound (allSites l nz).1)
    (by rw [dst];exact (BitVec.ofNat_add ..).symm) rfl (by dsimp [addr];omega) (by change _≤2^36;dsimp [addr];unfold Ceiling at lim;omega)
  let t:=(c.setMem (W addr) 0).setPC (c.pc+4)
  have zero:Models t (words g):=by
    have endMem:Models t (put (pending (words g) d (count d) tag) addr 0):=(view.word addr 0 (by dsimp [addr];unfold Ceiling at lim;omega)).mem mem
    intro i bi;rw [endMem _ bi]
    by_cases same:8*i=addr
    · rw [put,if_pos same]
      have loc:=pending_cell (d:=d.val) hcount
      have valid:floorAt d (count d)≤addr:=by dsimp [addr,j];split at loc <;> omega
      exact (fresh i (by omega) (by dsimp [addr] at same;omega)).symm
    · simp only [put,if_neg same,pending,if_neg (by omega : ¬count d=0)]
      exact if_neg same
  have ep:0<ending l:=(show ∀ l:Layer,0<ending l by decide) l
  have hdst : dstBias (ahead d full)=0 := by dsimp [ahead,full,d];rw [bankEndPhase l];rfl
  have cdst : c.getReg .x22=W (dstAddr d (42*(count d/42))) := by
    have h:=rc.dst;dsimp [full] at h;rw [hdst,Nat.add_zero] at h;exact h
  refine ⟨t,?_,pc'.trans (congrArg pcAt (by omega)),rc.toMode.stable (fun h _ _ _=>regs h),(regs _).trans rc.stride,(regs _).trans rc.scratch,
    moveTree (S5Machine.close_level prev out) (by have:=(height l).isLt;omega) zero,?_,
    ⟨(regs .x29).trans (rc.tag ⟨0,by decide⟩ (by have:=(shape l).2.2.2.1;show (0:Nat)<calls (height l);omega)), (regs .x30).trans rc.mask,
      (regs .x21).trans rc.src, (regs .x22).trans cdst⟩⟩
  · have run:=S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp head blocks) body) done_
    have queries:42*full*calls d+tail*calls d=q:=by dsimp [q];rw [←Nat.add_mul,sum]
    change Run o s t ((header l).length+1+loopSteps l full+span d tail+1)
      ((header l).length+1+(loopSteps l full+7*(42*full*calls d))+(span d tail+7*(tail*calls d))+1)
      (0+42*full*calls d+tail*calls d+0) at run
    change Run o s t ((header l).length+1+loopSteps l full+span d tail+1) (((header l).length+1+loopSteps l full+span d tail+1)+7*q) q
    convert run using 1 <;> omega
  · intro i lo hi;rw [zero _ (by unfold Ceiling at hi;omega)]
    exact fresh _ ((end_floor d (chained l)).trans lo) hi
end CommitGolfCandidate.RungD.Stream
