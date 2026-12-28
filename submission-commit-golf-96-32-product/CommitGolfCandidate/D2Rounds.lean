import CommitGolfCandidate.D2First
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output calls)
open S5Machine (pcAt dstAddr srcAddr tagWord tagStore count)
open S4.Machine (W)
def priorTag (d : Height) (i : Nat) := if i=0 then none else some (tagWord d ⟨i%16,by omega⟩)
theorem another (o : Oracle) (d : Height) (b p i P : Nat) (cut:S5Machine.chained d) (sub:i<15) (cq:i+1<calls d) (hp:p<count d)
    (s g : MachineState) (last : Bool) (reg:LaneRegs d b s) (pos:s.pc=pcAt P)
    (xp:s.getReg .x10=W (dstAddr d p)) (yp:s.getReg .x12=W (dstAddr d p))
    (fresh:Fresh (words g) (floorAt d p))
    (mem:Models s (rawWords (tagged d p g) (dstAddr d p) (reply o d p g i) (priorTag d i)))
    (code:R4.listed P (contOps (i+1) last)) :
    let n:=1+(replyOps last).length;let a:=dstAddr d p
    ∃ u,Run o s u n (n+7) 1 ∧ u.pc=pcAt (P+n) ∧ LaneRegs d b u ∧ u.getReg .x10=W a ∧ u.getReg .x12=W a ∧
      Models u (rawWords (tagged d p g) a (projected d last (reply o d p g (i+1))) (priorTag d (i+1))) := by
  intro n a
  have bound:=range d p cut hp
  rw [←dst_floor] at bound
  have al:a%8=0:=bound.2.2
  have fit:a+96≤2^36:=bound.2.1.trans (by decide)
  let k:Fin 16:=⟨i+1,by omega⟩
  let t:=tagStore s a (tagWord d k)
  have val:s.getReg (tagReg (i+1))=tagWord d k:=reg.tag k cq
  obtain ⟨one,rest⟩:=RungA.Kernel.listed_take (a:=[Instr.SD .x10 (tagReg (i+1)) 64]) (b:=replyOps last) code
  have sd:R4.Site P (.SD .x10 (tagReg (i+1)) 64):=by have z:=R4.listHere one 0 (by simp);simpa [R4.Site,R4.Here] using z
  have disp:s.getReg .x10+signExtend12 64=W (a+64):=by rw [xp];exact (BitVec.ofNat_add ..).symm
  let v:=t.setPC (s.pc+4)
  obtain ⟨store,pv,rv,mv⟩:=singleStore o s P (a+64) .x10 _ 64 (tagWord d k) pos sd disp val (by omega) (by change _≤2^36;omega)
  have reset:Models v (put (rawWords (tagged d p g) a (reply o d p g i) (priorTag d i)) (a+64) (tagWord d k)):=
    (mem.word _ _ (by omega)).mem mv
  have ef:=reg.stable (fun q _ _ _=>rv q)
  have raw: o.compression (readBuffer v a 96)=reply o d p g (i+1):=by
    change o.compression (readBuffer v a 96)=_
    have readEq:=S5Machine.read_congr_mem v t a 96 mv
    have ff:=tagFresh cut hp fresh
    rw [←dst_floor] at ff
    exact (congrArg o.compression (readEq.trans (continuationBlock d ⟨i,sub⟩ mem al bound.2.1 ff))).trans (reply_next o d cut p i g).symm
  obtain ⟨u,go,ip,ru,mu⟩:=issue o v (P+1) a a d cut last _ ef.toMode pv rest
    ((rv _).trans xp) ((rv _).trans yp) ef.mask fit al (by change _≤2^36;omega) al raw
  have model:Models u (digest (put (rawWords (tagged d p g) a (reply o d p g i) (priorTag d i)) (a+64) (tagWord d k)) a
        (projected d last (reply o d p g (i+1)))) := (reset.reply _ _ al (by omega)).mem mu
  rw [nextWords] at model
  have next:priorTag d (i+1)=some (tagWord d k):=by
    unfold priorTag;rw [if_neg (by omega : i+1≠0)];congr 2;apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
  refine ⟨u,?_,ip.trans (congrArg pcAt (by dsimp [n];omega)),ef.stable (fun q _ _ ne=>ru q ne),
    (ru _ (by decide)).trans ((rv _).trans xp),(ru _ (by decide)).trans ((rv _).trans yp),next.symm ▸ model⟩
  have total:=S5Machine.runs_comp store go
  convert total using 1 <;> dsimp [n] <;> omega
def firstSize (j : Nat) := 5+(if j%2=1 then 1 else 0)
def useSize (first j : Nat) (done_ : Bool) := first+2*j+(if done_ then 3 else 0)
def RoundSites (l : Layer) (tail : Bool) (i j : Nat) : Prop :=
  let d:=height l
  let p:=(if tail then latch l+2 else bankSlot l i) + span d j
  R4.listed p (headOps d (oddBank i) j)=true ∧ ∀ k:Fin 15,k.val+1<calls d →
    R4.listed (p+firstSize j+2*k.val) (contOps (k.val+1) (decide (k.val+2=calls d)))=true
instance (l tail i j) : Decidable (RoundSites l tail i j) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
def Checks (l : Layer) : Prop :=
  ∀ tail:Bool,∀ i:Fin (bankPeriod (height l)), (tail=true → i.val=0) →
    ∀ j:Fin 42,j.val<validLanes l tail → RoundSites l tail i.val j.val
instance (l : Layer) : Decidable (Checks l) := by unfold Checks; infer_instance
private theorem part1 : Checks 1 := by decide +kernel
private theorem part2 : Checks 2 := by decide +kernel
private theorem part3 : Checks 3 := by decide +kernel
private theorem part4 : Checks 4 := by decide +kernel
private theorem part5 : Checks 5 := by decide +kernel
private theorem part6 : Checks 6 := by decide +kernel
private theorem part7 : Checks 7 := by decide +kernel
theorem roundsROM (l : Layer) (nz:l.val≠0) (tail : Bool) (b : Nat)
    (last : tail=true → b=count (height l)/42) (j : Fin 42) (ok : j.val<validLanes l tail) :
    RoundSites l tail (bankIndex (height l) b) j.val := by
  have h : Checks l := by
    revert nz
    fin_cases l
    · intro nz;exact (nz rfl).elim
    · intro _;exact part1
    · intro _;exact part2
    · intro _;exact part3
    · intro _;exact part4
    · intro _;exact part5
    · intro _;exact part6
    · intro _;exact part7
  have phase : tail=true → bankIndex (height l) b=0 := by
    intro t;rw [last t];exact bankEndPhase l
  exact h tail ⟨bankIndex (height l) b,bankIndex_lt (height l) b⟩ phase j ok
end CommitGolfCandidate.RungD.Stream
