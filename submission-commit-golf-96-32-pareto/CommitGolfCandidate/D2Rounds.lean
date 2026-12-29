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
    (code:R4.listed P (contOps d (i+1) last)) :
    let n:=1+(replyOps d last).length;let a:=dstAddr d p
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
  obtain ⟨one,rest⟩:=RungA.Kernel.listed_take (a:=[Instr.SD .x10 (tagReg (i+1)) 64]) (b:=replyOps d last) code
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
def useSize (d : Height) (first j : Nat) (done_ : Bool) := first+2*j+(if done_ then trimCost d else 0)
def RoundSites (l : Layer) (tail : Bool) (j : Nat) : Prop :=
  let d:=height l;let p:=lanePC l tail j
  R4.listed p (headOps d j)=true ∧ ∀ i:Fin 15,i.val+1<calls d →
    R4.listed (p+firstSize j+2*i.val) (contOps d (i.val+1) (decide (i.val+2=calls d)))=true
instance (l tail j) : Decidable (RoundSites l tail j):=inferInstanceAs (Decidable (_ ∧ _))
private theorem part0 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 0 tail → RoundSites 0 tail j := by decide +kernel
private theorem part1 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 1 tail → RoundSites 1 tail j := by decide +kernel
private theorem part2 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 2 tail → RoundSites 2 tail j := by decide +kernel
private theorem part3 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 3 tail → RoundSites 3 tail j := by decide +kernel
private theorem part4 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 4 tail → RoundSites 4 tail j := by decide +kernel
private theorem part5 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 5 tail → RoundSites 5 tail j := by decide +kernel
private theorem part6 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 6 tail → RoundSites 6 tail j := by decide +kernel
private theorem part7 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 7 tail → RoundSites 7 tail j := by decide +kernel
private theorem part8 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 8 tail → RoundSites 8 tail j := by decide +kernel
private theorem part9 : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes 9 tail → RoundSites 9 tail j := by decide +kernel
theorem roundsROM (l : Layer) : ∀ tail:Bool,∀ j:Fin 42,j.val<validLanes l tail → RoundSites l tail j := by
  fin_cases l
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
end CommitGolfCandidate.RungD.Stream
