import CommitGolfCandidate.RDPlanSpec
import CommitGolfCandidate.RDTileModel
import CommitGolfCandidate.S4Padding
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
def stripe (t : Nat) := Late.rowBase+8832*t
def root (t : Nat) := Late.nodeAddress 6 t
def fiveRow (t : Nat) := 5335159072+96*t
def Kept (t : Nat) (s u : MachineState) := ∀ a n,a+n≤2^64 → 4096≤a → Apart a n (stripe t) 8832 →
    Apart a n (root t) 32 → Apart a n (fiveRow t) 64 → readBuffer u a n=readBuffer s a n
theorem rootAt (t : Nat) : (Addr.mk .roots (rootSlot (t%126%84))).atTile t=root t := by
  change 5351936320+6048*(t/126)+4032*(t%126/84)+(96*(t%126%84/2)+32*(t%126%84%2))=5351936320+(96*(t/2)+32*(t%2));omega
theorem rowAt (t j : Nat) : (Addr.mk .rows (rowSlot j)).atTile t=cache (96*t+j) := by
  rw [indexedCache];simp only [Addr.atTile,rowSlot,cacheOffset,Late.rowBase];omega
theorem saltAt (t j : Nat) : (Addr.mk .rows (saltSlot j)).atTile t=Late.sharedSaltAddr (96*t+j) := by
  simp only [Addr.atTile,saltSlot,Late.sharedSaltAddr,Late.rowBase];omega
theorem padAt (t j : Nat) : (Addr.mk .rows (padSlot j)).atTile t=padAddr (96*t+j) := by
  simp only [Addr.atTile,padSlot,padAddr,Late.rowBase];omega
theorem cacheRange (i : Nat) : stripe (i/96)≤cache i ∧ cache i+32≤stripe (i/96+1) := by
  rw [indexedCache];unfold stripe cacheOffset;omega
theorem saltRange (i : Nat) : stripe (i/96)≤Late.sharedSaltAddr i ∧ Late.sharedSaltAddr i+24≤stripe (i/96+1) := by
  unfold stripe Late.sharedSaltAddr;omega
theorem padRange (i : Nat) : stripe (i/96)≤padAddr i ∧ padAddr i+8≤stripe (i/96+1) := by
  unfold stripe padAddr;omega
theorem otherStripe {a n i t} (lo:stripe (i/96)≤a) (hi:a+n≤stripe (i/96+1)) (outside:i/96≠t) :
    Apart a n (stripe t) 8832 := by unfold Apart stripe at *;omega
private theorem coreSep {t a n} (f : Fact) (cover:coreArea f=true) (low:4096≤a) (row:Apart a n (stripe t) 8832) (five:Apart a n (fiveRow t) 64) :
    Apart a n (f.addr.atTile t) f.value.width := by
  obtain ⟨covered,noroot⟩:=Bool.and_eq_true_iff.mp cover
  rcases f with ⟨⟨space,off⟩,v⟩
  cases space with
  | msg=>contradiction
  | roots=>contradiction
  | mem=>have b:off+v.width≤4096:=of_decide_eq_true covered;change a+n≤0+off ∨ 0+off+v.width≤a;omega
  | rows=>have b:off+v.width≤8832:=of_decide_eq_true covered
          change a+n≤5905584160+8832*t+off ∨ 5905584160+8832*t+off+v.width≤a;unfold Apart stripe Late.rowBase at row;omega
  | l5=>have b:off+v.width≤64:=of_decide_eq_true covered
        change a+n≤5335159072+96*t+off ∨ 5335159072+96*t+off+v.width≤a;unfold Apart fiveRow at five;omega
def finishOps (g : Nat) : List Action := [
  .ptr false ⟨.x22,BitVec.ofNat 12 (rootSlot g+2128),⟨.roots,rootSlot g⟩⟩,
  .hash (.parent 5 0) ⟨.l5,0⟩ ⟨.roots,rootSlot g⟩]
def rootFrame (n : Nat) : Frame := ⟨some ⟨.l5,0⟩,none,rootInput n,if n=64 then 0 else 3⟩
def rootFact (g : Nat) : Fact := ⟨⟨.roots,rootSlot g⟩,.node 6 0⟩
private theorem rootChecks : ∀ far : Bool, ∀ g:Fin 84,∀ n:Fin 2,
    let size:=if n.val=0 then 64 else 96
    verify size far (rootFrame size) (finishOps g)=true ∧
    Good (finalState (rootFrame size) (finishOps g)).facts [rootFact g]=true := by decide +kernel
private theorem keepsRetained : ∀ n:Fin 2,∀ g:Fin 84,(retained (if n.val=0 then 64 else 96)++fiveFacts).all
    (fun f=>decide f.fit && decide (Disjoint f.addr f.value.width (rootFact g).addr 32))=true := by decide +kernel
theorem groupRun (o : Oracle) (d : Inputs) (t pc : Nat) (bt:t≤174762) (which:d.count=64 ∨ d.count=96) (rag:d.count=64 → t=174762)
    (s : MachineState) (fixed:Fixed t s 0) (ip:s.pc=Late.pcAt pc) (xs : List Action) (ok:CheckCore d.count (farSide (t%126)) xs)
    (site:listed pc (instructions (t%126) xs)) (ed:listed (pc+(instructions (t%126) xs).length) (instructions (t%126) (finishOps (t%126%84))))
    (init:Known o.compression d t s (initialFacts d.count)) :
    let n:=if d.count=64 then 728 else bodySteps (t%126)
    let q:=if d.count=64 then 237 else 351
    ∃ u,MRun o s n u (n+7*q) q ∧ u.pc=Late.pcAt (pc+n) ∧ Fixed t u (if d.count=64 then 0 else 3) ∧
      Known o.compression d t u (finalFacts d.count (t%126%84)) ∧ Kept t s u ∧
      u.getReg .x12 = Z (5351936320+(96*(t/2)+32*(t%2))) := by
  have len:=coreLength ok (t%126)
  obtain ⟨valid,good,area,src,_,bill,stage,_⟩:=ok
  let f:=initFrame d.count
  have initial:Sound o d t f s:=⟨fixed,(fun _ e=>by cases e),(fun _ e=>by cases e),live_initial init⟩
  obtain ⟨v,go,pos,fin,frame⟩:=run o d t bt rag f s initial xs valid pc ip site
  have all:=fin.data.needs _ good
  let ix : Fin 84:=⟨t%126%84,by omega⟩
  let flag : Fin 2:=if d.count=64 then 0 else 1
  have sz:(if flag.val=0 then 64 else 96)=d.count:=by rcases which with w|w <;> simp [flag,w]
  obtain ⟨v2,post⟩:=rootChecks (farSide (t%126)) ix flag
  rw [sz] at v2 post
  have input:Sound o d t (rootFrame d.count) v := by
    have mid : Fixed t v (if d.count=64 then 0 else 3) := by rw [← stage]; exact fin.fixed
    refine ⟨mid,?_,(fun _ e=>by cases e),live_initial (fun x m=>all _ (List.mem_append_left _ (List.mem_append_left _ m)))⟩
    intro a ha;exact fin.src a (src.trans ha)
  obtain ⟨u,last,atEnd,st,pr⟩:=run o d t bt rag _ _ input (finishOps ix) v2 _ pos ed
  have vroot:=st.data.needs _ post
  have dstFit:(rootFact ix).fit:=(show ∀ g:Fin 84,(rootFact g).fit by decide) ix
  have finalFrame (a n : Nat) (b:a+n≤2^64) (sep:Apart a n (root t) 32) : readBuffer u a n=readBuffer v a n := by
    apply pr _ _ b;intro w m
    have e:w=rootFact ix:=List.mem_singleton.mp m
    subst w;change Apart a n ((Addr.mk .roots (rootSlot (t%126%84))).atTile t) 32
    rw [rootAt];exact sep
  have retainedData:Known o.compression d t u (retained d.count++fiveFacts):=by
    intro x hx
    have h:=keepsRetained flag ix;rw [sz] at h
    obtain ⟨fit,sep⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)
    have rf:=of_decide_eq_true fit
    have ds:=disjoint_actual x.addr (rootFact ix).addr x.value.width 32 t bt rf dstFit (of_decide_eq_true sep)
    change Apart _ _ ((Addr.mk .roots (rootSlot (t%126%84))).atTile t) _ at ds
    rw [rootAt] at ds
    refine (finalFrame _ _ ((inMemory _ _ t bt rf).1.trans (by decide)) ds).trans ?_
    rcases List.mem_append.mp hx with h|h
    · exact all x (List.mem_append_left _ (List.mem_append_right _ h))
    · exact all x (List.mem_append_right _ h)
  refine ⟨u,?_,?_,st.fixed,?_,?_,?_⟩
  · have path:=go.trans last
    change MRun o s ((instructions (t%126) xs).length+5) u ((instructions (t%126) xs).length+7*queries xs+12) (queries xs+1) at path
    rw [len,bill] at path
    unfold bodySteps
    split_ifs at path ⊢ <;> convert path using 1 <;> omega
  · change u.pc=Late.pcAt (pc+(instructions (t%126) xs).length+5) at atEnd
    rw [len] at atEnd
    exact atEnd.trans (congrArg Late.pcAt (by unfold bodySteps;split_ifs <;> omega))
  · intro x hx;rcases List.mem_append.mp hx with h|h
    · rcases List.mem_append.mp h with h|h
      · exact vroot x h
      · exact retainedData x (List.mem_append_left _ h)
    · exact retainedData x (List.mem_append_right _ h)
  · intro a n b l row rt fv;exact (finalFrame _ _ b rt).trans (frame _ _ b (fun w m=>coreSep w (List.all_eq_true.mp area w m) l row fv))
  · have endDst := st.dst ⟨.roots,rootSlot (t%126%84)⟩ rfl
    rw [rootAt] at endDst
    exact endDst
end CommitGolfCandidate.RungD.Tile
