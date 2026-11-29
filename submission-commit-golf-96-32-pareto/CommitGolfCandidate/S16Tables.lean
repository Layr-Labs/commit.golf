import CommitGolfCandidate.S16Output
import CommitGolfCandidate.S16Boundary
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (NRegs Agree alu)
open S4.Machine (W wordAt indexBase proofBase valueBase)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
def batchSetup : List Op := [.pos .x8 .x12 0,.pos .x9 .x13 0,.pos .x18 .x15 0,.pos .x19 .x15 0,.hi .x6 393216,.pos .x6 .x6 72,.add .x20 .x8 .x6,.pos .x21 .x0 1024,.pos .x23 .x0 0,.pos .x24 .x0 0,.pos .x25 .x0 3,.pos .x26 .x0 1,.pos .x27 .x0 64]
theorem batchSetupSite : Site 574 batchSetup 13 13 := by decide +kernel
def gpSetup : List Op := [.hi .x3 1,.neg .x3 .x3 2048]
theorem gpSetupSite : Site 609 gpSetup 2 2 := by decide +kernel
def normalSetup : List Op := [.pos .x8 .x12 0,.pos .x9 .x13 0,.pos .x18 .x15 0,.pos .x19 .x15 0,.hi .x6 393216,.pos .x6 .x6 72,.add .x20 .x8 .x6,.pos .x22 .x16 0,.pos .x25 .x0 3,.hi .x3 1,.neg .x3 .x3 2048]
theorem normalSetupSite : Site 968 normalSetup 11 11 := by decide +kernel
def tableAt (b : Bool) (h : Nat) := (if b then 0 else 368)+(#[611,614,618,622,626,630,634,638,642,645,649,653,657,661,665,669,673,677,681,685,689,693,697] : Array Nat)[h]?.getD 0
def buildOps (h : Fin 22) : List Op := match h.val with
  | 0=>[.pos .x6 .x0 0,.add .x6 .x8 .x6]
  | 1=>[.hi .x6 131072,.pos .x6 .x6 64,.add .x6 .x8 .x6]
  | 2=>[.hi .x6 174763,.neg .x6 .x6 1216,.add .x6 .x8 .x6]
  | 3=>[.hi .x6 189326,.pos .x6 .x6 1120,.add .x6 .x8 .x6]
  | 4=>[.hi .x6 194181,.neg .x6 .x6 768,.add .x6 .x8 .x6]
  | 5=>[.hi .x6 195799,.pos .x6 .x6 32,.add .x6 .x8 .x6]
  | 6=>[.hi .x6 196338,.pos .x6 .x6 1728,.add .x6 .x8 .x6]
  | 7=>[.hi .x6 196608,.pos .x6 .x6 576,.add .x6 .x8 .x6]
  | 8=>[.hi .x6 196743,.add .x6 .x8 .x6]
  | 9=>[.hi .x6 196810,.pos .x6 .x6 1760,.add .x6 .x8 .x6]
  | 10=>[.hi .x6 196844,.pos .x6 .x6 640,.add .x6 .x8 .x6]
  | 11=>[.hi .x6 196861,.pos .x6 .x6 128,.add .x6 .x8 .x6]
  | 12=>[.hi .x6 196869,.pos .x6 .x6 1920,.add .x6 .x8 .x6]
  | 13=>[.hi .x6 196874,.neg .x6 .x6 1280,.add .x6 .x8 .x6]
  | 14=>[.hi .x6 196876,.neg .x6 .x6 832,.add .x6 .x8 .x6]
  | 15=>[.hi .x6 196877,.neg .x6 .x6 608,.add .x6 .x8 .x6]
  | 16=>[.hi .x6 196877,.pos .x6 .x6 1600,.add .x6 .x8 .x6]
  | 17=>[.hi .x6 196878,.neg .x6 .x6 1344,.add .x6 .x8 .x6]
  | 18=>[.hi .x6 196878,.neg .x6 .x6 768,.add .x6 .x8 .x6]
  | 19=>[.hi .x6 196878,.neg .x6 .x6 480,.add .x6 .x8 .x6]
  | 20=>[.hi .x6 196878,.neg .x6 .x6 288,.add .x6 .x8 .x6]
  | _=>[.hi .x6 196878,.neg .x6 .x6 192,.add .x6 .x8 .x6]

def tableSeed : NRegs | .x0=>some 0 | .x8=>some 4294971424 | _=>none
def TestOps (b : Bool) (h : Fin 22) : Prop :=
  let p:=tableAt b h
  let ops:=buildOps h
  Site p ops ops.length ops.length ∧ p+ops.length+1=tableAt b (h.val+1) ∧ p+ops.length<1570 ∧
  S4.Machine.listed .opening (p+ops.length) [.SD .x3 .x6 (R4b.imm12 (8*h.val))]=true ∧
  (finalRegs tableSeed ops) .x6=some (base h) ∧ (ops.map Op.dst).all (fun r=>r==.x6)=true
instance (b : Bool) (h:Fin 22) : Decidable (TestOps b h) := inferInstanceAs (Decidable (_ ∧ _))
theorem testOps (b : Bool) (h : Fin 22) : TestOps b h := by revert b h;decide +kernel
theorem legalOps (h : Fin 22) : okList tableSeed (buildOps h) := by
  fin_cases h <;> simp [buildOps,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,R4b.number,tableSeed] <;> decide +kernel

theorem addTable {start s ps h t} (state : Output start s [] ps h) (level : h<22)
    (mem : t.mem=(s.setMem (W (2048+8*h)) (W (base h))).mem)
    (w : S4.Machine.Wrote s t (2048+8*h) 8 (fun j=>extractByte (W (base h)) j)) : Output start t [] ps (h+1) := by
  have same (q : Nat) (room : q<2^64) (apart : q<2048+8*h ∨ 2048+8*h+8≤q) : S4.Machine.byte t q=S4.Machine.byte s q :=
    (w q room).trans (if_neg (by omega))
  refine ⟨fun q lo hi=>(same _ (by unfold valueBase at hi;omega) (Or.inr (by omega))).trans (state.reads q lo hi),?_,
    fun j hj=>(same _ (by omega) (Or.inl (by omega))).trans (state.flags j hj),S4.Open.containsEmpty t _⟩
  intro j hj
  have wordEq : wordAt t (2048+8*j)=(s.setMem (W (2048+8*h)) (W (base h))).getMem (W (2048+8*j)) :=
    congrFun mem _
  by_cases eq:j=h
  · subst j;exact wordEq.trans MachineState.getMem_setMem_eq
  · have distinct : W (2048+8*j)≠W (2048+8*h):=by
      intro e;have:=S4.Machine.wordNumber (by omega) (by omega) e;omega
    exact wordEq.trans ((MachineState.getMem_setMem_ne distinct).trans (state.table j (by omega)))

theorem buildCell (o : Oracle) (b : Bool) (h : Fin 22) (start s : MachineState) (xs : List Index)
    (view : Output start s [] xs h) (pc : s.pc=pcAt (tableAt b h)) (base_:s.getReg .x8=W 4294971424) (gp:s.getReg .x3=W 2048) :
    let n:=(buildOps h).length+1
    ∃ t,RungA.DetRun o RungA.image s n t n 0 ∧ t.pc=pcAt (tableAt b (h.val+1)) ∧
      Output start t [] xs (h.val+1) ∧ ∀ r,r≠.x6 → t.getReg r=s.getReg r := by
  let ops:=buildOps h;let p:=tableAt b h
  obtain ⟨codes,end_,space,store,data,writes⟩:=testOps b h
  have init : Agree tableSeed s:=by
    intro q n e;cases q <;> simp [tableSeed] at e <;> subst n <;> first | rfl | exact base_
  obtain ⟨u,calcRun,up,um,ug,keep⟩:=arithRun o p ops.length ops.length ops tableSeed s pc init (legalOps h) codes
  have unchanged (q : Reg) (ne:q≠.x6) : u.getReg q=s.getReg q := keep q (fun member=>ne (beq_iff_eq.mp (List.all_eq_true.mp writes q member)))
  let a:=2048+8*h.val
  have small : 8*h.val<2048:=by have:=h.isLt;omega
  have src := ug .x6 _ data
  have addr:=R4b.smallAddr u .x3 2048 (8*h.val) ((unchanged _ (by decide)).trans gp) small
  have safe : S4.Machine.Safe a 8:=⟨by dsimp [a,MEMORY_BYTES];have:=h.isLt;omega,by dsimp [a];omega⟩
  obtain ⟨one,w⟩:=R4b.writeWord u .x3 .x6 (8*h.val) a addr safe
  change p+ops.length<1570 at space
  obtain ⟨go,ip⟩:=one.exec (p+ops.length) up (Nat.succ_le_of_lt space) (S4.Machine.matchesListed store)
  let t:=(u.setMem (W a) (u.getReg .x6)).setPC (u.pc+4)
  have wt : S4.Machine.Wrote u t a 8 (fun j=>extractByte (W (base h)) j) := by rw [←src];exact w
  have mt : t.mem=(u.setMem (W a) (W (base h))).mem:=by rw [←src];rfl
  exact ⟨t,calcRun.trans (RungA.liftRun o go),ip.trans (congrArg pcAt end_),addTable (view.mem um) h.isLt mt wt,unchanged⟩

theorem tableRun (o : Oracle) (b : Bool) (start s : MachineState) (xs : List Index) (mem : Output start s [] xs 0)
    (pc : s.pc=pcAt (tableAt b 0)) (base_:s.getReg .x8=W 4294971424) (gp:s.getReg .x3=W 2048) (n : Nat) (fit:n≤22) :
    ∃ t,tableAt b 0≤tableAt b n ∧ RungA.DetRun o RungA.image s (tableAt b n-tableAt b 0) t (tableAt b n-tableAt b 0) 0 ∧
      t.pc=pcAt (tableAt b n) ∧ Output start t [] xs n ∧ ∀ r,r≠.x6 → t.getReg r=s.getReg r := by
  induction n with
  | zero=>exact ⟨s,le_rfl,by rw [Nat.sub_self];exact RungA.DetRun.refl o RungA.image s,pc,mem,fun _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨u,lo,first,up,mu,keep⟩:=ih (by omega)
    let h : Fin 22:=⟨n,by omega⟩
    obtain ⟨t,go,tp,view,same⟩:=buildCell o b h start u xs mu up ((keep _ (by decide)).trans base_) ((keep _ (by decide)).trans gp)
    have edge:=(testOps b h).2.1
    change tableAt b n+(buildOps h).length+1=tableAt b (n+1) at edge
    have cost : tableAt b n-tableAt b 0+((buildOps h).length+1)=tableAt b (n+1)-tableAt b 0:=by omega
    exact ⟨t,by omega,(congrArg (fun m=>RungA.DetRun o RungA.image s m t m 0) cost).mp (first.trans go),tp,view,fun q ne=>(same q ne).trans (keep q ne)⟩
end CommitGolfCandidate.S16.Open
