import CommitGolfCandidate.S16Writer
import CommitGolfCandidate.S16VMFrame
import CommitGolfCandidate.RungAArithmetic
namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (Safe W Moved)
set_option Elab.async false
set_option maxHeartbeats 500000
def stable (r : Reg) := r∉([.x0,.x10,.x11,.x19,.x23,.x24,.x28,.x29,.x30,.x31] : List Reg)
private theorem fetchKeeps (s : MachineState) (r : Reg) (h : r≠.x10 ∧ r≠.x28 ∧ r≠.x31) :
    (pathEnd s (fetchWord false)).getReg r=s.getReg r := by
  apply path_keeps_reg;cases r <;> first | decide | simp at h
private theorem mixKeeps (s : MachineState) (r : Reg) (h : r≠.x11 ∧ r≠.x29 ∧ r≠.x23 ∧ r≠.x24) :
    (pathEnd s mix).getReg r=s.getReg r := by
  apply path_keeps_reg;cases r <;> first | decide | simp at h
private theorem spillKeeps (s : MachineState) (r : Reg) (h : r≠.x19 ∧ r≠.x24 ∧ r≠.x23 ∧ r≠.x0) :
    (pathEnd s (spill true)).getReg r=s.getReg r := by
  apply path_keeps_reg;cases r <;> first | decide | simp at h

theorem runPc (o : Oracle) (s : MachineState) (code : PathCode) (sites : code.all (matchesWord .opening))
    (ready : pathReady s code) : RungA.DetRun o RungA.image s code.length (pathEnd s code) code.length 0 :=
  RungA.liftRun o (fun fuel coins=>path_run .opening coins s code sites ready fuel)
attribute [local irreducible] pathEnd readBuffer RungA.DetRun
structure Buffer (s : MachineState) (a d n : Nat) : Prop where
  pc : s.pc=pcAt 588
  src : s.getReg .x10=W a
  todo : s.getReg .x11=W (64*n)
  dst : s.getReg .x19=W d
  held : s.getReg .x23=0
  count : s.getReg .x24=0
  threshold : s.getReg .x27=64

theorem pushWord (o : Oracle) (s : MachineState) (a d n : Nat) (small:n<4) (args : Buffer s a d (n+1))
    (sa : Safe a 8) (sd : Safe d 8) :
    ∃ t,RungA.DetRun o RungA.image s 16 t 16 0 ∧ Buffer t (a+8) (d+8) n ∧ Moved s t a d 8 ∧
      ∀ r,stable r → t.getReg r=s.getReg r := by
  let u:=pathEnd s (fetchWord false)
  let v:=pathEnd u mix
  let t:=pathEnd v (spill true)
  have sizes : W (64*(n+1))≠0 ∧ (W (64*(n+1))).ult 64=false ∧ W (64*(n+1))-64=W (64*n) :=
    (by decide +kernel : ∀ k : Fin 4,W (64*(k.val+1))≠0 ∧ (W (64*(k.val+1))).ult 64=false ∧ W (64*(k.val+1))-64=W (64*k.val)) ⟨n,small⟩
  obtain ⟨fe,fp,data,inp,span,mem⟩:=fetch_ready s args.pc (by rw [args.todo];exact sizes.1) (by rw [args.src];exact sa.valid) false (by rw [args.todo];exact sizes.2.1)
  have span' : u.getReg .x31=64:=span
  have occ : occupied u=64:=by unfold occupied;rw [span',(fetchKeeps s .x24 (by decide)).trans args.count];rfl
  have payload : buffered u=s.getMem (W a):=by
    unfold buffered;rw [(fetchKeeps s .x23 (by decide)).trans args.held,(fetchKeeps s .x24 (by decide)).trans args.count,data,args.src];simp
  obtain ⟨mi,mp,remaining,word,count,mixmem⟩:=mix_ready u fp ((fetchKeeps s .x27 (by decide)).trans args.threshold)
  have mp' : v.pc=pcAt 599:=by rw [mp,occ];rfl
  have dptr : v.getReg .x19=W d:=(mixKeeps _ _ (by decide)).trans ((fetchKeeps _ _ (by decide)).trans args.dst)
  have full : v.getReg .x24=64:=count.trans occ
  obtain ⟨sp,ip,out,bits,held,sm⟩:=spill_ready v mp' (by rw [dptr];exact sd.valid) true (by rw [full];decide)
  have first:=runPc o s (fetchWord false) (fetch_sites false) fe
  have second:=runPc o u mix mix_sites mi
  have third:=runPc o v (spill true) (spill_sites true) sp
  have memEq : t.mem=(S4.Machine.copyDword s a d).mem:=by
    rw [sm,dptr,word,payload]
    unfold S4.Machine.copyDword
    change (v.setMem (W d) (s.getMem (W a))).mem=(s.setMem (W d) (s.getMem (W a))).mem
    unfold MachineState.setMem;rw [mixmem,mem]
  refine ⟨t,(first.trans second).trans third,⟨ip,?_,?_,?_,held,?_,?_⟩,
    (S4.Machine.Width.moved .dword s a d sa sd).congr rfl memEq,?_⟩
  · exact (spillKeeps v .x10 (by decide)).trans ((mixKeeps u .x10 (by decide)).trans (inp.trans
      (by rw [args.src];exact (BitVec.ofNat_add ..).symm)))
  · exact (spillKeeps v .x11 (by decide)).trans (remaining.trans
      (by rw [(fetchKeeps s .x11 (by decide)).trans args.todo,span'];exact sizes.2.2))
  · exact out.trans (by rw [dptr];exact (BitVec.ofNat_add ..).symm)
  · rw [bits,full];decide
  · exact (spillKeeps v .x27 (by decide)).trans ((mixKeeps u .x27 (by decide)).trans ((fetchKeeps s .x27 (by decide)).trans args.threshold))
  · intro q good
    have sf : q≠.x19 ∧ q≠.x24 ∧ q≠.x23 ∧ q≠.x0 := by cases q <;> simp [stable] at good ⊢
    have sm : q≠.x11 ∧ q≠.x29 ∧ q≠.x23 ∧ q≠.x24 := by cases q <;> simp [stable] at good ⊢
    have ss : q≠.x10 ∧ q≠.x28 ∧ q≠.x31 := by cases q <;> simp [stable] at good ⊢
    exact (spillKeeps v q sf).trans ((mixKeeps u q sm).trans (fetchKeeps s q ss))
end CommitGolfCandidate.S16.Machine.Writer
