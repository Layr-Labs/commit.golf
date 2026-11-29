import CommitGolfCandidate.S16Layer
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W proofBase valueBase)
open Machine.Open (Lookup)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] readBuffer RungA.DetRun
def lookupBatch : Lookup→Bool | .batch _=>true | .ordinary _=>false
private theorem encode (k : Lookup) : emitSites (lookupBatch k) (k.pc+10) 4:=by revert k;decide +kernel
private theorem nextPC (k : Lookup) : k.pc+10+emitSize (lookupBatch k) 4=tablePC (lookupBatch k) (k.level+1) := by revert k;decide +kernel
private theorem binaryAddr (i : Index) (h : Nat) (bin : 6≤h) :
    peerAddr i h 0=base h+Late.gapOffset (atLevel i.val h ^^^ 1) := by
  let j:=atLevel i.val h
  change rawSlot h (j/radix h) ((j%radix h+0+1)%radix h)=_
  rw [show radix h=2 from if_neg (by omega)]
  change base h+96*(j/2)+32*((j%2+0+1)%2)=base h+Late.gapOffset (j ^^^ 1)
  dsimp [Late.gapOffset]
  by_cases even:j%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr even)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : j%2=1))];omega

theorem binary (o : Oracle) (k : Lookup) (start s : MachineState) (i : Index) (p : Proof) (xs : List Index)
    (state : LayerState (lookupBatch k) start s i k.level p xs) (aligned : p.length%8=0)
    (room : proofBase+p.length+32≤MEMORY_BYTES) :
    ∃ t,RungA.DetRun o RungA.image s (phaseSteps (lookupBatch k) k.level) t (phaseCycles (lookupBatch k) k.level) 0 ∧
      LayerState (lookupBatch k) start t i (k.level+1) (p++phaseBytes start i k.level) xs ∧ Persist s t := by
  let b:=lookupBatch k;let h:=k.level;let j:=atLevel i.val h;let a:=peerAddr i h 0;let d:=proofBase+p.length
  have high : 6≤h ∧ h<21:=(by decide +kernel : ∀ x : Lookup,6≤x.level ∧ x.level<21) k
  have ra : radix h=2:=if_neg (by omega)
  have ps : j<2^64:=by have fit:=Nat.div_le_self i.val (span h);have bd:i.val<16777216:=i.isLt;dsimp [j,atLevel];omega
  have kpc : k.pc=tablePC b h := (by decide +kernel : ∀ x : Lookup,x.pc=tablePC (lookupBatch x) x.level) k
  obtain ⟨calcRun,up,um,child,address,keep⟩:=Machine.Open.sibling_lookup s k j ps (kpc.symm ▸ state.control) state.table state.path
    (state.source.table h (by omega))
  let u:=k.after s
  have src : u.getReg (inReg b)=W a:=by
    rw [show inReg b=k.dst by cases k <;> rfl]
    exact address.trans (congrArg W (binaryAddr i h high.1).symm)
  have retained (q : Reg) (safe:q≠.x4 ∧ q≠.x7 ∧ q≠.x6 ∧ q≠.x14 ∧ q≠.x10) : u.getReg q=s.getReg q:=by
    apply keep q safe.1 safe.2.1 safe.2.2.1 safe.2.2.2.1;cases k <;> first | exact safe.2.2.1 | exact safe.2.2.2.2
  have geo:=bounds (peerSlot i ⟨h,high.2⟩ 0)
  change 4294971424≤a ∧ a+32≤5905584160 ∧ a%8=0 at geo
  have buf := fun yes=>And.intro ((retained .x23 (by decide)).trans (state.held yes).1)
    (And.intro ((retained .x24 (by decide)).trans (state.held yes).2.1) ((retained .x27 (by decide)).trans (state.held yes).2.2))
  obtain ⟨t,copy,out⟩:=emit o b (k.pc+10) 4 a d u up (encode k) (by decide) src ((retained _ (by decide)).trans state.dest) buf
    ⟨geo.2.2,by dsimp [d,proofBase];omega⟩ (geo.2.1.trans (by decide)) room (by dsimp [d,proofBase];omega)
  have persist' : Persist s t:=by
    intro q good;apply (out.stable q (by cases q <;> simp [persist,saved,Machine.Writer.stable] at good ⊢)).trans
    apply retained;cases q <;> simp [persist] at good ⊢
  have bytes : phaseBytes start i h=Late.bytes (n:=32) (readBuffer start a 32):=by
    unfold phaseBytes;rw [ra];change _++[]=_;rw [List.append_nil]
  have filled := (state.source.mem um).copy (by decide) a 32 geo.1 (geo.2.1.trans (by decide)) (room.trans (by decide)) out.moved
  have next:=Auth.nextIndex i.val h
  rw [ra] at next
  refine ⟨t,?_,⟨?_,out.pc.trans (congrArg pcAt (nextPC k)),?_,?_,(persist' _ (by unfold persist;decide)).trans state.table,
    (persist' _ (by unfold persist;decide)).trans state.radixThree,fun yes=>⟨out.held yes,out.count yes,(persist' _ (by unfold persist;decide)).trans (state.held yes).2.2⟩⟩,persist'⟩
  · have payment:= (liftCalc o calcRun).trans copy
    have cost : 10+emitCost b 4=phaseSteps b h ∧ 10+emitCost b 4=phaseCycles b h :=by
      cases b <;> simp [phaseSteps,phaseCycles,emitCost,show ¬h<6 by omega]
    exact (congrArg₂ (fun n c=>RungA.DetRun o RungA.image s n t c 0) cost.1 cost.2).mp payment
  · rw [bytes];exact filled
  · rw [List.length_append,phaseSize,ra];exact out.dst.trans (congrArg W (by dsimp [d];omega))
  · exact (out.stable .x14 (by unfold saved Machine.Writer.stable;decide)).trans (child.trans (congrArg W next.symm))
end CommitGolfCandidate.S16.Open
