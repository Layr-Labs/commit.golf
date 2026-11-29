import CommitGolfCandidate.S16CapLatch
import CommitGolfCandidate.S16WriterLoop
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W proofBase)
open Late (pcAt)
open Machine.Open (flags)
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] readBuffer RungA.DetRun
def priceCap (xs : List Index) (p : Nat) := Machine.Writer.capCost (flags xs p).1 (flags xs p).2+30
def paid (xs : List Index) : Nat→Nat | 0=>0 | n+1=>paid xs n+priceCap xs n
def capFields (start : MachineState) (xs : List Index) (n : Nat) :=
  (List.range n).flatMap fun p=>Late.bytes (n:=32) (readBuffer start (capAddr xs p) 32)
theorem capLength (s xs n) : (capFields s xs n).length=32*n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [capFields,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,Late.bytes,List.length_ofFn] at ih ⊢;omega
def nextCapPC (p : Nat) :=if p<180 then 928 else 954
structure CapRegs (p n : Nat) (s : MachineState) : Prop where
  pc : s.pc=pcAt (nextCapPC p)
  head : s.getReg .x14=W (base 12)
  tail : s.getReg .x15=W (base 13)
  marks : s.getReg .x21=W 1024
  slot : s.getReg .x22=W p
  limit : s.getReg .x9=W 180
  dest : s.getReg .x19=W (proofBase+n)
  outBase : s.getReg .x18=W proofBase
  buf : s.getReg .x23=0
  bits : s.getReg .x24=0
  threshold : s.getReg .x27=64

private theorem capAddress (xs : List Index) (p : Nat) (low:p<180) :
    let l:=(flags xs p).1;let r:=(flags xs p).2
    capAddr xs p=locate (Machine.Open.slotLevel l r) (Machine.Open.slotIndex p l r) := by
  dsimp only [capAddr,Machine.Open.slotLevel,Machine.Open.slotIndex,Machine.Open.secondSide,flags,cap]
  split <;> rfl
theorem capStep {o start s} (xs : List Index) (p : Nat) (low:p<180) (prev : Proof)
    (v : Output start s prev xs 22) (regs : CapRegs p prev.length s) (room : proofBase+prev.length+32≤MEMORY_BYTES) (al:prev.length%8=0) :
    let dest:=prev++Late.bytes (n:=32) (readBuffer start (capAddr xs p) 32)
    ∃ t,RungA.DetRun o RungA.image s (priceCap xs p) t (priceCap xs p) 0 ∧ CapRegs (p+1) dest.length t ∧
      Output start t dest xs 22 := by
  let l:=(flags xs p).1;let r:=(flags xs p).2
  let h:=Machine.Open.slotLevel l r;let j:=Machine.Open.slotIndex p l r
  let a:=capAddr xs p
  let d:=proofBase+prev.length
  have round:=capAddress xs p low
  have size:=Machine.Open.slot_fits p low l r
  let hf : Fin 22:=⟨h,(by decide : ∀ a b : Bool,Machine.Open.slotLevel a b<22) l r⟩
  have bounds:=S16.bounds (indexSlot hf j size)
  change 4294971424≤locate h j ∧ locate h j+32≤5905584160 ∧ locate h j%8=0 at bounds
  change a=locate h j at round;rw [←round] at bounds
  have ip : s.pc=pcAt 928:=by simpa only [nextCapPC,if_pos low] using regs.pc
  obtain ⟨u,choose,up,src,um,keep⟩:=Machine.Open.cap_source s xs p low v.flags ip regs.marks regs.slot regs.head regs.tail
  have stable (q : Reg) (ok : q∉([.x6,.x7,.x10,.x28,.x29] : List Reg)):=keep q ok
  have source : u.getReg .x10=W a:=src.trans (congrArg W round.symm)
  obtain ⟨w,send,field⟩:=emit o true 950 4 a d u up (by decide +kernel) (by decide) source ((stable _ (by decide)).trans regs.dest)
    (fun _=>⟨(stable _ (by decide)).trans regs.buf,(stable _ (by decide)).trans regs.bits,(stable _ (by decide)).trans regs.threshold⟩)
    ⟨bounds.2.2,by dsimp [d,proofBase];omega⟩ (bounds.2.1.trans (by decide)) room (by dsimp [d,proofBase];omega)
  have same (q : Reg) (ok:saved q) (safe : q∉([.x6,.x7,.x10,.x28,.x29] : List Reg)) : w.getReg q=s.getReg q :=
    (field.stable q ok).trans (stable q safe)
  let t:=Machine.pathEnd w Machine.Open.capLatch
  obtain ⟨inc,tp,slot,tm,stay⟩:=Machine.Open.cap_latch w p low field.pc
    ((same _ (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.slot)
    ((same _ (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.limit)
  have add:= (v.mem um).copy (by decide) a 32 bounds.1 (bounds.2.1.trans (by decide)) (room.trans (by decide)) field.moved
  have keeps (q : Reg) (ne:q≠.x22) (ok:saved q) (safe:q∉([.x6,.x7,.x10,.x28,.x29] : List Reg)) :=
    (stay q ne).trans (same q ok safe)
  have price : Machine.Writer.capCost l r-4+32+2=priceCap xs p :=by
    change Machine.Writer.capCost l r-4+32+2=Machine.Writer.capCost l r+30
    cases l <;> cases r <;> decide
  have run:=((liftCalc o choose).trans send).trans (liftCalc o inc)
  refine ⟨t,(congrArg (fun n=>RungA.DetRun o RungA.image s n t n 0) price).mp run,⟨tp,?_,?_,?_,slot,?_,?_,?_,?_,?_,?_⟩,add.mem tm⟩
  all_goals first | exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.head |
    exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.tail |
    exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.marks |
    exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.limit |
    exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.outBase |
    exact (keeps _ (by decide) (by unfold saved Machine.Writer.stable;decide) (by decide)).trans regs.threshold |
    exact (stay _ (by decide)).trans (field.held rfl) | exact (stay _ (by decide)).trans (field.count rfl) |
    (rw [List.length_append,show (Late.bytes (n:=32) (readBuffer start a 32)).length=32 from List.length_ofFn];
     exact (stay _ (by decide)).trans (field.dst.trans (congrArg W (by dsimp [d];omega))))
end CommitGolfCandidate.S16.Open
