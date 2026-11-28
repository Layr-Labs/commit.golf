import CommitGolfCandidate.S16UpperInputs
import CommitGolfCandidate.S16UpperCode
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Kernel (rawInstruction setPointer)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] execute DetRun readBuffer S16.tree Late.node Fusion.reference R4.submission

structure Cursor (d : Fin 18) (i : Nat) (s : MachineState) : Prop where
  env : Env s
  input : s.getReg .x10=Z (base (source d)+96*i)
  target : s.getReg .x12=Z (locate (source d+1) i)
  stop : tiles d>0 → s.getReg .x20=Z (base (source d)+192*tiles d*96)

theorem delta_eq (d : Fin 18) (i : Nat) :
    locate (source d+1) i+dstDelta d i=locate (source d+1) (i+1) := by
  unfold locate rawSlot dstDelta radix
  by_cases tri:source d+1<6
  · simp [tri];omega
  · by_cases even:i%2=0 <;> simp [tri,even] <;> omega

theorem stepRun {o m r} (d : Fin 18) (i pc : Nat) (valid : i<count d) (s : MachineState)
    (entry : s.pc=pcAt pc) (cur : Cursor d i s) (cache : Memory o m r (source d+1) i s)
    (sites : listed pc (step d i)) :
    ∃ u,MRun o s 3 u 10 1 ∧ u.pc=pcAt (pc+3) ∧ Cursor d (i+1) u ∧ Memory o m r (source d+1) (i+1) u := by
  let h:=source d
  have lo : 3≤h:=by dsimp [h,source];omega
  have hi : h<top:=by dsimp [h,source,top];have:=d.isLt;omega
  let nextH : Fin 22:=⟨h+1,by unfold top at hi;omega⟩
  let dst:=locate (h+1) i
  let addr:=base h+96*i
  have destB:=bounds (indexSlot nextH i valid)
  change 4294971424≤dst ∧ dst+32≤5905584160 ∧ dst%8=0 at destB
  have srcB : addr%8=0 ∧ addr+96≤MEMORY_BYTES:=by
    have lim : ∀ d : Fin 18,base (source d)%8=0 ∧ base (source d)+96*count d≤5905584160:=by decide +kernel
    have:=lim d;dsimp [addr,h,MEMORY_BYTES];omega
  let out : Late.Digest:=o.compression (readBuffer s addr 96)
  let v:=writeBits s (Z dst) out
  have comp : MRun o s 1 v 8 1:=rawInstruction o _ s dst addr (listHere sites 0 (by decide : 0<3) s entry)
    cur.env.mode cur.env.kind cur.env.width cur.input cur.target srcB.1 destB.2.2 srcB.2 (destB.2.1.trans (by decide))
  have vp : v.pc=pcAt (pc+1):=(pc_writeBits s (Z dst) out).trans (pc_step_idx s _ entry)
  have stored : readBuffer v dst 32=Late.node (Fusion.reference o m r) (h+1) i :=
    (Late.store_read s dst out).trans (sourceRow cache lo hi valid)
  have cached:=cache.put nextH rfl (by omega) valid stored (memPreserved_writeBits s dst out (by change dst+32≤2^64;omega))
  have preserved (q : Reg) : v.getReg q=s.getReg q:=writeBits_register s _ out q
  have sx : v.getReg .x10+signExtend12 96=Z (base h+96*(i+1)) := by
    rw [preserved,cur.input];apply (add_signExtend12_ofNat_small _ 96 (by decide)).trans
    apply congrArg Z;dsimp [h];omega
  obtain ⟨w,inc,wp,wm,first,keep⟩:=setPointer o v (pc+1) .x10 .x10 96 _ (by decide)
    (listHere sites 1 (by decide : 1<3)) vp sx
  have small : dstDelta d i<2048:=by unfold dstDelta;split <;> decide
  have dx : w.getReg .x12+signExtend12 (BitVec.ofNat 12 (dstDelta d i))=Z (locate (h+1) (i+1)):=by
    rw [keep _ (by decide),preserved,cur.target]
    exact (add_signExtend12_ofNat_small _ _ small).trans (congrArg Z (delta_eq d i))
  obtain ⟨u,inc',up,um,target,keep'⟩:=setPointer o w (pc+2) .x12 .x12 _ _ (by decide)
    (listHere sites 2 (by decide : 2<3)) wp dx
  have stable (q : Reg) (k : q≠.x10) (l : q≠.x12) : u.getReg q=s.getReg q :=
    (keep' q l.symm).trans ((keep q k.symm).trans (preserved q))
  refine ⟨u,(comp.trans inc).trans inc',up,⟨?_,(keep' _ (by decide)).trans first,target,?_⟩,cached.mem (um.trans wm)⟩
  · exact ⟨(stable _ (by decide) (by decide)).trans cur.env.mode,(stable _ (by decide) (by decide)).trans cur.env.kind,
      (stable _ (by decide) (by decide)).trans cur.env.width,(stable _ (by decide) (by decide)).trans cur.env.root⟩
  · intro more;exact (stable _ (by decide) (by decide)).trans (cur.stop more)
end CommitGolfCandidate.S16.Upper
