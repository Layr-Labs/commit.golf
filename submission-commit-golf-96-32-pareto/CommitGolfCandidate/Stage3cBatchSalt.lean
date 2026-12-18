import CommitGolfCandidate.Stage3cBatchPath
import CommitGolfCandidate.Stage3cSaltLookup
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Levels SaltTape)
open Writer (widths)
set_option maxRecDepth 16000
attribute [local irreducible] emitted saltStart readBuffer ix

theorem mov_run (s : MachineState) (n : Nat) (rd rs : Reg) (diff : rd≠.x0) (pc : s.pc=pcAt n)
    (code : Site .opening n (.ADDI rd rs 0)) :
    let t:=execInstrBr s (.ADDI rd rs 0)
    Runs s t 1 1 ∧ t.pc=pcAt (n+1) ∧ t.getReg rd=s.getReg rs ∧ t.mem=s.mem ∧
      ∀ r,r≠rd → t.getReg r=s.getReg r := by
  let t:=execInstrBr s (.ADDI rd rs 0)
  have run : Runs s t 1 1:=fun fuel=>execute_ordinary_step _ _ _ _ _ _ (code s pc) rfl
  refine ⟨run,?_,?_,?_,?_⟩
  · change s.pc+4=_;rw [pc,pc_succ]
  · simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq diff,show signExtend12 0=0#64 by rfl,BitVec.add_zero]
  · cases rd <;> rfl
  · intro r ne;exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ ne.symm)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

theorem set_word_mem {t u : MachineState} (same : t.mem=u.mem) (A : Word) (v : BitVec 32) :
    (t.setWord32 A v).mem=(u.setWord32 A v).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [same]

theorem cursor_outside {s t : MachineState} {tree fs} (c : FieldCursor tree s fs) (a n : Nat)
    (frame : Outside s t a n) (low : a+n≤proofBase) (lim : widths fs≤534784)
    (ptr : t.getReg .x19=s.getReg .x19) (count : t.getReg .x24=s.getReg .x24)
    (sixty : t.getReg .x27=s.getReg .x27) (buf : t.getReg .x23=s.getReg .x23) : FieldCursor tree t fs := by
  refine ⟨ptr.trans c.ptr,count.trans c.count,sixty.trans c.sixty,?_⟩
  intro good;have p:=c.payload good
  refine ⟨p.value,ptr.trans p.ptr,count.trans p.bits,(congrArg BitVec.toNat buf).trans p.held,?_⟩
  intro j hj
  have q:=frame (proofBase+8*j) (by change _<2^36;unfold proofBase;omega)
    (by unfold proofBase;omega) (Or.inr (by omega))
  exact (congrArg BitVec.toNat q).trans (p.words j hj)

/-- The batch invariant survives zeroing the tag word of salt `i`. -/
theorem zero_tag_inputs {s xs seen tree salt} (env : InputRows s xs seen tree salt) (size : xs.length≤LENGTH)
    (i : Index) : InputRows (s.setWord32 (W (saltAddress i+20)) 0) xs seen tree salt := by
  have frame:=zero_tag_outside s i
  obtain ⟨lo,up,al⟩:=salt_ok i
  unfold tdEnd at up
  have tdlo : tdBase ≤ saltAddress i := lo
  unfold tdBase at tdlo
  have cap : xs.length≤16777216:=size
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro r hr
    exact (frame _ (by unfold indexBase;change _<2^36;omega) (by unfold indexBase;omega)
      (Or.inr (by unfold indexBase;omega))).trans (env.sources.index r hr)
  · intro d hd j hj
    have e:=parent_below_salts d j hj
    have rb : rowBase ≤ saltAddress i := by unfold saltAddress rowBase;omega
    exact (outside_read frame (by omega) (by decide) _ 32 (by unfold MEMORY_BYTES rowBase at *;omega)
      (Or.inl (by omega))).trans (env.sources.node d hd j hj)
  · intro k
    by_cases same : k=i
    · subst k;exact (zero_tag_low s i).trans (env.sources.salts i)
    · have ne : k.val≠i.val:=fun h=>same (Fin.ext h)
      have apart : saltAddress k+20≤saltAddress i+16 ∨ saltAddress i+16+8≤saltAddress k := by
        unfold saltAddress;omega
      obtain ⟨_,upk,_⟩:=salt_ok k
      unfold tdEnd at upk
      exact (outside_read frame (by omega) (by decide) _ 20 (by unfold MEMORY_BYTES;omega) apart).trans
        (env.sources.salts k)
  · intro j hj;exact (frame (2048+8*j) (by change _<2^36;omega) (by omega) (Or.inl (by omega))).trans (env.table j hj)
  · intro j hj
    exact (outside_byte frame (by omega) (by decide) (a:=1024+j) (by change _<2^36;omega) (Or.inl (by omega))).trans (env.marks j hj)

theorem low_salt_nat (salt : SaltTape) (i : Index) : (0#32 ++ lowSalt salt i).toNat=(salt i).toNat%2^160 := by
  rw [BitVec.toNat_append]
  simp [lowSalt,BitVec.extractLsb'_toNat]

theorem batch_salt (s : MachineState) (r : Nat) (xs seen : List Index) (tree : Levels) (salt : SaltTape)
    (fs : List Binary.Field) (hr : r<xs.length) (size : xs.length≤LENGTH) (limit : widths fs≤534784)
    (cur : FieldCursor tree s fs) (env : InputRows s xs seen tree salt) (pc : s.pc=pcAt 127)
    (indexPtr : s.getReg .x9=W (indexBase+8*r)) (row : s.getReg .x20=W rowBase) :
    let i:=ix xs r
    let cost:=11+emitCycles .salt (widths fs)
    ∃ t,Runs s t cost (cost+3) ∧ t.pc=pcAt 140 ∧ t.getReg .x14=W i.val ∧ t.getReg .x9=W (indexBase+8*(r+1)) ∧
      FieldCursor tree t (fs++[⟨160,(salt i).toNat%2^160⟩]) ∧ InputRows t xs seen tree salt ∧
      ∀ reg∈outerRegs,reg≠.x9 → t.getReg reg=s.getReg reg := by
  let i:=ix xs r
  let a:=indexBase+8*r
  let u:=saltStart true s i
  have nmax : xs.length≤16777216:=size
  have av : accessValid (W a) 8=true := by
    apply access_ok <;> dsimp [a,indexBase] <;> first | omega | (change _≤2^36;omega)
  obtain ⟨first,ip,src,cursor,index,mem,keep⟩:=salt_lookup s true a i pc indexPtr av (env.sources.index r hr) row
  have ip' : u.pc=pcAt 137 := ip
  let v:=execInstrBr u tagZero
  obtain ⟨zero,next,zmem,zregs⟩:=zero_tag_run u i ip' src
  let z:=s.setWord32 (W (saltAddress i+20)) 0
  have eq : v.mem=z.mem := by
    rw [zmem]
    exact set_word_mem mem _ _
  have stable (reg : Reg) (ok : reg∉([.x6,.x7,.x9,.x10,.x14] : List Reg)) : v.getReg reg=s.getReg reg := by
    apply (zregs reg).trans
    apply keep <;> intro e <;> (try simp only [saltDst,if_true] at e) <;> subst reg <;> simp at ok
  have zcur : FieldCursor tree z fs := cursor_outside cur _ _ (zero_tag_outside s i)
    (by have := (salt_ok i).2.1; unfold tdEnd at this; unfold proofBase; omega) limit rfl rfl rfl rfl
  have ready:=cursor_same zcur eq (stable _ (by decide)) (stable _ (by decide)) (stable _ (by decide)) (stable _ (by decide))
  have bounds:=salt_ok i
  have below : saltAddress i+32≤proofBase := by have h:=bounds.2.1;unfold tdEnd at h;unfold proofBase;omega
  have lowRead : readBuffer u (saltAddress i) 20=lowSalt salt i :=
    (read_congr_mem u s _ 20 mem).trans (env.sources.salts i)
  have full : readBuffer v (saltAddress i) 24=0#32 ++ lowSalt salt i :=
    (read_congr_mem v (u.setWord32 (W (saltAddress i+20)) 0) _ 24 zmem).trans (zero_tag_read u i salt lowRead)
  have written:=put_field v .salt fs tree (saltAddress i) 24 (0#32 ++ lowSalt salt i) ready next
    ((zregs _).trans src) bounds.2.2 below limit
    (fun _=>by rw [low_salt_nat];exact Nat.mod_lt _ (by decide)) full (by decide)
  rw [low_salt_nat] at written
  let t:=emitted .salt (widths fs) v
  refine ⟨t,?_,written.pc,?_,?_,written.cursor,inputs_below (inputs_mem (zero_tag_inputs env size i) eq) size written.low,?_⟩
  · have all:=(first.trans zero).trans written.run
    change Runs s t _ _; convert all using 1 <;> omega
  · exact (written.keep _ (by simp [Writer.preserved]) (by decide) (by decide)).trans ((zregs _).trans index)
  · exact (written.outer .x9 (by decide)).trans ((zregs _).trans (cursor.trans (congrArg W (by dsimp [a];omega))))
  · intro reg hr diff
    apply (written.outer reg hr).trans
    apply stable;cases reg <;> simp_all [outerRegs]
end CommitGolfCandidate.Chained.BinaryMachine.Open
