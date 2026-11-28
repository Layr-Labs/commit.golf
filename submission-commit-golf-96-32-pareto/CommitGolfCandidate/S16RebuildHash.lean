import CommitGolfCandidate.S16ReadHash
import CommitGolfCandidate.RungARaw
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt Digest)
set_option Elab.async false
set_option maxHeartbeats 220000
attribute [local irreducible] readBuffer S16.tree Fusion.reference Late.node RungA.DetRun
private theorem srcBoundsAt (h i : Nat) (low : h<3) (valid : i<width h) :
    source h i%8=0 ∧ source h i+96≤MEMORY_BYTES := by
  change _ ∧ source h i+96≤68719476736
  interval_cases h <;> norm_num [source,base,width,radix,RungA.finalRowAddress,Late.rowBase,LENGTH,LOG_LENGTH] at valid ⊢ <;> omega

theorem hashRun {o td ps C s} (g h n p : Nat) (low : h<3) (room : n<members h) (valid : baseIndex g h+n<width h)
    (v : View o td ps (frontier C g h n) s) (entry : s.pc=pcAt p) (fits : p<1570)
    (op : S4.Machine.stands .opening p .ECALL=true)
    (mode:s.getReg .x5=0) (args:s.getReg .x11=96) (kind:s.getReg .x13=0)
    (from_:s.getReg .x10=Z (source h (baseIndex g h+n))) (to_:s.getReg .x12=Z (locate h (baseIndex g h+n))) :
    ∃ t,RungA.DetRun o RungA.image s 1 t 8 1 ∧ t.pc=pcAt (p+1) ∧ (∀ r,t.getReg r=s.getReg r) ∧
      View o td ps (frontier C g h (n+1)) t := by
  let i:=baseIndex g h+n
  let hf : Fin 22:=⟨h,by omega⟩
  let addr:=source h i
  let dst:=locate h i
  have limits:=bounds (indexSlot hf i valid)
  change 4294971424≤dst ∧ dst+32≤5905584160 ∧ dst%8=0 at limits
  have srcBounds:=srcBoundsAt h i low valid
  let out : Digest:=o.compression (readBuffer s addr 96)
  let t:=writeBits s (Z dst) out
  have enc:=(S4.Machine.fetched .opening p fits s entry).trans (S4.Machine.stood op)
  have run:RungA.DetRun o RungA.image s 1 t 8 1:=RungA.rawInstruction o RungA.image s addr dst enc mode args kind from_ to_ srcBounds.1 limits.2.2 srcBounds.2 (limits.2.1.trans (by decide)) out rfl
  have written : ∀ m r,FusedTrapdoor o m r td → readBuffer t dst 32=Late.node (Fusion.reference o m r) h i :=
    fun _ _ honest => (Late.store_read s dst out).trans (sourceContents honest g h n low room valid v)
  have state:=v.put hf low i valid (memPreserved_writeBits s dst out (by change dst+32≤2^64;omega)) written
  exact ⟨t,run,(pc_writeBits s (Z dst) out).trans (pc_step_idx s p entry),writeBits_register s (Z dst) out,
    state.equiv (frontierValidStep C g h n low room valid)⟩

end CommitGolfCandidate.S16.Open
