import CommitGolfCandidate.RungACore
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
set_option Elab.async false
set_option maxRecDepth 12000
attribute [local irreducible] execute readBuffer DetRun

def clears (r : Reg) (off : Nat) := (List.range 4).map (fun k=>Instr.SD r .x0 (BitVec.ofNat 12 (off+8*k)))
theorem clearDynamic (o : Oracle) (s : MachineState) (p base off : Nat) (r : Reg)
    (al0:base%8=0) (fit:base+32≤MEMORY_BYTES)
    (ptr:∀ k,k<4 → s.getReg r+signExtend12 (BitVec.ofNat 12 (off+8*k))=Z (base+8*k))
    (code : listed p (clears r off)) (pc : s.pc=pcAt p) :
    ∃ t,MRun o s 4 t 4 0 ∧ t.pc=pcAt (p+4) ∧ (∀ q,t.getReg q=s.getReg q) ∧
      MemPreservedOutside s t base (base+32) ∧ readBuffer t base 32=0 := by
  have loop (k : Nat) (small : k≤4) :
      ∃ t,MRun o s k t k 0 ∧ t.pc=pcAt (p+k) ∧ (∀ q,t.getReg q=s.getReg q) ∧
        MemPreservedOutside s t base (base+8*k) ∧ ∀ i,i<8*k → t.getByte (Z (base+i))=0 := by
    induction k with
    | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,fun _=>rfl,MemPreservedOutside.refl s base (base+8*0),fun _ h=>by omega⟩
    | succ k ih=>
      obtain ⟨u,run,ip,regs,fr,v⟩:=ih (by omega)
      let a:=base+8*k
      have al : a%8=0:=by dsimp [a];omega
      have room : a+8≤MEMORY_BYTES:=by dsimp [a];omega
      have ab : u.getReg r+signExtend12 (BitVec.ofNat 12 (off+8*k))=Z a:=by rw [regs];exact ptr k (by omega)
      let t:=(u.setMem (Z a) 0).setPC (u.pc+4)
      have enc:=listHere code k (by simp [clears];omega)
      have site : Site (p+k) (.SD r .x0 (BitVec.ofNat 12 (off+8*k))) := by simpa [Site,Here,clears,a] using enc
      have safe : memoryArgumentsValid u (.SD r .x0 (BitVec.ofNat 12 (off+8*k)))=true:=by
        change accessValid _ 8=true;rw [ab];exact c_accessValid_ofNat _ _ al room
      have step : MRun o u 1 t 1 0:= by
        apply DetRun.step1 (site _ ip)
        change ordinaryStep u (.base (.SD r .x0 (BitVec.ofNat 12 (off+8*k))))=_
        rw [ordinaryStep_SD _ _ _ _ safe]
        change some ((u.setMem (u.getReg r+signExtend12 _) 0).setPC (u.pc+4))=_
        rw [ab]
      have last : MemPreservedOutside u t a (a+8):=memPreserved_setMem u a 0 al (room.trans (by decide))
      have all : MemPreservedOutside s t base (base+8*(k+1)) :=
        (fr.mono (le_refl _) (by omega)).trans (last.mono (by dsimp [a];omega) (by dsimp [a];omega))
      refine ⟨t,run.trans step,pc_step_idx u (p+k) ip,fun q=>(getReg_setMem u (Z a) 0 q).trans (regs q),all,?_⟩
      intro i hi
      by_cases old : i<8*k
      · exact (last _ (by change base+i<2^64;change base+32≤2^36 at fit;omega) (Or.inl (by dsimp [a];omega))).trans (v i old)
      · have atByte:=setMem_getByte_inside u a (i-8*k) 0 al (by omega)
        rw [show a+(i-8*k)=base+i by dsimp [a];omega] at atByte
        exact atByte.trans (BitVec.extractLsb'_zero (w:=64) (len:=8) (start:=8*(i-8*k)))
  obtain ⟨t,run,ip,regs,fr,bytes⟩:=loop 4 le_rfl
  exact ⟨t,run,ip,regs,fr,readBuffer_zero_of_bytes _ _ _ bytes⟩
end CommitGolfCandidate.RungD.Tile
