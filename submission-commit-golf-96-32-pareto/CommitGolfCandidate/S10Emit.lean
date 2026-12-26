import CommitGolfCandidate.S10Schedule
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe byte proofBase)
def Scratch (s t : MachineState) := ∀ r,r≠.x6 → r≠.x7 → r≠.x20 → t.getReg r=s.getReg r

theorem emit (s : MachineState) (tape : Nat→Bool) (k width src base off : Nat)
    (wpos : 0<width) (wlim : width≤256) (space : k+width≤554445) (localLim : off+width≤16384)
    (location : base+8*(off/64)=proofBase+8*(k/64)) (residue : off%64=k%64)
    (source : src%8=0 ∧ src+8*((width+63)/64)≤MEMORY_BYTES)
    (address : s.getReg .x12=W src) (out : s.getReg .x19=W base)
    (P : Prop) (prior : P → Cursor tape k s)
    (input : ∀ u,Protect s u → ∀ j,j<(width+63)/64 → ∀ b,b<min 64 (width-64*j) →
      (u.getMem (W (src+8*j))).getLsbD b=tape (k+64*j+b))
    (high : P → ∀ u,Protect s u → ∀ j,j<(width+63)/64 → ∀ b,min 64 (width-64*j)≤b → b<64 →
      (u.getMem (W (src+8*j))).getLsbD b=false) :
    ∃ z,Straight s (emitCode width off) z ∧ Protect s z ∧ Scratch s z ∧ (P → Cursor tape (k+width) z) := by
  have ind (j : Nat) (bj : j≤(width+63)/64) :
      ∃ u,Straight s ((List.range j).flatMap (emitChunk width off)) u ∧ Protect s u ∧ Scratch s u ∧
        (P → Cursor tape (k+min (64*j) width) u) := by
    induction j with
    | zero=>exact ⟨s,.nil _,Protect.ofMem rfl,fun _ _ _ _=>rfl,fun g=>by simpa using prior g⟩
    | succ j ih=>
      obtain ⟨u,pre,frame,regs,cur⟩:=ih (by omega)
      let n:=min 64 (width-64*j)
      let pos:=k+64*j
      let localOff:=off+64*j
      have remain : 64*j<width:=by omega
      have nlen : 0<n ∧ n≤64:=by dsimp [n];omega
      have limit : pos+n≤554445:=by dsimp [pos,n];omega
      have mod : localOff%64=pos%64:=by dsimp [localOff,pos];omega
      have dst : base+8*(localOff/64)=proofBase+8*(pos/64):=by dsimp [localOff,pos];omega
      have sPtr:=smallAddr u .x12 src (8*j) ((regs _ (by decide) (by decide) (by decide)).trans address) (by omega)
      have dPtr:=(smallAddr u .x19 base (8*(localOff/64)) ((regs _ (by decide) (by decide) (by decide)).trans out)
        (by dsimp [localOff];omega)).trans (congrArg W dst)
      have ss : Safe (src+8*j) 8:=⟨by omega,by omega⟩
      have ds : Safe (proofBase+8*(pos/64)) 8:=⟨by unfold proofBase;change _≤68719476736;omega,by unfold proofBase;omega⟩
      rw [Nat.min_eq_left remain.le] at cur
      obtain ⟨v,copy,saved,tail,stored⟩:=doChunk u (pos%64) n (8*j) (8*(localOff/64))
        (src+8*j) (proofBase+8*(pos/64)) (Nat.mod_lt _ (by decide)) nlen sPtr dPtr ss ds
      have away:=advanceProtect pos n _ _ limit stored
      have next (g : P) : Cursor tape (pos+n) v:=(advanceWord _ pos n _ limit nlen (cur g) (input u frame j (by omega))
        (tail (high g u frame j (by omega)) (fun nz b h1 h2=>by rw [(cur g).pending nz b h2,if_neg (by omega)])) stored).1
      have code : emitChunk width off j=chunkOps (pos%64) n (8*j) (8*(localOff/64)):=by unfold emitChunk;rw [←mod]
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,code]
      refine ⟨v,pre.append copy,frame.trans away,fun r a b c=>(saved r a b c).trans (regs r a b c),?_⟩
      exact fun g=>(show pos+n=k+min (64*(j+1)) width by dsimp [pos,n];omega) ▸ next g
  obtain ⟨z,h,f,g,out⟩:=ind ((width+63)/64) le_rfl
  exact ⟨z,h,f,g,fun p=>by have o:=out p;rw [Nat.min_eq_right (by omega)] at o;exact o⟩
end CommitGolfCandidate.S10
