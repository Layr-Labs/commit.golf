import CommitGolfCandidate.Stage3cPtrLeafRun
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem optional (o : Oracle) (p : Prop) [Decidable p] (s : MachineState) (word : Instr)
    (rd : Reg) (v : Word) (clk : instructionCycles (.base word)=1)
    (found : p → fetch commitImage s=some (.base word))
    (act : p → ordinaryStep s (.base word)=some ((s.setReg rd v).setPC (s.pc+4))) :
    Runs .commit true o s (advanceWhen p s rd v) (mark p) (mark p) 0 := by
  unfold mark advanceWhen;split
  next yes=>simpa only [clk] using runs_step (o:=o) (pg:=.commit) (coins:=true) (found yes) (act yes)
  next _=>exact runs_id .commit true o s 

private theorem tick (s : MachineState) (p : Prop) [Decidable p] (rd : Reg) (v : Word) (n : Nat) (ip:s.pc=pcAt n) :
    (advanceWhen p s rd v).pc=pcAt (n+mark p) := by
  unfold advanceWhen mark;split
  · exact (congrArg (·+4) ip).trans (pc_succ n)
  · exact ip

private theorem mark_le (p : Prop) [Decidable p] : mark p ≤ 1 := by
  unfold mark;split <;> decide

private theorem classified (k : Nat) :
    ((k+1)%16=0 → Site .commit (leafPC k+12) (.ADD .x21 .x21 .x25)) ∧
    (rowHit (k%128) → Site .commit (leafPC k+12+mark ((k+1)%16=0)) (.ADD .x22 .x22 (rowReg (k%128)))) ∧
    ((k+1)%64=0 → Site .commit (leafPC k+12+(mark ((k+1)%16=0)+mark (rowHit (k%128)))) (.ADD .x23 .x23 .x6)) ∧
    ((k+1)%128=0 → Site .commit (leafPC k+15) (.BEQ .x23 .x20 12) ∧
       Site .commit (leafPC k+16) (.JAL .x0 2090952)) := by
  let j:Fin 128:=⟨k%128,Nat.mod_lt _ (by decide)⟩
  obtain ⟨one,two,three,four⟩:=tail_classified j
  have fetch (e : Nat) (small:e<5) : Site .commit (leafPC k+12+e) (tailAt j e):=by
    rw [leaf_pc_local];exact tail_site j e small
  have h16 : (j.val+1)%16=(k+1)%16:=by dsimp [j];omega
  have bx:=mark_le ((k+1)%16=0)
  have byrow:=mark_le (rowHit (k%128))
  refine ⟨?_,?_,?_,?_⟩
  · intro hit;have step:=fetch 0 (by decide);rw [one (h16.trans hit)] at step;exact step
  · intro hit
    have found:=two hit
    rw [h16] at found
    have step:=fetch (mark ((k+1)%16=0)) (by omega)
    rw [found] at step;exact step
  · intro hit
    have found:=three (by dsimp [j];omega)
    rw [h16] at found
    have step:=fetch (mark ((k+1)%16=0)+mark (rowHit j.val)) (by change mark ((k+1)%16=0)+mark (rowHit (k%128))<5;omega)
    rw [found] at step;exact step
  · intro hit;obtain ⟨u,v⟩:=four (by dsimp [j];omega)
    exact ⟨u ▸ fetch 3 (by decide),v ▸ fetch 4 (by decide)⟩

private theorem move_run (o : Oracle) (s : MachineState) (k : Nat) (ip:s.pc=pcAt (leafPC k+12)) :
    Runs .commit true o s (movedCount s k) (moves k) (moves k) 0 ∧
    (movedCount s k).pc=pcAt (leafPC k+12+moves k) := by
  obtain ⟨one,two,three,_⟩:=classified k
  let x:=mark ((k+1)%16=0);let y:=mark (rowHit (k%128));let z:=mark ((k+1)%64=0)
  let a:=movedMsg s k;let b:=movedRow s k
  have ar : Runs .commit true o s a x x 0:=optional o _ s (.ADD .x21 .x21 .x25) _ _ rfl (fun h=>one h s ip) (fun _=>rfl)
  have ap:a.pc=pcAt (leafPC k+12+x):=tick _ _ _ _ _ ip
  have keepA (r : Reg) (d:Reg.x21≠r) : a.getReg r=s.getReg r:=by
    rw [show a=movedMsg s k by rfl,movedMsg,advanceRead _ _ _ _ _ (by decide),if_neg (fun h=>d h.1)]
  have br : Runs .commit true o a b y y 0:=by
    apply optional o _ a (.ADD .x22 .x22 (rowReg (k%128))) _ _ rfl
    · intro e;exact two e a ap
    · intro e;change some ((a.setReg .x22 (_+_)).setPC _) = _
      rw [keepA .x22 (by decide),keepA (rowReg (k%128)) (by unfold rowReg;split <;> decide)]
  have bp:b.pc=pcAt (leafPC k+12+x+y):=tick _ _ _ _ _ ap
  have keepB (r : Reg) (d:Reg.x22≠r) (d':Reg.x21≠r) : b.getReg r=s.getReg r:=by
    rw [show b=movedRow s k by rfl,movedRow,advanceRead _ _ _ _ _ (by decide),if_neg (fun h=>d h.1)];exact keepA _ d'
  have cr : Runs .commit true o b (movedCount s k) z z 0:=by
    apply optional o _ b (.ADD .x23 .x23 .x6) _ _ rfl
    · intro e;exact three e b (by simpa only [x,y,Nat.add_assoc] using bp)
    · intro e;change some ((b.setReg .x23 (_+_)).setPC _) = _
      rw [keepB .x23 (by decide) (by decide),keepB .x6 (by decide) (by decide)]
  exact ⟨runs_comp (runs_comp ar br) cr, by
    have atC:=tick b ((k+1)%64=0) .x23 (s.getReg .x23+s.getReg .x6) _ bp
    exact atC.trans (congrArg pcAt (show leafPC k+12+x+y+z=leafPC k+12+moves k by unfold moves;dsimp only [x,y,z];omega))⟩

private theorem setSame (s : MachineState) : s.setPC s.pc=s:=by cases s;rfl

theorem tail_run (o : Oracle) (s : MachineState) (k : Nat) (hk:k<LENGTH) (ip:s.pc=pcAt (leafPC k+12)) (regs:LeafRegs s k) :
    Runs .commit true o s (leafTail s k) (tailCount k) (tailCount k) 0 := by
  obtain ⟨path,pc⟩:=move_run o s k ip
  let t:=movedCount s k
  have room:k<16777216:=hk
  by_cases wrap:(k+1)%128=0
  · have h16:(k+1)%16=0:=by omega
    have hr:rowHit (k%128):=Or.inr (Or.inr (by omega))
    have h64:(k+1)%64=0:=by omega
    have pm:moves k=3:=by simp only [moves,mark,if_pos h16,if_pos hr,if_pos h64]
    have lastPC:leafPC k=5660:=by unfold leafPC;rw [show k%128=127 by omega];decide
    have tp:t.pc=pcAt 5675:=by rw [lastPC,pm] at pc;exact pc
    have counter:t.getReg .x20=BitVec.ofNat 64 (tileCounter (k+1)):=by
      change (movedCount s k).getReg .x20=_
      rw [movedRead];simp only [reduceCtorEq,false_and,ite_false];exact regs.counter
    have node:t.getReg .x23=BitVec.ofNat 64 (nodeCursor (k+1)):=by
      change (movedCount s k).getReg .x23=_
      rw [movedRead,if_pos ⟨rfl,h64⟩,regs.node,regs.stride3,node_succ k hk,if_pos h64]
      exact (BitVec.ofNat_add ..).symm
    obtain ⟨be,jal⟩:=(classified k).2.2.2 wrap
    rw [lastPC] at be jal
    have taken:((t.getReg .x23)==t.getReg .x20)=decide (k+1=LENGTH):=by
      rw [counter,node];exact leafZeroTest k hk wrap
    let u:=execInstrBr t (.BEQ .x23 .x20 12)
    have control:Runs .commit true o t u 1 1 0:=runs_step (be t tp) rfl
    by_cases last:k+1=LENGTH
    · have target:u=t.setPC (pcAt 5678):=by
        dsimp only [u,execInstrBr];rw [taken,decide_eq_true last,if_pos rfl,tp];rfl
      have same:leafTail s k=u:=by rw [target,leafTail,if_neg (by omega : ¬k+1<LENGTH)]
      rw [pm] at path
      rw [same,tailCount,if_pos wrap,if_pos last];exact runs_comp path control
    · have target:u=t.setPC (pcAt 5676):=by
        dsimp only [u,execInstrBr];rw [taken,decide_eq_false last,if_neg (by decide : ¬false=true),tp];rfl
      have up:u.pc=pcAt 5676:=by rw [target];rfl
      have far:Runs .commit true o u (execInstrBr u (.JAL .x0 2090952)) 1 1 0:=runs_step (jal u up) rfl
      have endState:execInstrBr u (.JAL .x0 2090952)=leafTail s k:=by
        change u.setPC (u.pc+signExtend21 2090952)=_
        rw [up,show pcAt 5676+signExtend21 2090952=pcAt 4126 by decide,target,leafTail,if_pos (by omega : k+1<LENGTH),pc_wrap k wrap];rfl
      rw [endState] at far;rw [pm] at path
      rw [tailCount,if_pos wrap,if_neg last];exact runs_comp (runs_comp path control) far
  · have hnext:k+1<LENGTH:=by change k+1<16777216;omega
    have cost:moves k=tailCount k:=by rw [tailCount,if_neg wrap]
    rw [cost] at pc path
    have same:leafTail s k=t:=by
      unfold leafTail;rw [if_pos hnext,pc_linear _ hk wrap,←pc];exact setSame t
    rw [same];exact path

theorem fixed_iteration (o : Oracle) {s : MachineState} {k : Nat} (a : AtLeaf s k) (hk:k<LENGTH) :
    Runs .commit true o s (afterLeaf o.compression s k) (12+tailCount k) (40+tailCount k) 4 := by
  obtain ⟨regs,ip⟩:=hashed_leaf o.compression a hk
  exact runs_comp (fixed_leaf o a hk) (tail_run o _ k hk ip regs)
end CommitGolfCandidate.Chained.BinaryMachine
