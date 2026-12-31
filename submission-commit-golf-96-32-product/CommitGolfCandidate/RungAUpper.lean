import CommitGolfCandidate.RungACache
namespace CommitGolfCandidate.RungA.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
set_option Elab.async false
set_option maxRecDepth 12000
theorem layer (o : Oracle) (s : MachineState) (d : Width) (env : Env s) (pc : s.pc=pcAt (stagePC d))
    (mask : d.val≠0 → s.getReg .x28=4294918143)
    (carry : d.val=7 → s.getReg .x10=Z (rowAddress d 0) ∧ s.getReg .x12=Z (nodeAddress (d.val+1) 0))
    (carry6 : d.val=6 → s.getReg .x10=Z 5351936320 ∧ s.getReg .x12=Z 5360324896)
    (base : Nat→Digest)
    (below : d.val<8) (low : 6≤d.val) (lev : Levels o.compression base d s) (gaps : Gaps s) :
    ∃ t,MRun o s (layerSteps d) t (layerCycles d) (nodes d) ∧ t.pc=pcAt (endPC d) ∧
      Pointers d (nodes d) t ∧ Levels o.compression base (d.val+1) t ∧ Gaps t ∧ Outside s t := by
  obtain ⟨u,entry,mem,ip,f,lim⟩:=enter o d ⟨low,below⟩ s pc env mask carry carry6
  obtain ⟨v,bulk,done,atTail⟩:=bulkRun o s u d ⟨low,below⟩ (blocks d) le_rfl ip ⟨f,lim,mem⟩
  simp only [lt_self_iff_false,ite_false] at done
  have even : bulkCount d%2=0:=by dsimp [bulkCount];rw [Nat.mul_mod,((show ∀ x : Width, groupSize x%2=0 by decide) d),Nat.mul_zero,Nat.zero_mod]
  have left:=bankCount d
  obtain ⟨t,tail,edge,finish⟩:=bankRun o s v d ⟨low,below⟩ true (bulkCount d) (tailSize d) even
    (by simp [bankSize,tailSize]) left.le done atTail
  rw [left] at finish
  have endAt : ∀ d : Width,lane d true (tailSize d)=endPC d:=by decide +kernel
  have same (a n : Nat) := readBuffer_of_mem_eq finish.memory a n
  refine ⟨t,?_,edge.trans (congrArg pcAt (endAt d)),finish.toPointers,?_,?_,?_⟩
  · have run:=(entry.trans bulk).trans tail
    simpa only [layerSteps,layerCycles,Nat.zero_add,show blocks d*groupSize d+tailSize d=nodes d from left] using run
  · intro h bottom bh i hi
    exact (same _ _).trans (retain_fill o.compression base s d d.isLt low lev gaps h bottom bh i hi)
  · intro h p k g
    exact (same _ _).trans (Late.level_keeps_gaps _ s d _ d.isLt le_rfl gaps h p k g)
  · intro a n fa rng;exact (same _ _).trans (outside_fill o s d low below a n fa rng)

def bill (f : Width→Nat) : Nat→Nat | 0=>0 | k+1=>bill f k+f (idx (6+k))

theorem suffixChain (o : Oracle) (base : Nat→Digest) (s : MachineState) (env : Env s)
    (pc : s.pc=pcAt (R4.nextPC 6)) (mask : s.getReg .x28=4294918143)
    (c6 : s.getReg .x10=Z 5351936320 ∧ s.getReg .x12=Z 5360324896)
    (leaf : Levels o.compression base 6 s) (gap : Gaps s) (k : Nat) (limit : k≤2) :
    ∃ t,MRun o s (bill layerSteps k) t (bill layerCycles k) (bill nodes k) ∧ t.pc=pcAt (R4.nextPC (6+k)) ∧
    Env t ∧ t.getReg .x28=4294918143 ∧ finishedPtr (6+k) t ∧ Levels o.compression base (6+k) t ∧ Gaps t ∧ Outside s t ∧
    (6+k=7 → t.getReg .x10=Z (rowAddress 7 0) ∧ t.getReg .x12=Z (nodeAddress 8 0)) ∧
    (k=0 → t.getReg .x10=Z 5351936320 ∧ t.getReg .x12=Z 5360324896) ∧
    (6+k=8 → t.getReg .x10=5364519328 ∧ t.getReg .x12=5366616480) := by
  induction k with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,env,mask,fun h=>by omega,leaf,gap,fun _ _ _ _=>rfl,
      fun h=>by omega,fun _ => c6,fun h=>by omega⟩
  | succ k ih=>
    have lt : 6+k<24:=by omega
    have eqn : (idx (6+k)).val=6+k:=Nat.mod_eq_of_lt lt
    obtain ⟨u,run,ip,eu,mu,_,known,g,old,cu,c6u,_⟩:=ih (by omega)
    rw [R4.nextPC,if_pos lt] at ip
    have carry : (idx (6+k)).val=7 → u.getReg .x10=Z (rowAddress (idx (6+k)) 0) ∧
        u.getReg .x12=Z (nodeAddress ((idx (6+k)).val+1) 0) := by
      intro h7
      rw [h7]
      exact cu (by omega)
    have carry6 : (idx (6+k)).val=6 → u.getReg .x10=Z 5351936320 ∧ u.getReg .x12=Z 5360324896 := by
      intro h6; rw [eqn] at h6; exact c6u (by omega)
    obtain ⟨t,pass,ed,f,new,g',fr⟩:=layer o u (idx (6+k)) eu ip (fun _=>mu) carry carry6 base (by omega) (by omega) (eqn.symm ▸ known) g
    have car : 6+(k+1)=7 → t.getReg .x10=Z (rowAddress 7 0) ∧ t.getReg .x12=Z (nodeAddress 8 0) := by
      intro h7
      have six : idx (6+k)=6:=Fin.ext (by change (idx (6+k)).val=6;omega)
      have src:=f.src
      have dst:=f.dst
      rw [six] at src dst
      exact ⟨src.trans (by decide +kernel),dst.trans (by decide +kernel)⟩
    have car8 : 6+(k+1)=8 → t.getReg .x10=5364519328 ∧ t.getReg .x12=5366616480 := by
      intro h8
      have seven : idx (6+k)=7:=Fin.ext (by change (idx (6+k)).val=7;omega)
      have src:=f.src
      have dst:=f.dst
      rw [seven] at src dst
      exact ⟨src.trans (by decide +kernel),dst.trans (by decide +kernel)⟩
    have dest : ∀ d : Width,6≤d.val → d.val<8 → endPC d=R4.nextPC (d.val+1):=by decide +kernel
    have ptr : finishedPtr (6+k+1) t:=by
      intro fin
      have last : idx (6+k)=23:=Fin.ext (by change (idx (6+k)).val=23;omega)
      have pos:=f.dst
      rw [last] at pos;exact pos
    rw [eqn] at new
    have dn:=dest (idx (6+k)) (by omega) (by omega);rw [eqn] at dn
    exact ⟨t,run.trans pass,ed.trans (congrArg pcAt dn),f.toEnv,f.mask,ptr,new,g',
      fun a n fs rg=>(fr a n fs rg).trans (old a n fs rg),car,fun h => by omega,car8⟩
end CommitGolfCandidate.RungA.Upper
