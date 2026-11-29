import CommitGolfCandidate.S16Frontier
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt Digest)
set_option Elab.async false
set_option maxHeartbeats 220000
attribute [local irreducible] readBuffer S16.tree Fusion.reference Late.node RungA.DetRun
private theorem childGroup (g h j k : Nat) (lo : h<2) (bj : j<members (h+1)) (bk : k<3) :
    (3*(baseIndex g (h+1)+j)+k)/members h=g := by
  interval_cases h <;> norm_num [baseIndex,members] at bj ⊢ <;> omega

theorem sourceContents {o m r td ps C s} (honest : FusedTrapdoor o m r td)
    (g h j : Nat) (low : h<3) (room : j<members h) (real : baseIndex g h+j<width h)
    (v : View o td ps (frontier C g h j) s) :
    let i:=baseIndex g h+j
    o.compression (readBuffer s (source h i) 96)=Late.node (Fusion.reference o m r) h i := by
  intro i
  have treeOK : HonestTree o.compression m (R4.pairSalts r) (Fusion.reference o m r):=by unfold Fusion.reference;exact honestTree ..
  cases h with
  | zero=>
    let idx : Index:=⟨i,real⟩
    have ib : i<16777216:=real
    have bound : 5905584160≤RungA.finalRowAddress i ∧ RungA.finalRowAddress i+96≤7650414624:=by
      dsimp [RungA.finalRowAddress,Late.rowBase];omega
    have row:=(v.frame (RungA.finalRowAddress i) 96 (by omega) (Or.inr (by omega))).trans
      ((S4.Open.fixed_in td ps (RungA.finalRowAddress i) 96 (by unfold S4.Open.tdBase;omega) bound.2).trans (honest.rows idx))
    change o.compression (readBuffer s (RungA.finalRowAddress i) 96)=_
    rw [row,treeOK.leaf idx];rfl
  | succ h=>
    let hf : Fin 22:=⟨h,by omega⟩
    have hh : h<top:=by unfold top;omega
    have div : radix h=3:=if_pos (by omega)
    have hi : i<cells hf:=by unfold cells;rw [if_neg (show hf.val≠top by dsimp [hf];omega)];exact real
    have part (k : Fin 3) : readBuffer s (base h+96*i+32*k) 32=Late.node (Fusion.reference o m r) h (3*i+k) := by
      let u : Slot:=⟨hf,i,k,hi⟩
      have index : u.index=3*i+k:=by change radix h*i+k.val=_;rw [div]
      apply (v.slots m r honest u).trans
      rw [layered_eq]
      by_cases yes:3*i+k.val<width h
      · have child : (3*i+k.val)/members h=g:=childGroup g h j k (by omega) room k.isLt
        have ok : u.real:=⟨by change k.val<radix h;rw [div];exact k.isLt,by rw [index];exact yes⟩
        have visit : frontier C g (h+1) j u.height u.index:=
          Or.inr ⟨⟨by change h<3;omega,ok.2,by rw [index];exact child⟩,Or.inl (Nat.lt_succ_self _)⟩
        exact (if_pos ⟨ok,Or.inr visit⟩).trans (congrArg (Late.node (Fusion.reference o m r) h) index)
      · have bad : ¬u.real:=fun a=>yes (index ▸ a.2)
        exact (if_neg (fun a=>bad a.1)).trans (treeOK.missing _ (by omega) _ (by omega)).symm
    change o.compression (readBuffer s (base h+96*i) 96)=_
    rw [Late.readTriple,treeOK.parent h hh i real]
    have third:=part 2;have mid:=part 1;have first:=part 0
    change readBuffer s (base h+96*i+64) 32=_ at third
    change readBuffer s (base h+96*i+32) 32=_ at mid
    change readBuffer s (base h+96*i) 32=_ at first
    rw [third,mid,first];simp [rowOf,div,show h<6 by omega]

end CommitGolfCandidate.S16.Open
