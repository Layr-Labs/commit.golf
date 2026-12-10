import CommitGolfCandidate.S16UpperMemory
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (Digest pcAt)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer DetRun S16.tree Late.node Fusion.reference

theorem initial {o m r a s} (input : RungA.Inputs o m r a) (endKernel : Fusion.GroupState o m r a 621379 s) :
    Memory o m r 4 0 s := by
  refine ⟨fun u=>?_,fun i=>?_,fun i=>?_⟩
  · have ub:=bounds u
    by_cases ready : done 4 0 u
    · rw [expected,if_pos ready]
      have same : u.height.val=3:=by obtain ⟨_,_,_⟩:=ready;omega
      have valid:=ready.1.2
      have iEq : u.address=5070451840+32*u.index:=by dsimp [Slot.address,rawSlot,Slot.index];rw [same];change 5070451840+96*u.row+32*u.lane.val=5070451840+32*(3*u.row+u.lane.val);omega
      rw [iEq,same];exact endKernel.roots _ (by rw [same] at valid;exact valid)
    · rw [expected,if_neg ready]
      have sep : u.address+32≤5070451840 ∨ 5070451840+32*621379≤u.address := by
        rcases lt_trichotomy u.height.val 3 with small|eq|big
        · have lim : ∀ h : Fin 22,h.val<3 → base h+96*cells h≤5070451840:=by decide +kernel
          have:=lim u.height small;have:=u.fits;have:=u.lane.isLt
          left;dsimp [Slot.address,rawSlot];omega
        · have lane : u.lane.val<radix u.height:=by rw [eq];exact u.lane.isLt
          have bad : width u.height≤u.index := by
            by_contra! valid;exact ready ⟨⟨lane,valid⟩,by omega,Or.inl (by omega)⟩
          dsimp [Slot.address,rawSlot,Slot.index] at bad ⊢;rw [eq] at bad ⊢
          change 621379≤3*u.row+u.lane.val at bad
          right;change _≤5070451840+96*u.row+32*u.lane.val;omega
        · have lim : ∀ h : Fin 22,3<h.val → 5070451840+32*621379≤base h :=by decide +kernel
          have:=lim u.height big;right;dsimp [Slot.address,rawSlot];omega
      apply (endKernel.frame _ _ (by omega) (by omega) sep).trans
      apply readBuffer_zero_of_bytes;intro k hk
      apply input.fresh _ (by dsimp [MEMORY_BYTES];omega)
      right;exact ⟨by unfold C_TD;omega,Or.inl (by unfold C_ROW;omega)⟩
  · have bound : i.val<16777216:=i.isLt
    apply Eq.trans _ (input.rows i)
    apply endKernel.frame <;> dsimp [RungA.finalRowAddress,Late.rowBase] <;> omega
  · have bound : i.val<16777216:=i.isLt
    apply Eq.trans _ (input.salts i)
    apply endKernel.frame <;> dsimp [Late.sharedSaltAddr,Late.rowBase] <;> omega

theorem sourceRow {o m r h i s} (state : Memory o m r (h+1) i s) (lo : 3≤h) (high : h<top)
    (valid : i<width (h+1)) :
    o.compression (readBuffer s (base h+96*i) 96)=Late.node (Fusion.reference o m r) (h+1) i := by
  let tr:=Fusion.reference o m r
  have honest : HonestTree o.compression m (R4.pairSalts r) tr := by unfold tr Fusion.reference;exact honestTree ..
  let hf : Fin 22:=⟨h,by unfold top at high;omega⟩
  have cellsOk : i<cells hf:=by dsimp [cells,hf];rw [if_neg (by omega : h≠top)];exact valid
  have lane (k : Fin 3) :
      readBuffer s (base h+96*i+32*k) 32=
      if k.val<radix h then Late.node tr h (radix h*i+k) else 0 := by
    let u : Slot:=⟨hf,i,k,cellsOk⟩
    apply (state.slots u).trans
    by_cases kle:k.val<radix h
    · rw [if_pos kle]
      by_cases exists_:radix h*i+k.val<width h
      · exact if_pos ⟨⟨kle,exists_⟩,lo,Or.inl (Nat.lt_succ_self _)⟩
      · have miss:=honest.missing h (by omega) (radix h*i+k) (by omega)
        rw [miss];exact if_neg (fun p=>exists_ p.1.2)
    · rw [if_neg kle];exact if_neg (fun p=>kle p.1.1)
  rw [Late.readTriple]
  have z:=lane 0;have l:=lane 1;have v:=lane 2
  change readBuffer s (base h+96*i) 32=_ at z
  change readBuffer s (base h+96*i+32) 32=_ at l
  change readBuffer s (base h+96*i+64) 32=_ at v
  rw [v,l,z,honest.parent h high i valid]
  unfold rowOf;by_cases tri:h<6
  · simp [radix,tri]
  · simp [radix,tri]
end CommitGolfCandidate.S16.Upper
