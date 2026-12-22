import CommitGolfCandidate.C20A.Passes
import CommitGolfCandidate.C20A.Bottom
import CommitGolfCandidate.C20A.Bands
import CommitGolfCandidate.C20A.Root

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
variable {b : Ctx} {msg : MessageAt} {tree : Tree}

theorem asBand (low : Bottom b msg tree) {m : Mem} {q : Nat}
    (h : start b msg tree 4096 m q) : Band b msg tree 262144 m q := by
  refine ⟨h.1,h.2.pad,h.2.past,?_⟩
  intro j lo hi
  have node := h.2.level (j-262144) (by change j-262144 < 262144;omega)
  rw [show 262144+(j-262144)=j by omega] at node
  refine Known.ofNode node ?_
  rw [low.low _ lo (by omega)]
  exact cleanKeep _ (by decide)

theorem runUpper {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (h : Ready header7 0 0 s) (p : start b msg tree 4096 (view s) q) : Runs b s 5942475 q := by
  have way := (highBands high msg).join (check_rootPath b 0 le_rfl _ _ (rootMap b msg tree))
  apply way s h q (asBand low p) 1
  intro n r hn ok
  have hr : r=LENGTH := ok.1.endTape
  subst r
  exact stop (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide)) (post _ _ ok)

theorem pass3D_shift {L g t : Nat} {m : Mem} {q : Nat}
    (h : pass3D b msg tree L g t 2048 m q) : pass3D b msg tree L g (t+1) 0 m q := by
  unfold pass3D at *
  rw [show 4096*(t+1)+2*0 = 4096*t+2*2048 by omega]
  exact h

theorem groupStartA (t : Nat) :
    Maps b t 0 [] (pass3D b msg tree (4096*t+8192) (64*t) (t+1) 2048)
      (pass4D b msg tree (4096*t+8192) t 0) := by
  intro d p
  obtain ⟨q,r,_⟩ := p
  rw [show 4096*(t+1)+2*2048 = 4096*t+8192 by omega] at r
  exact ⟨q,r⟩

theorem groupSwitch {t : Nat} {m : Mem} {q : Nat}
    (h : pass4D b msg tree (4096*t+8192) t 64 m q) : pass4 b msg tree (t+1) 0 m q := by
  unfold pass4D at h
  unfold pass4
  rw [show 4096*(t+1)+4096 = 4096*t+8192 by omega, show 64*(t+1)+0 = 64*t+64 by omega]
  exact h

theorem groupWayA (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4094) :
    Way b t groupPrepA latchA 40707 (pass3D b msg tree (4096*t+8192) (64*t) (t+1) 2048)
      (pass4D b msg tree (4096*t+8192) t 64) := by
  have e := check_groupEntryA b t ht _ _ (groupStartA (b := b) (msg := msg) (tree := tree) t)
  have h := check_groupPathA b t ht (fun i => pass4D b msg tree (4096*t+8192) t (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4D b msg tree (4096*t+8192) t) 64
      (fun k hk => groupMapD low _ (by omega) (by omega) (by omega) (by omega)))
  exact e.join h

theorem groupWayB (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t groupsB blockTest 40706 (pass4 b msg tree t 0) (start b msg tree (t+1)) := by
  have h := check_groupPathB b t ht (fun i => pass4 b msg tree t (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4 b msg tree t) 64 (fun k hk => groupMap low ht (by omega)))
  have last := check_latchPath b t ht (pass4 b msg tree t (64 * (0 + 1))) (start b msg tree (t+1)) (by
    intro d p
    simp only [start,Nat.mul_succ] at p ⊢
    exact p)
  exact h.join last

theorem oneBlock (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4094)
    {s : MachineState} (h : Ready tile t 0 s) {q c' : Nat} (p : start b msg tree t (view s) q)
    (tail : ∀ n r, Ready blockTest (t+1) 0 n → start b msg tree (t+1+1) (view n) r → Runs b n c' r) :
    Runs b s (589324+c') q := by
  rw [show 589324+c' = 352264+(155647+(40707+(40706+c'))) by omega]
  apply passesD b msg tree t ht s h q p
  intro n1 r1 h1 p1
  apply passesB b msg tree t ht n1 ⟨h1.1, link_ok permLink (idF t 0) (lift_ok t) h1.2⟩ r1 (pass3D_shift p1)
  intro n2 r2 h2 p2
  apply groupWayA low t ht n2 ⟨h2.1, link_ok groupLink (bumpT_ok t 0) (idF t 0) h2.2⟩ r2 p2
  intro n3 r3 h3 p3
  exact groupWayB low (t+1) (by omega) n3 ⟨h3.1, link_ok latchLink (idF t 0) (lift_ok t) h3.2⟩ r3
    (groupSwitch p3) c' tail

theorem jump_view (s : MachineState) (p : Word) (k : BitVec 21) :
    view (execInstrBr (s.setPC p) (.JAL .x0 k)) = view s :=
  (view_pc ((s.setPC p).setReg .x0 ((s.setPC p).pc+4))
    ((s.setPC p).pc + signExtend21 k)).trans
    ((view_reg (s.setPC p) .x0 ((s.setPC p).pc+4)).trans (view_pc s p))

theorem anotherB {s : MachineState} {t c q : Nat} (h : Ready blockTest t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → view n = view s → Runs b n c q) :
    Runs b s (1+(1+c)) q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x
  have diff : s.getReg .x16 ≠ s.getReg .x18 := by
    intro e; have eq : regs s .x16 = regs s .x18 := congrArg BitVec.toNat e; omega
  have jumpPC : At 164268 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply ordinary (direct h.1 (by decide)
    (show read blockTest.pc = .BEQ .x16 .x18 40 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply ordinary (direct jumpPC (by decide)
    (show read 164268 = .JAL .x0 1440204 from rfl) (by simp))
    (by simp) (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1440204)) rfl
  apply next
  rotate_left
  · exact jump_view s (s.pc+4) 1440204
  have edge : link blockTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1440204) rfl (show tgt 164268 _ = some 31 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem doneBlock {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (h : Ready blockTest 4095 0 s)
    (p : start b msg tree 4096 (view s) q) :
    Runs b s 5942476 q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x18 := BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply ordinary (c := 5942475) (q := q) (direct h.1 (by decide)
    (show read blockTest.pc = .BEQ .x16 .x18 40 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc + signExtend13 40))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link blockTest.env header7.env id (fixT 0) = true := by decide +kernel
  exact runUpper low high post ⟨pc_branch h.1 (signExtend13 40) rfl (show tgt blockTest.pc _ = some header7.pc from rfl),
    (link_ok done (idF 4095 0) (fixT_ok 4095 0 0) h.2).same (fun r => by simp)⟩ p

theorem runBlocks (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready tile (2*u) 0 s)
    (q : Nat) (p : start b msg tree (2*u) (view s) q) : Runs b s (589326*k + 6531800) q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    exact oneBlock low (2*2047) (by omega) h p (fun _ _ g pg => doneBlock low high post g pg)
  | succ k ih =>
    rw [show 589326*(k+1)+6531800 = 589324+(1+(1+(589326*k+6531800))) by omega]
    apply oneBlock low (2*u) (by omega) h p
    intro n r hn pn
    apply anotherB hn (by omega)
    intro y hy ey
    exact ih (u+1) (by omega) y (by simpa [Nat.mul_add] using hy) r (by rw [ey]; simpa [Nat.mul_add] using pn)

theorem machine (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (m : Message)
    (initial : start b msg tree 0 (view (Artifact.submission.initialState .commit m)) 0) :
    Runs b (Artifact.submission.initialState .commit m) 1212882153 0 := by
  apply check_initPath b 0 le_rfl _ _ (skip b 0 0 (start b msg tree 0)) _ (boot m) 0 initial 1212882122
  intro n r hn p
  have link0 : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact runBlocks low high post 2047 0 rfl n ⟨hn.1,link_ok link0 (idF 0 0) (fixT_ok 0 0 0) hn.2⟩ r p

end C20A
