import CommitGolfCandidate.C20A.Passes
import CommitGolfCandidate.C20A.Bottom
import CommitGolfCandidate.C20A.Bands
import CommitGolfCandidate.C20A.Root

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 400000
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
  exact node

theorem runUpper {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (h : Ready header7 0 0 s) (p : start b msg tree 4096 (view s) q) : Runs b s 2622519 q := by
  have way := (highBands high msg).join (check_rootPath b 0 le_rfl _ _ (rootMap b msg tree))
  apply way s h q (asBand low p) 1
  intro n r hn ok
  have hr : r=LENGTH := ok.1.endTape
  subst r
  exact stop (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide)) (post _ _ ok)

theorem oneTile (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t tile tileTest 288545 (start b msg tree t) (start b msg tree (t+1)) := by
  have h := check_groupPath b t ht (pass4 b msg tree t) (fun k hk => groupMap low ht hk)
  have last := check_latchPath b t ht (pass4 b msg tree t 64) (start b msg tree (t+1)) (by
    intro d p
    simp only [start,show 64 = 4*(15+1) by decide] at p ⊢
    exact p)
  exact ((passes b msg tree t ht).join h).join last

theorem jump_view (s : MachineState) (p : Word) (k : BitVec 21) :
    view (execInstrBr (s.setPC p) (.JAL .x0 k)) = view s :=
  (view_pc ((s.setPC p).setReg .x0 ((s.setPC p).pc+4))
    ((s.setPC p).pc + signExtend21 k)).trans
    ((view_reg (s.setPC p) .x0 ((s.setPC p).pc+4)).trans (view_pc s p))

theorem another {s : MachineState} {t c q : Nat} (h : Ready tileTest t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → view n = view s → Runs b n c q) :
    Runs b s (1+(1+c)) q := by
  have x := h.2 .x8 ⟨4294967297,1,0⟩ rfl
  have y := h.2 .x29 ⟨1052672,1048576,0⟩ rfl
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x y
  have diff : s.getReg .x8 ≠ s.getReg .x29 := by
    intro e
    have eq : regs s .x8 = regs s .x29 := congrArg BitVec.toNat e
    omega
  have jumpPC : At 80136 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply ordinary (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x8 .x29 8 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply ordinary (direct jumpPC (by decide)
    (show read 80136 = .JAL .x0 1793144 from rfl) (by simp))
    (by simp) (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1793144)) rfl
  apply next
  rotate_left
  · exact jump_view s (s.pc+4) 1793144
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1793144) rfl (show tgt 80136 _ = some 4134 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem doneTile {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (h : Ready tileTest 4095 0 s) (p : start b msg tree 4096 (view s) q) :
    Runs b s 2622523 q := by
  have x := h.2 .x8 ⟨4294967297,1,0⟩ rfl
  have y := h.2 .x29 ⟨1052672,1048576,0⟩ rfl
  have eq : s.getReg .x8 = s.getReg .x29 :=
    BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply ordinary (c := 2622522) (q := q) (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x8 .x29 8 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link tileTest.env postTile.env (fixT 4095) id = true := by decide +kernel
  have ready : Ready postTile 0 0 (s.setPC (s.pc + signExtend13 8)) :=
    ⟨pc_branch h.1 (signExtend13 8) rfl (show tgt tileTest.pc _ = some postTile.pc from rfl),
      (link_ok done (fixT_ok 0 0 4095) (idF 0 0) h.2).same (fun r => by simp)⟩
  exact check_postTilePath b 0 le_rfl _ _ (skip b 0 0 (start b msg tree 4096))
    _ ready q p 2622519 (fun _ _ hn pn => runUpper low high post hn pn)

theorem runTiles (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (k t : Nat) (e : k+t = 4095) (s : MachineState) (h : Ready tile t 0 s)
    (q : Nat) (p : start b msg tree t (view s) q) : Runs b s (288547*k + 2911068) q := by
  induction k generalizing t s q with
  | zero =>
    have ht : t = 4095 := by omega
    subst t
    exact oneTile low 4095 le_rfl s h q p 2622523 (fun _ _ => doneTile low high post)
  | succ k ih =>
    rw [show 288547*(k+1)+2911068 = 288545+(1+(1+(288547*k+2911068))) by omega]
    apply oneTile low t (by omega) s h q p
    intro n r hn pn
    apply another hn (by omega)
    intro y hy ey
    exact ih (t+1) (by omega) y hy r (by rw [ey];exact pn)

theorem machine (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (m : Message)
    (initial : start b msg tree 0 (view (Artifact.submission.initialState .commit m)) 0) :
    Runs b (Artifact.submission.initialState .commit m) 1184511067 0 := by
  apply check_initPath b 0 le_rfl _ _ (skip b 0 0 (start b msg tree 0)) _ (boot m) 0 initial 1184511033
  intro n r hn p
  have link0 : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact runTiles low high post 4095 0 rfl n ⟨hn.1,link_ok link0 (idF 0 0) (fixT_ok 0 0 0) hn.2⟩ r p

end C20A
