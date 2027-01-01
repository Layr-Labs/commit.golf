import CommitGolfCandidate.GT.GroupCode
import CommitGolfCandidate.GT.Bottom
import CommitGolfCandidate.GT.Bands
import CommitGolfCandidate.GT.Root

/-! Build A tree phase driver: group prologue (w90200), 2048 group iterations, upper phase. -/
namespace GT
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
variable {b : Ctx} {msg : MessageAt} {tree : Tree}

theorem asBand (low : Bottom b msg tree) {m : Mem} {q : Nat}
    (h : start b msg tree 4096 m q) : Band b msg tree 262144 m q := by
  refine ⟨h.1,⟨by simpa using part h.2.pad 0 (l := 176) (by decide),
    by simpa using part h.2.pad 24 (l := 64) (by decide)⟩,h.2.past,?_⟩
  intro j lo hi
  have node := h.2.level (j-262144) (by change j-262144 < 262144;omega)
  rw [show 262144+(j-262144)=j by omega] at node
  refine Known.ofNode node ?_
  rw [low.six _ lo hi]
  exact cleanKeep _ (by decide)

theorem runUpper {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (h : Ready header7 0 0 s) (p : start b msg tree 4096 (view s) q) : Runs b s 5293325 q := by
  have way := (highBands high msg).join (check_rootPath b 0 le_rfl _ _ (rootMap b msg tree))
  apply way s h q (asBand low p) 1
  intro n r hn ok
  have hr : r=LENGTH := ok.1.endTape
  subst r
  exact stop (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide)) (post _ _ ok)

theorem pass4D_shift {L t : Nat} {m : Mem} {q : Nat}
    (h : pass4D b msg tree L t 64 m q) : pass4D b msg tree L (t+1) 0 m q := by
  unfold pass4D at *
  rw [show 64*(t+1)+0 = 64*t+64 by omega]
  exact h

theorem jump_view0 (s : MachineState) (k : BitVec 21) :
    view (execInstrBr s (.JAL .x0 k)) = view s :=
  (view_pc (s.setReg .x0 (s.pc+4)) (s.pc + signExtend21 k)).trans (view_reg s .x0 (s.pc+4))

theorem jumpR {a z : Site} {t t' c q : Nat} {off : BitVec 21} {g : F → F} {s : MachineState}
    (h : Ready a t 0 s) (lt : a.pc < 184061) (jl : read a.pc = .JAL .x0 off)
    (tg : tgt a.pc (signExtend21 off).toNat = some z.pc)
    (edge : link a.env z.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready z t' 0 n → view n = view s → Runs b n c q) : Runs b s (1+c) q := by
  apply ordinary (direct h.1 lt jl (by simp)) (by simp) (n := execInstrBr s (.JAL .x0 off)) rfl
  apply next _ _ (jump_view0 s off)
  exact ⟨pc_branch h.1 (signExtend21 off) rfl tg,
    (link_ok edge (idF t 0) sub h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchGoR {E L : Site} {t t' c q : Nat} {r1 r2 : Reg} {off : BitVec 21} {g : F → F}
    {s : MachineState} (h : Ready E t 0 s) (lt : E.pc+1 < 184061)
    (br : read E.pc = .BEQ r1 r2 8) (jl : read (E.pc+1) = .JAL .x0 off)
    (tg : tgt (E.pc+1) (signExtend21 off).toNat = some L.pc)
    (ne : s.getReg r1 ≠ s.getReg r2)
    (edge : link E.env L.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready L t' 0 n → view n = view s → Runs b n c q) : Runs b s (1+(1+c)) q := by
  have jumpPC : At (E.pc+1) (s.setPC (s.pc + 4)) := pc_next h.1 (by omega)
  apply ordinary (direct h.1 (by omega) br (by simp)) (by simp) (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ne])
  exact jumpR (a := ⟨E.pc+1,E.env⟩) ⟨jumpPC,h.2.same (fun r => by simp)⟩ lt jl tg edge sub
    (fun n hn v => next n hn (v.trans (view_pc s _)))

theorem latchOutR {E X : Site} {t c q : Nat} {r1 r2 : Reg} {s : MachineState}
    (h : Ready E t 0 s) (lt : E.pc+2 < 184061)
    (br : read E.pc = .BEQ r1 r2 8) (tg : tgt E.pc (signExtend13 8).toNat = some X.pc)
    (eq : s.getReg r1 = s.getReg r2)
    (edge : link E.env X.env id fix00 = true)
    (next : ∀ n, Ready X 0 0 n → view n = view s → Runs b n c q) : Runs b s (1+c) q := by
  apply ordinary (direct h.1 (by omega) br (by simp)) (by simp) (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  exact next _ ⟨pc_branch h.1 (signExtend13 8) rfl tg,
    (link_ok edge (idF t 0) (fix00_ok t 0) h.2).same (fun r => by simp)⟩ (view_pc s _)

theorem groupBodyR (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4094) (s : MachineState)
    (h : Ready gA t 0 s) (q : Nat) (p : pass4D b msg tree 16777216 t 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready gLatchS (t+1) 0 n → pass4D b msg tree 16777216 (t+1) 64 (view n) r →
      Runs b n c' r) : Runs b s (81602+c') q := by
  rw [show 81602+c' = 40801+(40801+c') by omega]
  apply check_gtPathA b t (by omega) (fun i => pass4D b msg tree 16777216 t (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4D b msg tree 16777216 t) 64
      (fun k hk => groupMapD low _ (by omega) (by omega) (by omega) (by omega))) s h q p
  intro n1 r1 h1 p1
  apply check_gtPathB b (t+1) (by omega) (fun i => pass4D b msg tree 16777216 (t+1) (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4D b msg tree 16777216 (t+1)) 64
      (fun k hk => groupMapD low _ (by omega) (by omega) (by omega) (by omega)))
    n1 ⟨h1.1,link_ok gtLink (idF t 0) (lift_ok t) h1.2⟩ r1 (pass4D_shift p1)
  intro n2 r2 h2 p2
  exact tail n2 r2 h2 p2

theorem groupNext (u : Nat) {m : Mem} {r : Nat} (h : pass4D b msg tree 16777216 (2*u+1) 64 m r) :
    pass4D b msg tree 16777216 (2*(u+1)) 0 m r := by
  unfold pass4D at *; rw [show 64*(2*(u+1))+0 = 64*(2*u+1)+64 by omega]; exact h
theorem groupDone {m : Mem} {r : Nat} (h : pass4D b msg tree 16777216 (2*2047+1) 64 m r) :
    start b msg tree 4096 m r := by
  obtain ⟨q,rec⟩ := h
  exact ⟨by omega,by simpa using rec⟩

theorem groupLoopR (low : Bottom b msg tree) (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready gA (2*u) 0 s)
    (q : Nat) (p : pass4D b msg tree 16777216 (2*u) 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready header7 0 0 n → start b msg tree 4096 (view n) r → Runs b n c' r) :
    Runs b s (81604*k + 81603 + c') q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    rw [show 81604*0 + 81603 + c' = 81602+(1+c') by omega]
    apply groupBodyR low (2*2047) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x22 ⟨8598326272,2048,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 8606712832) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x22 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOutR (r1 := .x22) (r2 := .x20) (X := header7) hn (by decide) rfl rfl eq (by decide +kernel)
      (fun m hm vm => tail m r hm (by rw [vm]; exact groupDone pn))
  | succ k ih =>
    rw [show 81604*(k+1) + 81603 + c' = 81602+(1+(1+(81604*k + 81603 + c'))) by omega]
    apply groupBodyR low (2*u) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x22 ⟨8598326272,2048,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 8606712832) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x22 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGoR (r1 := .x22) (r2 := .x20) (L := gA) (off := gtJal) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (2*u+1))
      (fun m hm vm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm) r
        (by rw [vm]; exact groupNext u pn))

/-- The whole tree phase from the group prologue at w90200. -/
theorem treeMachine (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (s : MachineState) (h : Ready gPre 0 0 s)
    (q : Nat) (p : pass4D b msg tree 16777216 0 0 (view s) q) :
    Runs b s 172418332 q := by
  rw [show (172418332:Nat) = 16 + ((81604*2047 + 81603) + 5293325) by rfl]
  apply check_gPre b 0 le_rfl _ _ (skip b 0 0 _) s h q p
  intro n0 r0 h0 p0
  apply groupLoopR low 2047 0 rfl n0 h0 r0 p0
  intro n1 r1 h1 p1
  exact runUpper low high post h1 p1

end GT

