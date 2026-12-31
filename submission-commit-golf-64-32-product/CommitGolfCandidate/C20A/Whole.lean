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
  refine ⟨h.1,⟨by simpa using part h.2.pad 0 (l := 176) (by decide),
    by simpa using part h.2.pad 24 (l := 64) (by decide)⟩,h.2.past,fun g hg => (h.2.level g hg).2,?_⟩
  intro j lo hi _
  have node := (h.2.level (j-262144) (by change j-262144 < 262144;omega)).1
  rw [show 262144+(j-262144)=j by omega] at node
  refine Known.ofNode node ?_
  rw [low.six _ lo hi]
  exact cleanKeep _ (by decide)

theorem runUpper {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (h : Ready header7 0 0 s) (p : start b msg tree 4096 (view s) q) : Runs b s 5229847 q := by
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

theorem pass4D_shift {L t : Nat} {m : Mem} {q : Nat}
    (h : pass4D b msg tree L t 64 m q) : pass4D b msg tree L (t+1) 0 m q := by
  unfold pass4D at *
  rw [show 64*(t+1)+0 = 64*t+64 by omega]
  exact h

theorem jump_view (s : MachineState) (p : Word) (k : BitVec 21) :
    view (execInstrBr (s.setPC p) (.JAL .x0 k)) = view s :=
  (view_pc ((s.setPC p).setReg .x0 ((s.setPC p).pc+4))
    ((s.setPC p).pc + signExtend21 k)).trans
    ((view_reg (s.setPC p) .x0 ((s.setPC p).pc+4)).trans (view_pc s p))

theorem jump_view0 (s : MachineState) (k : BitVec 21) :
    view (execInstrBr s (.JAL .x0 k)) = view s :=
  (view_pc (s.setReg .x0 (s.pc+4)) (s.pc + signExtend21 k)).trans (view_reg s .x0 (s.pc+4))

theorem jumpR {a z : Site} {t t' c q : Nat} {off : BitVec 21} {g : F → F} {s : MachineState}
    (h : Ready a t 0 s) (lt : a.pc < 260862) (jl : read a.pc = .JAL .x0 off)
    (tg : tgt a.pc (signExtend21 off).toNat = some z.pc)
    (edge : link a.env z.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready z t' 0 n → view n = view s → Runs b n c q) : Runs b s (1+c) q := by
  apply ordinary (direct h.1 lt jl (by simp)) (by simp) (n := execInstrBr s (.JAL .x0 off)) rfl
  apply next _ _ (jump_view0 s off)
  exact ⟨pc_branch h.1 (signExtend21 off) rfl tg,
    (link_ok edge (idF t 0) sub h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchGoR {E L : Site} {t t' c q : Nat} {r1 r2 : Reg} {off : BitVec 21} {g : F → F}
    {s : MachineState} (h : Ready E t 0 s) (lt : E.pc+1 < 260862)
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
    (h : Ready E t 0 s) (lt : E.pc+2 < 260862)
    (br : read E.pc = .BEQ r1 r2 8) (tg : tgt E.pc (signExtend13 8).toNat = some X.pc)
    (eq : s.getReg r1 = s.getReg r2)
    (edge : link E.env X.env id fix00 = true)
    (next : ∀ n, Ready X 0 0 n → view n = view s → Runs b n c q) : Runs b s (1+c) q := by
  apply ordinary (direct h.1 (by omega) br (by simp)) (by simp) (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  exact next _ ⟨pc_branch h.1 (signExtend13 8) rfl tg,
    (link_ok edge (idF t 0) (fix00_ok t 0) h.2).same (fun r => by simp)⟩ (view_pc s _)

/-! Loop bodies. -/
theorem p1FirstWayR :
    Way b 0 p1First p1End1 81920 (gPass1 b msg tree 0 0) (gPass1 b msg tree 0 4096) :=
  check_p1FirstPath b 0 le_rfl (fun j => gPass1 b msg tree 0 (2*j)) (fun j hj => firstMapG b msg tree 0 j (by omega) (by omega))

theorem p1WayR (t : Nat) (ht : t ≤ 4093) :
    Way b t p1 p1End 245760 (gPass1 b msg tree t 0) (gPass1 b msg tree t 12288) :=
  check_p1Path b t ht (fun j => gPass1 b msg tree t (2*j)) (fun j hj => firstMapG b msg tree t j (by omega) (by omega))

theorem drawWayR (t : Nat) (ht : t ≤ 4088) :
    Way b t draws drawEnd 98304 (gPass2 b msg tree t 0) (gPass2 b msg tree t 32768) :=
  check_drawPath b t ht (fun j => gPass2 b msg tree t (2*j)) (fun j hj => secondMapG b msg tree t j ht (by omega))

theorem permBodyR (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready perms t 0 s) (q : Nat)
    (p : pass3D b msg tree 16777216 0 t 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready pLatch (t+1) 0 n → pass3D b msg tree 16777216 0 (t+1) 2048 (view n) r →
      Runs b n c' r) : Runs b s (311298+c') q := by
  rw [show 311298+c' = 155648+(1+(155648+(1+c'))) by omega]
  apply check_permPathA b t (by omega) (fun j => pass3D b msg tree 16777216 0 t (64*j))
    (fun j hj => thirdMapD b msg tree _ _ t j (by omega) (by omega) (by omega) (by omega) (by omega)) s h q p
  intro n1 r1 h1 p1
  apply check_bumpA b t (by omega) _ _ (skip b t 0 _) n1 h1 r1 p1
  intro n2 r2 h2 p2
  apply check_permPathB b (t+1) (by omega) (fun j => pass3D b msg tree 16777216 0 (t+1) (64*j))
    (fun j hj => thirdMapD b msg tree _ _ (t+1) j (by omega) (by omega) (by omega) (by omega) (by omega))
    n2 ⟨h2.1,link_ok permLink (idF t 0) (lift_ok t) h2.2⟩ r2 (pass3D_shift p2)
  intro n3 r3 h3 p3
  exact check_bumpB b (t+1) (by omega) _ _ (skip b (t+1) 0 _) n3 h3 r3 p3 c' tail

/-- A complete mirrored tile from any of the four physical code sites. -/
theorem groupTileR (low : Bottom b msg tree) (j : Nat) (hj : j ≤ 3) (t : Nat) (ht : t ≤ 4095) :
    Way b t (groupsA.sh (12544*j)) (gMid.sh (12544*j)) 40768
      (pass4D b msg tree 16777216 t 0) (pass4D b msg tree 16777216 t 64) := by
  apply check_groupPath j hj b t ht (fun i => pass4D b msg tree 16777216 t (64*i))
  intro i hi
  have hz : i = 0 := by omega
  subst hz
  exact groupBatchMap (P := pass4D b msg tree 16777216 t) 32
    (fun k hk => groupMapE low _ (by omega) (by omega) (by omega) (by omega))
    (fun k hk => groupMapO low _ (by omega) (by omega) (by omega) (by omega))

theorem groupBodyR (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4092) (s : MachineState)
    (h : Ready groupsA t 0 s) (q : Nat) (p : pass4D b msg tree 16777216 t 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready gLatch (t+3) 0 n → pass4D b msg tree 16777216 (t+3) 64 (view n) r →
      Runs b n c' r) : Runs b s (163072+c') q := by
  rw [show 163072+c' = 40768+(40768+(40768+(40768+c'))) by omega]
  apply groupTileR low 0 (by decide) t (by omega) s h q p
  intro n1 r1 h1 p1
  apply groupTileR low 1 (by decide) (t+1) (by omega) n1
    ⟨h1.1,link_ok groupLink (idF t 0) (lift_ok t) h1.2⟩ r1 (pass4D_shift p1)
  intro n2 r2 h2 p2
  apply groupTileR low 2 (by decide) (t+2) (by omega) n2
    ⟨h2.1,link_ok groupLink (idF (t+1) 0) (lift_ok (t+1)) h2.2⟩ r2 (pass4D_shift p2)
  intro n3 r3 h3 p3
  exact groupTileR low 3 (by decide) (t+3) (by omega) n3
    ⟨h3.1,link_ok groupLink (idF (t+2) 0) (lift_ok (t+2)) h3.2⟩ r3 (pass4D_shift p3) c' tail

theorem p1FirstNext {m : Mem} {r : Nat} (h : gPass1 b msg tree 0 4096 m r) :
    gPass1 b msg tree 1 0 m r := by
  unfold gPass1 at *; simpa using h
theorem p1Next3 (u : Nat) {m : Mem} {r : Nat} (h : gPass1 b msg tree (1+3*u) 12288 m r) :
    gPass1 b msg tree (1+3*(u+1)) 0 m r := by
  unfold gPass1 at *; rw [show 4096*(1+3*(u+1))+0 = 4096*(1+3*u)+12288 by omega]; exact h
theorem p1Done3 {m : Mem} {r : Nat} (h : gPass1 b msg tree (1+3*1364) 12288 m r) :
    gPass2 b msg tree 0 0 m r := by
  obtain ⟨q,rec,mix⟩ := h
  exact ⟨by omega,rec,fun n _ hi => mix n (by omega),fun n hn => by omega⟩
theorem drawNext (u : Nat) {m : Mem} {r : Nat} (h : gPass2 b msg tree (8*u) 32768 m r) :
    gPass2 b msg tree (8*(u+1)) 0 m r := by
  unfold gPass2 at *; rw [show 4096*(8*(u+1))+0 = 4096*(8*u)+32768 by omega]; exact h
theorem drawDone {m : Mem} {r : Nat} (h : gPass2 b msg tree (8*511) 32768 m r) :
    pass3D b msg tree 16777216 0 0 0 m r := by
  obtain ⟨q,rec,_,salt⟩ := h
  exact ⟨by omega,rec,fun n _ hi => salt n (by omega)⟩
theorem permNext (u : Nat) {m : Mem} {r : Nat} (h : pass3D b msg tree 16777216 0 (2*u+1) 2048 m r) :
    pass3D b msg tree 16777216 0 (2*(u+1)) 0 m r := by
  unfold pass3D at *; rw [show 4096*(2*(u+1))+2*0 = 4096*(2*u+1)+2*2048 by omega]; exact h
theorem permDone {m : Mem} {r : Nat} (h : pass3D b msg tree 16777216 0 (2*2047+1) 2048 m r) :
    pass4D b msg tree 16777216 0 0 m r := by
  obtain ⟨q,rec,_⟩ := h
  exact ⟨q,by simpa using rec⟩
theorem groupNext (u : Nat) {m : Mem} {r : Nat} (h : pass4D b msg tree 16777216 (4*u+3) 64 m r) :
    pass4D b msg tree 16777216 (4*(u+1)) 0 m r := by
  unfold pass4D at *; rw [show 64*(4*(u+1))+0 = 64*(4*u+3)+64 by omega]; exact h
theorem groupDone {m : Mem} {r : Nat} (h : pass4D b msg tree 16777216 (4*1023+3) 64 m r) :
    start b msg tree 4096 m r := by
  obtain ⟨q,rec⟩ := h
  exact ⟨by omega,by simpa using rec⟩

theorem p1Loop3R (k u : Nat) (e : k+u = 1364) (s : MachineState) (h : Ready p1 (1+3*u) 0 s)
    (q : Nat) (p : gPass1 b msg tree (1+3*u) 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready dPrep 0 0 n → gPass2 b msg tree 0 0 (view n) r → Runs b n c' r) :
    Runs b s (245762*k + 245761 + c') q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 1364 := by omega
    subst u
    rw [show 245762*0 + 245761 + c' = 245760+(1+c') by omega]
    apply p1WayR (1+3*1364) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x10 ⟨3149824,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x8 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOutR (r1 := .x10) (r2 := .x8) (X := dPrep) hn (by decide) rfl rfl eq (by decide +kernel)
      (fun m hm vm => tail m r hm (by rw [vm]; exact p1Done3 pn))
  | succ k ih =>
    rw [show 245762*(k+1) + 245761 + c' = 245760+(1+(1+(245762*k + 245761 + c'))) by omega]
    apply p1WayR (1+3*u) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x10 ⟨3149824,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x8 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGoR (r1 := .x10) (r2 := .x8) (L := p1) (off := 1802236) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift3_ok (1+3*u))
      (fun m hm vm => ih (u+1) (by omega) m (by simpa [show 1+3*(u+1) = 1+3*u+3 by omega] using hm) r
        (by rw [vm]; exact p1Next3 u pn))

theorem p1AllR (s : MachineState) (h : Ready p1First 0 0 s)
    (q : Nat) (p : gPass1 b msg tree 0 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready dPrep 0 0 n → gPass2 b msg tree 0 0 (view n) r → Runs b n c' r) :
    Runs b s (335547051 + c') q := by
  rw [show 335547051 + c' = 81920+(1+(1+(245762*1364 + 245761 + c'))) by omega]
  apply p1FirstWayR s h q p
  intro n r hn pn
  have x := hn.2 .x10 ⟨1052672,1048576,0⟩ rfl
  have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
  simp only [F.val,F.raw,modulus] at x
  have ne : n.getReg .x10 ≠ n.getReg .x8 := by
    intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
  exact latchGoR (r1 := .x10) (r2 := .x8) (L := p1) (off := 1802236) hn (by decide) rfl rfl rfl ne
    (by decide +kernel) (lift_ok 0)
    (fun m hm vm => p1Loop3R 1364 0 rfl m (by simpa using hm) r (by rw [vm]; exact p1FirstNext pn) c' tail)

theorem drawLoopR (k u : Nat) (e : k+u = 511) (s : MachineState) (h : Ready draws (8*u) 0 s)
    (q : Nat) (p : gPass2 b msg tree (8*u) 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready pPrep 0 0 n → pass3D b msg tree 16777216 0 0 0 (view n) r → Runs b n c' r) :
    Runs b s (98306*k + 98305 + c') q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 511 := by omega
    subst u
    rw [show 98306*0 + 98305 + c' = 98304+(1+c') by omega]
    apply drawWayR (8*511) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x10 ⟨8392928,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOutR (r1 := .x10) (r2 := .x20) (X := pPrep) hn (by decide) rfl rfl eq (by decide +kernel)
      (fun m hm vm => tail m r hm (by rw [vm]; exact drawDone pn))
  | succ k ih =>
    rw [show 98306*(k+1) + 98305 + c' = 98304+(1+(1+(98306*k + 98305 + c'))) by omega]
    apply drawWayR (8*u) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x10 ⟨8392928,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGoR (r1 := .x10) (r2 := .x20) (L := draws) (off := 1966076) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift8_ok (8*u))
      (fun m hm vm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm) r
        (by rw [vm]; exact drawNext u pn))

theorem permLoopR (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready perms (2*u) 0 s)
    (q : Nat) (p : pass3D b msg tree 16777216 0 (2*u) 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready jumpG 0 0 n → pass4D b msg tree 16777216 0 0 (view n) r → Runs b n c' r) :
    Runs b s (311300*k + 311299 + c') q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    rw [show 311300*0 + 311299 + c' = 311298+(1+c') by omega]
    apply permBodyR (2*2047) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x9 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x9 = n.getReg .x18 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOutR (r1 := .x9) (r2 := .x18) (X := jumpG) hn (by decide) rfl rfl eq (by decide +kernel)
      (fun m hm vm => tail m r hm (by rw [vm]; exact permDone pn))
  | succ k ih =>
    rw [show 311300*(k+1) + 311299 + c' = 311298+(1+(1+(311300*k + 311299 + c'))) by omega]
    apply permBodyR (2*u) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x9 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x9 ≠ n.getReg .x18 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGoR (r1 := .x9) (r2 := .x18) (L := perms) (off := 1802228) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (2*u+1))
      (fun m hm vm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm) r
        (by rw [vm]; exact permNext u pn))

theorem groupLoopR (low : Bottom b msg tree) (k u : Nat) (e : k+u = 1023) (s : MachineState) (h : Ready groupsA (4*u) 0 s)
    (q : Nat) (p : pass4D b msg tree 16777216 (4*u) 0 (view s) q) (c' : Nat)
    (tail : ∀ n r, Ready header7 0 0 n → start b msg tree 4096 (view n) r → Runs b n c' r) :
    Runs b s (163074*k + 163073 + c') q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 1023 := by omega
    subst u
    rw [show 163074*0 + 163073 + c' = 163072+(1+c') by omega]
    apply groupBodyR low (4*1023) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x12 ⟨4851518448,2949120,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 16928164848) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x12 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOutR (r1 := .x12) (r2 := .x20) (X := header7) hn (by decide) rfl rfl eq (by decide +kernel)
      (fun m hm vm => tail m r hm (by rw [vm]; exact groupDone pn))
  | succ k ih =>
    rw [show 163074*(k+1) + 163073 + c' = 163072+(1+(1+(163074*k + 163073 + c'))) by omega]
    apply groupBodyR low (4*u) (by omega) s h q p
    intro n r hn pn
    have x := hn.2 .x12 ⟨4851518448,2949120,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 16928164848) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x12 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y
      have lt : 4851518448 + 2949120 * (4 * u + 3) + 0 * 0 < 18446744073709551616 := by
        clear x y z; omega
      rw [Nat.mod_eq_of_lt lt] at x; omega
    exact latchGoR (r1 := .x12) (r2 := .x20) (L := groupsA) (off := 1896444) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (4*u+3))
      (fun m hm vm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm) r
        (by rw [vm]; exact groupNext u pn))

theorem machine (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (m : Message)
    (initial : start b msg tree 0 (view (Artifact.submission.initialState .commit m)) 0) :
    Runs b (Artifact.submission.initialState .commit m) 1195639791 0 := by
  rw [show (1195639791:Nat) = 10+(1+((335547051)+(4+((50332671)+(5+((637542399)+(28+((166987775)+5229847)))))))) by rfl]
  apply check_initPath b 0 le_rfl _ _ (skip b 0 0 (start b msg tree 0))
    (Artifact.submission.initialState .commit m) (boot m) 0 initial
  intro n0 r0 h0 p0
  apply jumpR (z := p1First) (off := 196612) h0 (by decide) rfl rfl startLink (fix00_ok 0 0)
  intro n0' h0' v0'
  apply p1AllR n0' h0' r0
    (by rw [v0']; obtain ⟨q,rec⟩ := p0; exact ⟨by omega,by simpa using rec,fun n hn => by omega⟩)
  intro n1 r1 h1 p1
  apply check_drawPrep b 0 (by decide) _ _ (skip b 0 0 _) n1 h1 r1 p1
  intro n2 r2 h2 p2
  rw [show (50332671:Nat) = 98306*511 + 98305 by rfl]
  apply drawLoopR 511 0 rfl n2 h2 r2 p2
  intro n3 r3 h3 p3
  apply check_permPrep b 0 (by decide) _ _ (skip b 0 0 _) n3 h3 r3 p3
  intro n4 r4 h4 p4
  rw [show (637542399:Nat) = 311300*2047 + 311299 by rfl]
  apply permLoopR 2047 0 rfl n4 h4 r4 p4
  intro n5 r5 h5 p5
  apply check_tail b 0 (by decide) _ _ (skip b 0 0 _) n5 ⟨h5.1, link_ok (by decide +kernel) (idF 0 0) (idF 0 0) h5.2⟩ r5 p5
  intro n7 r7 h7 p7
  rw [show (166987775:Nat) = 163074*1023 + 163073 by rfl]
  apply groupLoopR low 1023 0 rfl n7 ⟨h7.1, link_ok (by decide +kernel) (idF 0 0) (fix00_ok 0 0) h7.2⟩ r7 p7
  intro n9 r9 h9 p9
  exact runUpper low high post h9 p9

end C20A
