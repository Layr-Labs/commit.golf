import CommitGolfCandidate.C19B.Upper
import CommitGolfCandidate.C19B.Global

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 6204683 587007 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem drawBody (t : Nat) (ht : t ≤ 4092) (s : MachineState) (h : Ready draws t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready drawEnd t 0 n → Good n c' q') :
    Good s (65536+c') (0+q') := drawPath t ht s h c' q' tail

theorem p1Loop (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready p1 (2*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready dPrep 0 0 n → Good n c' q') :
    Good s (163842*k + 163841 + c') (16384*k + 16384 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    rw [show 163842*0 + 163841 + c' = 163840+(1+c') by omega, show 16384*0 + 16384 + q' = 16384+q' by omega]
    apply p1Body (2*2047) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨2101248,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x8 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x10) (r2 := .x8) (X := dPrep) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 163842*(k+1) + 163841 + c' = 163840+(1+(1+(163842*k + 163841 + c'))) by omega,
        show 16384*(k+1) + 16384 + q' = 16384+(16384*k + 16384 + q') by omega]
    apply p1Body (2*u) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨2101248,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x8 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x10) (r2 := .x8) (L := p1) (off := 1900540) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift2_ok (2*u))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem drawLoop (k u : Nat) (e : k+u = 1023) (s : MachineState) (h : Ready draws (4*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready pPrep 0 0 n → Good n c' q') :
    Good s (65538*k + 65537 + c') (0*k + 0 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 1023 := by omega
    subst u
    rw [show 65538*0 + 65537 + c' = 65536+(1+c') by omega, show 0*0 + 0 + q' = 0+q' by omega]
    apply drawBody (4*1023) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨4198624,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x10) (r2 := .x20) (X := pPrep) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 65538*(k+1) + 65537 + c' = 65536+(1+(1+(65538*k + 65537 + c'))) by omega,
        show 0*(k+1) + 0 + q' = 0+(0*k + 0 + q') by omega]
    apply drawBody (4*u) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨4198624,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x10) (r2 := .x20) (L := draws) (off := 1966076) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift4_ok (4*u))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem permLoop (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready perms (2*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready jumpG 0 0 n → Good n c' q') :
    Good s (311300*k + 311299 + c') (8192*k + 8192 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    rw [show 311300*0 + 311299 + c' = 311298+(1+c') by omega, show 8192*0 + 8192 + q' = 8192+q' by omega]
    apply permBody (2*2047) (by omega) s h
    intro n hn
    have x := hn.2 .x16 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x16 = n.getReg .x18 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x16) (r2 := .x18) (X := jumpG) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 311300*(k+1) + 311299 + c' = 311298+(1+(1+(311300*k + 311299 + c'))) by omega,
        show 8192*(k+1) + 8192 + q' = 8192+(8192*k + 8192 + q') by omega]
    apply permBody (2*u) (by omega) s h
    intro n hn
    have x := hn.2 .x16 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x16 ≠ n.getReg .x18 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x16) (r2 := .x18) (L := perms) (off := 1802228) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (2*u+1))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem groupLoop (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready groupsA (2*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready header7 0 0 n → Good n c' q') :
    Good s (81668*k + 81667 + c') (8064*k + 8064 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    rw [show 81668*0 + 81667 + c' = 81666+(1+c') by omega, show 8064*0 + 8064 + q' = 8064+q' by omega]
    apply groupBody (2*2047) (by omega) s h
    intro n hn
    have x := hn.2 .x22 ⟨8598326272,2048,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 8606712832) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x22 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x22) (r2 := .x20) (X := header7) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 81668*(k+1) + 81667 + c' = 81666+(1+(1+(81668*k + 81667 + c'))) by omega,
        show 8064*(k+1) + 8064 + q' = 8064+(8064*k + 8064 + q') by omega]
    apply groupBody (2*u) (by omega) s h
    intro n hn
    have x := hn.2 .x22 ⟨8598326272,2048,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 8606712832) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x22 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x22) (r2 := .x20) (L := groupsA) (off := 1996276) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (2*u+1))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem p1All (s : MachineState) (h : Ready p1 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready dPrep 0 0 n → Good n c' q') : Good s (335548415+c') (33554432+q') := by
  simpa using p1Loop 2047 0 rfl s h c' q' tail

theorem drawAll (s : MachineState) (h : Ready draws 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready pPrep 0 0 n → Good n c' q') : Good s (67110911+c') (0+q') := by
  simpa using drawLoop 1023 0 rfl s h c' q' tail

theorem permAll (s : MachineState) (h : Ready perms 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready jumpG 0 0 n → Good n c' q') : Good s (637542399+c') (16777216+q') := by
  simpa using permLoop 2047 0 rfl s h c' q' tail

theorem groupAll (s : MachineState) (h : Ready groupsA 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready header7 0 0 n → Good n c' q') : Good s (167256063+c') (16515072+q') := by
  simpa using groupLoop 2047 0 rfl s h c' q' tail

theorem jumpLink : link jumpG.env tailG.env id id = true := by decide +kernel
theorem tailLink : link tailEnd.env groupsA.env id fix00 = true := by decide +kernel

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1213662517 67433727 := by
  rw [show (1213662517:Nat) = 31+(335548415+(4+(67110911+(5+(637542399+(1+(4+(1+(167256063+6204683))))))))) by rfl,
      show (67433727:Nat) = 0+(33554432+(0+(0+(0+(16777216+(0+(16515072+587007))))))) by rfl]
  apply initPath 0 le_rfl _ (boot m)
  intro n0 h0
  apply p1All n0 ⟨h0.1,link_ok startLink (idF 0 0) (fix00_ok 0 0) h0.2⟩
  intro n1 h1
  apply drawPrepPath 0 (by decide) n1 h1
  intro n2 h2
  apply drawAll n2 h2
  intro n3 h3
  apply permPrepPath 0 (by decide) n3 h3
  intro n4 h4
  apply permAll n4 h4
  intro n5 h5
  apply jumpTo (b := tailG) (off := 392528) h5 (by decide) rfl rfl jumpLink (idF 0 0)
  intro n6 h6
  apply tailPath 0 (by decide) n6 h6
  intro n7 h7
  apply jumpTo (b := groupsA) (off := 1704612) h7 (by decide) rfl rfl tailLink (fix00_ok 0 0)
  intro n8 h8
  apply groupAll n8 h8
  intro n9 h9
  exact upper h9

end C19B.Prover
