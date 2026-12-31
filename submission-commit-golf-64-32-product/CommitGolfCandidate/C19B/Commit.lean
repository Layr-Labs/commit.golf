import CommitGolfCandidate.C19B.Upper
import CommitGolfCandidate.C19B.Global

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 5229783 473087 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem drawBody (t : Nat) (ht : t ≤ 4088) (s : MachineState) (h : Ready draws t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready drawEnd t 0 n → Good n c' q') :
    Good s (98304+c') (0+q') := drawPath t ht s h c' q' tail

theorem p1Loop3 (k u : Nat) (e : k+u = 1364) (s : MachineState) (h : Ready p1 (1+3*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready dPrep 0 0 n → Good n c' q') :
    Good s (245762*k + 245761 + c') (24576*k + 24576 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 1364 := by omega
    subst u
    rw [show 245762*0 + 245761 + c' = 245760+(1+c') by omega, show 24576*0 + 24576 + q' = 24576+q' by omega]
    apply p1Body (1+3*1364) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨3149824,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x8 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x10) (r2 := .x8) (X := dPrep) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 245762*(k+1) + 245761 + c' = 245760+(1+(1+(245762*k + 245761 + c'))) by omega,
        show 24576*(k+1) + 24576 + q' = 24576+(24576*k + 24576 + q') by omega]
    apply p1Body (1+3*u) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨3149824,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x8 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x10) (r2 := .x8) (L := p1) (off := 1802236) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift3_ok (1+3*u))
      (fun m hm => ih (u+1) (by omega) m (by simpa [show 1+3*(u+1) = 1+3*u+3 by omega] using hm))

theorem p1All (s : MachineState) (h : Ready p1First 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready dPrep 0 0 n → Good n c' q') : Good s (335547051+c') (33554432+q') := by
  rw [show 335547051+c' = 81920+(1+(1+(245762*1364 + 245761 + c'))) by omega,
      show 33554432+q' = 8192+(24576*1364 + 24576 + q') by omega]
  apply p1FirstBody s h
  intro n hn
  have x := hn.2 .x10 ⟨1052672,1048576,0⟩ rfl
  have y := hn.2.fixed (r := .x8) (v := 4294971392) rfl (by decide)
  simp only [F.val,F.raw,modulus] at x
  have ne : n.getReg .x10 ≠ n.getReg .x8 := by
    intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
  exact latchGo (r1 := .x10) (r2 := .x8) (L := p1) (off := 1802236) hn (by decide) rfl rfl rfl ne
    (by decide +kernel) (lift_ok 0)
    (fun m hm => p1Loop3 1364 0 rfl m (by simpa using hm) c' q' tail)

theorem drawLoop (k u : Nat) (e : k+u = 511) (s : MachineState) (h : Ready draws (8*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready pPrep 0 0 n → Good n c' q') :
    Good s (98306*k + 98305 + c') (0*k + 0 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 511 := by omega
    subst u
    rw [show 98306*0 + 98305 + c' = 98304+(1+c') by omega, show 0*0 + 0 + q' = 0+q' by omega]
    apply drawBody (8*511) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨8392928,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x10 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x10) (r2 := .x20) (X := pPrep) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 98306*(k+1) + 98305 + c' = 98304+(1+(1+(98306*k + 98305 + c'))) by omega,
        show 0*(k+1) + 0 + q' = 0+(0*k + 0 + q') by omega]
    apply drawBody (8*u) (by omega) s h
    intro n hn
    have x := hn.2 .x10 ⟨8392928,1048576,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 4294971616) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x10 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x10) (r2 := .x20) (L := draws) (off := 1966076) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift8_ok (8*u))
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
    have x := hn.2 .x9 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x9 = n.getReg .x18 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x9) (r2 := .x18) (X := jumpG) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 311300*(k+1) + 311299 + c' = 311298+(1+(1+(311300*k + 311299 + c'))) by omega,
        show 8192*(k+1) + 8192 + q' = 8192+(8192*k + 8192 + q') by omega]
    apply permBody (2*u) (by omega) s h
    intro n hn
    have x := hn.2 .x9 ⟨1,1,0⟩ rfl
    have y := hn.2.fixed (r := .x18) (v := 4096) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x9 ≠ n.getReg .x18 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y; omega
    exact latchGo (r1 := .x9) (r2 := .x18) (L := perms) (off := 1802228) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (2*u+1))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem groupLoop (k u : Nat) (e : k+u = 1023) (s : MachineState) (h : Ready groupsA (4*u) 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready header7 0 0 n → Good n c' q') :
    Good s (163074*k + 163073 + c') (16128*k + 16128 + q') := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 1023 := by omega
    subst u
    rw [show 163074*0 + 163073 + c' = 163072+(1+c') by omega, show 16128*0 + 16128 + q' = 16128+q' by omega]
    apply groupBody (4*1023) (by omega) s h
    intro n hn
    have x := hn.2 .x12 ⟨4851518448,2949120,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 16928164848) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have eq : n.getReg .x12 = n.getReg .x20 := BitVec.eq_of_toNat_eq (by unfold regs at x y; omega)
    exact latchOut (r1 := .x12) (r2 := .x20) (X := header7) hn (by decide) rfl rfl eq (by decide +kernel) tail
  | succ k ih =>
    rw [show 163074*(k+1) + 163073 + c' = 163072+(1+(1+(163074*k + 163073 + c'))) by omega,
        show 16128*(k+1) + 16128 + q' = 16128+(16128*k + 16128 + q') by omega]
    apply groupBody (4*u) (by omega) s h
    intro n hn
    have x := hn.2 .x12 ⟨4851518448,2949120,0⟩ rfl
    have y := hn.2.fixed (r := .x20) (v := 16928164848) rfl (by decide)
    simp only [F.val,F.raw,modulus] at x
    have ne : n.getReg .x12 ≠ n.getReg .x20 := by
      intro e'; have z := congrArg BitVec.toNat e'; unfold regs at x y
      have lt : 4851518448 + 2949120 * (4 * u + 3) + 0 * 0 < 18446744073709551616 := by
        clear x y z; omega
      rw [Nat.mod_eq_of_lt lt] at x; omega
    exact latchGo (r1 := .x12) (r2 := .x20) (L := groupsA) (off := 1896444) hn (by decide) rfl rfl rfl ne
      (by decide +kernel) (lift_ok (4*u+3))
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm))

theorem drawAll (s : MachineState) (h : Ready draws 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready pPrep 0 0 n → Good n c' q') : Good s (50332671+c') (0+q') := by
  simpa using drawLoop 511 0 rfl s h c' q' tail

theorem permAll (s : MachineState) (h : Ready perms 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready jumpG 0 0 n → Good n c' q') : Good s (637542399+c') (16777216+q') := by
  simpa using permLoop 2047 0 rfl s h c' q' tail

theorem groupAll (s : MachineState) (h : Ready groupsA 0 0 s) (c' q' : Nat)
    (tail : ∀ n, Ready header7 0 0 n → Good n c' q') : Good s (166987775+c') (16515072+q') := by
  simpa using groupLoop 1023 0 rfl s h c' q' tail

theorem jumpLink : link jumpG.env tailG.env id id = true := by decide +kernel
theorem tailLink : link tailEnd.env groupsA.env id fix00 = true := by decide +kernel

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1195639727 67319807 := by
  rw [show (1195639727:Nat) = 10+(1+(335547051+(4+(50332671+(5+(637542399+(28+(166987775+5229783)))))))) by rfl,
      show (67319807:Nat) = 0+(33554432+(0+(0+(0+(16777216+(0+(16515072+473087))))))) by rfl]
  apply initPath 0 le_rfl (Artifact.submission.initialState .commit m) (boot m)
  intro n0 h0
  apply jumpTo (b := p1First) (off := 196612) h0 (by decide) rfl rfl startLink (fix00_ok 0 0)
  intro n0' h0'
  apply p1All n0' h0'
  intro n1 h1
  apply drawPrepPath 0 (by decide) n1 h1
  intro n2 h2
  apply drawAll n2 h2
  intro n3 h3
  apply permPrepPath 0 (by decide) n3 h3
  intro n4 h4
  apply permAll n4 h4
  intro n5 h5
  apply tailPath 0 (by decide) n5 ⟨h5.1, link_ok jumpLink (idF 0 0) (idF 0 0) h5.2⟩
  intro n7 h7
  apply groupAll n7 ⟨h7.1, link_ok tailLink (idF 0 0) (fix00_ok 0 0) h7.2⟩
  intro n9 h9
  exact upper h9

end C19B.Prover
