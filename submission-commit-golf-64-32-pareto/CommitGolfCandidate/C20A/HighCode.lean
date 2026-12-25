import CommitGolfCandidate.C20A.Blocks
import CommitGolfCandidate.C20A.Seg

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem once {x : Nat} {a z : Site} {c : Nat} {ops : List Act} (k : Nat)
    (len : z.pc = a.pc+k) (bound : z.pc ≤ 259465)
    (ok : cert x 0 a.pc k a.env z.env c ops = true) : Repeats x 0 a z c ops := by
  intro b t ht P tr
  have w := straight (b := b) ht k len bound ok (tr 0 le_rfl)
  simpa using w

theorem check_entry7 : Connects 0 header7 height7 7 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 7 rfl (by decide) (by decide +kernel) tr

theorem check_loop7Inner : Repeats 127 1023 loop7Body loop7Latch 13 ((softOps 131072).map (subActT 1024)) :=
  unrolled (c := 13) 1023 6 loop7Step rfl (by decide) loop7Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_loop7 : OuterRepeats 127 1023 height7 header8 13 ((softOps 131072).map (subActT 1024)) :=
  outerWayJ (a₀ := height7) (a := loop7Body) (latch := loop7Latch) (z := header8) 127 1023 .x10 .x18 2072572 rfl (by decide +kernel) check_loop7Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨8598388736,65536,0⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry8 : Connects 0 header8 height8 5 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 5 rfl (by decide) (by decide +kernel) tr

theorem check_loop8Inner : Repeats 31 2047 loop8Body loop8Latch 13 ((softOps 65536).map (subActT 2048)) :=
  unrolled (c := 13) 2047 6 loop8Step rfl (by decide) loop8Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_loop8 : OuterRepeats 31 2047 height8 header9 13 ((softOps 65536).map (subActT 2048)) :=
  outerWayJ (a₀ := height8) (a := loop8Body) (latch := loop8Latch) (z := header9) 31 2047 .x10 .x18 2047996 rfl (by decide +kernel) check_loop8Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨8594259968,131072,0⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry9 : Connects 0 header9 height9 16 (headerOps 9) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 9)) ht 16 rfl (by decide) (by decide +kernel) tr

private def h9Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 32768 9 3 235).map (subAct 128 (lo + k))).map (subActT 8)

private theorem cl9c0 : Seg 31 7 211157 352 loop9Body.env loop9Mid1 1024 (h9Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl9c1 : Seg 31 7 211509 352 loop9Mid1 loop9Mid2 1024 (h9Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl9c2 : Seg 31 7 211861 352 loop9Mid2 loop9Mid3 1024 (h9Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl9c3 : Seg 31 7 212213 355 loop9Mid3 loop9Step 1027 (h9Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl9eq : (h9Ops 0 32 ++ h9Ops 32 32) ++ (h9Ops 64 32 ++ h9Ops 96 32) =
    (batchOps 128 (hardOps 32768 9 3 235) 128).map (subActT 8) := by decide +kernel

theorem check_loop9Inner : Repeats 31 7 loop9Body loop9Latch 4099
    ((batchOps 128 (hardOps 32768 9 3 235) 128).map (subActT 8)) :=
  unrolledS (c := 4099) 7 1411 loop9Step
    rfl (by decide) loop9Period (cl9eq ▸ ((cl9c0.join cl9c1).join (cl9c2.join cl9c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop9 : OuterRepeats 31 7 height9 header10 4099
    ((batchOps 128 (hardOps 32768 9 3 235) 128).map (subActT 8)) :=
  outerWayJ (a₀ := height9) (a := loop9Body) (latch := loop9Latch) (z := header10) 31 7 .x9 .x18 2051996 rfl (by decide +kernel) check_loop9Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8592099328,65536,0⟩ rfl
      have hz := h .x18 (con 8594130944) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry10 : Connects 0 header10 height10 13 (headerOps 10) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 10)) ht 13 rfl (by decide) (by decide +kernel) tr

private def h10Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 16384 10 6 233).map (subAct 128 (lo + k))).map (subActT 4)

private theorem cl10c0 : Seg 31 3 222460 448 loop10Body.env loop10Mid1 1792 (h10Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl10c1 : Seg 31 3 222908 448 loop10Mid1 loop10Mid2 1792 (h10Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl10c2 : Seg 31 3 223356 448 loop10Mid2 loop10Mid3 1792 (h10Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl10c3 : Seg 31 3 223804 451 loop10Mid3 loop10Step 1795 (h10Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl10eq : (h10Ops 0 32 ++ h10Ops 32 32) ++ (h10Ops 64 32 ++ h10Ops 96 32) =
    (batchOps 128 (hardOps 16384 10 6 233) 128).map (subActT 4) := by decide +kernel

theorem check_loop10Inner : Repeats 31 3 loop10Body loop10Latch 7171
    ((batchOps 128 (hardOps 16384 10 6 233) 128).map (subActT 4)) :=
  unrolledS (c := 7171) 3 1795 loop10Step
    rfl (by decide) loop10Period (cl10eq ▸ ((cl10c0.join cl10c1).join (cl10c2.join cl10c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop10 : OuterRepeats 31 3 height10 header11 7171
    ((batchOps 128 (hardOps 16384 10 6 233) 128).map (subActT 4)) :=
  outerWayJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (z := header11) 31 3 .x9 .x18 2068428 rfl (by decide +kernel) check_loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8591017984,32768,0⟩ rfl
      have hz := h .x18 (con 8592033792) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry11 : Connects 0 header11 height11 13 (headerOps 11) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 11)) ht 13 rfl (by decide) (by decide +kernel) tr

private def h11Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 8192 11 12 231).map (subAct 128 (lo + k))).map (subActT 4)

private theorem cl11c0 : Seg 15 3 229655 640 loop11Body.env loop11Mid1 3328 (h11Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl11c1 : Seg 15 3 230295 640 loop11Mid1 loop11Mid2 3328 (h11Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl11c2 : Seg 15 3 230935 640 loop11Mid2 loop11Mid3 3328 (h11Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl11c3 : Seg 15 3 231575 643 loop11Mid3 loop11Step 3331 (h11Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl11eq : (h11Ops 0 32 ++ h11Ops 32 32) ++ (h11Ops 64 32 ++ h11Ops 96 32) =
    (batchOps 128 (hardOps 8192 11 12 231) 128).map (subActT 4) := by decide +kernel

theorem check_loop11Inner : Repeats 15 3 loop11Body loop11Latch 13315
    ((batchOps 128 (hardOps 8192 11 12 231) 128).map (subActT 4)) :=
  unrolledS (c := 13315) 3 2563 loop11Step
    rfl (by decide) loop11Period (cl11eq ▸ ((cl11c0.join cl11c1).join (cl11c2.join cl11c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop11 : OuterRepeats 15 3 height11 header12 13315
    ((batchOps 128 (hardOps 8192 11 12 231) 128).map (subActT 4)) :=
  outerWayJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (z := header12) 15 3 .x9 .x18 2056140 rfl (by decide +kernel) check_loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590493696,32768,0⟩ rfl
      have hz := h .x18 (con 8590985216) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry12 : Connects 0 header12 height12 11 (headerOps 12) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 12)) ht 11 rfl (by decide) (by decide +kernel) tr

private def h12Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 4096 12 12 231).map (subAct 128 (lo + k))).map (subActT 2)

private theorem cl12c0 : Seg 15 1 239920 640 loop12Body.env loop12Mid1 3328 (h12Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl12c1 : Seg 15 1 240560 640 loop12Mid1 loop12Mid2 3328 (h12Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl12c2 : Seg 15 1 241200 640 loop12Mid2 loop12Mid3 3328 (h12Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl12c3 : Seg 15 1 241840 643 loop12Mid3 loop12Step 3331 (h12Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl12eq : (h12Ops 0 32 ++ h12Ops 32 32) ++ (h12Ops 64 32 ++ h12Ops 96 32) =
    (batchOps 128 (hardOps 4096 12 12 231) 128).map (subActT 2) := by decide +kernel

theorem check_loop12Inner : Repeats 15 1 loop12Body loop12Latch 13315
    ((batchOps 128 (hardOps 4096 12 12 231) 128).map (subActT 2)) :=
  unrolledS (c := 13315) 1 2563 loop12Step
    rfl (by decide) loop12Period (cl12eq ▸ ((cl12c0.join cl12c1).join (cl12c2.join cl12c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop12 : OuterRepeats 15 1 height12 header13 13315
    ((batchOps 128 (hardOps 4096 12 12 231) 128).map (subActT 2)) :=
  outerWayJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (z := header13) 15 1 .x9 .x18 2076644 rfl (by decide +kernel) check_loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590215168,16384,0⟩ rfl
      have hz := h .x18 (con 8590460928) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry13 : Connects 0 header13 height13 11 (headerOps 13) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 13)) ht 11 rfl (by decide) (by decide +kernel) tr

private def h13Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 2048 13 12 231).map (subAct 128 (lo + k))).map (subActT 2)

private theorem cl13c0 : Seg 7 1 245059 640 loop13Body.env loop13Mid1 3328 (h13Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl13c1 : Seg 7 1 245699 640 loop13Mid1 loop13Mid2 3328 (h13Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl13c2 : Seg 7 1 246339 640 loop13Mid2 loop13Mid3 3328 (h13Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl13c3 : Seg 7 1 246979 643 loop13Mid3 loop13Step 3331 (h13Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl13eq : (h13Ops 0 32 ++ h13Ops 32 32) ++ (h13Ops 64 32 ++ h13Ops 96 32) =
    (batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 2) := by decide +kernel

theorem check_loop13Inner : Repeats 7 1 loop13Body loop13Latch 13315
    ((batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 2)) :=
  unrolledS (c := 13315) 1 2563 loop13Step
    rfl (by decide) loop13Period (cl13eq ▸ ((cl13c0.join cl13c1).join (cl13c2.join cl13c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop13 : OuterRepeats 7 1 height13 header14 13315
    ((batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 2)) :=
  outerWayJ (a₀ := height13) (a := loop13Body) (latch := loop13Latch) (z := header14) 7 1 .x9 .x18 2076644 rfl (by decide +kernel) check_loop13Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590084096,16384,0⟩ rfl
      have hz := h .x18 (con 8590198784) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry14 : Connects 0 header14 height14 11 (headerOps 14) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 14)) ht 11 rfl (by decide) (by decide +kernel) tr

private def h14Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 1024 14 12 231).map (subAct 128 (lo + k))).map (subActT 1)

private theorem cl14c0 : Seg 7 0 250198 640 loop14Body.env loop14Mid1 3328 (h14Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl14c1 : Seg 7 0 250838 640 loop14Mid1 loop14Mid2 3328 (h14Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl14c2 : Seg 7 0 251478 640 loop14Mid2 loop14Mid3 3328 (h14Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl14c3 : Seg 7 0 252118 643 loop14Mid3 loop14Step 3331 (h14Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl14eq : (h14Ops 0 32 ++ h14Ops 32 32) ++ (h14Ops 64 32 ++ h14Ops 96 32) =
    (batchOps 128 (hardOps 1024 14 12 231) 128).map (subActT 1) := by decide +kernel

theorem check_loop14Inner : Repeats 7 0 loop14Body loop14Latch 13315
    ((batchOps 128 (hardOps 1024 14 12 231) 128).map (subActT 1)) :=
  unrolledS (c := 13315) 0 2563 loop14Step
    rfl (by decide) loop14Period (cl14eq ▸ ((cl14c0.join cl14c1).join (cl14c2.join cl14c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop14 : OuterRepeats 7 0 height14 header15 13315
    ((batchOps 128 (hardOps 1024 14 12 231) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height14) (a := loop14Body) (latch := loop14Latch) (z := header15) 7 0 .x9 .x18 2086896 rfl (by decide +kernel) check_loop14Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590010368,8192,0⟩ rfl
      have hz := h .x18 (con 8590067712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry15 : Connects 0 header15 height15 11 (headerOps 15) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 15)) ht 11 rfl (by decide) (by decide +kernel) tr

private def h15Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 512 15 12 231).map (subAct 128 (lo + k))).map (subActT 1)

private theorem cl15c0 : Seg 3 0 252774 640 loop15Body.env loop15Mid1 3328 (h15Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl15c1 : Seg 3 0 253414 640 loop15Mid1 loop15Mid2 3328 (h15Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl15c2 : Seg 3 0 254054 640 loop15Mid2 loop15Mid3 3328 (h15Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl15c3 : Seg 3 0 254694 643 loop15Mid3 loop15Step 3331 (h15Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl15eq : (h15Ops 0 32 ++ h15Ops 32 32) ++ (h15Ops 64 32 ++ h15Ops 96 32) =
    (batchOps 128 (hardOps 512 15 12 231) 128).map (subActT 1) := by decide +kernel

theorem check_loop15Inner : Repeats 3 0 loop15Body loop15Latch 13315
    ((batchOps 128 (hardOps 512 15 12 231) 128).map (subActT 1)) :=
  unrolledS (c := 13315) 0 2563 loop15Step
    rfl (by decide) loop15Period (cl15eq ▸ ((cl15c0.join cl15c1).join (cl15c2.join cl15c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop15 : OuterRepeats 3 0 height15 header16 13315
    ((batchOps 128 (hardOps 512 15 12 231) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (z := header16) 3 0 .x9 .x18 2086896 rfl (by decide +kernel) check_loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8589977600,8192,0⟩ rfl
      have hz := h .x18 (con 8590002176) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


theorem check_entry16 : Connects 0 header16 height16 11 (headerOps 16) := by
  intro b t ht P Q tr
  exact straight (ops := (headerOps 16)) ht 11 rfl (by decide) (by decide +kernel) tr

private def h16Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 256 16 12 231).map (subAct 128 (lo + k))).map (subActT 1)

private theorem cl16c0 : Seg 1 0 255350 640 loop16Body.env loop16Mid1 3328 (h16Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl16c1 : Seg 1 0 255990 640 loop16Mid1 loop16Mid2 3328 (h16Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl16c2 : Seg 1 0 256630 640 loop16Mid2 loop16Mid3 3328 (h16Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl16c3 : Seg 1 0 257270 643 loop16Mid3 loop16Step 3331 (h16Ops 96 32) := Seg.of (by decide +kernel)

private theorem cl16eq : (h16Ops 0 32 ++ h16Ops 32 32) ++ (h16Ops 64 32 ++ h16Ops 96 32) =
    (batchOps 128 (hardOps 256 16 12 231) 128).map (subActT 1) := by decide +kernel

theorem check_loop16Inner : Repeats 1 0 loop16Body loop16Latch 13315
    ((batchOps 128 (hardOps 256 16 12 231) 128).map (subActT 1)) :=
  unrolledS (c := 13315) 0 2563 loop16Step
    rfl (by decide) loop16Period (cl16eq ▸ ((cl16c0.join cl16c1).join (cl16c2.join cl16c3)))
    (by decide +kernel) (by decide +kernel)

theorem check_loop16 : OuterRepeats 1 0 height16 header17 13315
    ((batchOps 128 (hardOps 256 16 12 231) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (z := header17) 1 0 .x9 .x18 2086896 rfl (by decide +kernel) check_loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8589961216,8192,0⟩ rfl
      have hz := h .x18 (con 8589969408) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry17 : Connects 0 header17 height17 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop17 : Repeats 0 0 height17 header18 1662 (batchOps 128 (softOps 128) 128) :=
  once 766 rfl (by decide) (by decide +kernel)

theorem check_entry18 : Connects 0 header18 height18 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop18 : Repeats 0 0 height18 header19 830 (batchOps 64 (softOps 64) 64) :=
  once 382 rfl (by decide) (by decide +kernel)

theorem check_entry19 : Connects 0 header19 height19 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop19 : Repeats 0 0 height19 header20 414 (batchOps 32 (softOps 32) 32) :=
  once 190 rfl (by decide) (by decide +kernel)

theorem check_entry20 : Connects 0 header20 height20 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop20 : Repeats 0 0 height20 header21 206 (batchOps 16 (softOps 16) 16) :=
  once 94 rfl (by decide) (by decide +kernel)

theorem check_entry21 : Connects 0 header21 height21 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop21 : Repeats 0 0 height21 header22 102 (batchOps 8 (softOps 8) 8) :=
  once 46 rfl (by decide) (by decide +kernel)

theorem check_entry22 : Connects 0 header22 height22 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop22 : Repeats 0 0 height22 header23 50 (batchOps 4 (softOps 4) 4) :=
  once 22 rfl (by decide) (by decide +kernel)

theorem check_entry23 : Connects 0 header23 height23 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop23 : Repeats 0 0 height23 header24 24 (batchOps 2 (softOps 2) 2) :=
  once 10 rfl (by decide) (by decide +kernel)

theorem check_entry24 : Connects 0 header24 height24 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop24 : Repeats 0 0 height24 exitBlock 11 (batchOps 1 (softOps 1) 1) :=
  once 4 rfl (by decide) (by decide +kernel)

theorem check_rootPath : Connects 0 exitBlock haltSite 10 rootOps := by
  intro b t ht P Q tr
  exact straight (ops := rootOps) ht 10 rfl (by decide) (by decide +kernel) tr
end C20A
