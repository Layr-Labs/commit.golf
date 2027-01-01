import CommitGolfCandidate.C20A.Blocks
import CommitGolfCandidate.C20A.Seg

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem once {x : Nat} {a z : Site} {c : Nat} {ops : List Act} (k : Nat)
    (len : z.pc = a.pc+k) (bound : z.pc ≤ 262084)
    (ok : cert x 0 a.pc k a.env z.env c ops = true) : Repeats x 0 a z c ops := by
  intro b t ht P tr
  have w := straight (b := b) ht k len bound ok (tr 0 le_rfl)
  simpa using w

/-- Both transient height-seven nodes share storage with the result and next result. -/
def f7 (j : Nat) : F := ⟨4848661456+92160*j,0,184320⟩
def fusionRow : List Act :=
  [.hash (f7 1) (highF 65536 32), .ld7 (highF 65536 48), .mask (con 70368744177663), .sd7 (highF 65536 48),
   .hash (f7 0) (highF 65536 0), .ld7 (highF 65536 16), .mask (con 70368744177663), .sd7 (highF 65536 16),
   .hash (highF 65536 0) (highF 65536 0), .ld7 (highF 65536 16), .mask (con 70368744177663), .sd7 (highF 65536 16)]
def fusionOps := (batchOps 512 fusionRow 512).map (subActT 1)

/-- A LUI changes a tracked payload register, but not the memory or tape cursor
in a Way invariant. Check its immediate, register update, PC and cost directly. -/
private theorem loadOffset {a z : Site} {b : Ctx} {t : Nat} {P : Inv} (r : Reg) (u : BitVec 20)
    (lim : a.pc < 262084) (op : C19B.Prover.read a.pc = .LUI r u) (len : z.pc = a.pc+1)
    (ok : link ((r, some (con (luiWord u).toNat)) :: a.env) z.env id id = true) :
    Way b t a z 1 P P := by
  intro s hs q pre c' tail
  apply ordinary (direct hs.1 lim op (by simp)) (by simp) (n := execInstrBr s (.LUI r u)) rfl
  apply tail _ q
  · constructor
    · rw [len]; exact pc_next hs.1 (by omega)
    · apply link_ok ok (idF t 0) (idF t 0)
      apply hs.2.set
      intro f e; cases e
      exact (val_con (word_lt _) _ _).symm
  · simp only [execInstrBr,view_pc,view_reg]; exact pre

private def before17 : Site := ⟨230485, fusionStart.env.filter fun e => e.1 != .x29 && e.1 != .x30 && e.1 != .x21⟩
private def before18 : Site := ⟨230486, fusionStart.env.filter fun e => e.1 != .x30 && e.1 != .x21⟩
private def before19 : Site := ⟨230487, fusionStart.env.filter fun e => e.1 != .x21⟩

theorem check_fusionEntry : Connects 0 header7 fusionStart 30 [] := by
  intro b t ht P Q tr
  have prefixWay : Way b t header7 before17 27 P Q :=
    straight (ops := []) ht 27 rfl (by decide) (by decide +kernel) tr
  have off17 : Way b t before17 before18 1 Q Q :=
    loadOffset .x29 765 (by decide) (by decide +kernel) rfl (by decide +kernel)
  have off18 : Way b t before18 before19 1 Q Q :=
    loadOffset .x30 810 (by decide) (by decide +kernel) rfl (by decide +kernel)
  have off19 : Way b t before19 fusionStart 1 Q Q :=
    loadOffset .x21 855 (by decide) (by decide +kernel) rfl (by decide +kernel)
  exact ((prefixWay.join off17).join off18).join off19

private def fusionPart (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => fusionRow.map (subAct 512 (lo+k))).map (subActT 1)

private theorem fuseV0 : Seg 127 0 230488 698 fusionBody.env fuseMid1 1559 (fusionPart 0 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV1 : Seg 127 0 231186 698 fuseMid1 fuseMid2 1559 (fusionPart 41 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV2 : Seg 127 0 231884 698 fuseMid2 fuseMid3 1559 (fusionPart 82 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV3 : Seg 127 0 232582 698 fuseMid3 fuseMid4 1559 (fusionPart 123 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV4 : Seg 127 0 233280 698 fuseMid4 fuseMid5 1559 (fusionPart 164 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV5 : Seg 127 0 233978 698 fuseMid5 fuseMid6 1559 (fusionPart 205 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV6 : Seg 127 0 234676 698 fuseMid6 fuseMid7 1559 (fusionPart 246 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV7 : Seg 127 0 235374 698 fuseMid7 fuseMid8 1559 (fusionPart 287 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV8 : Seg 127 0 236072 698 fuseMid8 fuseMid9 1559 (fusionPart 328 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV9 : Seg 127 0 236770 698 fuseMid9 fuseMid10 1559 (fusionPart 369 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV10 : Seg 127 0 237468 698 fuseMid10 fuseMid11 1559 (fusionPart 410 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV11 : Seg 127 0 238166 698 fuseMid11 fuseMid12 1559 (fusionPart 451 41) :=
  Seg.of (by decide +kernel)
private theorem fuseV12 : Seg 127 0 238864 341 fuseMid12 fusionStep 761 (fusionPart 492 20) :=
  Seg.of (by decide +kernel)

private theorem fuseParts :
    ((((fusionPart 0 41 ++ fusionPart 41 41) ++ (fusionPart 82 41 ++ fusionPart 123 41)) ++ ((fusionPart 164 41 ++ fusionPart 205 41) ++ (fusionPart 246 41 ++ fusionPart 287 41))) ++ (((fusionPart 328 41 ++ fusionPart 369 41) ++ (fusionPart 410 41 ++ fusionPart 451 41)) ++ fusionPart 492 20)) =
      fusionOps := by decide +kernel

theorem check_fusionInner : Repeats 127 0 fusionBody fusionLatch 19469 fusionOps :=
  unrolledS (c := 19469) 0 8717 fusionStep rfl (by decide) fusionPeriod
    (fuseParts ▸ ((((fuseV0.join fuseV1).join (fuseV2.join fuseV3)).join ((fuseV4.join fuseV5).join (fuseV6.join fuseV7))).join (((fuseV8.join fuseV9).join (fuseV10.join fuseV11)).join fuseV12))) (by decide +kernel) (by decide +kernel)

theorem check_fusionLoop : OuterRepeats 127 0 fusionStart header9 19469 fusionOps :=
  outerWayJ (a₀ := fusionStart) (a := fusionBody) (latch := fusionLatch) (z := header9) 127 0 .x12 .x18 2062280
    rfl (by decide +kernel) check_fusionInner rfl (by decide) rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) fusionTest


private theorem connJoinL {a m z : Site} {c1 c2 : Nat} {ops : List Act}
    (h1 : Connects 0 a m c1 []) (h2 : Connects 0 m z c2 ops) : Connects 0 a z (c1 + c2) ops := by
  intro b t ht P Q tr
  exact (h1 b t ht P P (skip b t 0 P)).join (h2 b t ht P Q tr)

private theorem connJoinR {a m z : Site} {c1 c2 : Nat} {ops : List Act}
    (h1 : Connects 0 a m c1 ops) (h2 : Connects 0 m z c2 []) : Connects 0 a z (c1 + c2) ops := by
  intro b t ht P Q tr
  exact (h1 b t ht P Q tr).join (h2 b t ht Q Q (skip b t 0 Q))

private theorem jalConn0 {a z : Site} (off : BitVec 21) (lt : a.pc < 262084)
    (jl : read a.pc = .JAL .x0 off) (tg : tgt a.pc (signExtend21 off).toNat = some z.pc)
    (ok : link a.env z.env id id = true) : Connects 0 a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  apply ordinary (direct hs.1 lt jl (by simp)) (by simp) (n := execInstrBr s (.JAL .x0 off)) rfl
  have hv : view (execInstrBr s (.JAL .x0 off)) = view s :=
    (view_pc (s.setReg .x0 (s.pc+4)) (s.pc + signExtend21 off)).trans (view_reg s .x0 (s.pc+4))
  exact tail (execInstrBr s (.JAL .x0 off)) q ⟨pc_branch hs.1 (signExtend21 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun r => by cases r <;> rfl)⟩
    (hv ▸ tr (see s q) pre)

private theorem bnePassConn0 {a z : Site} (r1 r2 : Reg) (off : BitVec 13) (v : Nat)
    (lt : a.pc < 262084) (len : z.pc = a.pc + 1) (br : read a.pc = .BNE r1 r2 off)
    (e1 : get a.env r1 = some (con v)) (e2 : get a.env r2 = some (con v)) (vb : v < modulus)
    (ok : link a.env z.env id id = true) : Connects 0 a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  have eqr : s.getReg r1 = s.getReg r2 :=
    BitVec.eq_of_toNat_eq ((hs.2.fixed e1 vb).trans (hs.2.fixed e2 vb).symm)
  apply ordinary (direct hs.1 lt br (by simp)) (by simp) (n := s.setPC (s.pc + 4))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, eqr])
  exact tail (s.setPC (s.pc + 4)) q ⟨len ▸ pc_next hs.1 (by omega),
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩
    (view_pc s (s.pc + 4) ▸ tr (see s q) pre)

private theorem bneTakeConn0 {a z : Site} (r1 r2 : Reg) (off : BitVec 13) (v1 v2 : Nat)
    (lt : a.pc < 262084) (br : read a.pc = .BNE r1 r2 off)
    (tg : tgt a.pc (signExtend13 off).toNat = some z.pc)
    (e1 : get a.env r1 = some (con v1)) (e2 : get a.env r2 = some (con v2))
    (vb1 : v1 < modulus) (vb2 : v2 < modulus) (hne : v1 ≠ v2)
    (ok : link a.env z.env id id = true) : Connects 0 a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  have h1 := hs.2.fixed e1 vb1
  have h2 := hs.2.fixed e2 vb2
  have ner : s.getReg r1 ≠ s.getReg r2 := fun e =>
    hne ((h1.symm.trans (congrArg BitVec.toNat e)).trans h2)
  apply ordinary (direct hs.1 lt br (by simp)) (by simp) (n := s.setPC (s.pc + signExtend13 off))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ner])
  exact tail (s.setPC (s.pc + signExtend13 off)) q ⟨pc_branch hs.1 (signExtend13 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩
    (view_pc s (s.pc + signExtend13 off) ▸ tr (see s q) pre)

private theorem beqPassConn0 {a z : Site} (r1 r2 : Reg) (off : BitVec 13) (v1 v2 : Nat)
    (lt : a.pc < 262084) (len : z.pc = a.pc + 1) (br : read a.pc = .BEQ r1 r2 off)
    (e1 : get a.env r1 = some (con v1)) (e2 : get a.env r2 = some (con v2))
    (vb1 : v1 < modulus) (vb2 : v2 < modulus) (hne : v1 ≠ v2)
    (ok : link a.env z.env id id = true) : Connects 0 a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  have h1 := hs.2.fixed e1 vb1
  have h2 := hs.2.fixed e2 vb2
  have ner : s.getReg r1 ≠ s.getReg r2 := fun e =>
    hne ((h1.symm.trans (congrArg BitVec.toNat e)).trans h2)
  apply ordinary (direct hs.1 lt br (by simp)) (by simp) (n := s.setPC (s.pc + 4))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ner])
  exact tail (s.setPC (s.pc + 4)) q ⟨len ▸ pc_next hs.1 (by omega),
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩
    (view_pc s (s.pc + 4) ▸ tr (see s q) pre)

private theorem beqTakeConn0 {a z : Site} (r1 r2 : Reg) (off : BitVec 13) (v : Nat)
    (lt : a.pc < 262084) (br : read a.pc = .BEQ r1 r2 off)
    (tg : tgt a.pc (signExtend13 off).toNat = some z.pc)
    (e1 : get a.env r1 = some (con v)) (e2 : get a.env r2 = some (con v)) (vb : v < modulus)
    (ok : link a.env z.env id id = true) : Connects 0 a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  have eqr : s.getReg r1 = s.getReg r2 :=
    BitVec.eq_of_toNat_eq ((hs.2.fixed e1 vb).trans (hs.2.fixed e2 vb).symm)
  apply ordinary (direct hs.1 lt br (by simp)) (by simp) (n := s.setPC (s.pc + signExtend13 off))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, eqr])
  exact tail (s.setPC (s.pc + signExtend13 off)) q ⟨pc_branch hs.1 (signExtend13 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩
    (view_pc s (s.pc + signExtend13 off) ▸ tr (see s q) pre)

theorem check_entry9 : Connects 0 header9 height9 19 (headerOps 9) := by intro b t ht P Q tr; exact straight (ops := (headerOps 9)) ht 19 rfl (by decide) (by decide +kernel) tr
private def h9Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 32768 9 3 235).map (subAct 128 (lo + k))).map (subActT 8)
private theorem cl9c0 : Seg 31 7 239226 352 loop9Body.env loop9Mid1 1024 (h9Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl9c1 : Seg 31 7 239578 352 loop9Mid1 loop9Mid2 1024 (h9Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl9c2 : Seg 31 7 239930 352 loop9Mid2 loop9Mid3 1024 (h9Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl9c3 : Seg 31 7 240282 355 loop9Mid3 loop9Step 1027 (h9Ops 96 32) := Seg.of (by decide +kernel)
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
      have hr := h .x9 ⟨4313909248,65536,0⟩ rfl
      have hz := h .x18 (con 4315940864) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry10 : Connects 0 header10 height10 10 (headerOps 10) :=
  connJoinR (connJoinL
    (bnePassConn0 (a := header10) (z := hdr10Sub) .x19 .x28 40 10 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 8) (a := hdr10Sub) (z := hdr10Jal) (ops := (headerOps 10)) ht 8 rfl (by decide) (by decide +kernel) tr))
    (jalConn0 (a := hdr10Jal) (z := height10) 2051956 (by decide) rfl rfl (by decide +kernel))
private def h10Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 16384 10 3 235).map (subAct 128 (lo + k))).map (subActT 8)
private theorem cl10c0 : Seg 15 7 239226 352 loop10Body.env loop10Mid1 1024 (h10Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl10c1 : Seg 15 7 239578 352 loop10Mid1 loop10Mid2 1024 (h10Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl10c2 : Seg 15 7 239930 352 loop10Mid2 loop10Mid3 1024 (h10Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl10c3 : Seg 15 7 240282 355 loop10Mid3 loop10Step 1027 (h10Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl10eq : (h10Ops 0 32 ++ h10Ops 32 32) ++ (h10Ops 64 32 ++ h10Ops 96 32) =
    (batchOps 128 (hardOps 16384 10 3 235) 128).map (subActT 8) := by decide +kernel
theorem check_loop10Inner : Repeats 15 7 loop10Body loop10Latch 4099
    ((batchOps 128 (hardOps 16384 10 3 235) 128).map (subActT 8)) :=
  unrolledS (c := 4099) 7 1411 loop10Step
    rfl (by decide) loop9Period (cl10eq ▸ ((cl10c0.join cl10c1).join (cl10c2.join cl10c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop10 : OuterRepeats 15 7 height10 header11 4099
    ((batchOps 128 (hardOps 16384 10 3 235) 128).map (subActT 8)) :=
  outerWayJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (z := header11) 15 7 .x9 .x18 2051996 rfl (by decide +kernel) check_loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312860672,65536,0⟩ rfl
      have hz := h .x18 (con 4313843712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry11 : Connects 0 header11 height11 11 (headerOps 11) :=
  connJoinL
    (bneTakeConn0 (a := header11) (z := hdr11Sub) .x19 .x28 40 11 10 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 10) (a := hdr11Sub) (z := height11) (ops := (headerOps 11)) ht 10 rfl (by decide) (by decide +kernel) tr)
private def h11Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 8192 11 6 233).map (subAct 128 (lo + k))).map (subActT 2)
private theorem cl11c0 : Seg 31 1 250536 448 loop11Body.env loop11Mid1 1792 (h11Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl11c1 : Seg 31 1 250984 448 loop11Mid1 loop11Mid2 1792 (h11Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl11c2 : Seg 31 1 251432 448 loop11Mid2 loop11Mid3 1792 (h11Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl11c3 : Seg 31 1 251880 451 loop11Mid3 loop11Step 1795 (h11Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl11eq : (h11Ops 0 32 ++ h11Ops 32 32) ++ (h11Ops 64 32 ++ h11Ops 96 32) =
    (batchOps 128 (hardOps 8192 11 6 233) 128).map (subActT 2) := by decide +kernel
theorem check_loop11Inner : Repeats 31 1 loop11Body loop11Latch 7171
    ((batchOps 128 (hardOps 8192 11 6 233) 128).map (subActT 2)) :=
  unrolledS (c := 7171) 1 1795 loop11Step
    rfl (by decide) loop11Period (cl11eq ▸ ((cl11c0.join cl11c1).join (cl11c2.join cl11c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop11 : OuterRepeats 31 1 height11 header12 7171
    ((batchOps 128 (hardOps 8192 11 6 233) 128).map (subActT 2)) :=
  outerWayJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (z := header12) 31 1 .x9 .x18 2082788 rfl (by decide +kernel) check_loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312287232,16384,0⟩ rfl
      have hz := h .x18 (con 4312795136) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry12 : Connects 0 header12 height12 10 (headerOps 12) :=
  connJoinR (connJoinL
    (bnePassConn0 (a := header12) (z := hdr12Sub) .x19 .x28 40 12 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 8) (a := hdr12Sub) (z := hdr12Jal) (ops := (headerOps 12)) ht 8 rfl (by decide) (by decide +kernel) tr))
    (jalConn0 (a := hdr12Jal) (z := height12) 2082748 (by decide) rfl rfl (by decide +kernel))
private def h12Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 4096 12 6 233).map (subAct 128 (lo + k))).map (subActT 2)
private theorem cl12c0 : Seg 15 1 250536 448 loop12Body.env loop12Mid1 1792 (h12Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl12c1 : Seg 15 1 250984 448 loop12Mid1 loop12Mid2 1792 (h12Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl12c2 : Seg 15 1 251432 448 loop12Mid2 loop12Mid3 1792 (h12Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl12c3 : Seg 15 1 251880 451 loop12Mid3 loop12Step 1795 (h12Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl12eq : (h12Ops 0 32 ++ h12Ops 32 32) ++ (h12Ops 64 32 ++ h12Ops 96 32) =
    (batchOps 128 (hardOps 4096 12 6 233) 128).map (subActT 2) := by decide +kernel
theorem check_loop12Inner : Repeats 15 1 loop12Body loop12Latch 7171
    ((batchOps 128 (hardOps 4096 12 6 233) 128).map (subActT 2)) :=
  unrolledS (c := 7171) 1 1795 loop12Step
    rfl (by decide) loop11Period (cl12eq ▸ ((cl12c0.join cl12c1).join (cl12c2.join cl12c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop12 : OuterRepeats 15 1 height12 header13 7171
    ((batchOps 128 (hardOps 4096 12 6 233) 128).map (subActT 2)) :=
  outerWayJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (z := header13) 15 1 .x9 .x18 2082788 rfl (by decide +kernel) check_loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312025088,16384,0⟩ rfl
      have hz := h .x18 (con 4312270848) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry13 : Connects 0 header13 height13 10 (headerOps 13) :=
  connJoinL
    (bneTakeConn0 (a := header13) (z := hdr13Sub) .x19 .x28 40 13 12 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 9) (a := hdr13Sub) (z := height13) (ops := (headerOps 13)) ht 9 rfl (by decide) (by decide +kernel) tr)
private def h13Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 2048 13 12 231).map (subAct 128 (lo + k))).map (subActT 1)
private theorem cl13c0 : Seg 15 0 254147 640 loop13Body.env loop13Mid1 3328 (h13Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl13c1 : Seg 15 0 254787 640 loop13Mid1 loop13Mid2 3328 (h13Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl13c2 : Seg 15 0 255427 640 loop13Mid2 loop13Mid3 3328 (h13Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl13c3 : Seg 15 0 256067 643 loop13Mid3 loop13Step 3331 (h13Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl13eq : (h13Ops 0 32 ++ h13Ops 32 32) ++ (h13Ops 64 32 ++ h13Ops 96 32) =
    (batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 1) := by decide +kernel
theorem check_loop13Inner : Repeats 15 0 loop13Body loop13Latch 13315
    ((batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 1)) :=
  unrolledS (c := 13315) 0 2563 loop13Step
    rfl (by decide) loop13Period (cl13eq ▸ ((cl13c0.join cl13c1).join (cl13c2.join cl13c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop13 : OuterRepeats 15 0 height13 header14 13315
    ((batchOps 128 (hardOps 2048 13 12 231) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height13) (a := loop13Body) (latch := loop13Latch) (z := header14) 15 0 .x9 .x18 2086896 rfl (by decide +kernel) check_loop13Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311885824,8192,0⟩ rfl
      have hz := h .x18 (con 4312008704) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry14 : Connects 0 header14 height14 10 (headerOps 14) := by intro b t ht P Q tr; exact straight (ops := (headerOps 14)) ht 10 rfl (by decide) (by decide +kernel) tr
private def h14Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 1024 14 17 230).map (subAct 128 (lo + k))).map (subActT 1)
private theorem cl14c0 : Seg 7 0 256722 800 loop14Body.env loop14Mid1 4608 (h14Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl14c1 : Seg 7 0 257522 800 loop14Mid1 loop14Mid2 4608 (h14Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl14c2 : Seg 7 0 258322 800 loop14Mid2 loop14Mid3 4608 (h14Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl14c3 : Seg 7 0 259122 803 loop14Mid3 loop14Step 4611 (h14Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl14eq : (h14Ops 0 32 ++ h14Ops 32 32) ++ (h14Ops 64 32 ++ h14Ops 96 32) =
    (batchOps 128 (hardOps 1024 14 17 230) 128).map (subActT 1) := by decide +kernel
theorem check_loop14Inner : Repeats 7 0 loop14Body loop14Latch 18435
    ((batchOps 128 (hardOps 1024 14 17 230) 128).map (subActT 1)) :=
  unrolledS (c := 18435) 0 3203 loop14Step
    rfl (by decide) loop14Period (cl14eq ▸ ((cl14c0.join cl14c1).join (cl14c2.join cl14c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop14 : OuterRepeats 7 0 height14 header15 18435
    ((batchOps 128 (hardOps 1024 14 17 230) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height14) (a := loop14Body) (latch := loop14Latch) (z := header15) 7 0 .x9 .x18 2084336 rfl (by decide +kernel) check_loop14Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311820288,8192,0⟩ rfl
      have hz := h .x18 (con 4311877632) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry15 : Connects 0 header15 height15 10 (headerOps 15) :=
  connJoinR (connJoinL
    (beqPassConn0 (a := header15) (z := hdr15Sub) .x19 .x28 40 15 17 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 8) (a := hdr15Sub) (z := hdr15Jal) (ops := (headerOps 15)) ht 8 rfl (by decide) (by decide +kernel) tr))
    (jalConn0 (a := hdr15Jal) (z := height15) 2084296 (by decide) rfl rfl (by decide +kernel))
private def h15Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 512 15 17 230).map (subAct 128 (lo + k))).map (subActT 1)
private theorem cl15c0 : Seg 3 0 256722 800 loop15Body.env loop15Mid1 4608 (h15Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl15c1 : Seg 3 0 257522 800 loop15Mid1 loop15Mid2 4608 (h15Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl15c2 : Seg 3 0 258322 800 loop15Mid2 loop15Mid3 4608 (h15Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl15c3 : Seg 3 0 259122 803 loop15Mid3 loop15Step 4611 (h15Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl15eq : (h15Ops 0 32 ++ h15Ops 32 32) ++ (h15Ops 64 32 ++ h15Ops 96 32) =
    (batchOps 128 (hardOps 512 15 17 230) 128).map (subActT 1) := by decide +kernel
theorem check_loop15Inner : Repeats 3 0 loop15Body loop15Latch 18435
    ((batchOps 128 (hardOps 512 15 17 230) 128).map (subActT 1)) :=
  unrolledS (c := 18435) 0 3203 loop15Step
    rfl (by decide) loop14Period (cl15eq ▸ ((cl15c0.join cl15c1).join (cl15c2.join cl15c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop15 : OuterRepeats 3 0 height15 header16 18435
    ((batchOps 128 (hardOps 512 15 17 230) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (z := header16) 3 0 .x9 .x18 2084336 rfl (by decide +kernel) check_loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311787520,8192,0⟩ rfl
      have hz := h .x18 (con 4311812096) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry16 : Connects 0 header16 height16 10 (headerOps 16) :=
  connJoinR (connJoinL
    (beqPassConn0 (a := header16) (z := hdr16Sub) .x19 .x28 40 16 17 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact straight (c := 8) (a := hdr16Sub) (z := hdr16Jal) (ops := (headerOps 16)) ht 8 rfl (by decide) (by decide +kernel) tr))
    (jalConn0 (a := hdr16Jal) (z := height16) 2084296 (by decide) rfl rfl (by decide +kernel))
private def h16Ops (lo cnt : Nat) : List Act :=
  ((List.range cnt).flatMap fun k => (hardOps 256 16 17 230).map (subAct 128 (lo + k))).map (subActT 1)
private theorem cl16c0 : Seg 1 0 256722 800 loop16Body.env loop16Mid1 4608 (h16Ops 0 32) := Seg.of (by decide +kernel)
private theorem cl16c1 : Seg 1 0 257522 800 loop16Mid1 loop16Mid2 4608 (h16Ops 32 32) := Seg.of (by decide +kernel)
private theorem cl16c2 : Seg 1 0 258322 800 loop16Mid2 loop16Mid3 4608 (h16Ops 64 32) := Seg.of (by decide +kernel)
private theorem cl16c3 : Seg 1 0 259122 803 loop16Mid3 loop16Step 4611 (h16Ops 96 32) := Seg.of (by decide +kernel)
private theorem cl16eq : (h16Ops 0 32 ++ h16Ops 32 32) ++ (h16Ops 64 32 ++ h16Ops 96 32) =
    (batchOps 128 (hardOps 256 16 17 230) 128).map (subActT 1) := by decide +kernel
theorem check_loop16Inner : Repeats 1 0 loop16Body loop16Latch 18435
    ((batchOps 128 (hardOps 256 16 17 230) 128).map (subActT 1)) :=
  unrolledS (c := 18435) 0 3203 loop16Step
    rfl (by decide) loop14Period (cl16eq ▸ ((cl16c0.join cl16c1).join (cl16c2.join cl16c3)))
    (by decide +kernel) (by decide +kernel)
theorem check_loop16 : OuterRepeats 1 0 height16 header17 18435
    ((batchOps 128 (hardOps 256 16 17 230) 128).map (subActT 1)) :=
  outerWayJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (z := header17) 1 0 .x9 .x18 2084336 rfl (by decide +kernel) check_loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311771136,8192,0⟩ rfl
      have hz := h .x18 (con 4311779328) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

theorem check_entry17 : Connects 0 header17 height17 6 [] :=
  connJoinL
    (beqTakeConn0 (a := header17) (z := hdr17Sub) .x19 .x28 40 17 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel))
    (by intro b t ht P Q tr; exact enterWay (c := 5) (a := hdr17Sub) (z := height17) (ops := []) ht 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr)

theorem check_loop17 : Repeats 0 0 height17 header18 1662 (batchOps 128 (softOps 128) 128) :=
  once 766 rfl (by decide) (by decide +kernel)

theorem check_entry18 : Connects 0 header18 height18 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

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
