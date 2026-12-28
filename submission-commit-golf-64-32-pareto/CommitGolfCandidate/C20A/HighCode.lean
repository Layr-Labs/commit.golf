import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private def baseEnv : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]

private def upperLoopSite (pc chunk : Nat) : Site :=
  ⟨pc, [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some ⟨8589934592 + chunk, 0, 16384⟩), (.x11,some (con 64)),
    (.x12,some ⟨8589934592 + chunk / 2, 0, 8192⟩), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]⟩

private def upperInitEnv (chunk : Nat) : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some (con (8589934592 + chunk))), (.x11,some (con 64)),
    (.x12,some (con (8589934592 + chunk / 2))), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]

private def upperStepEnv (chunk : Nat) : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some ⟨8589934592 + chunk + 16384, 0, 16384⟩), (.x11,some (con 64)),
    (.x12,some ⟨8589934592 + chunk / 2 + 8192, 0, 8192⟩), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]

private theorem highEntryWay {hdr chunk : Nat} (bd : hdr + 5 ≤ 88661)
    (ok : cert 0 0 hdr 5 baseEnv (upperInitEnv chunk) 5 [] = true)
    (init : link (upperInitEnv chunk) (upperLoopSite (hdr + 5) chunk).env id (fixI 0) = true) :
    Connects 0 ⟨hdr, baseEnv⟩ (upperLoopSite (hdr + 5) chunk) 5 [] := by
  intro b t ht P Q tr
  exact enterWay ht 5 (upperInitEnv chunk) rfl (by dsimp [upperLoopSite]; omega) ok init tr

private theorem highLoopWay {hdr nxt m chunk tot : Nat}
    (len : nxt = hdr + 5 + 768 + 1) (bd : nxt ≤ 88661)
    (ok : cert 0 m (hdr + 5) 768 (upperLoopSite (hdr + 5) chunk).env (upperStepEnv chunk) 2560
      (batchOps 256 (softOps tot) 256) = true)
    (br : read (hdr + 5 + 768) = .BNE .x10 .x18 5120)
    (tg : tgt (hdr + 5 + 768) (signExtend13 5120).toNat = some (hdr + 5))
    (ag : link (upperStepEnv chunk) (upperLoopSite (hdr + 5) chunk).env id bumpI = true)
    (dn : link (upperStepEnv chunk) baseEnv (fixI m) id = true)
    (hm : chunk = 16384 * (m + 1)) (hmb : m ≤ 511) :
    Repeats 0 m (upperLoopSite (hdr + 5) chunk) ⟨nxt, baseEnv⟩ 2561 (batchOps 256 (softOps tot) 256) := by
  subst hm
  exact looped (c := 2560) m 768 (upperStepEnv (16384 * (m + 1))) .x10 .x18 5120 len bd
    ok br tg ag dn (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934592 + 16384 * (m + 1) + 16384, 0, 16384⟩ rfl
      have hz := h .x18 (con (8589934592 + 2 * (16384 * (m + 1)))) rfl
      rw [hr, hz]
      simp only [F.val, F.raw, con, modulus]
      omega)

theorem check_entry7 : Connects 0 header7 (upperLoopSite 80145 8388608) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop7 : Repeats 0 511 (upperLoopSite 80145 8388608) height8 2561 (batchOps 256 (softOps 131072) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry8 : Connects 0 height8 (upperLoopSite 80919 4194304) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop8 : Repeats 0 255 (upperLoopSite 80919 4194304) height9 2561 (batchOps 256 (softOps 65536) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry9 : Connects 0 height9 (upperLoopSite 81693 2097152) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop9 : Repeats 0 127 (upperLoopSite 81693 2097152) height10 2561 (batchOps 256 (softOps 32768) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry10 : Connects 0 height10 (upperLoopSite 82467 1048576) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop10 : Repeats 0 63 (upperLoopSite 82467 1048576) height11 2561 (batchOps 256 (softOps 16384) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry11 : Connects 0 height11 (upperLoopSite 83241 524288) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop11 : Repeats 0 31 (upperLoopSite 83241 524288) height12 2561 (batchOps 256 (softOps 8192) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry12 : Connects 0 height12 (upperLoopSite 84015 262144) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop12 : Repeats 0 15 (upperLoopSite 84015 262144) height13 2561 (batchOps 256 (softOps 4096) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry13 : Connects 0 height13 (upperLoopSite 84789 131072) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop13 : Repeats 0 7 (upperLoopSite 84789 131072) height14 2561 (batchOps 256 (softOps 2048) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry14 : Connects 0 height14 (upperLoopSite 85563 65536) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop14 : Repeats 0 3 (upperLoopSite 85563 65536) height15 2561 (batchOps 256 (softOps 1024) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry15 : Connects 0 height15 (upperLoopSite 86337 32768) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop15 : Repeats 0 1 (upperLoopSite 86337 32768) height16 2561 (batchOps 256 (softOps 512) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry16 : Connects 0 height16 (upperLoopSite 87111 16384) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop16 : Repeats 0 0 (upperLoopSite 87111 16384) height17 2561 (batchOps 256 (softOps 256) 256) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

private def s18 : Site := ⟨88460, baseEnv⟩
private def s19 : Site := ⟨88557, baseEnv⟩
private def s20 : Site := ⟨88605, baseEnv⟩
private def s21 : Site := ⟨88629, baseEnv⟩
private def s22 : Site := ⟨88641, baseEnv⟩
private def s23 : Site := ⟨88647, baseEnv⟩

theorem check_h17 : Connects 0 height17 mid18 1282 (flatOps 128 128) := by
  intro b t ht P Q tr
  exact straight ht 386 rfl (by decide) (by decide +kernel) tr

theorem check_h18 : Connects 0 mid18 s18 642 (flatOps 64 64) := by
  intro b t ht P Q tr
  exact straight ht 194 rfl (by decide) (by decide +kernel) tr

theorem check_h19 : Connects 0 s18 s19 321 (flatOps 32 32) := by
  intro b t ht P Q tr
  exact straight ht 97 rfl (by decide) (by decide +kernel) tr

theorem check_h20 : Connects 0 s19 s20 160 (flatOps 16 16) := by
  intro b t ht P Q tr
  exact straight ht 48 rfl (by decide) (by decide +kernel) tr

theorem check_h21 : Connects 0 s20 s21 80 (flatOps 8 8) := by
  intro b t ht P Q tr
  exact straight ht 24 rfl (by decide) (by decide +kernel) tr

theorem check_h22 : Connects 0 s21 s22 40 (flatOps 4 4) := by
  intro b t ht P Q tr
  exact straight ht 12 rfl (by decide) (by decide +kernel) tr

theorem check_h23 : Connects 0 s22 s23 20 (flatOps 2 2) := by
  intro b t ht P Q tr
  exact straight ht 6 rfl (by decide) (by decide +kernel) tr

theorem check_h24 : Connects 0 s23 exitBlock 10 (flatOps 1 1) := by
  intro b t ht P Q tr
  exact straight ht 3 rfl (by decide) (by decide +kernel) tr

theorem check_rootPath : Connects 0 exitBlock haltSite 10 rootOps := by
  intro b t ht P Q tr
  exact straight (ops := rootOps) ht 10 rfl (by decide) (by decide +kernel) tr

end C20A
