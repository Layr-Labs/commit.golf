import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private def baseEnv : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]

private def upperLoopSite (pc chunk : Nat) : Site :=
  ⟨pc, [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some ⟨8589934592 + chunk, 0, 8192⟩), (.x11,some (con 64)),
    (.x12,some ⟨8589934592 + chunk / 2, 0, 4096⟩), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]⟩

private def upperInitEnv (chunk : Nat) : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some (con (8589934592 + chunk))), (.x11,some (con 64)),
    (.x12,some (con (8589934592 + chunk / 2))), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]

private def upperStepEnv (chunk : Nat) : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)),
    (.x10,some ⟨8589934592 + chunk + 8192, 0, 8192⟩), (.x11,some (con 64)),
    (.x12,some ⟨8589934592 + chunk / 2 + 4096, 0, 4096⟩), (.x13,some (con 0)),
    (.x18,some (con (8589934592 + 2 * chunk))), (.x21,some (con 8589934592))]

private theorem highEntryWay {hdr chunk : Nat} (bd : hdr + 5 ≤ 88965)
    (ok : cert 0 0 hdr 5 baseEnv (upperInitEnv chunk) 5 [] = true)
    (init : link (upperInitEnv chunk) (upperLoopSite (hdr + 5) chunk).env id (fixI 0) = true) :
    Connects 0 ⟨hdr, baseEnv⟩ (upperLoopSite (hdr + 5) chunk) 5 [] := by
  intro b t ht P Q tr
  exact enterWay ht 5 (upperInitEnv chunk) rfl (by dsimp [upperLoopSite]; omega) ok init tr

private theorem highLoopWay {hdr nxt m chunk tot : Nat}
    (len : nxt = hdr + 5 + 384 + 1) (bd : nxt ≤ 88965)
    (ok : cert 0 m (hdr + 5) 384 (upperLoopSite (hdr + 5) chunk).env (upperStepEnv chunk) 1280
      (batchOps 128 (softOps tot) 128) = true)
    (br : read (hdr + 5 + 384) = .BNE .x10 .x18 6656)
    (tg : tgt (hdr + 5 + 384) (signExtend13 6656).toNat = some (hdr + 5))
    (ag : link (upperStepEnv chunk) (upperLoopSite (hdr + 5) chunk).env id bumpI = true)
    (dn : link (upperStepEnv chunk) baseEnv (fixI m) id = true)
    (hm : chunk = 8192 * (m + 1)) (hmb : m ≤ 1023) :
    Repeats 0 m (upperLoopSite (hdr + 5) chunk) ⟨nxt, baseEnv⟩ 1281 (batchOps 128 (softOps tot) 128) := by
  subst hm
  exact looped (c := 1280) m 384 (upperStepEnv (8192 * (m + 1))) .x10 .x18 6656 len bd
    ok br tg ag dn (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934592 + 8192 * (m + 1) + 8192, 0, 8192⟩ rfl
      have hz := h .x18 (con (8589934592 + 2 * (8192 * (m + 1)))) rfl
      rw [hr, hz]
      simp only [F.val, F.raw, con, modulus]
      omega)

theorem check_entry7 : Connects 0 header7 (upperLoopSite 84273 8388608) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop7 : Repeats 0 1023 (upperLoopSite 84273 8388608) height8 1281 (batchOps 128 (softOps 131072) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry8 : Connects 0 height8 (upperLoopSite 84663 4194304) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop8 : Repeats 0 511 (upperLoopSite 84663 4194304) height9 1281 (batchOps 128 (softOps 65536) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry9 : Connects 0 height9 (upperLoopSite 85053 2097152) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop9 : Repeats 0 255 (upperLoopSite 85053 2097152) height10 1281 (batchOps 128 (softOps 32768) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry10 : Connects 0 height10 (upperLoopSite 85443 1048576) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop10 : Repeats 0 127 (upperLoopSite 85443 1048576) height11 1281 (batchOps 128 (softOps 16384) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry11 : Connects 0 height11 (upperLoopSite 85833 524288) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop11 : Repeats 0 63 (upperLoopSite 85833 524288) height12 1281 (batchOps 128 (softOps 8192) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry12 : Connects 0 height12 (upperLoopSite 86223 262144) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop12 : Repeats 0 31 (upperLoopSite 86223 262144) height13 1281 (batchOps 128 (softOps 4096) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry13 : Connects 0 height13 (upperLoopSite 86613 131072) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop13 : Repeats 0 15 (upperLoopSite 86613 131072) height14 1281 (batchOps 128 (softOps 2048) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry14 : Connects 0 height14 (upperLoopSite 87003 65536) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop14 : Repeats 0 7 (upperLoopSite 87003 65536) height15 1281 (batchOps 128 (softOps 1024) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry15 : Connects 0 height15 (upperLoopSite 87393 32768) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop15 : Repeats 0 3 (upperLoopSite 87393 32768) height16 1281 (batchOps 128 (softOps 512) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem check_entry16 : Connects 0 height16 (upperLoopSite 87783 16384) 5 [] :=
  highEntryWay (by decide) (by decide +kernel) (by decide +kernel)
theorem check_loop16 : Repeats 0 1 (upperLoopSite 87783 16384) height17 1281 (batchOps 128 (softOps 256) 128) :=
  highLoopWay rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide)

private def s18 : Site := ⟨88752, baseEnv⟩
private def s19 : Site := ⟨88851, baseEnv⟩
private def s20 : Site := ⟨88901, baseEnv⟩
private def s21 : Site := ⟨88927, baseEnv⟩
private def s22 : Site := ⟨88941, baseEnv⟩
private def s23 : Site := ⟨88949, baseEnv⟩

theorem check_h17 : Connects 0 height17 mid18 1284 (flatOps 128 128) := by
  intro b t ht P Q tr
  exact straight ht 388 rfl (by decide) (by decide +kernel) tr

theorem check_h18 : Connects 0 mid18 s18 644 (flatOps 64 64) := by
  intro b t ht P Q tr
  exact straight ht 196 rfl (by decide) (by decide +kernel) tr

theorem check_h19 : Connects 0 s18 s19 323 (flatOps 32 32) := by
  intro b t ht P Q tr
  exact straight ht 99 rfl (by decide) (by decide +kernel) tr

theorem check_h20 : Connects 0 s19 s20 162 (flatOps 16 16) := by
  intro b t ht P Q tr
  exact straight ht 50 rfl (by decide) (by decide +kernel) tr

theorem check_h21 : Connects 0 s20 s21 82 (flatOps 8 8) := by
  intro b t ht P Q tr
  exact straight ht 26 rfl (by decide) (by decide +kernel) tr

theorem check_h22 : Connects 0 s21 s22 42 (flatOps 4 4) := by
  intro b t ht P Q tr
  exact straight ht 14 rfl (by decide) (by decide +kernel) tr

theorem check_h23 : Connects 0 s22 s23 22 (flatOps 2 2) := by
  intro b t ht P Q tr
  exact straight ht 8 rfl (by decide) (by decide +kernel) tr

theorem check_h24 : Connects 0 s23 exitBlock 12 (flatOps 1 1) := by
  intro b t ht P Q tr
  exact straight ht 5 rfl (by decide) (by decide +kernel) tr

theorem check_rootPath : Connects 0 exitBlock haltSite 10 rootOps := by
  intro b t ht P Q tr
  exact straight (ops := rootOps) ht 10 rfl (by decide) (by decide +kernel) tr

end C20A
