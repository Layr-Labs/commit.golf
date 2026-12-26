import CommitGolfCandidate.C19B.Tile

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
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

def height8 : Site := ⟨80914, baseEnv⟩
def height9 : Site := ⟨81688, baseEnv⟩
def height10 : Site := ⟨82462, baseEnv⟩
def height11 : Site := ⟨83236, baseEnv⟩
def height12 : Site := ⟨84010, baseEnv⟩
def height13 : Site := ⟨84784, baseEnv⟩
def height14 : Site := ⟨85558, baseEnv⟩
def height15 : Site := ⟨86332, baseEnv⟩
def height16 : Site := ⟨87106, baseEnv⟩
def height17 : Site := ⟨87880, baseEnv⟩
def mid18 : Site := ⟨88266, baseEnv⟩
def exitBlock : Site := ⟨88650, baseEnv⟩
def haltSite : Site := ⟨88660, [(.x5,some (con 1)), (.x10,some (con 0))]⟩

private theorem loopBand {hdr nxt m chunk c q : Nat}
    (eok : claims 0 0 hdr 5 baseEnv (upperInitEnv chunk) 5 0 = true)
    (el : link (upperInitEnv chunk) (upperLoopSite (hdr + 5) chunk).env id (fixI 0) = true)
    (len : nxt = hdr + 5 + 768 + 1) (bd : nxt ≤ 88661)
    (lok : claims 0 m (hdr + 5) 768 (upperLoopSite (hdr + 5) chunk).env (upperStepEnv chunk) 2560 256 = true)
    (br : read (hdr + 5 + 768) = .BNE .x10 .x18 5120)
    (tg : tgt (hdr + 5 + 768) (signExtend13 5120).toNat = some (hdr + 5))
    (ag : link (upperStepEnv chunk) (upperLoopSite (hdr + 5) chunk).env id bumpI = true)
    (dn : link (upperStepEnv chunk) baseEnv (fixI m) id = true)
    (hc : c = 5 + (m + 1) * 2561) (hq : q = (m + 1) * 256)
    (hm : chunk = 16384 * (m + 1)) (hmb : m ≤ 511) :
    Path 0 ⟨hdr, baseEnv⟩ ⟨nxt, baseEnv⟩ c q := by
  subst hc hq hm
  have p1 : Path 0 ⟨hdr, baseEnv⟩ (upperLoopSite (hdr + 5) (16384 * (m + 1))) 5 0 :=
    enter 5 (upperInitEnv (16384 * (m + 1))) rfl (by dsimp [upperLoopSite]; omega) eok el
  have p2 : Path 0 (upperLoopSite (hdr + 5) (16384 * (m + 1))) ⟨nxt, baseEnv⟩ ((m + 1) * (2560 + 1)) ((m + 1) * 256) :=
    rolled m 768 (upperStepEnv (16384 * (m + 1))) .x10 .x18 5120 len bd lok br tg ag dn (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934592 + 16384 * (m + 1) + 16384, 0, 16384⟩ rfl
      have hz := h .x18 (con (8589934592 + 2 * (16384 * (m + 1)))) rfl
      rw [hr, hz]
      simp only [F.val, F.raw, con, modulus]
      omega)
  simpa using p1.join p2

theorem band7 : Path 0 header7 height8 1311237 131072 :=
  loopBand (m := 511) (chunk := 8388608) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band8 : Path 0 height8 height9 655621 65536 :=
  loopBand (m := 255) (chunk := 4194304) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band9 : Path 0 height9 height10 327813 32768 :=
  loopBand (m := 127) (chunk := 2097152) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band10 : Path 0 height10 height11 163909 16384 :=
  loopBand (m := 63) (chunk := 1048576) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band11 : Path 0 height11 height12 81957 8192 :=
  loopBand (m := 31) (chunk := 524288) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band12 : Path 0 height12 height13 40981 4096 :=
  loopBand (m := 15) (chunk := 262144) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band13 : Path 0 height13 height14 20493 2048 :=
  loopBand (m := 7) (chunk := 131072) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band14 : Path 0 height14 height15 10249 1024 :=
  loopBand (m := 3) (chunk := 65536) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band15 : Path 0 height15 height16 5127 512 :=
  loopBand (m := 1) (chunk := 32768) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem band16 : Path 0 height16 height17 2566 256 :=
  loopBand (m := 0) (chunk := 16384) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)

theorem tail17 : Path 0 height17 mid18 1282 128 :=
  plain 386 rfl (by decide) (by decide +kernel)

theorem tail18_24 : Path 0 mid18 exitBlock 1273 127 :=
  plain 384 rfl (by decide) (by decide +kernel)

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 2622518 262143 :=
  ((((((band7.join band8).join (band9.join band10)).join ((band11.join band12).join (band13.join band14))).join (band15.join band16)).join tail17).join tail18_24).join rootPath

end C19B.Prover
