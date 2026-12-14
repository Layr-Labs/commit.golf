import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-! Refined sites retain the top-word mask and the first-domain tag. -/
def more (h w : Nat) (a : Env) : Env :=
  (.x27,some (con (2^(w-192)-1))) ::
    (if 9 ≤ h ∧ h ≤ 16 then (.x19,some (con (h+1))) :: a else a)

def keep (h w : Nat) (s : Site) : Site := ⟨s.pc,more h w s.env⟩

theorem check_entry7 : Connects 0 header7 (keep 7 238 height7) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 7 238 entry7Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop7 : Repeats 0 131071 (keep 7 238 height7) header8 14 (softOps 131072) :=
  looped (c := 13) 131071 6 (more 7 238 loop7Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8598323264,0,64⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry8 : Connects 0 header8 (keep 8 238 height8) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 8 238 entry8Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop8 : Repeats 0 65535 (keep 8 238 height8) header9 14 (softOps 65536) :=
  looped (c := 13) 65535 6 (more 8 238 loop8Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8594128960,0,64⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry9 : Connects 0 header9 (keep 9 235 height9) 11 (headerOps 9) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 9)) ht 11 (more 9 235 entry9Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop9 : Repeats 0 32767 (keep 9 235 height9) header10 36 (hardOps 32768 9 3 235) :=
  looped (c := 35) 32767 14 (more 9 235 loop9Step) .x9 .x18 8136 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8592031808,0,64⟩ rfl
      have hz := h .x18 (con 8594128896) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry10 : Connects 0 header10 (keep 10 233 height10) 11 (headerOps 10) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 10)) ht 11 (more 10 233 entry10Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop10 : Repeats 0 16383 (keep 10 233 height10) header11 60 (hardOps 16384 10 6 233) :=
  looped (c := 59) 16383 17 (more 10 233 loop10Step) .x9 .x18 8124 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590983232,0,64⟩ rfl
      have hz := h .x18 (con 8592031744) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry11 : Connects 0 header11 (keep 11 232 height11) 11 (headerOps 11) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 11)) ht 11 (more 11 232 entry11Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop11 : Repeats 0 8191 (keep 11 232 height11) header12 84 (hardOps 8192 11 9 232) :=
  looped (c := 83) 8191 20 (more 11 232 loop11Step) .x9 .x18 8112 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590458944,0,64⟩ rfl
      have hz := h .x18 (con 8590983168) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry12 : Connects 0 header12 (keep 12 231 height12) 11 (headerOps 12) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 12)) ht 11 (more 12 231 entry12Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop12 : Repeats 0 4095 (keep 12 231 height12) header13 108 (hardOps 4096 12 12 231) :=
  looped (c := 107) 4095 23 (more 12 231 loop12Step) .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590196800,0,64⟩ rfl
      have hz := h .x18 (con 8590458880) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry13 : Connects 0 header13 (keep 13 231 height13) 11 (headerOps 13) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 13)) ht 11 (more 13 231 entry13Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop13 : Repeats 0 2047 (keep 13 231 height13) header14 108 (hardOps 2048 13 12 231) :=
  looped (c := 107) 2047 23 (more 13 231 loop13Step) .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590065728,0,64⟩ rfl
      have hz := h .x18 (con 8590196736) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry14 : Connects 0 header14 (keep 14 231 height14) 11 (headerOps 14) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 14)) ht 11 (more 14 231 entry14Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop14 : Repeats 0 1023 (keep 14 231 height14) header15 108 (hardOps 1024 14 12 231) :=
  looped (c := 107) 1023 23 (more 14 231 loop14Step) .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590000192,0,64⟩ rfl
      have hz := h .x18 (con 8590065664) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry15 : Connects 0 header15 (keep 15 231 height15) 11 (headerOps 15) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 15)) ht 11 (more 15 231 entry15Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop15 : Repeats 0 511 (keep 15 231 height15) header16 108 (hardOps 512 15 12 231) :=
  looped (c := 107) 511 23 (more 15 231 loop15Step) .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589967424,0,64⟩ rfl
      have hz := h .x18 (con 8590000128) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry16 : Connects 0 header16 (keep 16 231 height16) 11 (headerOps 16) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 16)) ht 11 (more 16 231 entry16Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop16 : Repeats 0 255 (keep 16 231 height16) header17 108 (hardOps 256 16 12 231) :=
  looped (c := 107) 255 23 (more 16 231 loop16Step) .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589951040,0,64⟩ rfl
      have hz := h .x18 (con 8589967360) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry17 : Connects 0 header17 (keep 17 238 height17) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 17 238 entry17Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop17 : Repeats 0 127 (keep 17 238 height17) header18 14 (softOps 128) :=
  looped (c := 13) 127 6 (more 17 238 loop17Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589942848,0,64⟩ rfl
      have hz := h .x18 (con 8589950976) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry18 : Connects 0 header18 (keep 18 238 height18) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 18 238 entry18Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop18 : Repeats 0 63 (keep 18 238 height18) header19 14 (softOps 64) :=
  looped (c := 13) 63 6 (more 18 238 loop18Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589938752,0,64⟩ rfl
      have hz := h .x18 (con 8589942784) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry19 : Connects 0 header19 (keep 19 238 height19) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 19 238 entry19Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop19 : Repeats 0 31 (keep 19 238 height19) header20 14 (softOps 32) :=
  looped (c := 13) 31 6 (more 19 238 loop19Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589936704,0,64⟩ rfl
      have hz := h .x18 (con 8589938688) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry20 : Connects 0 header20 (keep 20 238 height20) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 20 238 entry20Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop20 : Repeats 0 15 (keep 20 238 height20) header21 14 (softOps 16) :=
  looped (c := 13) 15 6 (more 20 238 loop20Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935680,0,64⟩ rfl
      have hz := h .x18 (con 8589936640) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry21 : Connects 0 header21 (keep 21 238 height21) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 21 238 entry21Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop21 : Repeats 0 7 (keep 21 238 height21) header22 14 (softOps 8) :=
  looped (c := 13) 7 6 (more 21 238 loop21Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935168,0,64⟩ rfl
      have hz := h .x18 (con 8589935616) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry22 : Connects 0 header22 (keep 22 238 height22) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 22 238 entry22Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop22 : Repeats 0 3 (keep 22 238 height22) header23 14 (softOps 4) :=
  looped (c := 13) 3 6 (more 22 238 loop22Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934912,0,64⟩ rfl
      have hz := h .x18 (con 8589935104) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry23 : Connects 0 header23 (keep 23 238 height23) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 23 238 entry23Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop23 : Repeats 0 1 (keep 23 238 height23) header24 14 (softOps 2) :=
  looped (c := 13) 1 6 (more 23 238 loop23Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934784,0,64⟩ rfl
      have hz := h .x18 (con 8589934848) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry24 : Connects 0 header24 (keep 24 238 height24) 8 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 8 (more 24 238 entry24Initial) rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop24 : Repeats 0 0 (keep 24 238 height24) exitBlock 14 (softOps 1) :=
  looped (c := 13) 0 6 (more 24 238 loop24Step) .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934720,0,64⟩ rfl
      have hz := h .x18 (con 8589934720) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_rootPath : Connects 0 exitBlock haltSite 10 rootOps := by
  intro b t ht P Q tr
  exact straight (ops := rootOps) ht 10 rfl (by decide) (by decide +kernel) tr
end C20A
