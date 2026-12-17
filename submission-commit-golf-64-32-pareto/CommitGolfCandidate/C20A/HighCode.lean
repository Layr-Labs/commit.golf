import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def more (h w : Nat) (a : Env) : Env :=
  (.x27,some (con (2^(w-192)-1))) ::
    (if 9 ≤ h ∧ h ≤ 16 then (.x19,some (con (h+1))) :: a else a)

def keep (h w : Nat) (s : Site) : Site := ⟨s.pc,more h w s.env⟩

theorem check_entry7 : Connects 0 header7 height7 7 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 7 entry7Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop7 : Repeats 0 1023 height7 header8 1665 (batchOps 128 (softOps 131072) 128) :=
  looped (c := 1664) 1023 768 loop7Step .x10 .x18 5120 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8598331392,0,8192⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry8 : Connects 0 header8 height8 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry8Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop8 : Repeats 0 511 height8 header9 1665 (batchOps 128 (softOps 65536) 128) :=
  looped (c := 1664) 511 768 loop8Step .x10 .x18 5120 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8594137088,0,8192⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry9 : Connects 0 header9 height9 10 (headerOps 9) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 9)) ht 10 entry9Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop9 : Repeats 0 1023 height9 header10 1061 (batchOps 32 (hardOps 32768 9 3 235) 32) :=
  looped (c := 1060) 1023 388 loop9Step .x9 .x18 6640 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8592033792,0,2048⟩ rfl
      have hz := h .x18 (con 8594128896) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry10 : Connects 0 header10 height10 10 (headerOps 10) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 10)) ht 10 entry10Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop10 : Repeats 0 511 height10 header11 1829 (batchOps 32 (hardOps 16384 10 6 233) 32) :=
  looped (c := 1828) 511 484 loop10Step .x9 .x18 6256 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590985216,0,2048⟩ rfl
      have hz := h .x18 (con 8592031744) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry11 : Connects 0 header11 height11 10 (headerOps 11) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 11)) ht 10 entry11Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop11 : Repeats 0 255 height11 header12 2597 (batchOps 32 (hardOps 8192 11 9 232) 32) :=
  looped (c := 2596) 255 580 loop11Step .x9 .x18 5872 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590460928,0,2048⟩ rfl
      have hz := h .x18 (con 8590983168) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry12 : Connects 0 header12 height12 10 (headerOps 12) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 12)) ht 10 entry12Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop12 : Repeats 0 127 height12 header13 3365 (batchOps 32 (hardOps 4096 12 12 231) 32) :=
  looped (c := 3364) 127 676 loop12Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590198784,0,2048⟩ rfl
      have hz := h .x18 (con 8590458880) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry13 : Connects 0 header13 height13 8 (headerOps 13) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 13)) ht 8 entry13Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop13 : Repeats 0 63 height13 header14 3365 (batchOps 32 (hardOps 2048 13 12 231) 32) :=
  looped (c := 3364) 63 676 loop13Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590067712,0,2048⟩ rfl
      have hz := h .x18 (con 8590196736) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry14 : Connects 0 header14 height14 8 (headerOps 14) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 14)) ht 8 entry14Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop14 : Repeats 0 31 height14 header15 3365 (batchOps 32 (hardOps 1024 14 12 231) 32) :=
  looped (c := 3364) 31 676 loop14Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590002176,0,2048⟩ rfl
      have hz := h .x18 (con 8590065664) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry15 : Connects 0 header15 height15 8 (headerOps 15) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 15)) ht 8 entry15Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop15 : Repeats 0 15 height15 header16 3365 (batchOps 32 (hardOps 512 15 12 231) 32) :=
  looped (c := 3364) 15 676 loop15Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589969408,0,2048⟩ rfl
      have hz := h .x18 (con 8590000128) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry16 : Connects 0 header16 height16 8 (headerOps 16) := by
  intro b t ht P Q tr
  exact enterWay (ops := (headerOps 16)) ht 8 entry16Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop16 : Repeats 0 7 height16 header17 3365 (batchOps 32 (hardOps 256 16 12 231) 32) :=
  looped (c := 3364) 7 676 loop16Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589953024,0,2048⟩ rfl
      have hz := h .x18 (con 8589967360) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry17 : Connects 0 header17 height17 7 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 7 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop17 : Repeats 0 3 height17 header18 417 (batchOps 32 (softOps 128) 32) :=
  looped (c := 416) 3 192 loop17Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589944832,0,2048⟩ rfl
      have hz := h .x18 (con 8589950976) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry18 : Connects 0 header18 height18 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop18 : Repeats 0 1 height18 header19 417 (batchOps 32 (softOps 64) 32) :=
  looped (c := 416) 1 192 loop18Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589940736,0,2048⟩ rfl
      have hz := h .x18 (con 8589942784) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry19 : Connects 0 header19 height19 6 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 6 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop19 : Repeats 0 0 height19 header20 417 (batchOps 32 (softOps 32) 32) :=
  looped (c := 416) 0 192 loop19Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589938688,0,2048⟩ rfl
      have hz := h .x18 (con 8589938688) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry20 : Connects 0 header20 height20 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop20 : Repeats 0 0 height20 header21 209 (batchOps 16 (softOps 16) 16) :=
  looped (c := 208) 0 96 loop20Step .x10 .x18 7808 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589936640,0,1024⟩ rfl
      have hz := h .x18 (con 8589936640) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry21 : Connects 0 header21 height21 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop21 : Repeats 0 0 height21 header22 105 (batchOps 8 (softOps 8) 8) :=
  looped (c := 104) 0 48 loop21Step .x10 .x18 8000 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935616,0,512⟩ rfl
      have hz := h .x18 (con 8589935616) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry22 : Connects 0 header22 height22 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop22 : Repeats 0 0 height22 header23 53 (batchOps 4 (softOps 4) 4) :=
  looped (c := 52) 0 24 loop22Step .x10 .x18 8096 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935104,0,256⟩ rfl
      have hz := h .x18 (con 8589935104) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry23 : Connects 0 header23 height23 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop23 : Repeats 0 0 height23 header24 27 (batchOps 2 (softOps 2) 2) :=
  looped (c := 26) 0 12 loop23Step .x10 .x18 8144 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934848,0,128⟩ rfl
      have hz := h .x18 (con 8589934848) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_entry24 : Connects 0 header24 height24 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_loop24 : Repeats 0 0 height24 exitBlock 14 (batchOps 1 (softOps 1) 1) :=
  looped (c := 13) 0 6 loop24Step .x10 .x18 8168 rfl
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
