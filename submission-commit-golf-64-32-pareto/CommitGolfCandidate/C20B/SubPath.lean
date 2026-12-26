import CommitGolfCandidate.C20B.CachedPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! The four siblings at heights two through five. The first three roots are compressed into
their proof slots; the fourth is obtained from cached lower-tree cells. -/

private theorem len : LENGTH = 16777216 := rfl
theorem tgt2 (i : Index) : 4194304 ≤ ((LENGTH+i.val)/2^2) ^^^ 1 ∧ ((LENGTH+i.val)/2^2) ^^^ 1 < 8388608 :=
  target_range i (h := 2) (by decide) (by decide)
theorem tgt3 (i : Index) : 2097152 ≤ ((LENGTH+i.val)/2^3) ^^^ 1 ∧ ((LENGTH+i.val)/2^3) ^^^ 1 < 4194304 :=
  target_range i (h := 3) (by decide) (by decide)
theorem tgt4 (i : Index) : 1048576 ≤ ((LENGTH+i.val)/2^4) ^^^ 1 ∧ ((LENGTH+i.val)/2^4) ^^^ 1 < 2097152 :=
  target_range i (h := 4) (by decide) (by decide)
theorem tgt5 (i : Index) : 524288 ≤ ((LENGTH+i.val)/2^5) ^^^ 1 ∧ ((LENGTH+i.val)/2^5) ^^^ 1 < 1048576 :=
  target_range i (h := 5) (by decide) (by decide)

private theorem n64 : signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (2^64-64) := by decide
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide
private theorem n512 : signExtend12 (BitVec.ofNat 12 3584) = BitVec.ofNat 64 (2^64-512) := by decide
private theorem n32 : signExtend12 (BitVec.ofNat 12 4064) = BitVec.ofNat 64 (2^64-32) := by decide

section
variable (o : Oracle) (td : TD) (i : Index)

def T (h : Nat) := ((LENGTH+i.val)/2^h) ^^^ 1

def l0 : List (Nat × Nat × Nat) := [(2048,groupBase i 32,32)]
def l3 : List (Nat × Nat × Nat) := (3072,2*T i 3,2) :: l0 i
def l4 : List (Nat × Nat × Nat) := (3264,2*T i 4,2) :: (3136,4*T i 4,4) :: l3 i

theorem sub3_stage : Stage 80 80 o td (fun s => Built td o i 3072 (l0 i) s ∧ KeyV i s)
    (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s) 3091 3100 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3091) (K := 128) (C := 2) (nn := 8) (D := 4) 3 chain3
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (p := 3093) (n := 1) (w := 3072) (j := 2*T i 3) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))

theorem sub4_stage : Stage 80 80 o td (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s)
    (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s) 3100 3125 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3100) (K := 256) (C := 4) (nn := 4) (D := 8) 4 chain4
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3102) (n := 3) (w := 3136) (j := 4*T i 4) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3117) (w := 3264) (k := 128) (y := 3136) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stage o td i (p := 3118) (n := 1) (w := 3264) (j := 2*T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))))

theorem sub5_stage : Stage 80 80 o td (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s)
    (fun s => Lowered td o i 3328 (l4 i) s ∧ KeyV i s) 3125 3181 [] := by
  intro s b fs pc pre stored stream room
  rw [List.append_nil]
  apply (fixedJumpB o (q:=3181) (off:=224) pc (by decide +kernel) (by decide +kernel)).reaches.imp
  rintro _ ⟨p,rfl⟩
  have sm : SameRegs s (s.setPC (s.pc+signExtend21 224)) := afterJump _ _
  have c := stream.cursor
  exact ⟨p,⟨(pre.1.move sm.stable (fun _ _ => rfl)).lowered,pre.2⟩,
    ⟨sm.stable.rest,fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩

theorem root2_at : Stage 80 80 o td (fun s => Lowered td o i 3328 (l4 i) s ∧ KeyV i s)
    (PreRoot td o i 3328 (l4 i) (((LENGTH+i.val)/2^2) ^^^ 1)) 3181 3183 [] :=
  root2_stageN o td i (by decide +kernel) (by simp [l4,l3,l0]) (by decide)

theorem pair23_stage : StageX 8 80 128 o td (PreRoot td o i 3328 (l4 i) (((LENGTH+i.val)/2^2) ^^^ 1))
    (Lowered td o i 3328 (l4 i)) 3183 3214 [sibling td o i 2, sibling td o i 3] :=
  root_pair o td i (p := 3183) (d := 80) (c := 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by have := tgt2 i; have := len; omega) (by have := tgt3 i; have := len; omega) (by simp [l4,l3,T])

theorem root4_at : Stage 128 128 o td (Lowered td o i 3328 (l4 i))
    (PreRoot td o i 3328 (l4 i) (((LENGTH+i.val)/2^4) ^^^ 1)) 3214 3215 [] :=
  set_stage o td i (c := 1216) (by decide +kernel) (by decide) (by decide) (by decide) (by simp [l4,T])

theorem pair45_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 128 176 o r.2 (fun s => PreRoot r.2 o i 3328 (l4 i) (((LENGTH+i.val)/2^4) ^^^ 1) s ∧ Consts s)
      (fun s => (Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s)
      3215 3246 [sibling r.2 o i 4, sibling r.2 o i 5] := by
  intro s b fs pc pre stored stream room
  obtain ⟨⟨L,x,hx,row,xa,xb⟩,k⟩ := pre
  have top1 := local_top o r.2 i (h:=4) (by decide) (by decide)
  have top2 := local_top o r.2 i (h:=5) (by decide) (by decide)
  rw [sibling_root r.2 o i (h:=4) (by decide) (by decide),sibling_root r.2 o i (h:=5) (by decide) (by decide)] at room ⊢
  rw [show ∀ (u v : Nat × Digest), fs ++ [u,v] = (fs ++ [u]) ++ [v] from fun _ _ => by simp] at room ⊢
  have f1 := room.fits
  rw [fastEnd_append,fastEnd_append] at f1
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at f1
  have left1 : readBuffer s x 32 = nodes (sparse r.2) o.compression (2*(((LENGTH+i.val)/2^4) ^^^ 1)) := by
    simpa using row 0 (by norm_num)
  have right1 : readBuffer s (x+32) 32 = nodes (sparse r.2) o.compression (2*(((LENGTH+i.val)/2^4) ^^^ 1)+1) := by
    simpa using row 1 (by norm_num)
  have jA := tgt4 i
  refine (root_emitA o r.2 (r:=48) pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) stream
    ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩ room.left.left (by omega) (by omega) (by have := len;omega)
    left1 right1 top1).bind ?_
  rintro t ⟨pt,kt,wt,mt⟩
  have Lt := L.move kt mt
  have fr : Frame s t := ⟨kt.save.rest,fun z _ h => mt z h⟩
  refine (reload_five ok i pt (fr.stored stored) Lt.low (k.move fr.rest) Lt.pick.idx).bind ?_
  rintro v ⟨pv,kv,ptr,read⟩
  have f := fr.trans kv.frame
  have il : i.val < 16777216 := i.isLt
  have sz : fiveY i.val%8 = 0 ∧ fiveY i.val+32 ≤ proofBase := by
    unfold fiveY proofBase; split <;> constructor <;> omega
  refine (emitB o (lag:=152) (r:=48) pv (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (kv.keep.save.x11.trans Lt.low.bytes) (kv.stream wt room.left) room ptr sz.1 sz.2 read top2).bind ?_
  rintro w ⟨pw,sw,ww,mw⟩
  refine (fixedJumpB o (q:=3246) (off:=2095792) pw (by decide +kernel) (by decide +kernel)).reaches.imp ?_
  rintro _ ⟨pz,rfl⟩
  have sm : SameRegs w (w.setPC (w.pc+signExtend21 2095792)) := afterJump _ _
  have keep := ((kt.trans kv.keep).trans sw.keepR).trans sm.keepR
  have g := L.low.keep keep
  have c := ww.cursor
  refine ⟨pz,⟨⟨⟨L.pick.env.move keep.save.rest keep.save.x19,keep.save.x19.trans L.pick.idx⟩,g.bytes,g.kind⟩,
    k.move keep.save.rest⟩,⟨keep.save.rest,fun z lo hi => (mw z hi).trans (f.mem z lo hi)⟩,
    ?_⟩
  exact ww.move room (fun _ _ => rfl) ⟨(sm.reg _).trans c.fast,(sm.reg _).trans c.slow,
    (sm.reg _).trans c.used⟩ (sm.reg .x24)

theorem sibling_wide (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (h : Nat) :
    8 ≤ 8*widths (· / 64) ((h::hs).map (sibling td o i)) := by
  have : 3 ≤ levelWidth h / 64 := by
    unfold levelWidth; split_ifs <;> omega
  simp only [List.map_cons,widths,List.sum_cons,sibling]
  omega

/-- The fourth sibling is emitted by a normal field writer. Its slot therefore
needs no overhang allowance at the end of this stage. -/
theorem lower_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 80 176 o r.2 (fun s => (Layer r.2 o i 2048 32 s ∧ KeyV i s) ∧ Consts s)
    (fun s => (Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) 3091 3246
    [sibling r.2 o i 2, sibling r.2 o i 3, sibling r.2 o i 4, sibling r.2 o i 5] := by
  exact Stage.mono (P':=fun s => (Layer r.2 o i 2048 32 s ∧ KeyV i s) ∧ Consts s) (Stage.join (l := [])
    (Stage.keep (Stage.join (sub3_stage o r.2 i) (Stage.join (sub4_stage o r.2 i)
      (Stage.join (sub5_stage o r.2 i) (root2_at o r.2 i)))))
    (StageX.join (StageX.keep (pair23_stage o r.2 i))
      (Stage.join (Stage.keep (root4_at o r.2 i)) (pair45_stage ok i)) (sibling_wide r.2 o i [5] 4)))
    (fun _ h => ⟨⟨built_entry h.1.1,h.1.2⟩,h.2⟩) (fun _ h => h)

end
end C20B
