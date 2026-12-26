import CommitGolfCandidate.C19B.OpenDerive

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000
set_option Elab.async false

/-! Iterate over the actual ABI index memory, with no assumptions on trapdoor bytes. -/

theorem moved_inv {s v : MachineState} {k j g : Nat} (h : MarkInv k j s)
    (lo : 512 ≤ g) (hi : g < 1024) (lim : k ≤ 16777216)
    (eff : doneWalk s 1 g v) : MarkInv k j v := by
  obtain ⟨gs,m,_⟩ := h.flags
  have keep := eff.1
  have low := insert_low lo hi m eff
  exact ⟨⟨(keep .x9 (by decide)).trans h.trap,(keep .x15 (by decide)).trans h.out,
      (keep .x16 (by decide)).trans h.size,(keep .x18 (by decide)).trans h.start,
      h.loaded.move lim eff.2.1⟩,(keep .x3 (by decide)).trans h.tag,(keep .x1 (by decide)).trans h.ptr,
      (keep .x2 (by decide)).trans h.left,⟨_,low,fun _ => List.cons_ne_nil _ _⟩⟩

theorem moved {s v : MachineState} {k j g : Nat} (h : MarkInv k j s) (sh : Short j s)
    (lo : 512 ≤ g) (hi : g < 1024) (lim : k ≤ 16777216)
    (eff : doneWalk s 1 g v) : MarkInv k j v ∧ Short (j+1) v := by
  obtain ⟨gs,m,le,_⟩ := sh
  exact ⟨moved_inv h lo hi lim eff,
    ⟨_,insert_low lo hi m eff,by rw [List.length_cons]; omega,fun _ => List.cons_ne_nil _ _⟩⟩

theorem walk_group {s : MachineState} {k j : Nat} (pc : At 17 s) (h : MarkInv k j s)
    (sh : Short j s) (hi : regs s .x4 < 512) (lim : k ≤ 16777216) :
    Seg s 3 0 (fun t => At 20 t ∧ MarkInv k j t ∧ Short (j+1) t) := by
  have v := walkF_effect 1 s (regs s .x4 + 512) 512 (by omega) (by omega) (by omega)
    (by decide) le_rfl (by omega) h.tag
  have run := straight pc walkF_code v.1
  rw [(walkF_len 1 512).2,(walkF_len 1 512).1] at run
  apply run.imp
  rintro _ ⟨pc',rfl⟩
  exact ⟨pc',moved h sh (by omega) (by omega) lim v.2⟩

theorem addr8 (j : Nat) :
    w (17179869184+8*j) + signExtend12 8 = w (17179869184+8*(j+1)) := by
  change w (17179869184+8*j) + w 8 = _
  unfold w
  rw [BitVec.ofNat_add_ofNat,show 17179869184+8*j+8 = 17179869184+8*(j+1) by omega]

theorem sub1 (k j : Nat) (lt : j < k) (_lim : k ≤ 16777216) :
    w (k-j) + signExtend12 4095 = w (k-(j+1)) := by
  rw [show k-j = k-(j+1)+1 by omega]
  unfold w
  rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
    show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 by rfl,BitVec.add_zero]

theorem bump_group {s : MachineState} {k j : Nat} (pc : At 20 s) (h : MarkInv k j s)
    (seen : Short (j+1) s) (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun v => At 21 v ∧ MarkInv k (j+1) v ∧ Short (j+1) v) := by
  have ok : linearOK s bumpE := by
    simp only [bumpE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pc bumpE_code ok).imp
  rintro _ ⟨pc',rfl⟩
  refine ⟨pc',⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,?_,h.left,?_⟩,?_⟩
  · exact (congrArg (· + signExtend12 8) h.ptr).trans (addr8 j)
  · obtain ⟨gs,g,_,ne⟩ := seen; exact ⟨gs,g,ne⟩
  · obtain ⟨gs,g,le,ne⟩ := seen; exact ⟨gs,g,le,ne⟩

theorem latch_mark {s : MachineState} {k j : Nat} (pc : At 21 s) (h : MarkInv k j s)
    (sh : Short j s) (lt : j ≤ k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At (if j=k then 22 else 15) t ∧ MarkInv k j t ∧ Short j t) := by
  apply ord (i := .BNE .x1 .x2 8168) (t := execInstrBr s (.BNE .x1 .x2 8168))
    pc rfl (by simp) rfl rfl (by decide)
  have eq : s.getReg .x1 = s.getReg .x2 ↔ j=k := by
    rw [h.ptr,h.left]
    constructor
    · intro e
      have he := congrArg BitVec.toNat e
      simp only [w,BitVec.toNat_ofNat,two_pow_64] at he; omega
    · intro e; rw [e]
  have keep (x : Word) : MarkInv k j (s.setPC x) := by
    obtain ⟨g,m,ne⟩ := h.flags
    exact ⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨g,m,ne⟩⟩
  have keepS (x : Word) : Short j (s.setPC x) := by
    obtain ⟨g,m,le,ne⟩ := sh
    exact ⟨g,m,le,ne⟩
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases same : j=k
  · subst j; simp only [not_true_eq_false,↓reduceIte]
    exact ⟨pc_next pc (by decide),keep _,keepS _⟩
  · simp only [same,not_false_eq_true,↓reduceIte]
    exact ⟨pc_branch pc (signExtend13 8168) rfl rfl,keep _,keepS _⟩

theorem mark_loop (r j k : Nat) (e : j+(r+1)=k) (lim : k ≤ 16777216)
    (s : MachineState) (pc : At 15 s) (h : MarkInv k j s) (sh : Short j s) :
    Seg s (7*(r+1)) 0 (fun v => At 22 v ∧ MarkInv k k v ∧ Short k v) := by
  induction r generalizing j s with
  | zero =>
    refine (load_group pc h sh (by omega) lim).bind (a := 5) (b := 0) ?_
    rintro v ⟨a,b,sv,c⟩
    refine (walk_group a b sv c lim).bind (a := 2) (b := 0) ?_
    rintro n ⟨an,bn,sn⟩
    refine (bump_group an bn sn (by omega) lim).bind (a := 1) (b := 0) ?_
    rintro t ⟨at',bt,st⟩
    have u := latch_mark at' bt st (by omega) lim
    rw [ite_eq_left e,e] at u
    exact u
  | succ r ih =>
    rw [show 7*(r.succ+1) = 2+(3+(1+(1+(7*(r+1))))) by omega]
    refine (load_group pc h sh (by omega) lim).bind (a := 3+(1+(1+(7*(r+1))))) (b := 0) ?_
    rintro v ⟨a,b,sv,c⟩
    refine (walk_group a b sv c lim).bind (a := 1+(1+(7*(r+1)))) (b := 0) ?_
    rintro n ⟨an,bn,sn⟩
    refine (bump_group an bn sn (by omega) lim).bind (a := 1+(7*(r+1))) (b := 0) ?_
    rintro t ⟨at',bt,st⟩
    refine (latch_mark at' bt st (by omega) lim).bind (a := 7*(r+1)) (b := 0) ?_
    rintro z ⟨az,bz,sz⟩
    rw [ite_eq_right (show j+1 ≠ k by omega)] at az
    exact ih (j+1) (by omega) z az bz sz

theorem derive_all {s : MachineState} {k : Nat} (pc : At 22 s) (h : MarkInv k k s)
    (sh : Short k s) (pos : 0 < k) (lim : k ≤ 16777216) :
    Seg s 122 0 (fun v => At 144 v ∧ Base k v ∧ ∃ g, g.length ≤ k ∧ WMarks v g) := by
  obtain ⟨gs,m,le,ne⟩ := sh
  obtain ⟨ok,base,full,_⟩ := derived h.toBase m lim
  have run := straight pc fill_code ok
  rw [fill_len.2,fill_len.1] at run
  apply run.imp
  rintro _ ⟨pc',rfl⟩
  exact ⟨pc',base,gs,le,full.marks (ne pos)⟩

theorem marked (d : TD) (p : Positions) (pos : 0 < p.card) (lim : p.card ≤ 16777216) :
    Seg (init d p) (130 + 7*p.card) 0
      (fun v => At 144 v ∧ Base p.card v ∧ ∃ g, g.length ≤ p.card ∧ WMarks v g) := by
  rw [show 130+7*p.card = 8+(7*p.card+122) by omega]
  refine (begin_mark d p pos lim).bind (a := 7*p.card+122) (b := 0) ?_
  rintro n ⟨a,b,sn⟩
  have h := mark_loop (p.card-1) 0 p.card (by omega) lim n a b sn
  rw [Nat.sub_add_cancel pos] at h
  refine h.bind (a := 122) (b := 0) ?_
  rintro v ⟨av,bv,sv⟩
  exact derive_all av bv sv pos lim

end C19B.Op
