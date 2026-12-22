import CommitGolfCandidate.C19B.OpenMark

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000
set_option Elab.async false

/-! Iterate over the actual ABI index memory, with no assumptions on trapdoor bytes. -/

theorem Loaded.move {k : Nat} {s t : MachineState} (src : Loaded s k)
    (lim : k ≤ 16777216) (hi : high s t) : Loaded t k := by
  intro j lt
  unfold MachineState.getMem
  rw [hi _ (by rw [BitVec.toNat_ofNat,two_pow_64]; omega)]
  exact src j lt

theorem moved {s v : MachineState} {k j g : Nat} (h : MarkInv k j s)
    (lo : 512 ≤ g) (hi : g < 1024) (lim : k ≤ 16777216)
    (eff : doneWalk s 9 g v) : MarkInv k j v := by
  obtain ⟨gs,m⟩ := h.flags
  have keep := eff.1
  exact ⟨⟨(keep .x9 (by decide)).trans h.trap,(keep .x15 (by decide)).trans h.out,
      (keep .x16 (by decide)).trans h.size,(keep .x18 (by decide)).trans h.start,
      h.loaded.move lim eff.2.1⟩,(keep .x3 (by decide)).trans h.tag,(keep .x1 (by decide)).trans h.ptr,
      (keep .x2 (by decide)).trans h.left,⟨_,insert_group lo hi m eff⟩⟩

theorem walk_group {s : MachineState} {k j : Nat} (pc : At 14 s) (h : MarkInv k j s)
    (lo : 512 ≤ regs s .x4) (hi : regs s .x4 < 1024) (lim : k ≤ 16777216) :
    Seg s 19 0 (fun t => At 33 t ∧ MarkInv k j t) := by
  have v := walk_effect 9 s _ hi rfl h.tag
  have run := straight pc walk_code v.1
  rw [(walk_len 9).2,(walk_len 9).1] at run
  apply run.imp
  rintro _ ⟨pc',rfl⟩
  exact ⟨pc',moved h lo hi lim v.2⟩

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

theorem bump_group {s : MachineState} {k j : Nat} (pc : At 33 s) (h : MarkInv k j s)
    (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun v => At 34 v ∧ MarkInv k (j+1) v) := by
  have ok : linearOK s bumpE := by
    simp only [bumpE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pc bumpE_code ok).imp
  rintro _ ⟨pc',rfl⟩
  refine ⟨pc',⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,?_,h.left,?_⟩⟩
  · exact (congrArg (· + signExtend12 8) h.ptr).trans (addr8 j)
  · obtain ⟨gs,g⟩ := h.flags; exact ⟨gs,g⟩

theorem latch_mark {s : MachineState} {k j : Nat} (pc : At 34 s) (h : MarkInv k j s)
    (lt : j ≤ k) (lim : k ≤ 16777216) :
    Seg s 1 0 (fun t => At (if j=k then 35 else 11) t ∧ MarkInv k j t) := by
  apply ord (i := .BNE .x1 .x2 8100) (t := execInstrBr s (.BNE .x1 .x2 8100))
    pc rfl (by simp) rfl rfl (by decide)
  have eq : s.getReg .x1 = s.getReg .x2 ↔ j=k := by
    rw [h.ptr,h.left]
    constructor
    · intro e
      have he := congrArg BitVec.toNat e
      simp only [w,BitVec.toNat_ofNat,two_pow_64] at he; omega
    · intro e; rw [e]
  have keep (x : Word) : MarkInv k j (s.setPC x) := by
    obtain ⟨g,m⟩ := h.flags
    exact ⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨g,m⟩⟩
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases same : j=k
  · subst j; simp only [not_true_eq_false,↓reduceIte]
    exact ⟨pc_next pc (by decide),keep _⟩
  · simp only [same,not_false_eq_true,↓reduceIte]
    exact ⟨pc_branch pc (signExtend13 8100) rfl rfl,keep _⟩

/-- The padding word after the loop, executed once. -/
theorem pad_mark {s : MachineState} {k : Nat} (pc : At 35 s) (h : MarkInv k k s) :
    Seg s 1 0 (fun v => At 36 v ∧ MarkInv k k v) := by
  have ok : linearOK s padE := by
    simp only [padE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straight pc padE_code ok).imp
  rintro _ ⟨pc',rfl⟩
  obtain ⟨gs,g⟩ := h.flags
  exact ⟨pc',⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨gs,g⟩⟩⟩

theorem mark_loop (r j k : Nat) (e : j+(r+1)=k) (lim : k ≤ 16777216)
    (s : MachineState) (pc : At 11 s) (h : MarkInv k j s) :
    Seg s (24*(r+1)+1) 0 (fun v => At 36 v ∧ MarkInv k k v) := by
  induction r generalizing j s with
  | zero =>
    refine (load_group pc h (by omega) lim).bind (a := 22) (b := 0) ?_
    rintro v ⟨a,b,c,d⟩
    refine (walk_group a b c d lim).bind (a := 3) (b := 0) ?_
    rintro n ⟨an,bn⟩
    refine (bump_group an bn (by omega) lim).bind (a := 2) (b := 0) ?_
    rintro t ⟨at',bt⟩
    have u := latch_mark at' bt (by omega) lim
    rw [ite_eq_left e,e] at u
    refine u.bind (a := 1) (b := 0) ?_
    rintro z ⟨az,bz⟩
    exact pad_mark az bz
  | succ r ih =>
    rw [show 24*(r.succ+1)+1 = 3+(19+(1+(1+(24*(r+1)+1)))) by omega]
    refine (load_group pc h (by omega) lim).bind (a := 19+(1+(1+(24*(r+1)+1)))) (b := 0) ?_
    rintro v ⟨a,b,c,d⟩
    refine (walk_group a b c d lim).bind (a := 1+(1+(24*(r+1)+1))) (b := 0) ?_
    rintro n ⟨an,bn⟩
    refine (bump_group an bn (by omega) lim).bind (a := 1+(24*(r+1)+1)) (b := 0) ?_
    rintro t ⟨at',bt⟩
    refine (latch_mark at' bt (by omega) lim).bind (a := 24*(r+1)+1) (b := 0) ?_
    rintro z ⟨az,bz⟩
    rw [ite_eq_right (show j+1 ≠ k by omega)] at az
    exact ih (j+1) (by omega) z az bz

theorem marked (d : TD) (p : Positions) (pos : 0 < p.card) (lim : p.card ≤ 16777216) :
    Seg (init d p) (7 + (24*p.card+1)) 0 (fun v => At 36 v ∧ Base p.card v ∧ ∃ g, Marks v g) := by
  refine (begin_mark d p pos lim).bind (a := 24*p.card+1) (b := 0) ?_
  rintro n ⟨a,b⟩
  have h := mark_loop (p.card-1) 0 p.card (by omega) lim n a b
  rw [Nat.sub_add_cancel pos] at h
  exact h.imp (fun _ r => ⟨r.1,r.2.toBase,r.2.flags⟩)

end C19B.Op
