import CommitGolfCandidate.C7Exec

/-! # C7: runs, calls and control transfers of the frozen check image

All lemmas are stated for `dstep`/`dstepN` (C7Trace) over the official check image and
conclude a `Sim` (C7Exec) for the resulting state. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.Sampling TwoPermutationPrototype.RV64
open TwoPermutationPrototype.RV64.C3Leaves (c3_read_compression compression_write_memory
  oracle_input_compression_on)

set_option autoImplicit false

/-! ### Reachability -/

/-- `d` is reached from `c` in some number of official steps. -/
def Steps (oracle : Oracle) (c d : Cfg) : Prop := ∃ k, dstepN oracle img k c = some d

/-- `d` is reached from `c` in at least one official step. -/
def Steps1 (oracle : Oracle) (c d : Cfg) : Prop := ∃ k, 0 < k ∧ dstepN oracle img k c = some d

theorem Steps.refl (oracle : Oracle) (c : Cfg) : Steps oracle c c := ⟨0, rfl⟩

theorem Steps.trans {oracle : Oracle} {c d e : Cfg} (h1 : Steps oracle c d) (h2 : Steps oracle d e) :
    Steps oracle c e := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by rw [dstepN_add, hm, Option.bind_some, hn]⟩

theorem Steps1.of_step {oracle : Oracle} {c d : Cfg} (h : dstep oracle img c = some d) : Steps1 oracle c d :=
  ⟨1, by omega, by rw [dstepN_one, h]⟩

theorem Steps1.trans {oracle : Oracle} {c d e : Cfg} (h1 : Steps1 oracle c d) (h2 : Steps oracle d e) :
    Steps1 oracle c e := by
  obtain ⟨m, hm0, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by omega, by rw [dstepN_add, hm, Option.bind_some, hn]⟩

theorem Steps.trans1 {oracle : Oracle} {c d e : Cfg} (h1 : Steps oracle c d) (h2 : Steps1 oracle d e) :
    Steps1 oracle c e := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn0, hn⟩ := h2
  exact ⟨m + n, by omega, by rw [dstepN_add, hm, Option.bind_some, hn]⟩

theorem Steps1.steps {oracle : Oracle} {c d : Cfg} (h : Steps1 oracle c d) : Steps oracle c d :=
  let ⟨k, _, hk⟩ := h; ⟨k, hk⟩

/-! ### Code -/

/-- The check image holds `ops` at words `k, k+1, …`. -/
def CodeAt (k : Nat) (ops : List Instr) : Prop := ∀ i < ops.length, C6.prog.getD (k + i) .ECALL = ops.getD i .ECALL

theorem prog_A (i : Nat) (h : i < 951) : C6.prog.getD (4879 + i) .ECALL = C6.Data.progA.getD i .ECALL := by
  unfold C6.prog
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (by rw [C6.progB_length]; omega), C6.progB_length, show 4879 + i - 4879 = i by omega]

/-- A table-region slice of the code, checked by the kernel as a list equation. -/
theorem codeAt_A {m : Nat} {ops : List Instr} (h : (C6.Data.progA.drop m).take ops.length = ops)
    (hm : m + ops.length ≤ 951) : CodeAt (4879 + m) ops := by
  intro i hi
  rw [Nat.add_assoc, prog_A _ (by omega), ← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem codeAt_get {k : Nat} {ops : List Instr} (h : CodeAt k ops) {i : Nat} (hi : i < ops.length) :
    C6.prog.getD (k + i) .ECALL = ops.getD i .ECALL := h i hi

/-! ### Pc arithmetic -/

theorem pc_next {p : Word} {k : Nat} (h : p.toNat = 4096 + 4 * k) (hk : k < 5830) :
    (p + 4).toNat = 4096 + 4 * (k + 1) := by
  rw [BitVec.toNat_add, h]
  show (4096 + 4 * k + 4) % 18446744073709551616 = _
  omega

theorem pc_fwd {p x : Word} {k d : Nat} (h : p.toNat = 4096 + 4 * k) (hx : x.toNat = 4 * d)
    (hb : k + d < 5830) : (p + x).toNat = 4096 + 4 * (k + d) := by
  rw [BitVec.toNat_add, h, hx]
  show (4096 + 4 * k + 4 * d) % 18446744073709551616 = _
  omega

theorem pc_back {p x : Word} {k d : Nat} (h : p.toNat = 4096 + 4 * k) (hx : x.toNat = 18446744073709551616 - 4 * d)
    (hd : d ≤ k) (hk : k < 5830) : (p + x).toNat = 4096 + 4 * (k - d) := by
  rw [BitVec.toNat_add, h, hx]
  show (4096 + 4 * k + (18446744073709551616 - 4 * d)) % 18446744073709551616 = _
  omega

/-! ### One step -/

theorem fetch_at {st : MachineState} {k : Nat} {i : Instr} (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830)
    (hi : C6.prog.getD k .ECALL = i) : fetch img st = some (.base i) := by
  rw [← hi]; exact C6.fetch_check st k hk hpc

theorem ordinary_straight (st : MachineState) {i : Instr} (hS : Straight i = true) :
    ordinaryStep st (.base i) = if memoryArgumentsValid st i then some (execInstrBr st i) else none := by
  cases i <;> first | rfl | exact absurd hS (by simp [Straight])

theorem dstep_straight (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat} {i : Instr}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = i)
    (hS : Straight i = true) (hv : avalid a i) :
    dstep oracle img (st, rows) = some (execInstrBr st i, rows) := by
  apply dstep_ord (fetch_at hpc hk hi) (straight_ne hS)
  rw [ordinary_straight st hS, valid_of hs hS hv]
  rfl

/-! ### Straight runs -/

def arun (a : AS) (ops : List Instr) : AS := ops.foldl astep a

def AValid (a : AS) : List Instr → Prop
  | [] => True
  | i :: is => avalid a i ∧ AValid (astep a i) is

theorem arun_nil (a : AS) : arun a [] = a := rfl
theorem arun_cons (a : AS) (i : Instr) (is : List Instr) : arun a (i :: is) = arun (astep a i) is := rfl

theorem run_abs (oracle : Oracle) : ∀ (ops : List Instr) (st : MachineState) (a : AS) (rows : List PublicRow)
    (k : Nat), Sim st a → AValid a ops → ops.all Straight = true → CodeAt k ops → k + ops.length ≤ 5830 →
    st.pc.toNat = 4096 + 4 * k →
    ∃ st', dstepN oracle img ops.length (st, rows) = some (st', rows) ∧ Sim st' (arun a ops) ∧
      st'.pc.toNat = 4096 + 4 * (k + ops.length)
  | [], st, a, rows, k, hs, _, _, _, _, hpc => ⟨st, rfl, hs, by simpa using hpc⟩
  | i :: is, st, a, rows, k, hs, hv, hS, hc, hk, hpc => by
    have hS' : Straight i = true ∧ is.all Straight = true := by simpa using hS
    have hi : C6.prog.getD k .ECALL = i := by simpa using hc 0 (by simp)
    have hk' : k + 1 + is.length ≤ 5830 := by simp at hk; omega
    have h1 := dstep_straight oracle (rows := rows) hs hpc (by omega) hi hS'.1 hv.1
    have hpc' : (execInstrBr st i).pc.toNat = 4096 + 4 * (k + 1) := by
      rw [straight_pc hS'.1]; exact pc_next hpc (by omega)
    have hc' : CodeAt (k + 1) is := fun j hj => by
      have := hc (j + 1) (by simp; omega)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      simpa using this
    obtain ⟨st', e, hs', hpc''⟩ := run_abs oracle is _ _ rows (k + 1) (sim_step hs hS'.1 hv.1) hv.2 hS'.2 hc' hk' hpc'
    refine ⟨st', ?_, hs', by rw [hpc'']; simp; omega⟩
    rw [List.length_cons, dstepN, h1, Option.bind_some, e]

/-- A straight run as reachability. -/
theorem run_steps (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat}
    (hs : Sim st a) (hv : AValid a ops) (hS : ops.all Straight = true) (hc : CodeAt k ops)
    (hk : k + ops.length ≤ 5830) (hpc : st.pc.toNat = 4096 + 4 * k) :
    ∃ st', Steps oracle (st, rows) (st', rows) ∧ Sim st' (arun a ops) ∧
      st'.pc.toNat = 4096 + 4 * (k + ops.length) := by
  obtain ⟨st', e, h1, h2⟩ := run_abs oracle ops st a rows k hs hv hS hc hk hpc
  exact ⟨st', ⟨_, e⟩, h1, h2⟩

/-! ### Oracle calls -/

theorem window_congr {n : Nat} {st : MachineState} {M : Memory} (h : MEq st M) {src : Nat} (hb : src + n ≤ 2 ^ 33) :
    (window (memoryView st) src : Words n) = window M src := by
  funext i
  simp only [window]
  exact h _ (by omega)

theorem writeBits_pc {bits : Nat} (st : MachineState) (ad : Word) (y : BitVec bits) :
    (writeBits st ad y).pc = st.pc + 4 := rfl

/-- One compression `ECALL`: the recorded row and the reply in the abstract memory. -/
theorem call_comp (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k src dst : Nat}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = .ECALL)
    (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress src) (h11 : a.get .x11 = 64)
    (h12 : a.get .x12 = wordAddress dst) (h13 : a.get .x13 = 0) (bs : src + 8 ≤ 2 ^ 33) (bd : dst + 4 ≤ 2 ^ 33) :
    ∃ st', dstep oracle img (st, rows) = some (st', rows ++ [.compression (packWords8 (window a.m src))
        (oracle.compression (packWords8 (window a.m src)))]) ∧
      Sim st' ⟨a.r, writeWindow a.m dst (digestWords (oracle.compression (packWords8 (window a.m src))))⟩ ∧
      st'.pc.toNat = 4096 + 4 * (k + 1) := by
  have hq := oracle_input_compression_on st src dst (by omega) (by omega) ((hs.1 _).trans h10) ((hs.1 _).trans h12)
    ((hs.1 _).trans h11) ((hs.1 _).trans h13)
  rw [c3_read_compression, window_congr hs.2 bs] at hq
  have hd := dstep_call (oracle := oracle) (rows := rows) (fetch_at hpc hk hi) ((hs.1 _).trans h5) hq
  refine ⟨_, hd.trans (by rw [(hs.1 _).trans h12]; rfl), ⟨fun r => ?_, fun w hw => ?_⟩, ?_⟩
  · show (writeBits st (wordAddress dst) _).getReg r = _
    rw [writeBits_register]; exact hs.1 r
  · refine (compression_write_memory st dst w (oracle.compression (packWords8 (window a.m src))) bd hw).trans ?_
    show _ = writeWindow a.m dst (digestWords (oracle.compression (packWords8 (window a.m src)))) w
    unfold writeWindow
    split
    · rfl
    · exact hs.2 w hw
  · show (writeBits st (wordAddress dst) _).pc.toNat = _
    rw [writeBits_pc]; exact pc_next hpc hk

/-- One permutation `ECALL`. -/
theorem call_perm (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k src dst : Nat}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = .ECALL)
    (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress src) (h11 : a.get .x11 = 200)
    (h12 : a.get .x12 = wordAddress dst) (h13 : a.get .x13 = 1) (bs : src + 25 ≤ 2 ^ 33) (bd : dst + 25 ≤ 2 ^ 33) :
    ∃ st', dstep oracle img (st, rows) = some (st', rows ++ [.permutation (packBuffer (window a.m src))
        (oracle.permutation (packBuffer (window a.m src)))]) ∧
      Sim st' ⟨a.r, writeWindow a.m dst (replyWords (oracle.permutation (packBuffer (window a.m src))))⟩ ∧
      st'.pc.toNat = 4096 + 4 * (k + 1) := by
  have hq := oracle_input_permutation st src dst bs bd ((hs.1 _).trans h10) ((hs.1 _).trans h12)
    ((hs.1 _).trans h11) ((hs.1 _).trans h13)
  rw [window_congr hs.2 bs] at hq
  have hd := dstep_call (oracle := oracle) (rows := rows) (fetch_at hpc hk hi) ((hs.1 _).trans h5) hq
  refine ⟨_, hd.trans (by rw [(hs.1 _).trans h12]; rfl), ⟨fun r => ?_, fun w hw => ?_⟩, ?_⟩
  · show (writeBits st (wordAddress dst) _).getReg r = _
    rw [writeBits_register]; exact hs.1 r
  · refine (permutation_write_memory st dst w (oracle.permutation (packBuffer (window a.m src))) bd hw).trans ?_
    show _ = writeWindow a.m dst (replyWords (oracle.permutation (packBuffer (window a.m src)))) w
    unfold writeWindow
    split
    · rfl
    · exact hs.2 w hw
  · show (writeBits st (wordAddress dst) _).pc.toNat = _
    rw [writeBits_pc]; exact pc_next hpc hk

/-! ### Control transfers -/

theorem sim_setPC {st : MachineState} {a : AS} (h : Sim st a) (p : Word) : Sim (st.setPC p) a :=
  ⟨fun r => (MachineState.getReg_setPC).trans (h.1 r), h.2.setPC p⟩

theorem dstep_beq (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat} {r1 r2 : Reg}
    {off : BitVec 13} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830)
    (hi : C6.prog.getD k .ECALL = .BEQ r1 r2 off) :
    dstep oracle img (st, rows) =
      some (st.setPC (if a.get r1 == a.get r2 then st.pc + signExtend13 off else st.pc + 4), rows) := by
  apply dstep_ord (fetch_at hpc hk hi) (by simp)
  show (if memoryArgumentsValid st (.BEQ r1 r2 off) then some (execInstrBr st (.BEQ r1 r2 off)) else none) = _
  rw [show memoryArgumentsValid st (.BEQ r1 r2 off) = true from rfl]
  simp only [↓reduceIte, execInstrBr, hs.1]
  split <;> rfl

theorem dstep_bne (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat} {r1 r2 : Reg}
    {off : BitVec 13} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830)
    (hi : C6.prog.getD k .ECALL = .BNE r1 r2 off) :
    dstep oracle img (st, rows) =
      some (st.setPC (if a.get r1 != a.get r2 then st.pc + signExtend13 off else st.pc + 4), rows) := by
  apply dstep_ord (fetch_at hpc hk hi) (by simp)
  show (if memoryArgumentsValid st (.BNE r1 r2 off) then some (execInstrBr st (.BNE r1 r2 off)) else none) = _
  rw [show memoryArgumentsValid st (.BNE r1 r2 off) = true from rfl]
  simp only [↓reduceIte, execInstrBr, hs.1]
  split <;> rfl

theorem dstep_bltu (oracle : Oracle) {st : MachineState} {a : AS} {rows : List PublicRow} {k : Nat} {r1 r2 : Reg}
    {off : BitVec 13} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830)
    (hi : C6.prog.getD k .ECALL = .BLTU r1 r2 off) :
    dstep oracle img (st, rows) =
      some (st.setPC (if BitVec.ult (a.get r1) (a.get r2) then st.pc + signExtend13 off else st.pc + 4), rows) := by
  apply dstep_ord (fetch_at hpc hk hi) (by simp)
  show (if memoryArgumentsValid st (.BLTU r1 r2 off) then some (execInstrBr st (.BLTU r1 r2 off)) else none) = _
  rw [show memoryArgumentsValid st (.BLTU r1 r2 off) = true from rfl]
  simp only [↓reduceIte, execInstrBr, hs.1]
  split <;> rfl

theorem dstep_jal (oracle : Oracle) {st : MachineState} {rows : List PublicRow} {k : Nat} {off : BitVec 21}
    (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5830) (hi : C6.prog.getD k .ECALL = .JAL .x0 off) :
    dstep oracle img (st, rows) = some (st.setPC (st.pc + signExtend21 off), rows) := by
  apply dstep_ord (fetch_at hpc hk hi) (by simp)
  show (if memoryArgumentsValid st (.JAL .x0 off) then some (execInstrBr st (.JAL .x0 off)) else none) = _
  rw [show memoryArgumentsValid st (.JAL .x0 off) = true from rfl]
  rfl

end CommitGolfCandidate.C7
