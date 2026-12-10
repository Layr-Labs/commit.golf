import CommitGolfCandidate.C9CCode
import CommitGolfCandidate.C7Run

/-! # C9: running the commit image under the official semantics

`Runs s n c q t`: from `s`, the official `execute` of our commit image takes exactly `n` steps,
charges `c` cycles and `q` public calls, and its intermediate state is distributed as the oracle
computation `t` (which makes exactly the image's queries). `Runs.bind` composes runs; the step rules
are the official ordinary step (`runs_straight1`, through C7's abstract machine `AS`/`Sim`, which
carries registers and memory and decides the access checks) and the official compression `ECALL`
(`runs_call`). Everything is stated against `packedWideCommitImage`, i.e. the official artifact's
commit image. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq Straight avalid astep ea ea_sim sim_step valid_of straight_pc
  ordinary_straight AValid arun)
open R1bParents (ip)
open TwoPermutationPrototype.Sampling (digestWords)
open TwoPermutationPrototype.RV64.C3Leaves (compression_write_memory execute_compression_on)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev img : Image := packedWideCommitImage

theorem charge2 (r : Execution) (a b c d : Nat) : (r.charge a b).charge c d = r.charge (c + a) (d + b) := by
  cases r; simp only [Execution.charge, Execution.mk.injEq, true_and]; omega

theorem charge0 (r : Execution) : r.charge 0 0 = r := by
  cases r; simp only [Execution.charge, Nat.zero_add]

theorem ip_succ (k : Nat) : ip (k + 1) = ip k + 4 := by
  unfold ip
  rw [show 4096 + 4 * (k + 1) = 4096 + 4 * k + 4 by omega, BitVec.ofNat_add]
  rfl

theorem ip_add (k d : Nat) : ip (k + d) = ip k + BitVec.ofNat 64 (4 * d) := by
  unfold ip
  rw [show 4096 + 4 * (k + d) = 4096 + 4 * k + 4 * d by omega, BitVec.ofNat_add]

/-- The official execution of our commit image from `s` is `t` followed by the rest, with exactly
`n` steps, `c` cycles and `q` public calls in between. -/
def Runs (s : MachineState) (n c q : Nat) (t : OracleComp World MachineState) : Prop :=
  ∀ fuel, execute img (n + fuel) s true =
    (do let u ← t; let r ← execute img fuel u true; return r.charge c q)

theorem Runs.refl (s : MachineState) : Runs s 0 0 0 (pure s) := by
  intro fuel
  simp only [Nat.zero_add, pure_bind, charge0, bind_pure]

theorem Runs.bind {s : MachineState} {n1 c1 q1 n2 c2 q2 : Nat} {t1 : OracleComp World MachineState}
    {t2 : MachineState → OracleComp World MachineState}
    (h1 : Runs s n1 c1 q1 t1) (h2 : ∀ u ∈ support t1, Runs u n2 c2 q2 (t2 u)) :
    Runs s (n1 + n2) (c1 + c2) (q1 + q2) (t1 >>= t2) := by
  intro fuel
  rw [show n1 + n2 + fuel = n1 + (n2 + fuel) by omega, h1 (n2 + fuel), bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro u hu
  rw [h2 u hu fuel]
  simp only [bind_assoc, pure_bind, charge2]

theorem Runs.congr {s : MachineState} {n c q n' c' q' : Nat} {t t' : OracleComp World MachineState}
    (h : Runs s n c q t) (hn : n = n') (hc : c = c') (hq : q = q') (ht : t = t') : Runs s n' c' q' t' := by
  subst hn hc hq ht; exact h

/-! ### Straight instructions -/

/-- Straight one-cycle instructions (every straight instruction but `MUL`). -/
def Cheap : Instr → Bool
  | .MUL .. => false
  | i => Straight i

theorem cheap_straight {i : Instr} (h : Cheap i = true) : Straight i = true := by
  cases i <;> simp_all [Cheap]

theorem cheap_cycles {i : Instr} (h : Cheap i = true) : instructionCycles (.base i) = 1 := by
  cases i <;> simp_all [Cheap, Straight, instructionCycles]

theorem runs_straight1 (st : MachineState) (a : AS) (k : Nat) (op : Instr) (hs : Sim st a) (code : At k op)
    (kb : k < 262071) (pc : st.pc = ip k) (cheap : Cheap op = true) (hv : avalid a op) :
    Runs st 1 1 0 (pure (execInstrBr st op)) ∧ Sim (execInstrBr st op) (astep a op) ∧
      (execInstrBr st op).pc = ip (k + 1) := by
  have hS := cheap_straight cheap
  have f := fetch_at st k op kb pc code
  have step : ordinaryStep st (.base op) = some (execInstrBr st op) := by
    rw [ordinary_straight st hS, valid_of hs hS hv]; rfl
  refine ⟨fun fuel => ?_, sim_step hs hS hv, ?_⟩
  · rw [Nat.add_comm, execute_ordinary_step img (.base op) st _ fuel true f step, cheap_cycles cheap]
    simp only [pure_bind]
  · rw [straight_pc hS, pc, ip_succ]

theorem codeAt_cons {k : Nat} {op : Instr} {ops : List Instr} (h : CodeAt k (op :: ops)) :
    At k op ∧ CodeAt (k + 1) ops := by
  refine ⟨by simpa using h ⟨0, by simp⟩, fun i => ?_⟩
  have := h ⟨i.val + 1, by simp⟩
  simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem runs_ops : ∀ (ops : List Instr) (st : MachineState) (a : AS) (k : Nat),
    Sim st a → AValid a ops → ops.all Cheap = true → CodeAt k ops → k + ops.length ≤ 262071 →
    st.pc = ip k →
    Runs st ops.length ops.length 0 (pure (ops.foldl execInstrBr st)) ∧
      Sim (ops.foldl execInstrBr st) (arun a ops) ∧ (ops.foldl execInstrBr st).pc = ip (k + ops.length)
  | [], st, a, k, hs, _, _, _, _, pc => ⟨Runs.refl st, hs, by simpa using pc⟩
  | op :: ops, st, a, k, hs, hv, hc, code, kb, pc => by
    obtain ⟨c0, cT⟩ := codeAt_cons code
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [List.length_cons] at kb
    obtain ⟨r1, s1, p1⟩ := runs_straight1 st a k op hs c0 (by omega) pc hc.1 hv.1
    obtain ⟨r2, s2, p2⟩ := runs_ops ops _ _ (k + 1) s1 hv.2 hc.2 cT (by omega) p1
    refine ⟨?_, s2, by simp only [List.foldl_cons, List.length_cons]; rw [p2]; congr 1; omega⟩
    have := Runs.bind r1 (t2 := fun u => pure (ops.foldl execInstrBr u)) (fun u hu => by
      simp only [support_pure, Set.mem_singleton_iff] at hu; subst hu; exact r2)
    refine this.congr (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) rfl ?_
    simp only [pure_bind, List.foldl_cons]

/-! ### The compression call -/

/-- The official compression `ECALL` at `s`: query the 64 bytes at `a0`, write the reply at `a2`. -/
def cq (s : MachineState) : OracleComp World MachineState := do
  let v ← World.query (.inr (.inl (readBuffer s (s.getReg .x10).toNat 64)))
  pure (writeBits s (s.getReg .x12) v)

theorem cq_support {s u : MachineState} (h : u ∈ support (cq s)) :
    ∃ v : BitVec 256, u = writeBits s (s.getReg .x12) v := by
  simp only [cq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨v, _, rfl⟩ := h
  exact ⟨v, rfl⟩

theorem runs_call (st : MachineState) (a : AS) (k src dst : Nat) (hs : Sim st a) (code : At k .ECALL)
    (kb : k < 262071) (pc : st.pc = ip k) (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress src)
    (h11 : a.get .x11 = 64) (h12 : a.get .x12 = wordAddress dst) (h13 : a.get .x13 = 0)
    (bs : src + 8 ≤ 2 ^ 33) (bd : dst + 4 ≤ 2 ^ 33) :
    Runs st 1 8 1 (cq st) ∧ ∀ u ∈ support (cq st), ∃ v : BitVec 256,
      u = writeBits st (wordAddress dst) v ∧ Sim u ⟨a.r, writeWindow a.m dst (digestWords v)⟩ ∧
      u.pc = ip (k + 1) := by
  have f := fetch_at st k .ECALL kb pc code
  have e5 : st.getReg .x5 = 0 := (hs.1 _).trans h5
  have e10 : st.getReg .x10 = wordAddress src := (hs.1 _).trans h10
  have e11 : st.getReg .x11 = 64 := (hs.1 _).trans h11
  have e12 : st.getReg .x12 = wordAddress dst := (hs.1 _).trans h12
  have e13 : st.getReg .x13 = 0 := (hs.1 _).trans h13
  have srcN : (st.getReg .x10).toNat = 8 * src := by rw [e10]; exact word_address_value (by omega)
  refine ⟨fun fuel => ?_, fun u hu => ?_⟩
  · rw [Nat.add_comm, execute_compression_on img fuel st true src dst bs bd e10 e12 e5 e11 e13 f]
    unfold cq
    rw [srcN, e12]
    simp only [bind_assoc, pure_bind]
  · obtain ⟨v, rfl⟩ := cq_support hu
    rw [e12]
    refine ⟨v, rfl, ⟨fun r => ?_, fun w hw => ?_⟩, ?_⟩
    · rw [writeBits_register]; exact hs.1 r
    · refine (compression_write_memory st dst w v bd hw).trans ?_
      show _ = writeWindow a.m dst (digestWords v) w
      unfold writeWindow
      split
      · rfl
      · exact hs.2 w hw
    · rw [written_pc, pc, ip_succ]

/-- `c` consecutive compressions of the scratch (`a0 = a2 = 0`). -/
def cqs : Nat → MachineState → OracleComp World MachineState
  | 0, s => pure s
  | c + 1, s => cq s >>= cqs c

theorem runs_cqs : ∀ (c : Nat) (st : MachineState) (a : AS) (k : Nat), Sim st a →
    (∀ i < c, At (k + i) .ECALL) → k + c ≤ 262071 → st.pc = ip k →
    a.get .x5 = 0 → a.get .x10 = wordAddress 0 → a.get .x11 = 64 → a.get .x12 = wordAddress 0 →
    a.get .x13 = 0 →
    Runs st c (8 * c) c (cqs c st) ∧ ∀ u ∈ support (cqs c st), ∃ m, Sim u ⟨a.r, m⟩ ∧ u.pc = ip (k + c)
  | 0, st, a, k, hs, _, _, pc, _, _, _, _, _ => by
    refine ⟨Runs.refl st, fun u hu => ?_⟩
    simp only [cqs, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨a.m, hs, pc⟩
  | c + 1, st, a, k, hs, code, kb, pc, h5, h10, h11, h12, h13 => by
    obtain ⟨r1, post1⟩ := runs_call st a k 0 0 hs (by simpa using code 0 (by omega)) (by omega) pc
      h5 h10 h11 h12 h13 (by norm_num) (by norm_num)
    have step : ∀ u ∈ support (cq st), Runs u c (8 * c) c (cqs c u) ∧
        ∀ w ∈ support (cqs c u), ∃ m, Sim w ⟨a.r, m⟩ ∧ w.pc = ip (k + (c + 1)) := by
      intro u hu
      obtain ⟨v, _, su, pu⟩ := post1 u hu
      obtain ⟨r, post⟩ := runs_cqs c u ⟨a.r, writeWindow a.m 0 (digestWords v)⟩ (k + 1) su
        (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using code (i + 1) (by omega)) (by omega) pu
        h5 h10 h11 h12 h13
      refine ⟨r, fun w hw => ?_⟩
      obtain ⟨m, sw, pw⟩ := post w hw
      exact ⟨m, sw, by rw [pw]; congr 1; omega⟩
    refine ⟨(Runs.bind r1 (fun u hu => (step u hu).1)).congr (by omega) (by omega) (by omega) rfl, fun w hw => ?_⟩
    simp only [cqs, mem_support_bind_iff] at hw
    obtain ⟨u, hu, hw⟩ := hw
    exact (step u hu).2 w hw

/-! ### Runs with a postcondition -/

/-- `Runs` together with a property of every reachable intermediate state. -/
def Step (s : MachineState) (n c q : Nat) (t : OracleComp World MachineState) (P : MachineState → Prop) :
    Prop :=
  Runs s n c q t ∧ ∀ u ∈ support t, P u

theorem Step.bind {s : MachineState} {n1 c1 q1 n2 c2 q2 : Nat} {t1 : OracleComp World MachineState}
    {t2 : MachineState → OracleComp World MachineState} {P Q : MachineState → Prop}
    (h1 : Step s n1 c1 q1 t1 P) (h2 : ∀ u, P u → Step u n2 c2 q2 (t2 u) Q) :
    Step s (n1 + n2) (c1 + c2) (q1 + q2) (t1 >>= t2) Q := by
  refine ⟨Runs.bind h1.1 (fun u hu => (h2 u (h1.2 u hu)).1), fun w hw => ?_⟩
  simp only [mem_support_bind_iff] at hw
  obtain ⟨u, hu, hw⟩ := hw
  exact (h2 u (h1.2 u hu)).2 w hw

theorem Step.congr {s : MachineState} {n c q n' c' q' : Nat} {t : OracleComp World MachineState}
    {P : MachineState → Prop} (h : Step s n c q t P) (hn : n = n') (hc : c = c') (hq : q = q') :
    Step s n' c' q' t P := by
  subst hn hc hq; exact h

theorem Step.mono {s : MachineState} {n c q : Nat} {t : OracleComp World MachineState}
    {P Q : MachineState → Prop} (h : Step s n c q t P) (hPQ : ∀ u, P u → Q u) : Step s n c q t Q :=
  ⟨h.1, fun u hu => hPQ u (h.2 u hu)⟩

theorem Step.pure (s : MachineState) {P : MachineState → Prop} (h : P s) : Step s 0 0 0 (pure s) P := by
  refine ⟨Runs.refl s, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu; exact h

theorem step_ops (ops : List Instr) (st : MachineState) (a : AS) (k : Nat) (hs : Sim st a)
    (hv : AValid a ops) (hc : ops.all Cheap = true) (code : CodeAt k ops) (kb : k + ops.length ≤ 262071)
    (pc : st.pc = ip k) :
    Step st ops.length ops.length 0 (pure (ops.foldl execInstrBr st))
      (fun u => Sim u (arun a ops) ∧ u.pc = ip (k + ops.length)) := by
  obtain ⟨r, s, p⟩ := runs_ops ops st a k hs hv hc code kb pc
  refine ⟨r, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu; exact ⟨s, p⟩

theorem step_call (st : MachineState) (a : AS) (k src dst : Nat) (hs : Sim st a) (code : At k .ECALL)
    (kb : k < 262071) (pc : st.pc = ip k) (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress src)
    (h11 : a.get .x11 = 64) (h12 : a.get .x12 = wordAddress dst) (h13 : a.get .x13 = 0)
    (bs : src + 8 ≤ 2 ^ 33) (bd : dst + 4 ≤ 2 ^ 33) :
    Step st 1 8 1 (cq st) (fun u => ∃ v : BitVec 256,
      Sim u ⟨a.r, writeWindow a.m dst (digestWords v)⟩ ∧ u.pc = ip (k + 1)) := by
  obtain ⟨r, post⟩ := runs_call st a k src dst hs code kb pc h5 h10 h11 h12 h13 bs bd
  refine ⟨r, fun u hu => ?_⟩
  obtain ⟨v, _, s, p⟩ := post u hu
  exact ⟨v, s, p⟩

theorem step_cqs (c : Nat) (st : MachineState) (a : AS) (k : Nat) (hs : Sim st a)
    (code : ∀ i < c, At (k + i) .ECALL) (kb : k + c ≤ 262071) (pc : st.pc = ip k)
    (h5 : a.get .x5 = 0) (h10 : a.get .x10 = wordAddress 0) (h11 : a.get .x11 = 64)
    (h12 : a.get .x12 = wordAddress 0) (h13 : a.get .x13 = 0) :
    Step st c (8 * c) c (cqs c st) (fun u => ∃ m, Sim u ⟨a.r, m⟩ ∧ u.pc = ip (k + c)) :=
  runs_cqs c st a k hs code kb pc h5 h10 h11 h12 h13

end CommitGolfCandidate.C9
