import CommitGolfCandidate.C7Hard

/-! # C7: the paired-leaf blocks

The even leaf (words 4919–4998) and the odd leaf (words 4999–5076) of the frozen checker. Each
calls the compression on `v[0..8)` and `v[24..32)` (`q`, `r`), on `q ‖ r` (`z`), assembles the
25-word permutation input of `c3pPermWords` in `PW` (words 344–368), calls the permutation into
`PR` (words 369–393), and copies the leaf digest and the level-1 sibling into `KB`. The recorded
rows are exactly the four rows of `C3PLeafRows` for the nonce read from the proof. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- The three compression calls; `zo` is the byte offset of `z` from `s4`. -/
def leafA (zo : Nat) : List Instr :=
  [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .ADDI .x10 .x25 0#12, .ADDI .x12 .x20 640#12, .ECALL,
   .ADDI .x10 .x25 192#12, .ADDI .x12 .x20 672#12, .ECALL, .ADDI .x10 .x20 640#12,
   .ADDI .x12 .x20 (BitVec.ofNat 12 zo), .ECALL]

/-- The permutation call from `PW` into `PR`. -/
def permCall : List Instr :=
  [.ADDI .x11 .x0 200#12, .ADDI .x13 .x0 1#12, .ADDI .x10 .x20 704#12, .ADDI .x12 .x20 904#12, .ECALL]

def leafEB1 : List Instr :=
  [.LD .x29 .x25 56#12, .SD .x20 .x29 704#12, .LD .x29 .x25 64#12, .SD .x20 .x29 712#12, .LD .x29 .x25 72#12,
   .SD .x20 .x29 720#12, .LD .x29 .x25 80#12, .SD .x20 .x29 728#12, .LD .x29 .x25 88#12,
   .SD .x20 .x29 736#12, .LD .x29 .x25 96#12, .SD .x20 .x29 744#12, .LD .x29 .x25 104#12,
   .SD .x20 .x29 752#12, .LD .x29 .x25 112#12, .SD .x20 .x29 760#12, .LD .x29 .x25 120#12,
   .SD .x20 .x29 768#12, .LD .x29 .x25 128#12, .SD .x20 .x29 776#12, .LD .x29 .x25 136#12,
   .SD .x20 .x29 784#12, .LD .x29 .x25 144#12, .SD .x20 .x29 792#12, .LD .x29 .x25 152#12,
   .SD .x20 .x29 800#12, .LD .x29 .x25 160#12, .SD .x20 .x29 808#12, .LD .x29 .x25 168#12,
   .SD .x20 .x29 816#12, .LD .x29 .x25 176#12, .SD .x20 .x29 824#12, .LD .x29 .x25 184#12,
   .SD .x20 .x29 832#12, .SLLI .x6 .x27 8#6, .LUI .x7 1#20, .ADD .x6 .x6 .x7, .ADDI .x6 .x6 56#12,
   .SD .x20 .x6 872#12, .LD .x29 .x20 680#12, .SD .x20 .x29 880#12, .LD .x29 .x21 0#12, .SD .x20 .x29 888#12,
   .LD .x29 .x21 8#12, .SD .x20 .x29 896#12]

def leafOB1 : List Instr :=
  [.LD .x29 .x25 64#12, .SD .x20 .x29 768#12, .LD .x29 .x25 72#12, .SD .x20 .x29 776#12, .LD .x29 .x25 80#12,
   .SD .x20 .x29 784#12, .LD .x29 .x25 88#12, .SD .x20 .x29 792#12, .LD .x29 .x25 96#12,
   .SD .x20 .x29 800#12, .LD .x29 .x25 104#12, .SD .x20 .x29 808#12, .LD .x29 .x25 112#12,
   .SD .x20 .x29 816#12, .LD .x29 .x25 120#12, .SD .x20 .x29 824#12, .LD .x29 .x25 128#12,
   .SD .x20 .x29 832#12, .LD .x29 .x25 136#12, .SD .x20 .x29 840#12, .LD .x29 .x25 144#12,
   .SD .x20 .x29 848#12, .LD .x29 .x25 152#12, .SD .x20 .x29 856#12, .LD .x29 .x25 160#12,
   .SD .x20 .x29 864#12, .LD .x29 .x25 168#12, .SD .x20 .x29 872#12, .LD .x29 .x25 176#12,
   .SD .x20 .x29 880#12, .LD .x29 .x25 184#12, .SD .x20 .x29 888#12, .LD .x29 .x25 192#12,
   .SD .x20 .x29 896#12, .LD .x29 .x21 0#12, .SD .x20 .x29 704#12, .LD .x29 .x21 8#12, .SD .x20 .x29 712#12,
   .SLLI .x6 .x27 8#6, .LUI .x7 1#20, .ADD .x6 .x6 .x7, .SD .x20 .x6 720#12, .LD .x29 .x20 664#12,
   .SD .x20 .x29 728#12]

def leafEC : List Instr :=
  [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .LD .x29 .x20 1072#12, .SD .x20 .x29 512#12,
   .LD .x29 .x21 16#12, .SD .x20 .x29 544#12, .LD .x29 .x20 1080#12, .SD .x20 .x29 520#12,
   .LD .x29 .x21 24#12, .SD .x20 .x29 552#12, .LD .x29 .x20 1088#12, .SD .x20 .x29 528#12,
   .LD .x29 .x21 32#12, .SD .x20 .x29 560#12, .LD .x29 .x20 1096#12, .SD .x20 .x29 536#12,
   .LD .x29 .x21 40#12, .SD .x20 .x29 568#12]

def leafOC : List Instr :=
  [.ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12, .LD .x29 .x20 904#12, .SD .x20 .x29 544#12,
   .LD .x29 .x21 16#12, .SD .x20 .x29 512#12, .LD .x29 .x20 912#12, .SD .x20 .x29 552#12,
   .LD .x29 .x21 24#12, .SD .x20 .x29 520#12, .LD .x29 .x20 920#12, .SD .x20 .x29 560#12,
   .LD .x29 .x21 32#12, .SD .x20 .x29 528#12, .LD .x29 .x20 928#12, .SD .x20 .x29 568#12,
   .LD .x29 .x21 40#12, .SD .x20 .x29 536#12]

def leafE : List Instr := leafA 840 ++ leafEB1 ++ permCall ++ leafEC
def leafO : List Instr := leafA 736 ++ leafOB1 ++ permCall ++ leafOC

def leafRegs : List Reg := [.x6, .x7, .x10, .x11, .x12, .x13, .x29]

theorem window_qr (m : Memory) (A B : Words 4) :
    (window (writeWindow (writeWindow m 336 A) 340 B) 336 : Words 8) = c3pZWords A B := by
  funext i
  fin_cases i <;> simp (config := { decide := true }) [window, writeWindow, c3pZWords]

theorem window_wwin_out {n k : Nat} (m : Memory) (st : Nat) (w : Words k) (s : Nat) (h : s + n ≤ st ∨ st + k ≤ s) :
    (window (writeWindow m st w) s : Words n) = window m s := by
  funext i
  exact wwin_out m st w _ (by omega)

theorem replyWords_congr (y : BitVec 1600) {j k : Nat} (hj : j < 25) (hk : k < 25) (e : j = k) :
    replyWords y ⟨j, hj⟩ = replyWords y ⟨k, hk⟩ := by subst e; rfl

/-- The three compression calls record `q`, `r`, `z` and leave them at words 336–343 and `z`. -/
theorem leafA_run (oracle : Oracle) (b : AS) (rows : List PublicRow) {zo Vw : Nat} (hzo : zo = 840 ∨ zo = 736)
    (x5 : b.get .x5 = 0#64) (x20 : b.get .x20 = 2048#64) (x25 : b.get .x25 = BitVec.ofNat 64 (8 * Vw))
    (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33) {v : Words 32} (hv : ∀ i (h : i < 32), b.m (Vw + i) = v ⟨i, h⟩) :
    CValid oracle (b, rows) (leafA zo) ∧
    (crun oracle (b, rows) (leafA zo)).2 = rows ++
      [.compression (c3pQInput v) (c3pQ oracle.compression v), .compression (c3pRInput v) (c3pR oracle.compression v),
       .compression (c3pZInput oracle.compression v) (c3pZ oracle.compression v)] ∧
    (crun oracle (b, rows) (leafA zo)).1.m = writeWindow (writeWindow (writeWindow b.m 336
      (digestWords (c3pQ oracle.compression v))) 340 (digestWords (c3pR oracle.compression v))) (256 + zo / 8)
      (digestWords (c3pZ oracle.compression v)) ∧
    (crun oracle (b, rows) (leafA zo)).1.get .x11 = 64#64 ∧ (crun oracle (b, rows) (leafA zo)).1.get .x13 = 0#64 ∧
    (∀ g, g ∉ Dsts (leafA zo) → (crun oracle (b, rows) (leafA zo)).1.get g = b.get g) := by
  have kq : (window b.m Vw : Words 8) = c3pQWords v := funext fun i => hv i.val (by omega)
  have kr : (window b.m (Vw + 24) : Words 8) = c3pRWords v := funext fun i => by
    show b.m (Vw + 24 + i.val) = v ⟨24 + i.val, _⟩
    rw [Nat.add_assoc]
    exact hv _ _
  have hV8 : 8 * Vw + 192 < 18446744073709551616 := by omega
  have hV2 : Vw + 32 ≤ 8589934592 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun g hg => crun_get_of_not_mem oracle _ _ g hg⟩ <;>
  rcases hzo with rfl | rfl <;>
  · simp only [leafA]
    c7run [x5, x20, x25, kq, kr, window_qr, window_wwin_out, c3pQInput, c3pQ, c3pRInput, c3pR, c3pZInput, c3pZ,
      Nat.mul_mod_right, Nat.mul_add_mod, false_and, or_false, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try omega

/-- The permutation call. -/
theorem permCall_run (oracle : Oracle) (b : AS) (rows : List PublicRow) (x5 : b.get .x5 = 0#64)
    (x20 : b.get .x20 = 2048#64) :
    CValid oracle (b, rows) permCall ∧
    (crun oracle (b, rows) permCall).2 = rows ++
      [.permutation (packBuffer (window b.m 344)) (oracle.permutation (packBuffer (window b.m 344)))] ∧
    (crun oracle (b, rows) permCall).1.m =
      writeWindow b.m 369 (replyWords (oracle.permutation (packBuffer (window b.m 344)))) ∧
    (∀ g, g ∉ Dsts permCall → (crun oracle (b, rows) permCall).1.get g = b.get g) := by
  refine ⟨?_, ?_, ?_, fun g hg => crun_get_of_not_mem oracle _ _ g hg⟩ <;>
  · simp only [permCall]
    c7run [x5, x20]

set_option maxHeartbeats 10000000 in
/-- The even copy section assembles `c3pEvenWords` in `PW`. -/
theorem leafEB1_run (b : AS) {m0 : Memory} {Vw Xw : Nat} (index : Index) {v : Words 32} {q r z : BitVec 256}
    (hb : b.m = writeWindow (writeWindow (writeWindow m0 336 (digestWords q)) 340 (digestWords r)) 361 (digestWords z))
    (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (x25 : b.get .x25 = BitVec.ofNat 64 (8 * Vw)) (x27 : b.get .x27 = BitVec.ofNat 64 index.val)
    (hP : index.val < 2 ^ 24) (he : index.val % 2 = 0) (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33)
    (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33) (hv : ∀ i (h : i < 32), m0 (Vw + i) = v ⟨i, h⟩) :
    (window (arun b leafEB1).m 344 : Words 25) =
      c3pEvenWords index (fun i => m0 (Xw + i.val)) v (digestWords z) (digestWords r) ∧
    (∀ X, X < 344 ∨ 369 ≤ X → (arun b leafEB1).m X = b.m X) := by
  have hV8 : 8 * Vw + 256 < 18446744073709551616 := by omega
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have hP8 : index.val * 256 + 4096 + 56 < 18446744073709551616 := by omega
  refine ⟨funext fun i => ?_, fun X hX => ?_⟩
  · fin_cases i <;> simp only [window, leafEB1, arun_cons, arun_nil] <;>
      c7run [hb, x20, x21, x25, x27, hv, he, c3pEvenWords, c3pTag, c3pEven, Nat.mul_mod_right, Nat.mul_add_mod]
    all_goals first | (congr 1; omega) | rfl
  · simp only [leafEB1, arun_cons, arun_nil]
    c7run [x20, x21, x25, x27]

set_option maxHeartbeats 10000000 in
/-- The odd copy section assembles `c3pOddWords` in `PW`. -/
theorem leafOB1_run (b : AS) {m0 : Memory} {Vw Xw : Nat} (index : Index) {v : Words 32} {q r z : BitVec 256}
    (hb : b.m = writeWindow (writeWindow (writeWindow m0 336 (digestWords q)) 340 (digestWords r)) 348 (digestWords z))
    (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (x25 : b.get .x25 = BitVec.ofNat 64 (8 * Vw)) (x27 : b.get .x27 = BitVec.ofNat 64 index.val)
    (hP : index.val < 2 ^ 24) (ho : index.val % 2 = 1) (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33)
    (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33) (hv : ∀ i (h : i < 32), m0 (Vw + i) = v ⟨i, h⟩) :
    (window (arun b leafOB1).m 344 : Words 25) =
      c3pOddWords index (fun i => m0 (Xw + i.val)) v (digestWords z) (digestWords q) ∧
    (∀ X, X < 344 ∨ 369 ≤ X → (arun b leafOB1).m X = b.m X) := by
  have hV8 : 8 * Vw + 256 < 18446744073709551616 := by omega
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  have hP8 : index.val * 256 + 4096 < 18446744073709551616 := by omega
  refine ⟨funext fun i => ?_, fun X hX => ?_⟩
  · fin_cases i <;> simp only [window, leafOB1, arun_cons, arun_nil] <;>
      c7run [hb, x20, x21, x25, x27, hv, ho, c3pOddWords, c3pTag, c3pEven, Nat.mul_mod_right, Nat.mul_add_mod]
    all_goals first | (congr 1; omega) | rfl
  · simp only [leafOB1, arun_cons, arun_nil]
    c7run [x20, x21, x25, x27]

/-- The even write-back: the leaf digest `PR[21..25)` to the low half of `KB`. -/
theorem leafEC_run (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw' : Xw + 6 ≤ 2 ^ 33) :
    (arun b leafEC).get .x11 = 64#64 ∧ (arun b leafEC).get .x13 = 0#64 ∧
    (∀ i, i < 4 → (arun b leafEC).m (320 + i) = b.m (390 + i)) ∧
    (∀ X, X < 320 ∨ 328 ≤ X → (arun b leafEC).m X = b.m X) := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  refine ⟨?_, ?_, fun i hi => ?_, fun X hX => ?_⟩
  · simp only [leafEC, arun_cons, arun_nil]
    c7run [x20, x21]
  · simp only [leafEC, arun_cons, arun_nil]
    c7run [x20, x21]
  · interval_cases i <;> simp only [leafEC, arun_cons, arun_nil] <;> c7run [x20, x21]
  · simp only [leafEC, arun_cons, arun_nil]
    c7run [x20, x21]

/-- The odd write-back: the leaf digest `PR[0..4)` to the high half of `KB`. -/
theorem leafOC_run (b : AS) {Xw : Nat} (x20 : b.get .x20 = 2048#64) (x21 : b.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw' : Xw + 6 ≤ 2 ^ 33) :
    (arun b leafOC).get .x11 = 64#64 ∧ (arun b leafOC).get .x13 = 0#64 ∧
    (∀ i, i < 4 → (arun b leafOC).m (324 + i) = b.m (369 + i)) ∧
    (∀ X, X < 320 ∨ 328 ≤ X → (arun b leafOC).m X = b.m X) := by
  have hX8 : 8 * Xw + 48 < 18446744073709551616 := by omega
  refine ⟨?_, ?_, fun i hi => ?_, fun X hX => ?_⟩
  · simp only [leafOC, arun_cons, arun_nil]
    c7run [x20, x21]
  · simp only [leafOC, arun_cons, arun_nil]
    c7run [x20, x21]
  · interval_cases i <;> simp only [leafOC, arun_cons, arun_nil] <;> c7run [x20, x21]
  · simp only [leafOC, arun_cons, arun_nil]
    c7run [x20, x21]

/-- What a leaf block establishes, at the code position `k` where the path levels start. -/
def LeafPost (oracle : Oracle) (a : AS) (rows : List PublicRow) (index : Index) (Xw : Nat) (v : Words 32) (k : Nat)
    (R : Cfg → Prop) : Prop :=
  ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' → st'.pc.toNat = 4096 + 4 * k →
    (∀ g, g ∉ leafRegs → a'.get g = a.get g) → a'.get .x11 = 64#64 → a'.get .x13 = 0#64 →
    (∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → a'.m X = a.m X) → (∀ x ∈ rows, x ∈ rows') →
    C3PLeafRows rows' oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v →
    (∃ s, KB a'.m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) s) →
    R (st', rows')

set_option maxHeartbeats 1000000 in
/-- **The even leaf.** -/
theorem leaf_even (oracle : Oracle) {w : Nat} (hc : CodeAt w (leafE ++ [.JAL .x0 316#21])) (hw : w + 158 < 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (x5 : a.get .x5 = 0#64) (x20 : a.get .x20 = 2048#64) {Vw Xw : Nat}
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (x25 : a.get .x25 = BitVec.ofNat 64 (8 * Vw))
    (index : Index) (x27 : a.get .x27 = BitVec.ofNat 64 index.val) (he : index.val % 2 = 0)
    (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33)
    {v : Words 32} (hv : ∀ i (h : i < 32), a.m (Vw + i) = v ⟨i, h⟩) {R : Cfg → Prop}
    (hR : LeafPost oracle a rows index Xw v (w + 158) R) : Reach oracle (st, rows) R := by
  have hP : index.val < 2 ^ 24 := index.isLt
  have nd : ∀ (ops : List Instr), (∀ x ∈ Dsts ops, x ∈ leafRegs) → ∀ g, g ∉ leafRegs → g ∉ Dsts ops :=
    fun _ h g hg hm => hg (h g hm)
  have cA : CodeAt w (leafA 840) := hc.left.left.left.left
  have cB : CodeAt (w + 11) leafEB1 := codeAt_eq hc.left.left.left.right (by rfl)
  have cP : CodeAt (w + 56) permCall := codeAt_eq hc.left.left.right (by rfl)
  have cC : CodeAt (w + 61) leafEC := codeAt_eq hc.left.right (by rfl)
  obtain ⟨av, arows, am, -, -, ag⟩ := leafA_run oracle a rows (zo := 840) (Or.inl rfl) x5 x20 x25 hVw hVw' hv
  rw [show 256 + 840 / 8 = 361 from rfl] at am
  refine reach_run_then oracle hs hpc rfl cA (by show w + 11 ≤ 5830; omega) av ?_
  intro st1 hs1 hpc1
  set b1 := (crun oracle (a, rows) (leafA 840)).1 with hb1
  set rows1 := (crun oracle (a, rows) (leafA 840)).2 with hrows1
  have r1 : ∀ g, g ∉ Dsts (leafA 840) → b1.get g = a.get g := ag
  obtain ⟨bw, bm⟩ := leafEB1_run b1 (m0 := a.m) index am ((r1 .x20 (by decide)).trans x20)
    ((r1 .x21 (by decide)).trans x21) ((r1 .x25 (by decide)).trans x25) ((r1 .x27 (by decide)).trans x27) hP he
    hVw hVw' hXw hXw' hv
  refine reach_arun_then oracle hs1 (hpc1.trans (by rfl)) rfl cB (by show w + 11 + 45 ≤ 5830; omega) ?_
  intro st2 hs2 hpc2
  set b2 := arun b1 leafEB1 with hb2
  have r2 : ∀ g, g ∉ Dsts leafEB1 → b2.get g = b1.get g := fun g hg => arun_get_of_not_mem _ b1 g hg
  obtain ⟨pv, prows, pm, pg⟩ := permCall_run oracle b2 rows1 (((r2 .x5 (by decide)).trans (r1 .x5 (by decide))).trans x5)
    (((r2 .x20 (by decide)).trans (r1 .x20 (by decide))).trans x20)
  refine reach_run_then oracle hs2 (hpc2.trans (by rfl)) rfl cP (by show w + 56 + 5 ≤ 5830; omega) pv ?_
  intro st3 hs3 hpc3
  set b3 := (crun oracle (b2, rows1) permCall).1 with hb3
  set rows3 := (crun oracle (b2, rows1) permCall).2 with hrows3
  have g3 : ∀ g, g ∉ leafRegs → b3.get g = a.get g := fun g hg => by
    rw [pg g (nd _ (by decide) g hg), r2 g (nd _ (by decide) g hg), r1 g (nd _ (by decide) g hg)]
  obtain ⟨c11, c13, cw, cm⟩ := leafEC_run b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw'
  -- the recorded rows
  have hperm : c3pPermInput oracle.compression index (fun i => a.m (Xw + i.val)) v = packBuffer (window b2.m 344) := by
    rw [bw]
    unfold c3pPermInput c3pPermWords
    rw [ite_eq_left_of_eq_true (c := c3pEven index) _ _ (eq_true he)]
  have leaf : C3PLeafRows rows3 oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [prows, arows]; simp
    · rw [prows, arows]; simp
    · rw [prows, arows]; simp
    · rw [prows, hperm]; simp
  have hd : c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v =
      c3pEvenDigest (oracle.permutation (packBuffer (window b2.m 344))) := by
    rw [← hperm]
    simp only [c3pLeafDigest, c3pDigestWindow, c3pEven, he, Nat.one_ne_zero, eq_self_iff_true, ↓reduceIte]
  refine reach_arun_then oracle hs3 (hpc3.trans (by rfl)) rfl cC (by show w + 61 + 18 ≤ 5830; omega) ?_
  intro st4 hs4 hpc4
  have cJ : C6.prog.getD (w + 79) .ECALL = .JAL .x0 316#21 := (codeAt_eq hc.right (by rfl)).head
  have hpc4' : st4.pc.toNat = 4096 + 4 * (w + 79) := hpc4.trans (by rfl)
  refine Reach.of_steps1 (Steps1.of_step (dstep_jal oracle (rows := rows3) hpc4' (by omega) cJ)) ?_
  have frame : ∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → (arun b3 leafEC).m X = a.m X := by
    intro X hX
    rw [cm X (by omega), pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  have regs : ∀ g, g ∉ leafRegs → (arun b3 leafEC).get g = a.get g := fun g hg => by
    rw [arun_get_of_not_mem _ b3 g (nd _ (by decide) g hg), g3 g hg]
  have grow : ∀ x ∈ rows, x ∈ rows3 := fun x hx => by
    rw [prows, arows]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have kb : ∃ s, KB (arun b3 leafEC).m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) s := by
    refine ⟨W4 (arun b3 leafEC).m (324 - 4 * (index.val % 2)), ?_, rfl⟩
    rw [he, hd]
    show W4 (arun b3 leafEC).m 320 = _
    refine W4_of (fun i => ?_)
    rw [cw i.val i.isLt, pm, wwin_in _ _ _ _ (by omega) (by omega)]
    exact (replyWords_congr _ _ _ (by omega)).trans (reply_even _ i)
  refine hR _ _ rows3 (sim_setPC hs4 _) ?_ regs c11 c13 frame grow leaf kb
  rw [pc_setPC]
  exact (pc_fwd hpc4' (d := 79) (by decide) (by omega)).trans (by omega)

set_option maxHeartbeats 1000000 in
/-- **The odd leaf.** -/
theorem leaf_odd (oracle : Oracle) {w : Nat} (hc : CodeAt w leafO) (hw : w + 78 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (x5 : a.get .x5 = 0#64) (x20 : a.get .x20 = 2048#64) {Vw Xw : Nat}
    (x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw)) (x25 : a.get .x25 = BitVec.ofNat 64 (8 * Vw))
    (index : Index) (x27 : a.get .x27 = BitVec.ofNat 64 index.val) (ho : index.val % 2 = 1)
    (hVw : 394 ≤ Vw) (hVw' : Vw + 32 ≤ 2 ^ 33) (hXw : 394 ≤ Xw) (hXw' : Xw + 6 ≤ 2 ^ 33)
    {v : Words 32} (hv : ∀ i (h : i < 32), a.m (Vw + i) = v ⟨i, h⟩) {R : Cfg → Prop}
    (hR : LeafPost oracle a rows index Xw v (w + 78) R) : Reach oracle (st, rows) R := by
  have hP : index.val < 2 ^ 24 := index.isLt
  have nd : ∀ (ops : List Instr), (∀ x ∈ Dsts ops, x ∈ leafRegs) → ∀ g, g ∉ leafRegs → g ∉ Dsts ops :=
    fun _ h g hg hm => hg (h g hm)
  have cA : CodeAt w (leafA 736) := hc.left.left.left
  have cB : CodeAt (w + 11) leafOB1 := codeAt_eq hc.left.left.right (by rfl)
  have cP : CodeAt (w + 55) permCall := codeAt_eq hc.left.right (by rfl)
  have cC : CodeAt (w + 60) leafOC := codeAt_eq hc.right (by rfl)
  obtain ⟨av, arows, am, -, -, ag⟩ := leafA_run oracle a rows (zo := 736) (Or.inr rfl) x5 x20 x25 hVw hVw' hv
  rw [show 256 + 736 / 8 = 348 from rfl] at am
  refine reach_run_then oracle hs hpc rfl cA (by show w + 11 ≤ 5830; omega) av ?_
  intro st1 hs1 hpc1
  set b1 := (crun oracle (a, rows) (leafA 736)).1 with hb1
  set rows1 := (crun oracle (a, rows) (leafA 736)).2 with hrows1
  have r1 : ∀ g, g ∉ Dsts (leafA 736) → b1.get g = a.get g := ag
  obtain ⟨bw, bm⟩ := leafOB1_run b1 (m0 := a.m) index am ((r1 .x20 (by decide)).trans x20)
    ((r1 .x21 (by decide)).trans x21) ((r1 .x25 (by decide)).trans x25) ((r1 .x27 (by decide)).trans x27) hP ho
    hVw hVw' hXw hXw' hv
  refine reach_arun_then oracle hs1 (hpc1.trans (by rfl)) rfl cB (by show w + 11 + 44 ≤ 5830; omega) ?_
  intro st2 hs2 hpc2
  set b2 := arun b1 leafOB1 with hb2
  have r2 : ∀ g, g ∉ Dsts leafOB1 → b2.get g = b1.get g := fun g hg => arun_get_of_not_mem _ b1 g hg
  obtain ⟨pv, prows, pm, pg⟩ := permCall_run oracle b2 rows1 (((r2 .x5 (by decide)).trans (r1 .x5 (by decide))).trans x5)
    (((r2 .x20 (by decide)).trans (r1 .x20 (by decide))).trans x20)
  refine reach_run_then oracle hs2 (hpc2.trans (by rfl)) rfl cP (by show w + 55 + 5 ≤ 5830; omega) pv ?_
  intro st3 hs3 hpc3
  set b3 := (crun oracle (b2, rows1) permCall).1 with hb3
  set rows3 := (crun oracle (b2, rows1) permCall).2 with hrows3
  have g3 : ∀ g, g ∉ leafRegs → b3.get g = a.get g := fun g hg => by
    rw [pg g (nd _ (by decide) g hg), r2 g (nd _ (by decide) g hg), r1 g (nd _ (by decide) g hg)]
  obtain ⟨c11, c13, cw, cm⟩ := leafOC_run b3 ((g3 .x20 (by decide)).trans x20) ((g3 .x21 (by decide)).trans x21) hXw'
  -- the recorded rows
  have hperm : c3pPermInput oracle.compression index (fun i => a.m (Xw + i.val)) v = packBuffer (window b2.m 344) := by
    rw [bw]
    unfold c3pPermInput c3pPermWords
    rw [ite_eq_right_of_eq_false (c := c3pEven index) _ _ (eq_false (by unfold c3pEven; omega))]
  have leaf : C3PLeafRows rows3 oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [prows, arows]; simp
    · rw [prows, arows]; simp
    · rw [prows, arows]; simp
    · rw [prows, hperm]; simp
  have hd : c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v =
      outputDigest (oracle.permutation (packBuffer (window b2.m 344))) := by
    rw [← hperm]
    simp only [c3pLeafDigest, c3pDigestWindow, c3pEven, ho, Nat.one_ne_zero, eq_self_iff_true, ↓reduceIte]
  refine reach_arun oracle hs3 (hpc3.trans (by rfl)) rfl cC (by show w + 60 + 18 ≤ 5830; omega)
    (by show 0 < 18; omega) ?_
  intro st4 hs4 hpc4
  have frame : ∀ X, X < 320 ∨ (328 ≤ X ∧ X < 336) ∨ 394 ≤ X → (arun b3 leafOC).m X = a.m X := by
    intro X hX
    rw [cm X (by omega), pm, wwin_out _ _ _ _ (by omega), bm X (by omega), am, wwin_out _ _ _ _ (by omega),
      wwin_out _ _ _ _ (by omega), wwin_out _ _ _ _ (by omega)]
  have regs : ∀ g, g ∉ leafRegs → (arun b3 leafOC).get g = a.get g := fun g hg => by
    rw [arun_get_of_not_mem _ b3 g (nd _ (by decide) g hg), g3 g hg]
  have grow : ∀ x ∈ rows, x ∈ rows3 := fun x hx => by
    rw [prows, arows]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have kb : ∃ s, KB (arun b3 leafOC).m (index.val % 2)
      (c3pLeafDigest oracle.compression oracle.permutation index (fun i => a.m (Xw + i.val)) v) s := by
    refine ⟨W4 (arun b3 leafOC).m (324 - 4 * (index.val % 2)), ?_, rfl⟩
    rw [ho, hd]
    show W4 (arun b3 leafOC).m 324 = _
    refine W4_of (fun i => ?_)
    rw [cw i.val i.isLt, pm, wwin_in _ _ _ _ (by omega) (by omega)]
    exact (replyWords_congr _ _ _ (by omega)).trans (reply_odd _ i)
  exact hR st4 _ rows3 hs4 (hpc4.trans (by rfl)) regs c11 c13 frame grow leaf kb

end CommitGolfCandidate.C7
