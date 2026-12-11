import CommitGolfCandidate.GradedReference.C6Region

/-! # C6: front-region infrastructure

Instruction lookup for words 0–4878 of the check image, the mark and frontier counting facts the
front invariant needs (`fr_count`: at most 255 frontier nodes, for every leaf set), the byte
arithmetic of the mark array, and the initial machine state of the official `initialState`. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### Instruction lookup -/

theorem getD_app_left {l l' : List Instr} {n : Nat} (h : n < l.length) :
    (l ++ l').getD n .ECALL = l.getD n .ECALL := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {l l' : List Instr} {n : Nat} (h : l.length ≤ n) :
    (l ++ l').getD n .ECALL = l'.getD (n - l.length) .ECALL := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem progFront_length : Data.progFront.length = 31 := rfl

theorem mpBlock_length (n : Nat) : (mpBlock n).length = 4 := rfl

theorem mpCode_length : ∀ N : Nat, (mpCode N).length = 4 * N
  | 0 => rfl
  | N + 1 => by
    simp only [mpCode, List.length_append, mpCode_length N, mpBlock_length]
    omega

theorem fsHead_length : fsHead.length = 2 := rfl

theorem progB_eq : progB = Data.progFront ++ (mpCode 255 ++ (fsHead ++ fsCode fsOrder)) := by
  simp only [progB, List.append_assoc]

theorem prog_lt {w : Nat} (hw : w < 4879) : prog.getD w .ECALL = progB.getD w .ECALL := by
  unfold prog
  exact getD_app_left (by rw [progB_length]; exact hw)

theorem front_at {w : Nat} {i : Instr} (hw : w < 31) (h : Data.progFront.getD w .ECALL = i) :
    prog.getD w .ECALL = i := by
  rw [prog_lt (by omega), progB_eq, getD_app_left (by rw [progFront_length]; exact hw)]
  exact h

theorem mpCode_get : ∀ (N n j : Nat), 1 ≤ n → n ≤ N → j < 4 →
    (mpCode N).getD (4 * (N - n) + j) .ECALL = (mpBlock n).getD j .ECALL := by
  intro N
  induction N with
  | zero => intro n j h1 h2; omega
  | succ N ih =>
    intro n j h1 h2 hj
    simp only [mpCode]
    by_cases hn : n = N + 1
    · subst hn
      rw [getD_app_left (by rw [mpBlock_length]; omega)]
      congr 1
      omega
    · rw [getD_app_right (by rw [mpBlock_length]; omega), mpBlock_length,
        show 4 * (N + 1 - n) + j - 4 = 4 * (N - n) + j by omega]
      exact ih n j h1 (by omega) hj

theorem prog_mp {n j : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 255) (hj : j < 4) :
    prog.getD (31 + 4 * (255 - n) + j) .ECALL = (mpBlock n).getD j .ECALL := by
  rw [prog_lt (by omega), progB_eq, getD_app_right (by rw [progFront_length]; omega), progFront_length,
    getD_app_left (by rw [mpCode_length]; omega), show 31 + 4 * (255 - n) + j - 31 = 4 * (255 - n) + j by omega]
  exact mpCode_get 255 n j h1 h2 hj

theorem prog_head {j : Nat} (hj : j < 2) : prog.getD (1051 + j) .ECALL = fsHead.getD j .ECALL := by
  rw [prog_lt (by omega), progB_eq, getD_app_right (by rw [progFront_length]; omega), progFront_length,
    getD_app_right (by rw [mpCode_length]; omega), mpCode_length,
    getD_app_left (by rw [fsHead_length]; omega)]
  congr 1
  omega

def fsOffL (l : List Nat) (b : Nat) : Nat := ((l.take b).map (fun n => (fsBlock n).length)).sum

theorem fsCode_get : ∀ (l : List Nat) (b j : Nat), b < l.length → j < (fsBlock (l.getD b 0)).length →
    (fsCode l).getD (fsOffL l b + j) .ECALL = (fsBlock (l.getD b 0)).getD j .ECALL := by
  intro l
  induction l with
  | nil => intro b j hb; simp at hb
  | cons n rest ih =>
    intro b j hb hj
    cases b with
    | zero =>
      have e : fsOffL (n :: rest) 0 = 0 := rfl
      rw [e, Nat.zero_add]
      show (fsBlock n ++ fsCode rest).getD j .ECALL = (fsBlock n).getD j .ECALL
      exact getD_app_left hj
    | succ b =>
      have e : fsOffL (n :: rest) (b + 1) = (fsBlock n).length + fsOffL rest b := rfl
      have hb' : b < rest.length := by simp at hb; omega
      have hj' : j < (fsBlock (rest.getD b 0)).length := hj
      show (fsBlock n ++ fsCode rest).getD _ .ECALL = (fsBlock (rest.getD b 0)).getD j .ECALL
      rw [e, getD_app_right (by omega),
        show (fsBlock n).length + fsOffL rest b + j - (fsBlock n).length = fsOffL rest b + j by omega]
      exact ih b j hb' hj'

/-- The node scanned by block `b` of the frontier scan. -/
def node (b : Nat) : Nat := fsOrder.getD b 0

/-- Words before block `b` of the frontier scan. -/
def fsOff (b : Nat) : Nat := fsOffL fsOrder b

set_option maxRecDepth 65536 in
theorem fsOff_510 : fsOff 510 = 3826 := by decide +kernel

theorem fsOrder_len : fsOrder.length = 510 := fsOrder_spec.1

theorem node_mem {b : Nat} (hb : b < 510) : node b ∈ fsOrder := by
  have hl : b < fsOrder.length := by rw [fsOrder_len]; exact hb
  unfold node
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

theorem node_range {b : Nat} (hb : b < 510) : 2 ≤ node b ∧ node b < 512 :=
  fsOrder_spec.2.2 _ (node_mem hb)

theorem take_succ_node {b : Nat} (hb : b < 510) : fsOrder.take (b + 1) = fsOrder.take b ++ [node b] := by
  have hl : b < fsOrder.length := by rw [fsOrder_len]; exact hb
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  unfold node
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

theorem fsOff_succ {b : Nat} (hb : b < 510) : fsOff (b + 1) = fsOff b + (fsBlock (node b)).length := by
  unfold fsOff fsOffL
  rw [take_succ_node hb, List.map_append, List.sum_append]
  simp

theorem fsOff_mono : ∀ (d b : Nat), b + d ≤ 510 → fsOff b ≤ fsOff (b + d) := by
  intro d
  induction d with
  | zero => intro b _; exact le_refl _
  | succ d ih =>
    intro b h
    have := ih b (by omega)
    rw [show b + (d + 1) = (b + d) + 1 by omega, fsOff_succ (by omega)]
    omega

theorem fs_word_lt {b j : Nat} (hb : b < 510) (hj : j < (fsBlock (node b)).length) :
    1053 + fsOff b + j < 4879 := by
  have h1 := fsOff_succ hb
  have h2 := fsOff_mono (510 - (b + 1)) (b + 1) (by omega)
  rw [show b + 1 + (510 - (b + 1)) = 510 by omega, fsOff_510] at h2
  omega

theorem fsBlock_length (n : Nat) : (fsBlock n).length = if 256 ≤ n then 8 else 7 := by
  unfold fsBlock
  split <;> rfl

theorem prog_fs {b j : Nat} (hb : b < 510) (hj : j < (fsBlock (node b)).length) :
    prog.getD (1053 + fsOff b + j) .ECALL = (fsBlock (node b)).getD j .ECALL := by
  have hw := fs_word_lt hb hj
  rw [prog_lt hw, progB_eq, getD_app_right (by rw [progFront_length]; omega), progFront_length,
    getD_app_right (by rw [mpCode_length]; omega), mpCode_length,
    getD_app_right (by rw [fsHead_length]; omega), fsHead_length,
    show 1053 + fsOff b + j - 31 - 4 * 255 - 2 = fsOffL fsOrder b + j by unfold fsOff; omega]
  exact fsCode_get fsOrder b j (by rw [fsOrder_len]; exact hb) hj

/-! ### Mark-tree counting -/

open C5 in
theorem cm_int (G : Finset Nat) {p : Nat} (h1 : 1 ≤ p) (h2 : p < 256) :
    capMarked G p = (capMarked G (2 * p) || capMarked G (2 * p + 1)) := by
  rw [capMarked, ite_eq_left ⟨h1, h2⟩]

open C5 in
theorem cm_leaf (G : Finset Nat) {m : Nat} (h : 256 ≤ m) : capMarked G m = decide (m ∈ G) := by
  rw [capMarked, ite_eq_right (by omega)]

/-- A frontier node: unmarked, with a marked parent. -/
def fr (G : Finset Nat) (n : Nat) : Bool := !C5.capMarked G n && C5.capMarked G (n / 2)

/-- **At most 255 frontier nodes**, for every leaf set: distinct frontier nodes have distinct
parents, since a marked parent has a marked child. -/
theorem fr_count (G : Finset Nat) : (fsOrder.filter (fr G)).length ≤ 255 := by
  obtain ⟨-, hnd, hr⟩ := fsOrder_spec
  have nd : (fsOrder.filter (fr G)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup nd]
  calc (fsOrder.filter (fr G)).toFinset.card ≤ (Finset.Icc 1 255).card := by
        apply Finset.card_le_card_of_injOn (fun n => n / 2)
        · intro n hn
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hn
          have := hr n hn.1
          rw [Finset.mem_coe, Finset.mem_Icc]
          dsimp only
          omega
        · intro a ha b hb hab
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
          simp only at hab
          by_contra hne
          have ra := hr a ha.1
          have fa := ha.2
          have fb := hb.2
          simp only [fr, Bool.and_eq_true, Bool.not_eq_true'] at fa fb
          have hp := cm_int G (p := a / 2) (by omega) (by omega)
          rcases (by omega : (a = 2 * (a / 2) ∧ b = 2 * (a / 2) + 1) ∨ (a = 2 * (a / 2) + 1 ∧ b = 2 * (a / 2)))
            with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [← e2, ← e1, fa.1, fb.1] at hp
            have := fa.2
            rw [hp] at this
            simp at this
          · rw [← e1, ← e2, fa.1, fb.1] at hp
            have := fa.2
            rw [hp] at this
            simp at this
    _ = 255 := by simp

/-- Frontier nodes among the first `b` scanned. -/
def cntP (G : Finset Nat) (b : Nat) : Nat := ((fsOrder.take b).filter (fr G)).length

theorem cntP_le (G : Finset Nat) (b : Nat) : cntP G b ≤ 255 :=
  le_trans ((List.take_sublist b fsOrder).filter _).length_le (fr_count G)

theorem cntP_succ (G : Finset Nat) {b : Nat} (hb : b < 510) :
    cntP G (b + 1) = cntP G b + (if fr G (node b) then 1 else 0) := by
  unfold cntP
  rw [take_succ_node hb, List.filter_append, List.length_append]
  cases h : fr G (node b) <;> simp [List.filter, h]

theorem cntP_zero (G : Finset Nat) : cntP G 0 = 0 := rfl

/-! ### Byte arithmetic -/

def b2 (b : Bool) : BitVec 8 := if b then 1 else 0

theorem or_b2 (x y : Bool) :
    (((b2 x).zeroExtend 64 ||| (b2 y).zeroExtend 64 : Word).truncate 8) = b2 (x || y) := by
  cases x <;> cases y <;> decide

theorem sltu_b2 (x y : Bool) :
    (if BitVec.ult ((b2 x).zeroExtend 64 : Word) ((b2 y).zeroExtend 64) then (1 : Word) else 0) =
      if (!x && y) then 1 else 0 := by
  cases x <;> cases y <;> decide

theorem b2_ne_zero (x : Bool) : b2 x ≠ 0 ↔ x = true := by
  cases x <;> decide

set_option maxRecDepth 65536 in
theorem addr_lo_all : ∀ x, x < 512 →
    (BitVec.ofNat 64 2048 : Word) + signExtend12 (BitVec.ofNat 12 (2048 + x)) = BitVec.ofNat 64 x := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem imm_lo_all : ∀ x, x < 512 → (0 : Word) + signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
  decide +kernel

theorem x20_word {st : MachineState} (h : reg st .x20 = 2048) : st.getReg .x20 = BitVec.ofNat 64 2048 :=
  BitVec.eq_of_toNat_eq (h.trans rfl)

theorem mark_addr {st : MachineState} (h : reg st .x20 = 2048) {x : Nat} (hx : x < 512) :
    st.getReg .x20 + signExtend12 (BitVec.ofNat 12 (2048 + x)) = BitVec.ofNat 64 x := by
  rw [x20_word h]; exact addr_lo_all x hx

theorem mb_eq (st : MachineState) (x : Nat) : st.getByte (BitVec.ofNat 64 x) = mb st x := rfl

theorem mb_of_mem {st nxt : MachineState} (h : nxt.mem = st.mem) (m : Nat) : mb nxt m = mb st m := by
  unfold mb MachineState.getByte MachineState.getMem
  rw [h]

theorem G2_of_mem {st nxt : MachineState} (h : nxt.mem = st.mem) (g : G2 st) : G2 nxt := by
  intro a h1 h2
  rw [h]
  exact g a h1 h2

theorem mem_setPC (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl

theorem mb_setPC (s : MachineState) (p : Word) (m : Nat) : mb (s.setPC p) m = mb s m := rfl

theorem setByte_high {st : MachineState} {x : Word} {b : BitVec 8} (hx : x.toNat < 512) (a : Word)
    (ha : 512 ≤ a.toNat) : (st.setByte x b).mem a = st.mem a := by
  have : a ≠ alignToDword x := fun e => by
    have := align_toNat x
    rw [← e] at this
    omega
  simp [MachineState.setByte, MachineState.setMem, this]

theorem G2_setByte {st : MachineState} {x : Word} {b : BitVec 8} (hx : x.toNat < 512) (g : G2 st) :
    G2 (st.setByte x b) := by
  intro a h1 h2
  rw [setByte_high hx a h1]
  exact g a h1 h2

theorem mb_setByte (st : MachineState) {a m : Nat} (ha : a < 512) (hm : m < 512) (b : BitVec 8) :
    mb (st.setByte (BitVec.ofNat 64 a) b) m = if a = m then b else mb st m :=
  getByte_setByte st (by omega) (by omega) b

theorem mb_setMem_high (st : MachineState) {m : Nat} (hm : m < 512) {x : Word} (hx : 512 ≤ x.toNat) (v : Word) :
    mb (st.setMem x v) m = mb st m := by
  apply getByte_setMem_far st (by omega)
  intro e
  rw [e, BitVec.toNat_ofNat] at hx
  have : (m - m % 8) % 2 ^ 64 = m - m % 8 := Nat.mod_eq_of_lt (by omega)
  omega

theorem G2_setMem {st : MachineState} {x : Word} {v : Word} (hv : v.toNat < 512) (g : G2 st) :
    G2 (st.setMem x v) := by
  intro a h1 h2
  by_cases e : a = x
  · subst e
    simp [MachineState.setMem]
    exact hv
  · simp [MachineState.setMem, e]
    exact g a h1 h2

/-! ### The official initial state -/

theorem mem_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem dataBase_check : Riscv.dataBase (GradedReferenceImage.submission.image .check) = 68719476736 := by
  unfold Riscv.dataBase
  rw [C5.CheckImage.check_image_data]
  rfl

theorem layout_eq : GradedReferenceImage.submission.layout = ⟨4096, 4294971392, 4294971424, 8187289632, 8321507424, 12616474720⟩ :=
  rfl

theorem init_buffers_high (input : CheckInput) :
    ∀ b ∈ GradedReferenceImage.submission.inputBuffers .check input, 4294971392 ≤ b.address := by
  intro b hb
  simp only [Submission.inputBuffers, layout_eq, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [fixedBuffer, positionsBuffer, valuesBuffer]

theorem init_mem (input : CheckInput) (a : Word) (ha : a.toNat < 2560) :
    (GradedReferenceImage.submission.initialState .check input).mem a = 0 := by
  unfold Submission.initialState
  simp only [mem_setReg']
  rw [Finset.sum_eq_zero (fun j hj => ?_)]
  · rfl
  · have hj8 := Finset.mem_range.mp hj
    split
    · rename_i b hb
      have hm := List.mem_of_find?_eq_some hb
      have hp := List.find?_some hb
      have := init_buffers_high input b hm
      simp only [decide_eq_true_eq] at hp
      omega
    · simp [dataBase_check, show ¬ (68719476736 ≤ a.toNat + j) by omega]

theorem init_pc (input : CheckInput) : (GradedReferenceImage.submission.initialState .check input).pc = 4096#64 := rfl

theorem init_x13 (input : CheckInput) :
    (GradedReferenceImage.submission.initialState .check input).getReg .x13 = BitVec.ofNat 64 8187289632 := rfl

theorem init_x16 (input : CheckInput) :
    (GradedReferenceImage.submission.initialState .check input).getReg .x16 = BitVec.ofNat 64 input.positions.card := rfl

theorem extractByte_zero (k : Nat) : extractByte 0 k = 0 := by
  simp [extractByte]

theorem init_mb (input : CheckInput) {m : Nat} (hm : m < 2560) :
    mb (GradedReferenceImage.submission.initialState .check input) m = 0 := by
  unfold mb MachineState.getByte MachineState.getMem
  rw [init_mem input _ (by rw [align_toNat, BitVec.toNat_ofNat]; omega), extractByte_zero]

theorem init_G2 (input : CheckInput) : G2 (GradedReferenceImage.submission.initialState .check input) := by
  intro a _ h2
  rw [init_mem input a h2]
  decide

end GradedParent.C6
